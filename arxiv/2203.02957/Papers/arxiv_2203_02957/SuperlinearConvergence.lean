module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "A
   regularized Newton method for $\ell_q$-norm composite optimization problems",
   arXiv:2203.02957, https://arxiv.org/abs/2203.02957. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02957.Defs
public import Papers.arxiv_2203_02957.SubdiffKL
public import Papers.arxiv_2203_02957.AlgorithmProps
public import Papers.arxiv_2203_02957.NewtonBounds
public import Papers.arxiv_2203_02957.ObjectiveConvergence
public import Papers.arxiv_2203_02957.IterateConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# $Q$-Superlinear Convergence Rate for HpgSRN (`arXiv:2203.02957`)

Formalization of Theorem 4.2 (`lemma-newtondir`) of Yuqia Wu, Shaohua Pan, and Xiaoqi Yang,
*"A regularized Newton method for $\ell_q$-norm composite optimization problems"*,
`arXiv:2203.02957`: under Assumptions 4.1–4.2, the KL property, positive semidefiniteness
$\nabla^2 F_{S_*}(u^*) \succeq 0$, and the local error bound
$\kappa_1 \mathrm{dist}(u, \mathcal{U}^*) \le \|\nabla F_{S_*}(u)\|$ on $\mathbb{B}(u^*, \delta)$,
the iterate sequence $\{x^k\}_{k \in \mathbb{N}}$ converges to $x^*$ at a $Q$-superlinear rate
of order $1 + \sigma$. All Ueda–Yamashita intermediate estimates (direction bound, eventual unit
Armijo step, and superlinear distance contraction) are proved directly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal
open Filter Topology Set

/-! ### Private Taylor and Ueda–Yamashita Step Helpers -/

private lemma norm_grad_sub_taylor_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam cH : ℝ}
    {S : Finset (Fin n)} {u₁ u₂ : EuclideanSpace ℝ S}
    (hseg_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i : S, (u₁ + τ • (u₂ - u₁)).ofLp i ≠ 0)
    (hLip : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖hessianSub A f q lam S (u₁ + τ • (u₂ - u₁)) - hessianSub A f q lam S u₁‖ ≤
        cH * ‖(u₁ + τ • (u₂ - u₁)) - u₁‖) :
    ‖gradient (objectiveSub A f q lam S) u₂ - gradient (objectiveSub A f q lam S) u₁ -
        hessianSub A f q lam S u₁ (u₂ - u₁)‖ ≤
      cH * ‖u₂ - u₁‖ ^ 2 := by
  rcases eq_or_ne u₂ u₁ with rfl | hne
  · simp
  have hcH_nn : 0 ≤ cH := by
    have h1 := hLip 1 (right_mem_Icc.2 zero_le_one)
    rw [one_smul, add_sub_cancel_left] at h1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (norm_pos_iff.2 (sub_ne_zero.2 hne))
  let γ : ℝ → EuclideanSpace ℝ S := fun τ ↦
    gradient (objectiveSub A f q lam S) (u₁ + τ • (u₂ - u₁)) -
      τ • hessianSub A f q lam S u₁ (u₂ - u₁)
  have hγ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ
        ((hessianSub A f q lam S (u₁ + τ • (u₂ - u₁)) - hessianSub A f q lam S u₁) (u₂ - u₁))
        (Set.Icc 0 1) τ := fun τ hτ ↦ by
    have hc2 := contDiffAt_objectiveSub (A := A) hf (q := q) lam S (hseg_ne τ hτ)
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (objectiveSub A f q lam S)) (u₁ + τ • (u₂ - u₁)) :=
      hc2.fderiv_right (m := 1) (by decide)
    let e : StrongDual ℝ (EuclideanSpace ℝ S) →L[ℝ] EuclideanSpace ℝ S :=
      LinearMap.toContinuousLinearMap
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.toLinearMap
    have hcomp : gradient (objectiveSub A f q lam S) = e ∘ fderiv ℝ (objectiveSub A f q lam S) :=
      rfl
    have hg_diff : DifferentiableAt ℝ (gradient (objectiveSub A f q lam S))
        (u₁ + τ • (u₂ - u₁)) := by
      rw [hcomp]; exact (e.contDiff.contDiffAt.comp _ h1).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ u₁ + s • (u₂ - u₁)) (u₂ - u₁) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (u₂ - u₁)).const_add u₁
    have hd1 : HasDerivAt (fun s ↦ gradient (objectiveSub A f q lam S) (u₁ + s • (u₂ - u₁)))
        (hessianSub A f q lam S (u₁ + τ • (u₂ - u₁)) (u₂ - u₁)) τ := by
      rw [hessianSub_def]; exact hg_diff.hasFDerivAt.comp_hasDerivAt τ hline
    have hd2 : HasDerivAt (fun s : ℝ ↦ s • hessianSub A f q lam S u₁ (u₂ - u₁))
        (hessianSub A f q lam S u₁ (u₂ - u₁)) τ := by
      simpa using (hasDerivAt_id τ).smul_const (hessianSub A f q lam S u₁ (u₂ - u₁))
    exact ((hd1.sub hd2).congr_deriv (by rw [sub_apply])).hasDerivWithinAt
  have hγ_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖(hessianSub A f q lam S (u₁ + τ • (u₂ - u₁)) - hessianSub A f q lam S u₁) (u₂ - u₁)‖ ≤
        cH * ‖u₂ - u₁‖ ^ 2 := fun τ hτ ↦ by
    have h1 := hLip τ hτ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at h1
    have h2 : cH * (τ * ‖u₂ - u₁‖) ≤ cH * ‖u₂ - u₁‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hτ.2) hcH_nn
    calc ‖(hessianSub A f q lam S (u₁ + τ • (u₂ - u₁)) - hessianSub A f q lam S u₁) (u₂ - u₁)‖
        ≤ ‖hessianSub A f q lam S (u₁ + τ • (u₂ - u₁)) - hessianSub A f q lam S u₁‖ *
            ‖u₂ - u₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (cH * ‖u₂ - u₁‖) * ‖u₂ - u₁‖ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
      _ = cH * ‖u₂ - u₁‖ ^ 2 := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hγ_deriv hγ_bd (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hγ0 : γ 0 = gradient (objectiveSub A f q lam S) u₁ := by simp [γ]
  have hγ1 : γ 1 = gradient (objectiveSub A f q lam S) u₂ -
      hessianSub A f q lam S u₁ (u₂ - u₁) := by simp [γ]
  rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
  have heq : (gradient (objectiveSub A f q lam S) u₂ - hessianSub A f q lam S u₁ (u₂ - u₁)) -
      gradient (objectiveSub A f q lam S) u₁ =
      gradient (objectiveSub A f q lam S) u₂ - gradient (objectiveSub A f q lam S) u₁ -
        hessianSub A f q lam S u₁ (u₂ - u₁) := by abel
  rwa [heq] at hmv

/-- Single-step Ueda–Yamashita Lemma 5.3 direction bound:
$\|d\| \le \bigl(\frac{L_H}{b_2 \kappa_1^\sigma} \varepsilon^{1-\sigma} +
\frac{b_1}{b_1 - 1} + 1\bigr) \mathrm{dist}(u, \mathcal{U}^*)$. -/
private lemma ueda_yamashita_dir_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    {q lam b₁ b₂ σ ε L_H κ₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₂ : 0 < b₂) (hσ : σ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hε_pos : 0 < ε) (hLH_pos : 0 < L_H) (hκ₁_pos : 0 < κ₁)
    {SStar : Finset (Fin n)} (hSStar_ne : SStar.Nonempty)
    {uStar u uTilde du : EuclideanSpace ℝ SStar}
    (hu_cb : u ∈ Metric.closedBall uStar ε)
    (huTilde_cb : uTilde ∈ Metric.closedBall uStar ε)
    (huTilde_grad : gradient (objectiveSub A f q lam SStar) uTilde = 0)
    (hdist_eq : ‖u - uTilde‖ = Metric.infDist u (secondOrderStationarySub A f q lam SStar))
    (hdist_le : Metric.infDist u (secondOrderStationarySub A f q lam SStar) ≤ ε)
    (hball_ne : ∀ w ∈ Metric.closedBall uStar ε, ∀ i : SStar, w.ofLp i ≠ 0)
    (hH_lip : ∀ u₁ ∈ Metric.closedBall uStar ε, ∀ u₂ ∈ Metric.closedBall uStar ε,
      ‖hessianSub A f q lam SStar u₁ - hessianSub A f q lam SStar u₂‖ ≤ L_H * ‖u₁ - u₂‖)
    (hG_eq : regHessianSub A f q lam b₁ b₂ σ SStar u du =
      -gradient (objectiveSub A f q lam SStar) u)
    (hr_pos : 0 < ‖gradient (objectiveSub A f q lam SStar) u‖)
    (herr : κ₁ * Metric.infDist u (secondOrderStationarySub A f q lam SStar) ≤
      ‖gradient (objectiveSub A f q lam SStar) u‖) :
    ‖du‖ ≤ (L_H / (b₂ * κ₁ ^ σ) * ε ^ (1 - σ) + b₁ / (b₁ - 1) + 1) *
      Metric.infDist u (secondOrderStationarySub A f q lam SStar) := by
  set r := gradient (objectiveSub A f q lam SStar) u
  set H := hessianSub A f q lam SStar u
  set G := regHessianSub A f q lam b₁ b₂ σ SStar u
  set distk := Metric.infDist u (secondOrderStationarySub A f q lam SStar)
  have hdist_nn : 0 ≤ distk := Metric.infDist_nonneg
  have hb1_sub : 0 < b₁ - 1 := by linarith
  have h1σ_pos : 0 < 1 - σ := by linarith [hσ.2]
  have htay : ‖-r + H (u - uTilde)‖ ≤ L_H * distk ^ 2 := by
    have hseg_cb : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        u + τ • (uTilde - u) ∈ Metric.closedBall uStar ε := fun τ hτ ↦ by
      have heq : u + τ • (uTilde - u) = (1 - τ) • u + τ • uTilde := by module
      rw [heq]; exact convex_closedBall uStar ε hu_cb huTilde_cb (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    have h1 := norm_grad_sub_taylor_le (A := A) hf (q := q) (lam := lam) (cH := L_H)
      (u₁ := u) (u₂ := uTilde)
      (fun τ hτ ↦ hball_ne _ (hseg_cb τ hτ))
      (fun τ hτ ↦ hH_lip _ (hseg_cb τ hτ) _ hu_cb)
    rw [huTilde_grad, zero_sub] at h1
    have hneg_eq : -r - H (uTilde - u) = -r + H (u - uTilde) := by
      rw [show uTilde - u = -(u - uTilde) by abel, map_neg, sub_neg_eq_add]
    rw [hneg_eq, norm_sub_rev uTilde u, hdist_eq] at h1
    exact h1
  set μk : ℝ := b₁ * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ
  set v : EuclideanSpace ℝ SStar := du + (u - uTilde)
  have hGv : G v = (-r + H (u - uTilde)) + μk • (u - uTilde) := by
    rw [map_add, hG_eq]
    have hreg : G (u - uTilde) = H (u - uTilde) + μk • (u - uTilde) := by
      simp only [G, H, r, μk, regHessianSub_def, add_apply, smul_apply,
        ContinuousLinearMap.id_apply]
    rw [hreg]; abel
  have hmin_ge := le_minEig_regHessianSub A f q lam b₁ b₂ σ hSStar_ne u
  have hmin_pos : 0 < minEig G := by
    have h1 : 0 ≤ (b₁ - 1) * zetaSub A f q lam SStar u :=
      mul_nonneg hb1_sub.le (zetaSub_nonneg _ _ _ _ _ _)
    have h2 : 0 < b₂ * ‖r‖ ^ σ := mul_pos hb₂ (Real.rpow_pos_of_pos hr_pos σ)
    linarith
  have hmin_v := norm_mul_minEig_le_norm_apply G v
  have hGv_norm : ‖G v‖ ≤ L_H * distk ^ 2 + μk * distk := by
    have hμ_nn : 0 ≤ μk :=
      add_nonneg (mul_nonneg (by linarith) (zetaSub_nonneg _ _ _ _ _ _))
        (mul_nonneg hb₂.le (Real.rpow_nonneg (norm_nonneg _) _))
    calc ‖G v‖
        ≤ ‖-r + H (u - uTilde)‖ + ‖μk • (u - uTilde)‖ := by rw [hGv]; exact norm_add_le _ _
      _ = ‖-r + H (u - uTilde)‖ + μk * ‖u - uTilde‖ := by
          rw [norm_smul, Real.norm_of_nonneg hμ_nn]
      _ ≤ L_H * distk ^ 2 + μk * distk := by rw [hdist_eq]; linarith
  have hμ_ratio : μk ≤ (b₁ / (b₁ - 1)) * minEig G := by
    have hratio_ge1 : 1 ≤ b₁ / (b₁ - 1) := (one_le_div hb1_sub).2 (by linarith)
    have h1 : b₁ * zetaSub A f q lam SStar u =
        (b₁ / (b₁ - 1)) * ((b₁ - 1) * zetaSub A f q lam SStar u) := by
      field_simp [hb1_sub.ne']
    have h2 : b₂ * ‖r‖ ^ σ ≤ (b₁ / (b₁ - 1)) * (b₂ * ‖r‖ ^ σ) :=
      le_mul_of_one_le_left (mul_nonneg hb₂.le (Real.rpow_nonneg (norm_nonneg _) _)) hratio_ge1
    have h3 : (b₁ / (b₁ - 1)) * ((b₁ - 1) * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ) ≤
        (b₁ / (b₁ - 1)) * minEig G :=
      mul_le_mul_of_nonneg_left hmin_ge (by positivity)
    dsimp [μk]; linarith
  have hquad_ratio : L_H * distk ^ 2 ≤ (L_H / (b₂ * κ₁ ^ σ) * ε ^ (1 - σ)) * distk * minEig G := by
    rcases eq_or_lt_of_le hdist_nn with h0 | hdist_pos
    · rw [← h0]; simp
    · have hmin_b2 : b₂ * (κ₁ * distk) ^ σ ≤ minEig G := by
        have h1 : (κ₁ * distk) ^ σ ≤ ‖r‖ ^ σ :=
          Real.rpow_le_rpow (mul_nonneg hκ₁_pos.le hdist_nn) herr hσ.1.le
        have h2 : 0 ≤ (b₁ - 1) * zetaSub A f q lam SStar u :=
          mul_nonneg hb1_sub.le (zetaSub_nonneg _ _ _ _ _ _)
        have h3 : b₂ * (κ₁ * distk) ^ σ ≤ b₂ * ‖r‖ ^ σ := mul_le_mul_of_nonneg_left h1 hb₂.le
        linarith
      have hpow_split : distk ^ 2 = distk ^ (1 - σ) * distk * distk ^ σ := by
        rw [show distk ^ 2 = distk ^ (2 : ℝ) by norm_cast,
          show distk ^ (1 - σ) * distk = distk ^ (1 - σ) * distk ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hdist_pos, ← Real.rpow_add hdist_pos]
        congr 1; ring
      have hd_eps : distk ^ (1 - σ) ≤ ε ^ (1 - σ) :=
        Real.rpow_le_rpow hdist_nn hdist_le h1σ_pos.le
      have hmul_b2 : b₂ * κ₁ ^ σ * distk ^ σ ≤ minEig G := by
        rwa [Real.mul_rpow hκ₁_pos.le hdist_nn, ← mul_assoc] at hmin_b2
      have hLH_step : L_H * distk ^ 2 =
          (L_H / (b₂ * κ₁ ^ σ) * distk ^ (1 - σ)) * distk * (b₂ * κ₁ ^ σ * distk ^ σ) := by
        rw [hpow_split]; field_simp [hb₂.ne', (Real.rpow_pos_of_pos hκ₁_pos σ).ne']
      have hA : (L_H / (b₂ * κ₁ ^ σ) * distk ^ (1 - σ)) * distk ≤
          (L_H / (b₂ * κ₁ ^ σ) * ε ^ (1 - σ)) * distk := by gcongr
      have h1 := mul_le_mul hA hmul_b2 (by positivity) (by positivity)
      linarith
  have hv_le : ‖v‖ ≤ (L_H / (b₂ * κ₁ ^ σ) * ε ^ (1 - σ) + b₁ / (b₁ - 1)) * distk := by
    have hcomb : minEig G * ‖v‖ ≤
        minEig G * ((L_H / (b₂ * κ₁ ^ σ) * ε ^ (1 - σ) + b₁ / (b₁ - 1)) * distk) := by
      have h1 : μk * distk ≤ (b₁ / (b₁ - 1)) * minEig G * distk :=
        mul_le_mul_of_nonneg_right hμ_ratio hdist_nn
      linarith [hmin_v.trans hGv_norm]
    exact le_of_mul_le_mul_left hcomb hmin_pos
  have htri : ‖du‖ ≤ ‖v‖ + ‖u - uTilde‖ := by
    have heq : du = v - (u - uTilde) := by dsimp [v]; abel
    rw [heq]; exact norm_sub_le _ _
  rw [hdist_eq] at htri
  linarith

/-- Single-step Ueda–Yamashita Theorem 5.1 superlinear distance contraction:
$\mathrm{dist}(u + d, \mathcal{U}^*) \le C_U \mathrm{dist}(u, \mathcal{U}^*)^{1+\sigma}$. -/
private lemma ueda_yamashita_superlinear_step {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    {q lam b₁ b₂ σ ε L_H L_g cH c0 κ₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₂ : 0 < b₂) (hσ : σ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hLH_pos : 0 < L_H) (hLg_pos : 0 < L_g) (hcH_pos : 0 < cH) (hc0_pos : 0 < c0)
    (hκ₁_pos : 0 < κ₁)
    {SStar : Finset (Fin n)} {uStar u du : EuclideanSpace ℝ SStar}
    (hu_cb : u ∈ Metric.closedBall uStar ε)
    (hu1_cb : u + du ∈ Metric.closedBall uStar ε)
    (hball_ne : ∀ w ∈ Metric.closedBall uStar ε, ∀ i : SStar, w.ofLp i ≠ 0)
    (hH_lip : ∀ u₁ ∈ Metric.closedBall uStar ε, ∀ u₂ ∈ Metric.closedBall uStar ε,
      ‖hessianSub A f q lam SStar u₁ - hessianSub A f q lam SStar u₂‖ ≤ L_H * ‖u₁ - u₂‖)
    (hG_eq : regHessianSub A f q lam b₁ b₂ σ SStar u du =
      -gradient (objectiveSub A f q lam SStar) u)
    (hdist_le : Metric.infDist u (secondOrderStationarySub A f q lam SStar) ≤ ε)
    (hr_lip : ‖gradient (objectiveSub A f q lam SStar) u‖ ≤
      L_g * Metric.infDist u (secondOrderStationarySub A f q lam SStar))
    (hzeta_bd : zetaSub A f q lam SStar u ≤
      cH * Metric.infDist u (secondOrderStationarySub A f q lam SStar))
    (hd_le : ‖du‖ ≤ c0 * Metric.infDist u (secondOrderStationarySub A f q lam SStar))
    (herr_next : κ₁ * Metric.infDist (u + du) (secondOrderStationarySub A f q lam SStar) ≤
      ‖gradient (objectiveSub A f q lam SStar) (u + du)‖) :
    Metric.infDist (u + du) (secondOrderStationarySub A f q lam SStar) ≤
      (κ₁⁻¹ * (b₁ * cH * c0 * ε ^ (1 - σ) + b₂ * L_g ^ σ * c0 + L_H * c0 ^ 2 * ε ^ (1 - σ))) *
        (Metric.infDist u (secondOrderStationarySub A f q lam SStar)) ^ (1 + σ) := by
  set UStar := secondOrderStationarySub A f q lam SStar
  set d_u := Metric.infDist u UStar
  set r := gradient (objectiveSub A f q lam SStar) u
  set H := hessianSub A f q lam SStar u
  have h1σ_pos : 0 < 1 - σ := by linarith [hσ.2]
  have hseg_cb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, u + τ • du ∈ Metric.closedBall uStar ε := fun τ hτ ↦ by
    have heq : u + τ • du = (1 - τ) • u + τ • (u + du) := by module
    rw [heq]; exact convex_closedBall uStar ε hu_cb hu1_cb (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  have htay := norm_grad_sub_taylor_le (A := A) hf (q := q) (lam := lam) (cH := L_H)
    (u₁ := u) (u₂ := u + du)
    (fun τ hτ ↦ by rw [add_sub_cancel_left]; exact hball_ne _ (hseg_cb τ hτ))
    (fun τ hτ ↦ by rw [add_sub_cancel_left]; exact hH_lip _ (hseg_cb τ hτ) _ hu_cb)
  rw [add_sub_cancel_left] at htay
  have hlin_res : r + H du = -(b₁ * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ) • du := by
    have hG := hG_eq
    rw [regHessianSub_def, add_apply, smul_apply, ContinuousLinearMap.id_apply] at hG
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left (by
      change r + H du + (b₁ * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ) • du = 0
      rw [show r + H du + (b₁ * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ) • du =
        r + (H du + (b₁ * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ) • du) by abel, hG,
        add_neg_cancel])
  have hgrad_next : ‖gradient (objectiveSub A f q lam SStar) (u + du)‖ ≤
      (b₁ * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ) * ‖du‖ + L_H * ‖du‖ ^ 2 := by
    have htri : ‖gradient (objectiveSub A f q lam SStar) (u + du)‖ ≤
        ‖gradient (objectiveSub A f q lam SStar) (u + du) - r - H du‖ + ‖r + H du‖ := by
      have heq : gradient (objectiveSub A f q lam SStar) (u + du) =
          (gradient (objectiveSub A f q lam SStar) (u + du) - r - H du) + (r + H du) := by abel
      calc ‖gradient (objectiveSub A f q lam SStar) (u + du)‖
          = ‖(gradient (objectiveSub A f q lam SStar) (u + du) - r - H du) + (r + H du)‖ := by
            rw [← heq]
        _ ≤ _ := norm_add_le _ _
    have hlin_norm : ‖r + H du‖ = (b₁ * zetaSub A f q lam SStar u + b₂ * ‖r‖ ^ σ) * ‖du‖ := by
      rw [hlin_res, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) (zetaSub_nonneg _ _ _ _ _ _))
          (mul_nonneg hb₂.le (Real.rpow_nonneg (norm_nonneg _) _)))]
    linarith [htay, hlin_norm]
  let C_U : ℝ := κ₁⁻¹ * (b₁ * cH * c0 * ε ^ (1 - σ) + b₂ * L_g ^ σ * c0 +
    L_H * c0 ^ 2 * ε ^ (1 - σ))
  have hε_nn : 0 ≤ ε := Metric.infDist_nonneg.trans hdist_le
  have hgrad_bd : ‖gradient (objectiveSub A f q lam SStar) (u + du)‖ ≤
      (κ₁ * C_U) * d_u ^ (1 + σ) := by
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := u) (s := UStar)) with h0 | hdu_pos
    · have hdu0 : d_u = 0 := h0.symm
      have hd0 : ‖du‖ = 0 := by
        have h : ‖du‖ ≤ c0 * d_u := hd_le
        rw [hdu0, mul_zero] at h
        exact le_antisymm h (norm_nonneg _)
      rw [hd0] at hgrad_next
      have hr0 : ‖gradient (objectiveSub A f q lam SStar) (u + du)‖ ≤ 0 := by linarith
      have hb1 : 0 < b₁ := by linarith
      exact hr0.trans (by positivity)
    · have hdu_pos' : 0 < d_u := hdu_pos
      have hdu_sq : d_u ^ 2 ≤ ε ^ (1 - σ) * d_u ^ (1 + σ) := by
        have h1 : d_u ^ 2 = d_u ^ (1 - σ) * d_u ^ (1 + σ) := by
          rw [show d_u ^ 2 = d_u ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hdu_pos']
          congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hdu_pos'.le hdist_le h1σ_pos.le) (Real.rpow_nonneg hdu_pos'.le _)
      have hdu_1σ : d_u ^ σ * d_u = d_u ^ (1 + σ) := by
        rw [show d_u ^ σ * d_u = d_u ^ σ * d_u ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hdu_pos']; congr 1; ring
      have ht1 : b₁ * zetaSub A f q lam SStar u * ‖du‖ ≤
          b₁ * cH * c0 * ε ^ (1 - σ) * d_u ^ (1 + σ) := by
        have hb1 : 0 ≤ b₁ := by linarith
        calc b₁ * zetaSub A f q lam SStar u * ‖du‖
            ≤ b₁ * (cH * d_u) * (c0 * d_u) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hzeta_bd hb1) hd_le (norm_nonneg _)
                (by positivity)
          _ = b₁ * cH * c0 * d_u ^ 2 := by ring
          _ ≤ b₁ * cH * c0 * (ε ^ (1 - σ) * d_u ^ (1 + σ)) :=
              mul_le_mul_of_nonneg_left hdu_sq (by positivity)
          _ = b₁ * cH * c0 * ε ^ (1 - σ) * d_u ^ (1 + σ) := by ring
      have ht2 : b₂ * ‖r‖ ^ σ * ‖du‖ ≤ b₂ * L_g ^ σ * c0 * d_u ^ (1 + σ) := by
        have h1 : ‖r‖ ^ σ ≤ L_g ^ σ * d_u ^ σ := by
          rw [← Real.mul_rpow hLg_pos.le hdu_pos.le]
          exact Real.rpow_le_rpow (norm_nonneg _) hr_lip hσ.1.le
        calc b₂ * ‖r‖ ^ σ * ‖du‖
            ≤ b₂ * (L_g ^ σ * d_u ^ σ) * (c0 * d_u) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hb₂.le) hd_le (norm_nonneg _) (by positivity)
          _ = b₂ * L_g ^ σ * c0 * (d_u ^ σ * d_u) := by ring
          _ = b₂ * L_g ^ σ * c0 * d_u ^ (1 + σ) := by rw [hdu_1σ]
      have ht3 : L_H * ‖du‖ ^ 2 ≤ L_H * c0 ^ 2 * ε ^ (1 - σ) * d_u ^ (1 + σ) := by
        have h1 : ‖du‖ ^ 2 ≤ c0 ^ 2 * d_u ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
          linarith [show (c0 * d_u) ^ 2 = c0 ^ 2 * d_u ^ 2 by ring]
        calc L_H * ‖du‖ ^ 2 ≤ L_H * (c0 ^ 2 * d_u ^ 2) := mul_le_mul_of_nonneg_left h1 hLH_pos.le
          _ = L_H * c0 ^ 2 * d_u ^ 2 := by ring
          _ ≤ L_H * c0 ^ 2 * (ε ^ (1 - σ) * d_u ^ (1 + σ)) :=
              mul_le_mul_of_nonneg_left hdu_sq (by positivity)
          _ = L_H * c0 ^ 2 * ε ^ (1 - σ) * d_u ^ (1 + σ) := by ring
      have hκCU : κ₁ * C_U =
          b₁ * cH * c0 * ε ^ (1 - σ) + b₂ * L_g ^ σ * c0 + L_H * c0 ^ 2 * ε ^ (1 - σ) := by
        dsimp [C_U]; field_simp [hκ₁_pos.ne']
      rw [hκCU]; linarith [hgrad_next, ht1, ht2, ht3]
  have hfinal : κ₁ * Metric.infDist (u + du) UStar ≤ κ₁ * (C_U * d_u ^ (1 + σ)) := by
    calc κ₁ * Metric.infDist (u + du) UStar
        ≤ ‖gradient (objectiveSub A f q lam SStar) (u + du)‖ := herr_next
      _ ≤ κ₁ * C_U * d_u ^ (1 + σ) := hgrad_bd
      _ = κ₁ * (C_U * d_u ^ (1 + σ)) := by ring
  exact le_of_mul_le_mul_left hfinal hκ₁_pos

/-! ### Theorem 4.2 (`lemma-newtondir`) -/

/-- Theorem 4.2 (`lemma-newtondir`): under Assumptions 4.1 and 4.2, if $F$ is a KL function,
$x^*$ is the limit of $\{x^k\}$ with $S_* = \mathrm{supp}(x^*)$, $u^* = x^*_{S_*}$,
$\nabla^2 F_{S_*}(u^*) \succeq 0$, and there exist $\delta > 0, \kappa_1 > 0$ such that
$\kappa_1 \mathrm{dist}(u, \mathcal{U}^*) \le \|\nabla F_{S_*}(u)\|$ for all
$u \in \mathbb{B}(u^*, \delta)$, then $\{x^k\}$ converges to $x^*$ at a $Q$-superlinear rate of
order $1 + \sigma$. -/
theorem iterate_qSuperlinear_convergence {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_tend : Tendsto seq.x atTop (𝓝 xStar))
    (hpsd : ∀ v : EuclideanSpace ℝ (support xStar),
      0 ≤ ⟪hessianSub A f q lam (support xStar) (restrictSubspace (support xStar) xStar) v, v⟫)
    {δ κ₁ : ℝ} (hδ_pos : 0 < δ) (hκ₁_pos : 0 < κ₁)
    (hErrBd : ∀ u ∈ Metric.ball (restrictSubspace (support xStar) xStar) δ,
      κ₁ * Metric.infDist u (secondOrderStationarySub A f q lam (support xStar)) ≤
        ‖gradient (objectiveSub A f q lam (support xStar)) u‖) :
    ∃ C > (0 : ℝ), ∃ kHat : ℕ, ∀ k ≥ kHat,
      ‖seq.x (k + 1) - xStar‖ ≤ C * ‖seq.x k - xStar‖ ^ (1 + σ) := by
  let SStar : Finset (Fin n) := support xStar
  let uStar : EuclideanSpace ℝ SStar := restrictSubspace SStar xStar
  let UStar : Set (EuclideanSpace ℝ SStar) := secondOrderStationarySub A f q lam SStar
  have hxStar_cl : xStar ∈ seq.clusterSet := by
    rw [seq.mem_clusterSet_iff]; exact ClusterPt.of_le_nhds hxStar_tend
  obtain ⟨S0, hS0_ne, ⟨K_supp, hK_supp⟩, hS0_cl⟩ :=
    exists_stable_support_and_eventually_K2 hf hbdd hq hlam hAss1 seq
  have hS_eq : SStar = S0 := hS0_cl xStar hxStar_cl
  have hSStar_ne : SStar.Nonempty := hS_eq ▸ hS0_ne
  have hxStar_ne : xStar ≠ 0 := support_nonempty_iff.1 hSStar_ne
  have hmin_pos : 0 < minAbsNonzero xStar := minAbsNonzero_pos hxStar_ne
  have hxStar_stat : IsLStationary A f q lam xStar :=
    isLStationary_of_mem_clusterSet hf hbdd hq hlam hAss1 seq hxStar_cl
  have hcrit := (isLStationary_iff_isCriticalPoint hf hq hlam xStar).1 hxStar_stat
  have hgrad_uStar : gradient (objectiveSub A f q lam SStar) uStar = 0 := by
    rw [isCriticalPoint_def] at hcrit
    have h0 : Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (fun z ↦ (objective A f q lam z : EReal)) xStar) =
        0 := Metric.infDist_zero_of_mem hcrit
    rw [infDist_zero_limitingSubdiff_objective (A := A) hf hq hlam xStar] at h0
    exact norm_eq_zero.1 h0
  have huStar_mem : uStar ∈ UStar := by
    dsimp only [UStar]; rw [secondOrderStationarySub_def]
    exact ⟨fun i ↦ by rw [restrictSubspace_apply]; exact mem_support_iff.1 i.2, hgrad_uStar, hpsd⟩
  let ε : ℝ := min (minAbsNonzero xStar / 4) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hδ_pos)
  have hκ_pos : 0 < minAbsNonzero xStar / 2 := by positivity
  have hball_lb : ∀ u ∈ Metric.closedBall uStar ε, ∀ i : SStar,
      minAbsNonzero xStar / 2 ≤ |u.ofLp i| := fun u hu i ↦ by
    have hdiff : |u.ofLp i - uStar.ofLp i| ≤ minAbsNonzero xStar / 4 := by
      have h1 : ‖u - uStar‖ ≤ ε := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
      have h2 := PiLp.norm_apply_le (u - uStar) i
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
      exact h2.trans (h1.trans (min_le_left _ _))
    have huStar_i : minAbsNonzero xStar ≤ |uStar.ofLp i| := by
      rw [restrictSubspace_apply]; exact minAbsNonzero_le i.2
    have htri := abs_sub_abs_le_abs_sub (uStar.ofLp i) (u.ofLp i)
    rw [abs_sub_comm] at htri; linarith
  have hball_ne : ∀ u ∈ Metric.closedBall uStar ε, ∀ i : SStar, u.ofLp i ≠ 0 := fun u hu i ↦
    abs_pos.1 (lt_of_lt_of_le hκ_pos (hball_lb u hu i))
  let C_emb : Set (EuclideanSpace ℝ (Fin n)) := embedSubspace SStar '' Metric.closedBall uStar ε
  have hC_emb_comp : IsCompact C_emb :=
    (isCompact_closedBall uStar ε).image (embedSubspace SStar).continuous
  obtain ⟨L_H, hLH_pos, hLH_lip⟩ :=
    hessianSub_lipschitz_on_ball (A := A) hf hAss1 hq hlam hκ_pos hC_emb_comp
  have hH_lip : ∀ u₁ ∈ Metric.closedBall uStar ε, ∀ u₂ ∈ Metric.closedBall uStar ε,
      ‖hessianSub A f q lam SStar u₁ - hessianSub A f q lam SStar u₂‖ ≤ L_H * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine hLH_lip SStar u₁ u₂ fun τ hτ ↦ ?_
    have hz_cb : u₁ + τ • (u₂ - u₁) ∈ Metric.closedBall uStar ε := by
      have heq : u₁ + τ • (u₂ - u₁) = (1 - τ) • u₁ + τ • u₂ := by module
      rw [heq]; exact convex_closedBall uStar ε hu₁ hu₂ (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    exact ⟨⟨_, hz_cb, rfl⟩, hball_lb _ hz_cb⟩
  obtain ⟨_, _, L_g, hLg_pos, _, _, hderiv_cb⟩ :=
    exists_uniform_deriv_bounds (A := A) hf hq hlam hC_emb_comp.isBounded hκ_pos
  have hgrad_lip : ∀ u₁ ∈ Metric.closedBall uStar ε, ∀ u₂ ∈ Metric.closedBall uStar ε,
      ‖gradient (objectiveSub A f q lam SStar) u₁ - gradient (objectiveSub A f q lam SStar) u₂‖ ≤
        L_g * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    let γ : ℝ → EuclideanSpace ℝ SStar :=
      fun τ ↦ gradient (objectiveSub A f q lam SStar) (u₂ + τ • (u₁ - u₂))
    have hseg_cb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, u₂ + τ • (u₁ - u₂) ∈ Metric.closedBall uStar ε :=
      fun τ hτ ↦ by
        have heq : u₂ + τ • (u₁ - u₂) = (1 - τ) • u₂ + τ • u₁ := by module
        rw [heq]; exact convex_closedBall uStar ε hu₂ hu₁ (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    have hγ_d : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ
          (hessianSub A f q lam SStar (u₂ + τ • (u₁ - u₂)) (u₁ - u₂)) (Set.Icc 0 1) τ := by
      intro τ hτ
      have hc2 := contDiffAt_objectiveSub (A := A) hf (q := q) lam SStar (hball_ne _ (hseg_cb τ hτ))
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ (objectiveSub A f q lam SStar)) (u₂ + τ • (u₁ - u₂)) :=
        hc2.fderiv_right (m := 1) (by decide)
      let e : StrongDual ℝ (EuclideanSpace ℝ SStar) →L[ℝ] EuclideanSpace ℝ SStar :=
        LinearMap.toContinuousLinearMap
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SStar)).symm.toLinearMap
      have hcomp : gradient (objectiveSub A f q lam SStar) =
          e ∘ fderiv ℝ (objectiveSub A f q lam SStar) := rfl
      have hg_d : DifferentiableAt ℝ (gradient (objectiveSub A f q lam SStar))
          (u₂ + τ • (u₁ - u₂)) := by
        rw [hcomp]; exact (e.contDiff.contDiffAt.comp _ h1).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun s : ℝ ↦ u₂ + s • (u₁ - u₂)) (u₁ - u₂) τ := by
        simpa using ((hasDerivAt_id τ).smul_const (u₁ - u₂)).const_add u₂
      rw [hessianSub_def]
      exact (hg_d.hasFDerivAt.comp_hasDerivAt τ hline).hasDerivWithinAt
    have hγ_b : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖hessianSub A f q lam SStar (u₂ + τ • (u₁ - u₂)) (u₁ - u₂)‖ ≤ L_g * ‖u₁ - u₂‖ := by
      intro τ hτ
      set z := u₂ + τ • (u₁ - u₂)
      set y := embedSubspace SStar z
      have hz_cb := hseg_cb τ hτ
      have hsupp_y : support y = SStar := by
        ext i; rw [mem_support_iff]; simp only [y, embedSubspace_apply]
        split_ifs with hi
        · exact iff_of_true (hball_ne z hz_cb ⟨i, hi⟩) hi
        · exact iff_of_false (not_not.2 rfl) hi
      have hy_ne : y ≠ 0 := by rw [← support_nonempty_iff, hsupp_y]; exact hSStar_ne
      have hy_min : minAbsNonzero xStar / 2 ≤ minAbsNonzero y := by
        rw [le_minAbsNonzero_iff hy_ne]
        intro i hi
        have hiS : i ∈ SStar := hsupp_y ▸ hi
        rw [show y.ofLp i = z.ofLp ⟨i, hiS⟩ from embedSubspace_apply_of_mem z hiS]
        exact hball_lb z hz_cb ⟨i, hiS⟩
      have hH_le : ‖hessianSub A f q lam SStar z‖ ≤ L_g := by
        have h1 := (hderiv_cb y ⟨z, hz_cb, rfl⟩ hy_ne hy_min).2.1
        have heq : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (w : EuclideanSpace ℝ (Fin n)),
            ‖hessianSub A f q lam S₁ (restrictSubspace S₁ w)‖ =
              ‖hessianSub A f q lam S₂ (restrictSubspace S₂ w)‖ := by
          rintro S₁ _ rfl _; rfl
        have hrz : restrictSubspace SStar y = z := restrictSubspace_embedSubspace SStar z
        rw [← hrz, ← heq (support y) SStar hsupp_y y]; exact h1
      calc ‖hessianSub A f q lam SStar z (u₁ - u₂)‖
          ≤ ‖hessianSub A f q lam SStar z‖ * ‖u₁ - u₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L_g * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hH_le (norm_nonneg _)
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hγ_d hγ_b (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hγ0 : γ 0 = gradient (objectiveSub A f q lam SStar) u₂ := by simp [γ]
    have hγ1 : γ 1 = gradient (objectiveSub A f q lam SStar) u₁ := by simp [γ]
    rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
    exact hmv
  obtain ⟨cH, hcH_pos, K_zeta, hK_zeta⟩ :=
    exists_zeta_le_mul_infDist hf hbdd hq hlam hAss1 seq hxStar_tend hpsd
  have h1σ_pos : 0 < 1 - σ := by linarith [seq.hσ.2]
  have hb1_sub : 0 < b₁ - 1 := by linarith [seq.hb₁]
  let c0 : ℝ := L_H / (b₂ * κ₁ ^ σ) * ε ^ (1 - σ) + b₁ / (b₁ - 1) + 1
  have hc0_pos : 0 < c0 := by have := seq.hb₁; have := seq.hb₂; positivity
  let C_U : ℝ := κ₁⁻¹ * (b₁ * cH * c0 * ε ^ (1 - σ) + b₂ * L_g ^ σ * c0 +
    L_H * c0 ^ 2 * ε ^ (1 - σ))
  have hCU_pos : 0 < C_U := by have := seq.hb₁; have := seq.hb₂; positivity
  let r_small : ℝ := min (ε / 4)
    (min (ε / (4 * c0))
      (min ((b₂ * κ₁ ^ σ / (L_H * c0)) ^ (1 / (1 - σ)) / 2)
        ((1 / (2 * C_U)) ^ (1 / σ) / 2)))
  have hr_small_pos : 0 < r_small := by
    have := seq.hb₂; have := seq.hσ.1
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hu_tend : Tendsto (fun k ↦ restrictSubspace SStar (seq.x k)) atTop (𝓝 uStar) :=
    (restrictSubspace SStar).continuous.continuousAt.tendsto.comp hxStar_tend
  obtain ⟨K_r, hK_r⟩ := Metric.tendsto_atTop.1 hu_tend r_small hr_small_pos
  let K₁ : ℕ := max (max K_supp K_zeta) K_r
  let uk : ℕ → EuclideanSpace ℝ SStar := fun k ↦ restrictSubspace SStar (seq.x k)
  let dk : ℕ → EuclideanSpace ℝ SStar := fun k ↦ restrictSubspace SStar (seq.d k)
  let rk : ℕ → EuclideanSpace ℝ SStar := fun k ↦ gradient (objectiveSub A f q lam SStar) (uk k)
  have hsupp_eq : ∀ k ≥ K₁, seq.supp k = SStar := fun k hk ↦
    (hK_supp k ((le_max_left K_supp K_zeta).trans ((le_max_left _ _).trans hk))).1.trans hS_eq.symm
  have hk2_all : ∀ k ≥ K₁, k ∈ seq.K2 := fun k hk ↦
    (hK_supp k ((le_max_left K_supp K_zeta).trans ((le_max_left _ _).trans hk))).2.2
  have huk_r : ∀ k ≥ K₁, ‖uk k - uStar‖ < r_small := fun k hk ↦ by
    simpa only [dist_eq_norm] using hK_r k ((le_max_right _ _).trans hk)
  have hdist_r : ∀ k ≥ K₁, Metric.infDist (uk k) UStar < r_small := fun k hk ↦
    (Metric.infDist_le_dist_of_mem huStar_mem).trans_lt (by
      simpa only [dist_eq_norm] using huk_r k hk)
  have huk_ball_eps : ∀ k ≥ K₁, uk k ∈ Metric.ball uStar (ε / 2) := fun k hk ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (huk_r k hk).trans_le ((min_le_left _ _).trans (by linarith))
  have huk_ball_δ : ∀ k ≥ K₁, uk k ∈ Metric.ball uStar δ := fun k hk ↦
    Metric.ball_subset_ball
      (le_trans (by linarith : ε / 2 ≤ ε) (le_trans (min_le_right _ _) (by linarith)))
      (huk_ball_eps k hk)
  have huk_cb : ∀ k ≥ K₁, uk k ∈ Metric.closedBall uStar ε := fun k hk ↦
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (huk_ball_eps k hk))
  have hGk_eq : ∀ k ≥ K₁, regHessianSub A f q lam b₁ b₂ σ SStar (uk k) (dk k) = -rk k :=
    fun k hk ↦ by
      have hsw := (seq.mem_K2_iff).1 (hk2_all k hk)
      have h1 := seq.hd_eq k hsw
      have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x d : EuclideanSpace ℝ (Fin n)),
          regHessianSub A f q lam b₁ b₂ σ S₁ (restrictSubspace S₁ x) (restrictSubspace S₁ d) =
            -gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x) →
          regHessianSub A f q lam b₁ b₂ σ S₂ (restrictSubspace S₂ x) (restrictSubspace S₂ d) =
            -gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x) := by
        rintro S₁ _ rfl _ _ h; exact h
      exact htr (seq.supp k) SStar (hsupp_eq k hk) (seq.x k) (seq.d k) h1
  have hrk_pos : ∀ k ≥ K₁, 0 < ‖rk k‖ := fun k hk ↦ by
    have h1 := norm_r_pos_of_mem_K2 seq hf hbdd hq hlam (hk2_all k hk)
    have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x : EuclideanSpace ℝ (Fin n)),
        ‖gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x)‖ =
          ‖gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x)‖ := by
      rintro S₁ _ rfl _; rfl
    rwa [htr (seq.supp k) SStar (hsupp_eq k hk) (seq.x k)] at h1
  have hzeta_bd : ∀ k ≥ K₁, zetaSub A f q lam SStar (uk k) ≤ cH * Metric.infDist (uk k) UStar := by
    intro k hk
    have h1 := hK_zeta k ((le_max_right K_supp K_zeta).trans ((le_max_left _ _).trans hk))
    change zetaSub A f q lam (seq.supp k) (seq.u k) ≤ _ at h1
    have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x : EuclideanSpace ℝ (Fin n)),
        zetaSub A f q lam S₁ (restrictSubspace S₁ x) =
          zetaSub A f q lam S₂ (restrictSubspace S₂ x) := by
      rintro S₁ _ rfl _; rfl
    rwa [htr (seq.supp k) SStar (hsupp_eq k hk) (seq.x k)] at h1
  -- Step 1: Direction bound ‖dk k‖ ≤ c0 * dist(uk k, U*)
  have hdk_le : ∀ k ≥ K₁, ‖dk k‖ ≤ c0 * Metric.infDist (uk k) UStar := by
    intro k hk
    obtain ⟨uTilde, huTilde_U, huTilde_cb, hdist_eq⟩ :=
      exists_proj_secondOrderStationarySub hf huStar_mem hε_pos hball_ne (huk_ball_eps k hk)
    have huTilde_grad : gradient (objectiveSub A f q lam SStar) uTilde = 0 := by
      rw [secondOrderStationarySub_def] at huTilde_U; exact huTilde_U.2.1
    exact ueda_yamashita_dir_bound hf seq.hb₁ seq.hb₂ seq.hσ hε_pos hLH_pos hκ₁_pos hSStar_ne
      (huk_cb k hk) huTilde_cb huTilde_grad hdist_eq
      ((hdist_r k hk).le.trans ((min_le_left _ _).trans (by linarith)))
      hball_ne hH_lip (hGk_eq k hk) (hrk_pos k hk) (hErrBd (uk k) (huk_ball_δ k hk))
  -- Step 2: Unit step mStep k = 0 for all k ≥ K₁
  have hmStep_zero : ∀ k ≥ K₁, seq.mStep k = 0 := by
    intro k hk
    by_contra hne0
    have hpos_m : 0 < seq.mStep k := Nat.pos_of_ne_zero hne0
    have hsw := (seq.mem_K2_iff).1 (hk2_all k hk)
    have hviol := seq.harmijo_min k hsw 0 hpos_m
    dsimp only at hviol
    have hviol_S : objectiveSub A f q lam SStar (uk k) + varrho * β ^ 0 * ⟪rk k, dk k⟫ <
        objectiveSub A f q lam SStar (uk k + β ^ 0 • dk k) := by
      have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x d : EuclideanSpace ℝ (Fin n)),
          objectiveSub A f q lam S₁ (restrictSubspace S₁ x) +
              varrho * β ^ 0 * ⟪gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x),
                restrictSubspace S₁ d⟫ <
            objectiveSub A f q lam S₁ (restrictSubspace S₁ x + β ^ 0 • restrictSubspace S₁ d) →
          objectiveSub A f q lam S₂ (restrictSubspace S₂ x) +
              varrho * β ^ 0 * ⟪gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x),
                restrictSubspace S₂ d⟫ <
            objectiveSub A f q lam S₂ (restrictSubspace S₂ x + β ^ 0 • restrictSubspace S₂ d) := by
        rintro S₁ _ rfl _ _ h; exact h
      exact htr (seq.supp k) SStar (hsupp_eq k hk) (seq.x k) (seq.d k) hviol
    rw [pow_zero, mul_one, one_smul] at hviol_S
    have hdk_small : ‖dk k‖ < ε / 2 := by
      calc ‖dk k‖ ≤ c0 * Metric.infDist (uk k) UStar := hdk_le k hk
        _ < c0 * r_small := mul_lt_mul_of_pos_left (hdist_r k hk) hc0_pos
        _ ≤ c0 * (ε / (4 * c0)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc0_pos.le
        _ = ε / 4 := by field_simp [hc0_pos.ne']
        _ < ε / 2 := by linarith
    have hseg_cb : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        uk k + τ • ((1 : ℝ) • dk k) ∈ Metric.closedBall uStar ε := fun τ hτ ↦ by
      rw [one_smul, Metric.mem_closedBall, dist_eq_norm]
      have h1 : uk k + τ • dk k - uStar = (uk k - uStar) + τ • dk k := by abel
      have hu_lt : ‖uk k - uStar‖ ≤ ε / 2 := by
        have h := Metric.mem_ball.1 (huk_ball_eps k hk); rw [dist_eq_norm] at h; exact h.le
      rw [h1]
      calc ‖(uk k - uStar) + τ • dk k‖
          ≤ ‖uk k - uStar‖ + ‖τ • dk k‖ := norm_add_le _ _
        _ = ‖uk k - uStar‖ + τ * ‖dk k‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.1]
        _ ≤ ε / 2 + 1 * (ε / 2) :=
            add_le_add hu_lt (mul_le_mul hτ.2 hdk_small.le (norm_nonneg _) zero_le_one)
        _ = ε := by ring
    have harm_lb := armijo_rhs_lower_bound (A := A) hf (q := q) (lam := lam)
      seq.hb₁ seq.hb₂ seq.hvarrho zero_lt_one le_rfl
      (fun τ hτ ↦ hball_ne _ (hseg_cb τ hτ))
      (fun τ hτ ↦ hH_lip _ (huk_cb k hk) _ (hseg_cb τ hτ))
      (hGk_eq k hk)
    have hdist_le_r : Metric.infDist (uk k) UStar ≤
        (b₂ * κ₁ ^ σ / (L_H * c0)) ^ (1 / (1 - σ)) := by
      have h1 : r_small ≤ (b₂ * κ₁ ^ σ / (L_H * c0)) ^ (1 / (1 - σ)) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 0 ≤ (b₂ * κ₁ ^ σ / (L_H * c0)) ^ (1 / (1 - σ)) := by have := seq.hb₂; positivity
      linarith [hdist_r k hk]
    have hdist_rpow : (Metric.infDist (uk k) UStar) ^ (1 - σ) ≤ b₂ * κ₁ ^ σ / (L_H * c0) := by
      have hrp := Real.rpow_le_rpow Metric.infDist_nonneg hdist_le_r h1σ_pos.le
      rw [← Real.rpow_mul (by have := seq.hb₂; positivity), one_div_mul_cancel h1σ_pos.ne',
        Real.rpow_one] at hrp
      exact hrp
    have hLH_d_le : L_H * ‖dk k‖ ≤ b₂ * ‖rk k‖ ^ σ := by
      set d_u := Metric.infDist (uk k) UStar
      have herr := hErrBd (uk k) (huk_ball_δ k hk)
      have h1 : b₂ * κ₁ ^ σ * d_u ^ σ ≤ b₂ * ‖rk k‖ ^ σ := by
        have h := Real.rpow_le_rpow (mul_nonneg hκ₁_pos.le Metric.infDist_nonneg) herr seq.hσ.1.le
        rw [Real.mul_rpow hκ₁_pos.le Metric.infDist_nonneg] at h
        have := mul_le_mul_of_nonneg_left h seq.hb₂.le; linarith
      have h2 : L_H * ‖dk k‖ ≤ L_H * c0 * d_u := by
        have := mul_le_mul_of_nonneg_left (hdk_le k hk) hLH_pos.le; linarith
      rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := uk k) (s := UStar)) with h0 | hd_pos
      · have hdu0 : d_u = 0 := h0.symm
        rw [hdu0, mul_zero] at h2
        exact h2.trans (mul_nonneg seq.hb₂.le (Real.rpow_nonneg (norm_nonneg _) _))
      · have hd_pos' : 0 < d_u := hd_pos
        have hdu_split : d_u = d_u ^ (1 - σ) * d_u ^ σ := by
          rw [← Real.rpow_add hd_pos']; simp
        have h3 : L_H * c0 * d_u ^ (1 - σ) ≤ b₂ * κ₁ ^ σ :=
          (le_div_iff₀' (mul_pos hLH_pos hc0_pos)).1 hdist_rpow
        calc L_H * ‖dk k‖ ≤ L_H * c0 * d_u := h2
          _ = (L_H * c0 * d_u ^ (1 - σ)) * d_u ^ σ := by
              rw [mul_assoc (L_H * c0), ← hdu_split]
          _ ≤ (b₂ * κ₁ ^ σ) * d_u ^ σ :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hd_pos.le σ)
          _ ≤ b₂ * ‖rk k‖ ^ σ := h1
    have hlhs_nn : 0 ≤ (1 / 2 : ℝ) * b₂ * 1 * ‖rk k‖ ^ σ * ‖dk k‖ ^ 2 -
        (1 / 2 : ℝ) * L_H * 1 ^ 3 * ‖dk k‖ ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right hLH_d_le (by positivity : 0 ≤
        (1 / 2 : ℝ) * ‖dk k‖ ^ 2)
      linarith [show L_H * ‖dk k‖ * ((1 / 2 : ℝ) * ‖dk k‖ ^ 2) =
          (1 / 2 : ℝ) * L_H * 1 ^ 3 * ‖dk k‖ ^ 3 by ring,
        show b₂ * ‖rk k‖ ^ σ * ((1 / 2 : ℝ) * ‖dk k‖ ^ 2) =
          (1 / 2 : ℝ) * b₂ * 1 * ‖rk k‖ ^ σ * ‖dk k‖ ^ 2 by ring]
    rw [one_smul, mul_one] at harm_lb
    linarith
  -- Step 3: Superlinear distance contraction
  have huk_succ : ∀ k ≥ K₁, uk (k + 1) = uk k + dk k := fun k hk ↦ by
    have hsw := (seq.mem_K2_iff).1 (hk2_all k hk)
    have hstep2 := seq.hstep2 k hsw
    rw [hmStep_zero k hk, pow_zero, one_smul] at hstep2
    dsimp [uk, dk]; rw [hstep2, map_add]
  have hdist_super : ∀ k ≥ K₁,
      Metric.infDist (uk (k + 1)) UStar ≤ C_U * (Metric.infDist (uk k) UStar) ^ (1 + σ) := by
    intro k hk
    obtain ⟨uTilde, huTilde_U, huTilde_cb, hdist_eq⟩ :=
      exists_proj_secondOrderStationarySub hf huStar_mem hε_pos hball_ne (huk_ball_eps k hk)
    have huTilde_grad : gradient (objectiveSub A f q lam SStar) uTilde = 0 := by
      rw [secondOrderStationarySub_def] at huTilde_U; exact huTilde_U.2.1
    have hrk_lip : ‖rk k‖ ≤ L_g * Metric.infDist (uk k) UStar := by
      have h1 := hgrad_lip (uk k) (huk_cb k hk) uTilde huTilde_cb
      rw [huTilde_grad, sub_zero, hdist_eq] at h1; exact h1
    have hu1_cb : uk k + dk k ∈ Metric.closedBall uStar ε := by
      rw [← huk_succ k hk]; exact huk_cb (k + 1) (hk.trans (Nat.le_succ k))
    have herr_next := hErrBd (uk (k + 1)) (huk_ball_δ (k + 1) (hk.trans (Nat.le_succ k)))
    rw [huk_succ k hk] at herr_next ⊢
    exact ueda_yamashita_superlinear_step hf seq.hb₁ seq.hb₂ seq.hσ hLH_pos hLg_pos hcH_pos
      hc0_pos hκ₁_pos (huk_cb k hk) hu1_cb hball_ne hH_lip (hGk_eq k hk)
      ((hdist_r k hk).le.trans ((min_le_left _ _).trans (by linarith)))
      hrk_lip (hzeta_bd k hk) (hdk_le k hk) herr_next
  -- Step 4: Half-contraction and geometric tail bound
  have hdist_half : ∀ k ≥ K₁,
      Metric.infDist (uk (k + 1)) UStar ≤ (1 / 2 : ℝ) * Metric.infDist (uk k) UStar := by
    intro k hk
    set d_u := Metric.infDist (uk k) UStar
    have hdu_le : d_u ≤ (1 / (2 * C_U)) ^ (1 / σ) := by
      have h1 : r_small ≤ (1 / (2 * C_U)) ^ (1 / σ) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : 0 ≤ (1 / (2 * C_U)) ^ (1 / σ) := by positivity
      linarith [hdist_r k hk]
    have hCU_le : C_U * d_u ^ σ ≤ 1 / 2 := by
      have hrp := Real.rpow_le_rpow Metric.infDist_nonneg hdu_le seq.hσ.1.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel seq.hσ.1.ne', Real.rpow_one] at hrp
      have hmul := mul_le_mul_of_nonneg_left hrp hCU_pos.le
      have heq : C_U * (1 / (2 * C_U)) = 1 / 2 := by field_simp [hCU_pos.ne']
      linarith
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := uk k) (s := UStar)) with h0 | hdu_pos
    · have hdu0 : d_u = 0 := h0.symm
      have h1 : Metric.infDist (uk (k + 1)) UStar ≤ C_U * d_u ^ (1 + σ) := hdist_super k hk
      rw [hdu0, Real.zero_rpow (by linarith [seq.hσ.1]), mul_zero] at h1
      rw [hdu0, mul_zero]
      exact h1
    · calc Metric.infDist (uk (k + 1)) UStar
          ≤ C_U * d_u ^ (1 + σ) := hdist_super k hk
        _ = (C_U * d_u ^ σ) * d_u := by rw [Real.rpow_add hdu_pos, Real.rpow_one]; ring
        _ ≤ (1 / 2 : ℝ) * d_u := mul_le_mul_of_nonneg_right hCU_le hdu_pos.le
  have hdist_geom : ∀ k ≥ K₁, ∀ j : ℕ,
      Metric.infDist (uk (k + j)) UStar ≤ (1 / 2 : ℝ) ^ j * Metric.infDist (uk k) UStar := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ]
      calc Metric.infDist (uk (k + j + 1)) UStar
          ≤ (1 / 2 : ℝ) * Metric.infDist (uk (k + j)) UStar :=
            hdist_half (k + j) (hk.trans (Nat.le_add_right k j))
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * Metric.infDist (uk k) UStar) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) * Metric.infDist (uk k) UStar := by ring
  have hstep_eq_dk : ∀ k ≥ K₁, ‖seq.x (k + 1) - seq.x k‖ = ‖dk k‖ := fun k hk ↦ by
    have hsw := (seq.mem_K2_iff).1 (hk2_all k hk)
    have hstep2 := seq.hstep2 k hsw
    rw [hmStep_zero k hk, pow_zero, one_smul] at hstep2
    rw [hstep2, add_sub_cancel_left]
    have hd_emb : embedSubspace SStar (dk k) = seq.d k :=
      embedSubspace_restrictSubspace_eq ((seq.hd_supp k hsw).trans (hsupp_eq k hk).le)
    rw [← hd_emb, (embedSubspace SStar).norm_map]
  have hsum_tail : Summable (fun j : ℕ ↦ ‖seq.x (K₁ + j + 1) - seq.x (K₁ + j)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
        (c0 * Metric.infDist (uk K₁) UStar))
    calc ‖seq.x (K₁ + j + 1) - seq.x (K₁ + j)‖
        = ‖dk (K₁ + j)‖ := hstep_eq_dk (K₁ + j) (Nat.le_add_right K₁ j)
      _ ≤ c0 * Metric.infDist (uk (K₁ + j)) UStar := hdk_le (K₁ + j) (Nat.le_add_right K₁ j)
      _ ≤ c0 * ((1 / 2 : ℝ) ^ j * Metric.infDist (uk K₁) UStar) :=
          mul_le_mul_of_nonneg_left (hdist_geom K₁ le_rfl j) hc0_pos.le
      _ = (1 / 2 : ℝ) ^ j * (c0 * Metric.infDist (uk K₁) UStar) := by ring
  have hsum_all : Summable (fun k : ℕ ↦ ‖seq.x (k + 1) - seq.x k‖) := by
    rw [← summable_nat_add_iff K₁]
    simpa only [Nat.add_comm _ K₁, Nat.add_assoc] using hsum_tail
  obtain ⟨xStar', hxStar'_tend, htail_bd⟩ := cauchySeq_of_summable_norm_sub hsum_all
  have hxEq : xStar' = xStar := tendsto_nhds_unique hxStar'_tend hxStar_tend
  rw [hxEq] at htail_bd
  refine ⟨2 * c0 * C_U, by positivity, K₁, fun k hk ↦ ?_⟩
  have htail_k1 : ‖seq.x (k + 1) - xStar‖ ≤ 2 * c0 * Metric.infDist (uk (k + 1)) UStar := by
    have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hshift : Summable fun j : ℕ ↦ ‖seq.x (k + 1 + j + 1) - seq.x (k + 1 + j)‖ := by
      have := hsum_all.comp_injective (add_right_injective (k + 1))
      simpa only [Function.comp_def, Nat.add_comm (k + 1)] using this
    have hle := hshift.tsum_le_tsum (fun j ↦ by
      calc ‖seq.x (k + 1 + j + 1) - seq.x (k + 1 + j)‖
          = ‖dk (k + 1 + j)‖ := hstep_eq_dk _ (hk.trans (by omega))
        _ ≤ c0 * Metric.infDist (uk (k + 1 + j)) UStar := hdk_le _ (hk.trans (by omega))
        _ ≤ c0 * ((1 / 2 : ℝ) ^ j * Metric.infDist (uk (k + 1)) UStar) :=
            mul_le_mul_of_nonneg_left (hdist_geom (k + 1) (hk.trans (Nat.le_succ k)) j) hc0_pos.le
        _ = (c0 * Metric.infDist (uk (k + 1)) UStar) * (1 / 2 : ℝ) ^ j := by ring)
      (hgeom.mul_left _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    exact (htail_bd (k + 1)).trans (hle.trans_eq (by ring))
  have hdist_le_norm : Metric.infDist (uk k) UStar ≤ ‖seq.x k - xStar‖ := by
    have h1 : Metric.infDist (uk k) UStar ≤ ‖uk k - uStar‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem huStar_mem
    have h2 : ‖uk k - uStar‖ ≤ ‖seq.x k - xStar‖ := by
      simpa only [uk, uStar, map_sub] using norm_restrictSubspace_le SStar (seq.x k - xStar)
    exact h1.trans h2
  calc ‖seq.x (k + 1) - xStar‖
      ≤ 2 * c0 * Metric.infDist (uk (k + 1)) UStar := htail_k1
    _ ≤ 2 * c0 * (C_U * (Metric.infDist (uk k) UStar) ^ (1 + σ)) :=
        mul_le_mul_of_nonneg_left (hdist_super k hk) (by positivity)
    _ = (2 * c0 * C_U) * (Metric.infDist (uk k) UStar) ^ (1 + σ) := by ring
    _ ≤ (2 * c0 * C_U) * ‖seq.x k - xStar‖ ^ (1 + σ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow Metric.infDist_nonneg hdist_le_norm (by linarith [seq.hσ.1]))
          (by positivity)

end Papers.arxiv_2203_02957
