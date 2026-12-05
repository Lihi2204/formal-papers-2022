module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2211_10857.LocalContraction

/-!
# Local Linear Convergence of RTSMRAA and Error Corollaries

Formalization of the main local linear convergence theorem (`\label{add0}`) and iterate error
corollary (`\label{fe2}`) from Section 4 of *Restarted Nonnegativity Preserving Tensor Splitting
Methods via Relaxed Anderson Acceleration for Solving Multilinear Systems* (`arXiv:2211.10857`).

## Main declarations

- `exists_isRtsmraaTrajectory_weightedInfNorm`: unconditional existence of Algorithm 1
  trajectories optimizing step 7 in the $\mathbf{x}^*$-weighted $\ell_\infty$ norm
  `weightedInfNorm xStar`.
- `rtsmraa_local_linear_convergence` (Theorem `\label{add0}`): local linear residual decay
  $\|f_{\mathcal{E}}(\mathbf{z}_k)\|_{\mathbf{x}^*,\infty} \le
  \tau \overline{c}^k \|f_{\mathcal{E}}(\mathbf{z}_0)\|_{\mathbf{x}^*,\infty}$ with
  $\tau = \frac{1 + c}{1 - c}$ for every $\overline{c} \in (c, 1)$, invariance of the ball
  $\mathbb{U}_{\hat{\delta}_1}$ for $(\mathbf{z}_k, \boldsymbol{\mu}_k)$ (and for accepted
  candidates $\mathbf{y}_{k+1}$), whenever $\mathbf{z}_0 \in \mathbb{U}_{\hat{\delta}_0}$.
- `rtsmraa_error_linear_convergence` (Corollary `\label{fe2}`): local linear iterate error decay
  $\|\mathbf{z}_k - \mathbf{x}^*\|_{\mathbf{x}^*,\infty} \le
  \tau^2 \overline{c}^k \|\mathbf{z}_0 - \mathbf{x}^*\|_{\mathbf{x}^*,\infty}$.
- `rtsmraa_error_linear_convergence_euclidean`: transfer of the iterate error bound to the
  Euclidean $\ell_2$ norm on `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

- Theorem `\label{add0}` (`anderson.tex`, Section 4):
  `rtsmraa_local_linear_convergence` (proved for radii $0 < \hat{\delta}_0 \le \hat{\delta}_1
  \le \delta$,
  with Step 7 minimizing `weightedInfNorm xStar`; see `README.md#formalization-notes` and
  `Examples.lean`).
- Corollary (`\eqref{fe2}`, `anderson.tex`, Section 4):
  `rtsmraa_error_linear_convergence`, `rtsmraa_error_linear_convergence_euclidean`.
-/

@[expose] public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix
open Filter Topology Hypermatrix
open Matrix (weightedInfNorm weightedInfNorm_def weightedInfNorm_nonneg weightedInfNorm_le_iff
  abs_div_le_weightedInfNorm abs_le_weightedInfNorm_mul weightedInfNorm_zero weightedInfNorm_neg
  weightedInfNorm_smul weightedInfNorm_add_le weightedInfNorm_eq_zero_iff)

/-! ### 1. Trajectory existence in the adapted x*-weighted norm -/

section WeightedTrajectoryExistence

/-- Existence of Algorithm 1 (RTSMRAA) trajectories minimizing step 7 in `weightedInfNorm xStar`
for any $\mathbf{x}^* \in \mathbb{R}_{++}^n$. -/
theorem exists_isRtsmraaTrajectory_weightedInfNorm {ord n : ℕ}
    (E F : Hypermatrix (ord + 2) (Fin n) ℝ) (b : Fin n → ℝ)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n))
    (m : ℕ) (κ_α : ℝ) (θ : ℕ → ℝ) (z₀ : Fin n → ℝ) :
    ∃ (z μ y : ℕ → Fin n → ℝ) (α : (k : ℕ) → Fin (min m k + 1) → ℝ),
      z 0 = z₀ ∧
        IsRtsmraaTrajectory E F b (weightedInfNorm xStar) m κ_α θ z μ y α := by
  have heq : (fun v ↦ ‖weightScaleEquiv hxStar v‖) = weightedInfNorm xStar := rfl
  simpa only [heq] using
    exists_isRtsmraaTrajectory_linearEquiv (weightScaleEquiv hxStar) E F b m κ_α θ z₀

end WeightedTrajectoryExistence

/-! ### 2. Theorem `\ref{add0}` and Corollary `\ref{fe2}`: Local linear convergence -/

section MainConvergence

private lemma weightedInfNorm_sum_le {n : ℕ} (xStar : Fin n → ℝ) {ι : Type*}
    (s : Finset ι) (v : ι → Fin n → ℝ) :
    weightedInfNorm xStar (∑ i ∈ s, v i) ≤ ∑ i ∈ s, weightedInfNorm xStar (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, weightedInfNorm_zero, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (weightedInfNorm_add_le xStar _ _).trans (add_le_add le_rfl ih)

private lemma weightedInfNorm_sub_le {n : ℕ} (xStar u v : Fin n → ℝ) :
    weightedInfNorm xStar (u - v) ≤
      weightedInfNorm xStar u + weightedInfNorm xStar v := by
  rw [sub_eq_add_neg, ← weightedInfNorm_neg xStar v]
  exact weightedInfNorm_add_le xStar u (-v)

private lemma jacMat_comm_sub_id {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (J - 1) *ᵥ (J *ᵥ v) = J *ᵥ ((J - 1) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]

private lemma weightedInfNorm_mulVec_jacobian_le {ord n : ℕ} [NeZero n]
    {A E F : Hypermatrix (ord + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b)
    {δ c : ℝ} (hδ_pos : 0 < δ)
    (hcontr : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ,
      weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b y) ≤
        c * weightedInfNorm xStar (x - y))
    (v : Fin n → ℝ) :
    weightedInfNorm xStar (tsmStepJacMat E F b xStar *ᵥ v) ≤ c * weightedInfNorm xStar v := by
  by_cases hv : weightedInfNorm xStar v = 0
  · have hv0 : v = 0 := (weightedInfNorm_eq_zero_iff (fun r ↦ (hxStar r).ne')).mp hv
    subst hv0
    simp [hv]
  · have hv_pos : 0 < weightedInfNorm xStar v :=
      lt_of_le_of_ne (weightedInfNorm_nonneg xStar v) (Ne.symm hv)
    have hfix : tsmStep E F b xStar = xStar :=
      (tsmStep_eq_self_iff_contract_eq hsplit (fun i ↦ (hb i).le)
        (fun i ↦ (hxStar i).le)).mpr hsol
    have hxStar_ball : xStar ∈ weightedClosedBall xStar δ := by
      change weightedInfNorm xStar (xStar - xStar) ≤ δ
      rw [sub_self, weightedInfNorm_zero]
      exact hδ_pos.le
    obtain ⟨C₁, C₂, _, hC₂_pos, hnorm_eq⟩ := weightedInfNorm_equiv_piNorm hxStar
    have hlittle : ∀ ε : ℝ, 0 < ε →
        weightedInfNorm xStar (tsmStepJacMat E F b xStar *ᵥ v) ≤
          c * weightedInfNorm xStar v + ε * ‖v‖ := by
      intro ε hε
      have ho := (hasFDerivAt_tsmStep hsplit hb hxStar).isLittleO.bound (div_pos hε hC₂_pos)
      rw [Metric.eventually_nhds_iff] at ho
      obtain ⟨r, hr_pos, hr⟩ := ho
      let t₀ : ℝ := min (δ / weightedInfNorm xStar v) (r / (‖v‖ + 1))
      have ht₀_pos : 0 < t₀ := lt_min (div_pos hδ_pos hv_pos) (div_pos hr_pos (by positivity))
      let t : ℝ := t₀ / 2
      have ht_pos : 0 < t := div_pos ht₀_pos zero_lt_two
      have ht_lt : t < t₀ := half_lt_self ht₀_pos
      have ht_ball : t ≤ δ / weightedInfNorm xStar v :=
        le_trans ht_lt.le (min_le_left _ _)
      have ht_r : t < r / (‖v‖ + 1) := lt_of_lt_of_le ht_lt (min_le_right _ _)
      have hmem : xStar + t • v ∈ weightedClosedBall xStar δ := by
        change weightedInfNorm xStar (xStar + t • v - xStar) ≤ δ
        rw [add_sub_cancel_left, weightedInfNorm_smul, abs_of_pos ht_pos]
        exact (le_div_iff₀ hv_pos).mp ht_ball
      have hdist : dist (xStar + t • v) xStar < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        calc t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
          _ < r := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)).mp ht_r
      have hrem_pi := hr hdist
      simp only [add_sub_cancel_left, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos] at hrem_pi
      have hrem_w :
          weightedInfNorm xStar
            (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar -
              t • (tsmStepJacMat E F b xStar *ᵥ v)) ≤
            ε * (t * ‖v‖) := by
        calc weightedInfNorm xStar
              (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar -
                t • (tsmStepJacMat E F b xStar *ᵥ v))
            ≤ C₂ * ‖tsmStep E F b (xStar + t • v) - tsmStep E F b xStar -
                t • (tsmStepJacMat E F b xStar *ᵥ v)‖ := (hnorm_eq _).2
          _ ≤ C₂ * ((ε / C₂) * (t * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hrem_pi hC₂_pos.le
          _ = ε * (t * ‖v‖) := by field_simp [hC₂_pos.ne']
      have hstep_le := hcontr (xStar + t • v) hmem xStar hxStar_ball
      rw [add_sub_cancel_left, weightedInfNorm_smul, abs_of_pos ht_pos] at hstep_le
      have htri :
          t * weightedInfNorm xStar (tsmStepJacMat E F b xStar *ᵥ v) ≤
            weightedInfNorm xStar (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar) +
              weightedInfNorm xStar
                (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar -
                  t • (tsmStepJacMat E F b xStar *ᵥ v)) := by
        have hdiff_eq :
            t • (tsmStepJacMat E F b xStar *ᵥ v) =
              (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar) -
                (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar -
                  t • (tsmStepJacMat E F b xStar *ᵥ v)) := by
          abel
        have h1 :
            weightedInfNorm xStar (t • (tsmStepJacMat E F b xStar *ᵥ v)) ≤
              weightedInfNorm xStar (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar) +
                weightedInfNorm xStar
                  (tsmStep E F b (xStar + t • v) - tsmStep E F b xStar -
                    t • (tsmStepJacMat E F b xStar *ᵥ v)) := by
          conv_lhs => rw [hdiff_eq]
          exact weightedInfNorm_sub_le xStar _ _
        rwa [weightedInfNorm_smul, abs_of_pos ht_pos] at h1
      have hscaled :
          t * weightedInfNorm xStar (tsmStepJacMat E F b xStar *ᵥ v) ≤
            t * (c * weightedInfNorm xStar v + ε * ‖v‖) := by
        linarith
      exact le_of_mul_le_mul_left hscaled ht_pos
    by_cases hv0 : ‖v‖ = 0
    · have hzero := hlittle 1 zero_lt_one
      rw [hv0, mul_zero, add_zero] at hzero
      exact hzero
    · have hv_norm_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      refine le_of_forall_pos_le_add fun δ' hδ'_pos ↦ ?_
      have h1 := hlittle (δ' / ‖v‖) (div_pos hδ'_pos hv_norm_pos)
      rwa [div_mul_cancel₀ _ hv0] at h1

/-- **Theorem `\ref{add0}`**: Under the assumptions of Lemma `\ref{map}` (a strong
$\mathcal{M}$-tensor $\mathcal{A}$ of order $ord + 2$ on $\mathrm{Fin}\,n$ with `[NeZero n]`,
$\mathbf{b} \in \mathbb{R}_{++}^n$, weak regular splitting $\mathcal{A} = \mathcal{E} -
\mathcal{F}$, unique positive solution $\mathbf{x}^* \in \mathbb{R}_{++}^n$, local contraction
factor $c \in [0, 1)$, safeguarding bound $\kappa_\alpha \ge 1$, memory depth $m \in \mathbb{N}$,
and relaxation parameters $\theta_k \in [0, 1]$), for every $\overline{c} \in (c, 1)$, there
exist radii $0 < \hat{\delta}_0 \le \hat{\delta}_1 \le \delta$ such that for every initial
vector $\mathbf{z}_0 \in \mathbb{U}_{\hat{\delta}_0}$ (in particular for $\mathbf{z}_0 \in
(\mathbb{I} \setminus \{\mathbf{x}^*\}) \cap \mathbb{U}_{\hat{\delta}_0}$), every RTSMRAA
trajectory optimizing Step 7 in `weightedInfNorm xStar` satisfies:
- $\mathbf{z}_k, \boldsymbol{\mu}_k \in \mathbb{U}_{\hat{\delta}_1}$ for all $k \ge 1$,
- $\mathbf{y}_1 \in \mathbb{U}_{\hat{\delta}_1}$ and
  $\mathbf{y}_{k+1} \in \mathbb{U}_{\hat{\delta}_1}$ whenever the Step 9 safeguard
  ($\mathbf{y}_{k+1} \ge 0$ and $\sum |\alpha_i^{(k)}| \le \kappa_\alpha$) holds, and
- $\|f_{\mathcal{E}}(\mathbf{z}_k)\|_{\mathbf{x}^*,\infty} \le
  \tau \overline{c}^k \|f_{\mathcal{E}}(\mathbf{z}_0)\|_{\mathbf{x}^*,\infty}$ for all $k$,
  where $\tau = \frac{1 + c}{1 - c}$. -/
theorem rtsmraa_local_linear_convergence {ord n : ℕ} [NeZero n]
    {A E F : Hypermatrix (ord + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b)
    {δ c γ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hc_nn : 0 ≤ c) (hc_lt1 : c < 1) (hγ_pos : 0 < γ)
    (hcontr : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ,
      weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b y) ≤
        c * weightedInfNorm xStar (x - y))
    (hLip : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ, ∀ v : Fin n → ℝ,
      weightedInfNorm xStar
        (fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v) ≤
        γ * weightedInfNorm xStar (x - y) * weightedInfNorm xStar v)
    {m : ℕ} {κ_α : ℝ} (hκα : 1 ≤ κ_α)
    {θ : ℕ → ℝ} (hθ : ∀ k : ℕ, 1 ≤ k → 0 ≤ θ k ∧ θ k ≤ 1)
    {cBar : ℝ} (hc_lt_cBar : c < cBar) (hcBar_lt1 : cBar < 1) :
    ∃ (δHat₀ δHat₁ : ℝ),
      0 < δHat₀ ∧ δHat₀ ≤ δHat₁ ∧ δHat₁ ≤ δ ∧
      ∀ (z μ y : ℕ → Fin n → ℝ) (α : (k : ℕ) → Fin (min m k + 1) → ℝ),
        IsRtsmraaTrajectory E F b (weightedInfNorm xStar) m κ_α θ z μ y α →
        z 0 ∈ weightedClosedBall xStar δHat₀ →
        (∀ k : ℕ, 1 ≤ k →
          z k ∈ weightedClosedBall xStar δHat₁ ∧ μ k ∈ weightedClosedBall xStar δHat₁) ∧
        y 1 ∈ weightedClosedBall xStar δHat₁ ∧
        (∀ k : ℕ, 1 ≤ k →
          (∀ j : Fin n, 0 ≤ y (k + 1) j) → (∑ i : Fin (min m k + 1), |α k i|) ≤ κ_α →
          y (k + 1) ∈ weightedClosedBall xStar δHat₁) ∧
        (∀ k : ℕ,
          weightedInfNorm xStar (tsmResidual E F b (z k)) ≤
            ((1 + c) / (1 - c)) * cBar ^ k *
              weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have h1pc_pos : 0 < 1 + c := by linarith
  have hcBar_pos : 0 < cBar := lt_of_le_of_lt hc_nn hc_lt_cBar
  let τ : ℝ := (1 + c) / (1 - c)
  have hτ_ge1 : 1 ≤ τ := by
    rw [one_le_div h1mc_pos]
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  let B : ℝ := (κ_α * γ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) + γ / (2 * (1 - c))
  have hB_pos : 0 < B := by
    have h1 : 0 < cBar ^ (-(m : ℤ) - 1) := zpow_pos hcBar_pos _
    positivity
  let δHat₁ : ℝ := min δ (min ((1 - c) / γ) ((1 - c / cBar) / B))
  have hnum_pos : 0 < 1 - c / cBar := by
    rw [sub_pos, div_lt_one hcBar_pos]
    exact hc_lt_cBar
  have hδHat₁_pos : 0 < δHat₁ :=
    lt_min hδ_pos (lt_min (div_pos h1mc_pos hγ_pos) (div_pos hnum_pos hB_pos))
  have hδHat₁_le_δ : δHat₁ ≤ δ := min_le_left _ _
  have hδHat₁_lt1 : δHat₁ < 1 := lt_of_le_of_lt hδHat₁_le_δ hδ_lt1
  have hden_pos : 0 < 1 - γ * δHat₁ / (2 * (1 - c)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    have h1 : δHat₁ ≤ (1 - c) / γ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : γ * δHat₁ ≤ 1 - c := (le_div_iff₀' hγ_pos).mp h1
    linarith
  have he4 :
      (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) /
        (1 - γ * δHat₁ / (2 * (1 - c))) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hleB : δHat₁ ≤ (1 - c / cBar) / B := (min_le_right _ _).trans (min_le_right _ _)
    have hB_mul : B * δHat₁ ≤ 1 - c / cBar := (le_div_iff₀' hB_pos).mp hleB
    have hB_expand : B * δHat₁ =
        (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) +
          γ * δHat₁ / (2 * (1 - c)) := by
      dsimp only [B]; ring
    linarith
  let C₀ : ℝ :=
    (κ_α * τ * (2 * c + γ * δHat₁) * (1 + c) / (2 * (1 - c))) * cBar ^ (-(m : ℤ))
  let M₀ : ℝ := max 1 C₀
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δHat₀ : ℝ := δHat₁ / M₀
  have hδHat₀_pos : 0 < δHat₀ := div_pos hδHat₁_pos hM₀_pos
  have hδHat₀_le_δHat₁ : δHat₀ ≤ δHat₁ := div_le_self hδHat₁_pos.le (le_max_left _ _)
  refine ⟨δHat₀, δHat₁, hδHat₀_pos, hδHat₀_le_δHat₁, hδHat₁_le_δ, ?_⟩
  intro z μ y α htraj hz₀_ball₀
  have hz₀_ball₁ : z 0 ∈ weightedClosedBall xStar δHat₁ :=
    le_trans hz₀_ball₀ hδHat₀_le_δHat₁
  have hz₀_ball : z 0 ∈ weightedClosedBall xStar δ :=
    le_trans hz₀_ball₁ hδHat₁_le_δ
  have hfix : tsmStep E F b xStar = xStar :=
    (tsmStep_eq_self_iff_contract_eq hsplit (fun i ↦ (hb i).le) (fun i ↦ (hxStar i).le)).mpr hsol
  have hf_xStar : tsmResidual E F b xStar = 0 := by
    ext i
    simp [tsmResidual_apply, hfix]
  have hw0_nn : 0 ≤ weightedInfNorm xStar (tsmResidual E F b (z 0)) :=
    weightedInfNorm_nonneg xStar _
  have hxStar_ball : xStar ∈ weightedClosedBall xStar δ := by
    change weightedInfNorm xStar (xStar - xStar) ≤ δ
    rw [sub_self, weightedInfNorm_zero]
    exact hδ_pos.le
  have hk0_res : weightedInfNorm xStar (tsmResidual E F b (z 0)) ≤
      τ * cBar ^ 0 * weightedInfNorm xStar (tsmResidual E F b (z 0)) := by
    rw [pow_zero, mul_one]
    exact le_mul_of_one_le_left hw0_nn hτ_ge1
  have hz₁_contr : weightedInfNorm xStar (z 1 - xStar) ≤
      c * weightedInfNorm xStar (z 0 - xStar) := by
    have hsub : z 1 - xStar = tsmStep E F b (z 0) - tsmStep E F b xStar := by
      rw [htraj.1, hfix]
    rw [hsub]
    exact hcontr (z 0) hz₀_ball xStar hxStar_ball
  have hz₁_ball₁ : z 1 ∈ weightedClosedBall xStar δHat₁ := by
    change weightedInfNorm xStar (z 1 - xStar) ≤ δHat₁
    exact hz₁_contr.trans
      ((mul_le_of_le_one_left (weightedInfNorm_nonneg xStar _) hc_lt1.le).trans hz₀_ball₁)
  have hμ₁_ball₁ : μ 1 ∈ weightedClosedBall xStar δHat₁ := by
    rwa [htraj.2.1]
  have hy₁_ball₁ : y 1 ∈ weightedClosedBall xStar δHat₁ := by
    rwa [htraj.2.2.1]
  have hk1_res : weightedInfNorm xStar (tsmResidual E F b (z 1)) ≤
      τ * cBar ^ 1 * weightedInfNorm xStar (tsmResidual E F b (z 0)) := by
    have hb1 := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr
      (le_trans hz₁_ball₁ hδHat₁_le_δ)
    have hb0 := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hz₀_ball
    calc weightedInfNorm xStar (tsmResidual E F b (z 1))
        ≤ (1 + c) * weightedInfNorm xStar (z 1 - xStar) := hb1.2
      _ ≤ (1 + c) * (c * weightedInfNorm xStar (z 0 - xStar)) :=
          mul_le_mul_of_nonneg_left hz₁_contr h1pc_pos.le
      _ ≤ (1 + c) * (cBar * weightedInfNorm xStar (z 0 - xStar)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hc_lt_cBar.le (weightedInfNorm_nonneg xStar _))
            h1pc_pos.le
      _ = τ * cBar ^ 1 * ((1 - c) * weightedInfNorm xStar (z 0 - xStar)) := by
          dsimp only [τ]; rw [pow_one]; field_simp [h1mc_pos.ne']
      _ ≤ τ * cBar ^ 1 * weightedInfNorm xStar (tsmResidual E F b (z 0)) :=
          mul_le_mul_of_nonneg_left hb0.1 (by positivity)
  let J : Matrix (Fin n) (Fin n) ℝ := tsmStepJacMat E F b xStar
  have hfderiv_f : fderiv ℝ (tsmResidual E F b) xStar =
      (J - 1).mulVecLin.toContinuousLinearMap := by
    have hd := (hasFDerivAt_tsmResidual hsplit hb hxStar).fderiv
    rw [hd]
    ext v i
    simp [J, LinearMap.coe_toContinuousLinearMap']
  have hJ_bound : ∀ v : Fin n → ℝ,
      weightedInfNorm xStar (J *ᵥ v) ≤ c * weightedInfNorm xStar v :=
    weightedInfNorm_mulVec_jacobian_le hsplit hb hxStar hsol hδ_pos hcontr
  have he3_res :
      (κ_α * τ * (2 * c + γ * δHat₁) / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) *
        weightedInfNorm xStar (tsmResidual E F b (z 0)) ≤ δHat₁ := by
    have hb0 := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hz₀_ball
    have hC₀_le : C₀ ≤ M₀ := le_max_right 1 C₀
    have hz0_mul : C₀ * weightedInfNorm xStar (z 0 - xStar) ≤ δHat₁ := by
      have h1 : C₀ * weightedInfNorm xStar (z 0 - xStar) ≤ M₀ * δHat₀ :=
        mul_le_mul hC₀_le hz₀_ball₀ (weightedInfNorm_nonneg xStar _) hM₀_pos.le
      have h2 : M₀ * δHat₀ = δHat₁ := by
        dsimp only [δHat₀]; field_simp [hM₀_pos.ne']
      linarith
    have hcoeff_nn :
        0 ≤ (κ_α * τ * (2 * c + γ * δHat₁) / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) := by
      have h1 : 0 < cBar ^ (-(m : ℤ)) := zpow_pos hcBar_pos _
      positivity
    calc (κ_α * τ * (2 * c + γ * δHat₁) / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) *
          weightedInfNorm xStar (tsmResidual E F b (z 0))
        ≤ (κ_α * τ * (2 * c + γ * δHat₁) / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) *
            ((1 + c) * weightedInfNorm xStar (z 0 - xStar)) :=
          mul_le_mul_of_nonneg_left hb0.2 hcoeff_nn
      _ = C₀ * weightedInfNorm xStar (z 0 - xStar) := by dsimp only [C₀]; ring
      _ ≤ δHat₁ := hz0_mul
  have hind : ∀ N : ℕ,
      (∀ k : ℕ, k ≤ N → z k ∈ weightedClosedBall xStar δHat₁) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ N → μ k ∈ weightedClosedBall xStar δHat₁) ∧
      (∀ k : ℕ, 1 ≤ k → k + 1 ≤ N →
        (∀ j : Fin n, 0 ≤ y (k + 1) j) → (∑ i : Fin (min m k + 1), |α k i|) ≤ κ_α →
        y (k + 1) ∈ weightedClosedBall xStar δHat₁) ∧
      (∀ k : ℕ, k ≤ N →
        weightedInfNorm xStar (tsmResidual E F b (z k)) ≤
          τ * cBar ^ k * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk1 hk0 ↦ by omega,
        fun k hk1 hk0 ↦ by omega, fun k hk ↦ ?_⟩
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact hz₀_ball₁
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact hk0_res
    | succ N ih =>
      rcases N with _ | N'
      · refine ⟨fun k hk ↦ ?_, fun k hk1 hk ↦ ?_, fun k hk1 hk ↦ by omega, fun k hk ↦ ?_⟩
        · rcases Nat.le_succ_iff.mp hk with hk0 | rfl
          · obtain rfl : k = 0 := Nat.le_zero.mp hk0; exact hz₀_ball₁
          · exact hz₁_ball₁
        · have hk_eq : k = 1 := by omega
          subst hk_eq; exact hμ₁_ball₁
        · rcases Nat.le_succ_iff.mp hk with hk0 | rfl
          · obtain rfl : k = 0 := Nat.le_zero.mp hk0; exact hk0_res
          · exact hk1_res
      · set M : ℕ := N' + 1
        have hM_ge1 : 1 ≤ M := Nat.succ_pos N'
        have hstep := htraj.2.2.2 M hM_ge1
        have hzM_ball₁ : z M ∈ weightedClosedBall xStar δHat₁ := ih.1 M le_rfl
        have hzM_ball : z M ∈ weightedClosedBall xStar δ := le_trans hzM_ball₁ hδHat₁_le_δ
        have hμ_succ_contr : weightedInfNorm xStar (μ (M + 1) - xStar) ≤
            c * weightedInfNorm xStar (z M - xStar) := by
          have hsub : μ (M + 1) - xStar = tsmStep E F b (z M) - tsmStep E F b xStar := by
            rw [hstep.1, hfix]
          rw [hsub]
          exact hcontr (z M) hzM_ball xStar hxStar_ball
        have hμ_succ_ball₁ : μ (M + 1) ∈ weightedClosedBall xStar δHat₁ := by
          change weightedInfNorm xStar (μ (M + 1) - xStar) ≤ δHat₁
          exact hμ_succ_contr.trans
            ((mul_le_of_le_one_left (weightedInfNorm_nonneg xStar _) hc_lt1.le).trans hzM_ball₁)
        let ε : ℕ → Fin n → ℝ := fun k ↦ z k - xStar
        let Ω : ℕ → Fin n → ℝ := fun k ↦ tsmResidual E F b (z k) - (J - 1) *ᵥ ε k
        have htaylor_gen : ∀ w : Fin n → ℝ, w ∈ weightedClosedBall xStar δHat₁ →
            weightedInfNorm xStar (tsmResidual E F b w - (J - 1) *ᵥ (w - xStar)) ≤
              (γ * δHat₁ / (2 * (1 - c))) * weightedInfNorm xStar (tsmResidual E F b w) := by
          intro w hw₁
          have hw : w ∈ weightedClosedBall xStar δ := le_trans hw₁ hδHat₁_le_δ
          have htaylor := tsmResidual_taylor_remainder_le hsplit hb hxStar hδ_lt1 hγ_pos.le
            hLip hw
          rw [hf_xStar, sub_zero, hfderiv_f] at htaylor
          have hbilip := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hw
          have hε_bound : weightedInfNorm xStar (w - xStar) ≤
              weightedInfNorm xStar (tsmResidual E F b w) / (1 - c) :=
            (le_div_iff₀' h1mc_pos).mpr hbilip.1
          calc weightedInfNorm xStar (tsmResidual E F b w - (J - 1) *ᵥ (w - xStar))
              ≤ γ / 2 * (weightedInfNorm xStar (w - xStar)) ^ 2 := htaylor
            _ = γ / 2 * (weightedInfNorm xStar (w - xStar) *
                  weightedInfNorm xStar (w - xStar)) := by ring
            _ ≤ γ / 2 * (δHat₁ * (weightedInfNorm xStar (tsmResidual E F b w) / (1 - c))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul hw₁ hε_bound (weightedInfNorm_nonneg xStar _) hδHat₁_pos.le
            _ = (γ * δHat₁ / (2 * (1 - c))) *
                  weightedInfNorm xStar (tsmResidual E F b w) := by
                field_simp [h1mc_pos.ne']
        have hΩ_decay : ∀ k : ℕ, k ≤ M →
            weightedInfNorm xStar (Ω k) ≤
              (γ * δHat₁ / (2 * (1 - c))) * (τ * cBar ^ k *
                weightedInfNorm xStar (tsmResidual E F b (z 0))) := fun k hkM ↦
          (htaylor_gen (z k) (ih.1 k hkM)).trans
            (mul_le_mul_of_nonneg_left (ih.2.2.2 k hkM) (by positivity))
        have hg_split : ∀ k : ℕ, tsmStep E F b (z k) - xStar = J *ᵥ ε k + Ω k := fun k ↦ by
          ext j
          simp only [Ω, ε, tsmResidual_apply, Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec,
            Matrix.one_mulVec]
          ring
        have hres_split : ∀ k : ℕ, tsmResidual E F b (z k) = (J - 1) *ᵥ ε k + Ω k := fun k ↦ by
          ext j
          simp only [Ω, Pi.sub_apply, Pi.add_apply]
          ring
        have hlin_μ :
            (J - 1) *ᵥ (μ (M + 1) - xStar) = J *ᵥ tsmResidual E F b (z M) - Ω M := by
          have hμ_diff : μ (M + 1) - xStar = tsmResidual E F b (z M) + ε M := by
            rw [hstep.1]
            ext j
            simp only [Pi.sub_apply, Pi.add_apply, tsmResidual_apply, ε]
            ring
          rw [hμ_diff, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec]
          conv_lhs =>
            arg 1; arg 2
            rw [hres_split M]
          abel
        have hpart_μ :
            weightedInfNorm xStar (J *ᵥ tsmResidual E F b (z M) - Ω M) ≤
              (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
          have hJM :
              weightedInfNorm xStar (J *ᵥ tsmResidual E F b (z M)) ≤
                (c / cBar) *
                  (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
            calc weightedInfNorm xStar (J *ᵥ tsmResidual E F b (z M))
                ≤ c * weightedInfNorm xStar (tsmResidual E F b (z M)) := hJ_bound _
              _ ≤ c * (τ * cBar ^ M * weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                  mul_le_mul_of_nonneg_left (ih.2.2.2 M le_rfl) hc_nn
              _ = (c / cBar) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                  have hpow : cBar ^ (M + 1) = cBar ^ M * cBar := pow_succ cBar M
                  rw [hpow]; field_simp [hcBar_pos.ne']
          have hΩM :
              weightedInfNorm xStar (Ω M) ≤
                (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                  (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
            have hM_zpow : cBar ^ M ≤ cBar ^ (-(m : ℤ) - 1) * cBar ^ (M + 1) := by
              rw [← zpow_natCast cBar M, ← zpow_natCast cBar (M + 1), ← zpow_add₀ hcBar_pos.ne']
              exact zpow_le_zpow_right_of_le_one₀ hcBar_pos hcBar_lt1.le (by omega)
            have h1 := hΩ_decay M le_rfl
            have h2 :
                (γ * δHat₁ / (2 * (1 - c))) *
                  (τ * cBar ^ M * weightedInfNorm xStar (tsmResidual E F b (z 0))) ≤
                (γ * δHat₁ / (2 * (1 - c))) *
                  (τ * (cBar ^ (-(m : ℤ) - 1) * cBar ^ (M + 1)) *
                    weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_zpow hτ_pos.le) hw0_nn)
                (by positivity)
            have hpos_r : 0 ≤ (γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
              have hz1 : 0 < cBar ^ (-(m : ℤ) - 1) := zpow_pos hcBar_pos _
              positivity
            calc weightedInfNorm xStar (Ω M)
                ≤ (γ * δHat₁ / (2 * (1 - c))) *
                    (τ * (cBar ^ (-(m : ℤ) - 1) * cBar ^ (M + 1)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0))) := h1.trans h2
              _ = 1 * ((γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                    (τ * cBar ^ (M + 1) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0)))) := by ring
              _ ≤ κ_α * ((γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                    (τ * cBar ^ (M + 1) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0)))) :=
                  mul_le_mul_of_nonneg_right hκα hpos_r
              _ = (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                  ring
          calc weightedInfNorm xStar (J *ᵥ tsmResidual E F b (z M) - Ω M)
              ≤ weightedInfNorm xStar (J *ᵥ tsmResidual E F b (z M)) +
                  weightedInfNorm xStar (Ω M) := weightedInfNorm_sub_le xStar _ _
            _ ≤ (c / cBar) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) +
                  (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                add_le_add hJM hΩM
            _ = (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                  (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                ring
        have hz_succ_and_res :
            (z (M + 1) ∈ weightedClosedBall xStar δHat₁) ∧
            (((∀ j : Fin n, 0 ≤ y (M + 1) j) ∧
              (∑ i : Fin (min m M + 1), |α M i|) ≤ κ_α) →
                y (M + 1) ∈ weightedClosedBall xStar δHat₁) ∧
            (weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
              τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
          by_cases hcond :
              (∀ j : Fin n, 0 ≤ y (M + 1) j) ∧ (∑ i : Fin (min m M + 1), |α M i|) ≤ κ_α
          · let idx : Fin (min m M + 1) → ℕ := fun i ↦ M - min m M + i.1
            have hidx_le : ∀ i : Fin (min m M + 1), idx i ≤ M := fun i ↦ by
              dsimp only [idx]
              have hi : i.1 ≤ min m M := Nat.le_of_lt_succ i.2
              have hmin : min m M ≤ M := min_le_right m M
              omega
            have hidx_zpow : ∀ i : Fin (min m M + 1),
                cBar ^ idx i ≤ cBar ^ ((M : ℤ) - (m : ℤ)) := fun i ↦ by
              have hle_z : (M : ℤ) - (m : ℤ) ≤ (idx i : ℤ) := by
                dsimp only [idx]
                have hmin_m : min m M ≤ m := min_le_left m M
                have hmin_M : min m M ≤ M := min_le_right m M
                omega
              rw [← zpow_natCast cBar (idx i)]
              exact zpow_le_zpow_right_of_le_one₀ hcBar_pos hcBar_lt1.le hle_z
            have hzpow_factor :
                cBar ^ ((M : ℤ) - (m : ℤ)) = cBar ^ (-(m : ℤ) - 1) * cBar ^ (M + 1) := by
              rw [← zpow_natCast cBar (M + 1), ← zpow_add₀ hcBar_pos.ne']
              congr 1
              omega
            have hres_idx : ∀ i : Fin (min m M + 1),
                weightedInfNorm xStar (tsmResidual E F b (z (idx i))) ≤
                  τ * cBar ^ (-(m : ℤ)) *
                    weightedInfNorm xStar (tsmResidual E F b (z 0)) := fun i ↦ by
              have h1 := ih.2.2.2 (idx i) (hidx_le i)
              have hle_z : -(m : ℤ) ≤ (idx i : ℤ) := by
                have hmin_m : min m M ≤ m := min_le_left m M
                have hmin_M : min m M ≤ M := min_le_right m M
                dsimp only [idx]
                omega
              have hc1 : cBar ^ idx i ≤ cBar ^ (-(m : ℤ)) := by
                rw [← zpow_natCast cBar (idx i)]
                exact zpow_le_zpow_right_of_le_one₀ hcBar_pos hcBar_lt1.le hle_z
              calc weightedInfNorm xStar (tsmResidual E F b (z (idx i)))
                  ≤ τ * cBar ^ idx i * weightedInfNorm xStar (tsmResidual E F b (z 0)) := h1
                _ ≤ τ * cBar ^ (-(m : ℤ)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 hτ_pos.le)
                      (weightedInfNorm_nonneg xStar _)
            have hy_decomp :
                y (M + 1) - xStar =
                  (∑ i : Fin (min m M + 1), α M i • (J *ᵥ ε (idx i))) +
                    (∑ i : Fin (min m M + 1), α M i • Ω (idx i)) := by
              rw [hstep.2.2.2.1, affineComb_def]
              have hsum1 : (1 : ℝ) • xStar = ∑ i : Fin (min m M + 1), α M i • xStar := by
                rw [← Finset.sum_smul, isAffineWeight_iff.mp hstep.2.1]
              conv_lhs => rw [← one_smul ℝ xStar, hsum1, ← Finset.sum_sub_distrib]
              simp_rw [rtsmraaStepWindow_apply, ← smul_sub]
              have hterm : ∀ i : Fin (min m M + 1),
                  α M i • (tsmStep E F b (z (M - min m M + i.1)) - xStar) =
                    α M i • (J *ᵥ ε (idx i)) + α M i • Ω (idx i) := fun i ↦ by
                dsimp only [idx]
                rw [hg_split, smul_add]
              rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
            have hterm1_bound :
                weightedInfNorm xStar (∑ i : Fin (min m M + 1), α M i • (J *ᵥ ε (idx i))) ≤
                  (κ_α * τ * c / (1 - c)) * cBar ^ (-(m : ℤ)) *
                    weightedInfNorm xStar (tsmResidual E F b (z 0)) := by
              refine (weightedInfNorm_sum_le xStar _ _).trans ?_
              have hsingle : ∀ i : Fin (min m M + 1),
                  weightedInfNorm xStar (α M i • (J *ᵥ ε (idx i))) ≤
                    |α M i| * ((c * τ / (1 - c)) * cBar ^ (-(m : ℤ)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0))) := fun i ↦ by
                rw [weightedInfNorm_smul]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hzk_ball : z (idx i) ∈ weightedClosedBall xStar δ :=
                  le_trans (ih.1 (idx i) (hidx_le i)) hδHat₁_le_δ
                have hb_i := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hzk_ball
                have hε_le : weightedInfNorm xStar (ε (idx i)) ≤
                    weightedInfNorm xStar (tsmResidual E F b (z (idx i))) / (1 - c) :=
                  (le_div_iff₀' h1mc_pos).mpr hb_i.1
                calc weightedInfNorm xStar (J *ᵥ ε (idx i))
                    ≤ c * weightedInfNorm xStar (ε (idx i)) := hJ_bound _
                  _ ≤ c * (weightedInfNorm xStar (tsmResidual E F b (z (idx i))) / (1 - c)) :=
                      mul_le_mul_of_nonneg_left hε_le hc_nn
                  _ ≤ c * ((τ * cBar ^ (-(m : ℤ)) *
                        weightedInfNorm xStar (tsmResidual E F b (z 0))) / (1 - c)) := by
                      refine mul_le_mul_of_nonneg_left ?_ hc_nn
                      exact div_le_div_of_nonneg_right (hres_idx i) h1mc_pos.le
                  _ = (c * τ / (1 - c)) * cBar ^ (-(m : ℤ)) *
                        weightedInfNorm xStar (tsmResidual E F b (z 0)) := by ring
              calc ∑ i : Fin (min m M + 1), weightedInfNorm xStar (α M i • (J *ᵥ ε (idx i)))
                  ≤ ∑ i : Fin (min m M + 1),
                      |α M i| * ((c * τ / (1 - c)) * cBar ^ (-(m : ℤ)) *
                        weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                    Finset.sum_le_sum fun i _ ↦ hsingle i
                _ = (∑ i : Fin (min m M + 1), |α M i|) *
                      ((c * τ / (1 - c)) * cBar ^ (-(m : ℤ)) *
                        weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ κ_α * ((c * τ / (1 - c)) * cBar ^ (-(m : ℤ)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                    refine mul_le_mul_of_nonneg_right hcond.2 ?_
                    have h1 : 0 < cBar ^ (-(m : ℤ)) := zpow_pos hcBar_pos _
                    positivity
                _ = (κ_α * τ * c / (1 - c)) * cBar ^ (-(m : ℤ)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0)) := by ring
            have hterm2_decay :
                weightedInfNorm xStar (∑ i : Fin (min m M + 1), α M i • Ω (idx i)) ≤
                  (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
              refine (weightedInfNorm_sum_le xStar _ _).trans ?_
              have hsingle : ∀ i : Fin (min m M + 1),
                  weightedInfNorm xStar (α M i • Ω (idx i)) ≤
                    |α M i| * ((γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                      (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)))) := by
                intro i
                rw [weightedInfNorm_smul]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                calc weightedInfNorm xStar (Ω (idx i))
                    ≤ (γ * δHat₁ / (2 * (1 - c))) * (τ * cBar ^ idx i *
                        weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                      hΩ_decay (idx i) (hidx_le i)
                  _ ≤ (γ * δHat₁ / (2 * (1 - c))) *
                        (τ * cBar ^ ((M : ℤ) - (m : ℤ)) *
                          weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left (hidx_zpow i) hτ_pos.le)
                          (weightedInfNorm_nonneg xStar _))
                        (by positivity)
                  _ = (γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                      rw [hzpow_factor]; ring
              calc ∑ i : Fin (min m M + 1), weightedInfNorm xStar (α M i • Ω (idx i))
                  ≤ ∑ i : Fin (min m M + 1),
                      |α M i| * ((γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)))) :=
                    Finset.sum_le_sum fun i _ ↦ hsingle i
                _ = (∑ i : Fin (min m M + 1), |α M i|) *
                      ((γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)))) :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ κ_α * ((γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                      (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)))) := by
                    refine mul_le_mul_of_nonneg_right hcond.2 ?_
                    have h1 : 0 < cBar ^ (-(m : ℤ) - 1) := zpow_pos hcBar_pos _
                    positivity
                _ = (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                      (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                    ring
            have hterm2_bound :
                weightedInfNorm xStar (∑ i : Fin (min m M + 1), α M i • Ω (idx i)) ≤
                  (κ_α * τ * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) *
                    weightedInfNorm xStar (tsmResidual E F b (z 0)) := by
              refine hterm2_decay.trans ?_
              have hc_pow : cBar ^ (-(m : ℤ) - 1) * cBar ^ (M + 1) ≤ cBar ^ (-(m : ℤ)) := by
                rw [← hzpow_factor]
                have hM_le : -(m : ℤ) ≤ (M : ℤ) - (m : ℤ) := by omega
                exact zpow_le_zpow_right_of_le_one₀ hcBar_pos hcBar_lt1.le hM_le
              calc (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)))
                  = (κ_α * τ * γ * δHat₁ / (2 * (1 - c))) *
                      (cBar ^ (-(m : ℤ) - 1) * cBar ^ (M + 1)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0)) := by ring
                _ ≤ (κ_α * τ * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_pow (by positivity))
                      (weightedInfNorm_nonneg xStar _)
            have hy_succ_ball₁ : y (M + 1) ∈ weightedClosedBall xStar δHat₁ := by
              change weightedInfNorm xStar (y (M + 1) - xStar) ≤ δHat₁
              rw [hy_decomp]
              calc weightedInfNorm xStar
                    ((∑ i : Fin (min m M + 1), α M i • (J *ᵥ ε (idx i))) +
                      (∑ i : Fin (min m M + 1), α M i • Ω (idx i)))
                  ≤ weightedInfNorm xStar (∑ i : Fin (min m M + 1), α M i • (J *ᵥ ε (idx i))) +
                      weightedInfNorm xStar (∑ i : Fin (min m M + 1), α M i • Ω (idx i)) :=
                    weightedInfNorm_add_le xStar _ _
                _ ≤ (κ_α * τ * c / (1 - c)) * cBar ^ (-(m : ℤ)) *
                        weightedInfNorm xStar (tsmResidual E F b (z 0)) +
                      (κ_α * τ * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) *
                        weightedInfNorm xStar (tsmResidual E F b (z 0)) :=
                    add_le_add hterm1_bound hterm2_bound
                _ = (κ_α * τ * (2 * c + γ * δHat₁) / (2 * (1 - c))) * cBar ^ (-(m : ℤ)) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0)) := by
                    field_simp [h1mc_pos.ne']
                _ ≤ δHat₁ := he3_res
            have hz_succ_ball₁ : z (M + 1) ∈ weightedClosedBall xStar δHat₁ := by
              change weightedInfNorm xStar (z (M + 1) - xStar) ≤ δHat₁
              rw [hstep.2.2.2.2.1 hcond]
              have hdiff : θ M • y (M + 1) + (1 - θ M) • μ (M + 1) - xStar =
                  θ M • (y (M + 1) - xStar) + (1 - θ M) • (μ (M + 1) - xStar) := by
                ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hdiff]
              have hθM := hθ M hM_ge1
              calc weightedInfNorm xStar
                    (θ M • (y (M + 1) - xStar) + (1 - θ M) • (μ (M + 1) - xStar))
                  ≤ weightedInfNorm xStar (θ M • (y (M + 1) - xStar)) +
                      weightedInfNorm xStar ((1 - θ M) • (μ (M + 1) - xStar)) :=
                    weightedInfNorm_add_le xStar _ _
                _ = |θ M| * weightedInfNorm xStar (y (M + 1) - xStar) +
                      |1 - θ M| * weightedInfNorm xStar (μ (M + 1) - xStar) := by
                    rw [weightedInfNorm_smul, weightedInfNorm_smul]
                _ ≤ θ M * δHat₁ + (1 - θ M) * δHat₁ := by
                    rw [abs_of_nonneg hθM.1, abs_of_nonneg (sub_nonneg.mpr hθM.2)]
                    exact add_le_add (mul_le_mul_of_nonneg_left hy_succ_ball₁ hθM.1)
                      (mul_le_mul_of_nonneg_left hμ_succ_ball₁ (sub_nonneg.mpr hθM.2))
                _ = δHat₁ := by ring
            have hΩ_succ_le : weightedInfNorm xStar (Ω (M + 1)) ≤
                (γ * δHat₁ / (2 * (1 - c))) *
                  weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) :=
              htaylor_gen (z (M + 1)) hz_succ_ball₁
            have hres_succ_eq :
                tsmResidual E F b (z (M + 1)) =
                  θ M • ((J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M)) -
                    ∑ i : Fin (min m M + 1), α M i • Ω (idx i)) +
                  (1 - θ M) • (J *ᵥ tsmResidual E F b (z M) - Ω M) +
                  Ω (M + 1) := by
              have hlin1 :
                  (J - 1) *ᵥ (y (M + 1) - xStar) =
                    J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M) -
                      ∑ i : Fin (min m M + 1), α M i • Ω (idx i) := by
                rw [hy_decomp, Matrix.mulVec_add]
                have hsum_J :
                    (J - 1) *ᵥ (∑ i : Fin (min m M + 1), α M i • (J *ᵥ ε (idx i))) =
                      J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M) -
                        J *ᵥ (∑ i : Fin (min m M + 1), α M i • Ω (idx i)) := by
                  have hmap1 :
                      (J - 1) *ᵥ (∑ i : Fin (min m M + 1), α M i • (J *ᵥ ε (idx i))) =
                        ∑ i : Fin (min m M + 1), α M i • ((J - 1) *ᵥ (J *ᵥ ε (idx i))) := by
                    rw [Matrix.mulVec_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Matrix.mulVec_smul]
                  rw [hmap1]
                  have hterm : ∀ i : Fin (min m M + 1),
                      α M i • ((J - 1) *ᵥ (J *ᵥ ε (idx i))) =
                        J *ᵥ (α M i • tsmResidual E F b (z (idx i))) -
                          J *ᵥ (α M i • Ω (idx i)) := fun i ↦ by
                    rw [jacMat_comm_sub_id, hres_split (idx i), Matrix.mulVec_smul,
                      Matrix.mulVec_smul, Matrix.mulVec_add, smul_add, add_sub_cancel_right]
                  simp_rw [hterm, Finset.sum_sub_distrib, ← Matrix.mulVec_sum]
                  congr 1
                rw [hsum_J, Matrix.sub_mulVec, Matrix.one_mulVec]
                abel
              have hz_diff : ε (M + 1) =
                  θ M • (y (M + 1) - xStar) + (1 - θ M) • (μ (M + 1) - xStar) := by
                dsimp only [ε]
                rw [hstep.2.2.2.2.1 hcond]
                ext j
                simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
              rw [hres_split (M + 1), hz_diff, Matrix.mulVec_add, Matrix.mulVec_smul,
                Matrix.mulVec_smul, hlin1, hlin_μ]
            have hpart1 :
                weightedInfNorm xStar
                  (J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M) -
                    ∑ i : Fin (min m M + 1), α M i • Ω (idx i)) ≤
                  (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
              have hJ_comb :
                  weightedInfNorm xStar
                    (J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M)) ≤
                    (c / cBar) *
                      (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                have h1 := hJ_bound (affineComb (rtsmraaResWindow E F b z m M) (α M))
                have h2 := htraj.norm_affineComb_res_le hM_ge1
                have h3 := ih.2.2.2 M le_rfl
                calc weightedInfNorm xStar
                      (J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M))
                    ≤ c * weightedInfNorm xStar
                        (affineComb (rtsmraaResWindow E F b z m M) (α M)) := h1
                  _ ≤ c * weightedInfNorm xStar (tsmResidual E F b (z M)) :=
                      mul_le_mul_of_nonneg_left h2 hc_nn
                  _ ≤ c * (τ * cBar ^ M * weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                      mul_le_mul_of_nonneg_left h3 hc_nn
                  _ = (c / cBar) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                      have hpow : cBar ^ (M + 1) = cBar ^ M * cBar := pow_succ cBar M
                      rw [hpow]; field_simp [hcBar_pos.ne']
              calc weightedInfNorm xStar
                    (J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M) -
                      ∑ i : Fin (min m M + 1), α M i • Ω (idx i))
                  ≤ weightedInfNorm xStar
                        (J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M)) +
                      weightedInfNorm xStar (∑ i : Fin (min m M + 1), α M i • Ω (idx i)) :=
                    weightedInfNorm_sub_le xStar _ _
                _ ≤ (c / cBar) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) +
                      (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                    add_le_add hJ_comb hterm2_decay
                _ = (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                      (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                    ring
            have hres_succ_le :
                weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                  τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)) := by
              have hθM := hθ M hM_ge1
              have hconv_comb :
                  weightedInfNorm xStar
                    (θ M • ((J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M)) -
                      ∑ i : Fin (min m M + 1), α M i • Ω (idx i)) +
                      (1 - θ M) • (J *ᵥ tsmResidual E F b (z M) - Ω M)) ≤
                    (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                      (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                calc weightedInfNorm xStar
                      (θ M • ((J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M)) -
                        ∑ i : Fin (min m M + 1), α M i • Ω (idx i)) +
                        (1 - θ M) • (J *ᵥ tsmResidual E F b (z M) - Ω M))
                    ≤ θ M * weightedInfNorm xStar
                          ((J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M)) -
                            ∑ i : Fin (min m M + 1), α M i • Ω (idx i)) +
                        (1 - θ M) * weightedInfNorm xStar (J *ᵥ tsmResidual E F b (z M) - Ω M) := by
                      refine (weightedInfNorm_add_le xStar _ _).trans ?_
                      rw [weightedInfNorm_smul, weightedInfNorm_smul, abs_of_nonneg hθM.1,
                        abs_of_nonneg (sub_nonneg.mpr hθM.2)]
                  _ ≤ θ M * ((c / cBar +
                          (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                          (τ * cBar ^ (M + 1) *
                            weightedInfNorm xStar (tsmResidual E F b (z 0)))) +
                        (1 - θ M) * ((c / cBar +
                          (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                          (τ * cBar ^ (M + 1) *
                            weightedInfNorm xStar (tsmResidual E F b (z 0)))) :=
                      add_le_add (mul_le_mul_of_nonneg_left hpart1 hθM.1)
                        (mul_le_mul_of_nonneg_left hpart_μ (sub_nonneg.mpr hθM.2))
                  _ = (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                      ring
              have htri_all :
                  (1 - γ * δHat₁ / (2 * (1 - c))) *
                    weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                  (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                have h1 :
                    weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                      weightedInfNorm xStar
                        (θ M • ((J *ᵥ affineComb (rtsmraaResWindow E F b z m M) (α M)) -
                          ∑ i : Fin (min m M + 1), α M i • Ω (idx i)) +
                          (1 - θ M) • (J *ᵥ tsmResidual E F b (z M) - Ω M)) +
                        weightedInfNorm xStar (Ω (M + 1)) := by
                  conv_lhs => rw [hres_succ_eq]
                  exact weightedInfNorm_add_le xStar _ _
                linarith [h1, hconv_comb, hΩ_succ_le]
              have hdiv_le :
                  weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                    ((c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) /
                      (1 - γ * δHat₁ / (2 * (1 - c)))) *
                      (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
                linarith
              calc weightedInfNorm xStar (tsmResidual E F b (z (M + 1)))
                  ≤ ((c / cBar +
                        (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) /
                        (1 - γ * δHat₁ / (2 * (1 - c)))) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                    hdiv_le
                _ ≤ 1 * (τ * cBar ^ (M + 1) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                    mul_le_mul_of_nonneg_right he4 (by positivity)
                _ = τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)) :=
                    one_mul _
            exact ⟨hz_succ_ball₁, fun _ ↦ hy_succ_ball₁, hres_succ_le⟩
          · -- Case I: safeguard fails, so `z (M + 1) = μ (M + 1)` (`θ = 0` Taylor bound).
            have hz_eq : z (M + 1) = μ (M + 1) := hstep.2.2.2.2.2 hcond
            have hz_succ_ball₁ : z (M + 1) ∈ weightedClosedBall xStar δHat₁ := by
              rw [hz_eq]; exact hμ_succ_ball₁
            have hΩ_succ_le : weightedInfNorm xStar (Ω (M + 1)) ≤
                (γ * δHat₁ / (2 * (1 - c))) *
                  weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) :=
              htaylor_gen (z (M + 1)) hz_succ_ball₁
            have hres_eq_I :
                tsmResidual E F b (z (M + 1)) =
                  (J *ᵥ tsmResidual E F b (z M) - Ω M) + Ω (M + 1) := by
              rw [hres_split (M + 1)]
              have hz_diff : ε (M + 1) = μ (M + 1) - xStar := by dsimp only [ε]; rw [hz_eq]
              rw [hz_diff, hlin_μ]
            have htri_all :
                (1 - γ * δHat₁ / (2 * (1 - c))) *
                  weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                (c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) *
                  (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
              have h1 :
                  weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                    weightedInfNorm xStar (J *ᵥ tsmResidual E F b (z M) - Ω M) +
                      weightedInfNorm xStar (Ω (M + 1)) := by
                conv_lhs => rw [hres_eq_I]
                exact weightedInfNorm_add_le xStar _ _
              linarith [h1, hpart_μ, hΩ_succ_le]
            have hdiv_le :
                weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                  ((c / cBar + (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) /
                    (1 - γ * δHat₁ / (2 * (1 - c)))) *
                    (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
              linarith
            have hres_succ_le :
                weightedInfNorm xStar (tsmResidual E F b (z (M + 1))) ≤
                  τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)) := by
              calc weightedInfNorm xStar (tsmResidual E F b (z (M + 1)))
                  ≤ ((c / cBar +
                        (κ_α * γ * δHat₁ / (2 * (1 - c))) * cBar ^ (-(m : ℤ) - 1)) /
                        (1 - γ * δHat₁ / (2 * (1 - c)))) *
                        (τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                    hdiv_le
                _ ≤ 1 * (τ * cBar ^ (M + 1) *
                      weightedInfNorm xStar (tsmResidual E F b (z 0))) :=
                    mul_le_mul_of_nonneg_right he4 (by positivity)
                _ = τ * cBar ^ (M + 1) * weightedInfNorm xStar (tsmResidual E F b (z 0)) :=
                    one_mul _
            exact ⟨hz_succ_ball₁, fun h ↦ absurd h hcond, hres_succ_le⟩
        refine ⟨fun k hk ↦ ?_, fun k hk1 hk ↦ ?_, fun k hk1 hk hy hα ↦ ?_, fun k hk ↦ ?_⟩
        · rcases Nat.le_succ_iff.mp hk with hkM | rfl
          · exact ih.1 k hkM
          · exact hz_succ_and_res.1
        · rcases Nat.le_succ_iff.mp hk with hkM | rfl
          · exact ih.2.1 k hk1 hkM
          · exact hμ_succ_ball₁
        · rcases Nat.le_succ_iff.mp hk with hkM | hkeq
          · exact ih.2.2.1 k hk1 hkM hy hα
          · have hk_eq : k = M := Nat.succ.inj hkeq
            subst hk_eq
            exact hz_succ_and_res.2.1 ⟨hy, hα⟩
        · rcases Nat.le_succ_iff.mp hk with hkM | rfl
          · exact ih.2.2.2 k hkM
          · exact hz_succ_and_res.2.2
  refine ⟨fun k hk ↦ ⟨(hind k).1 k le_rfl, (hind k).2.1 k hk le_rfl⟩, hy₁_ball₁,
    fun k hk hy hα ↦ (hind (k + 1)).2.2.1 k hk le_rfl hy hα,
    fun k ↦ (hind k).2.2.2 k le_rfl⟩

/-- **Corollary `\ref{fe2}`**: Under the hypotheses of Theorem `\ref{add0}`, for the same
radii $0 < \hat{\delta}_0 \le \hat{\delta}_1 \le \delta$, every RTSMRAA trajectory starting at
$\mathbf{z}_0 \in \mathbb{U}_{\hat{\delta}_0}$ satisfies the local linear iterate error
bound
$$\|\mathbf{z}_k - \mathbf{x}^*\|_{\mathbf{x}^*,\infty} \le
\tau^2 \overline{c}^k \|\mathbf{z}_0 - \mathbf{x}^*\|_{\mathbf{x}^*,\infty}, \qquad
\tau = \frac{1 + c}{1 - c}.$$ -/
theorem rtsmraa_error_linear_convergence {ord n : ℕ} [NeZero n]
    {A E F : Hypermatrix (ord + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b)
    {δ c γ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hc_nn : 0 ≤ c) (hc_lt1 : c < 1) (hγ_pos : 0 < γ)
    (hcontr : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ,
      weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b y) ≤
        c * weightedInfNorm xStar (x - y))
    (hLip : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ, ∀ v : Fin n → ℝ,
      weightedInfNorm xStar
        (fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v) ≤
        γ * weightedInfNorm xStar (x - y) * weightedInfNorm xStar v)
    {m : ℕ} {κ_α : ℝ} (hκα : 1 ≤ κ_α)
    {θ : ℕ → ℝ} (hθ : ∀ k : ℕ, 1 ≤ k → 0 ≤ θ k ∧ θ k ≤ 1)
    {cBar : ℝ} (hc_lt_cBar : c < cBar) (hcBar_lt1 : cBar < 1) :
    ∃ (δHat₀ δHat₁ : ℝ),
      0 < δHat₀ ∧ δHat₀ ≤ δHat₁ ∧ δHat₁ ≤ δ ∧
      ∀ (z μ y : ℕ → Fin n → ℝ) (α : (k : ℕ) → Fin (min m k + 1) → ℝ),
        IsRtsmraaTrajectory E F b (weightedInfNorm xStar) m κ_α θ z μ y α →
        z 0 ∈ weightedClosedBall xStar δHat₀ →
        ∀ k : ℕ,
          weightedInfNorm xStar (z k - xStar) ≤
            ((1 + c) / (1 - c)) ^ 2 * cBar ^ k *
              weightedInfNorm xStar (z 0 - xStar) := by
  obtain ⟨δHat₀, δHat₁, hδ₀_pos, hδ₀_le, hδ₁_le, hconv⟩ :=
    rtsmraa_local_linear_convergence hsplit hb hxStar hsol hδ_pos hδ_lt1 hc_nn hc_lt1 hγ_pos
      hcontr hLip hκα hθ hc_lt_cBar hcBar_lt1
  refine ⟨δHat₀, δHat₁, hδ₀_pos, hδ₀_le, hδ₁_le, ?_⟩
  intro z μ y α htraj hz₀ k
  obtain ⟨hinv, _, _, hres⟩ := hconv z μ y α htraj hz₀
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hcBar_pos : 0 < cBar := lt_of_le_of_lt hc_nn hc_lt_cBar
  have hzk_ball : z k ∈ weightedClosedBall xStar δ := by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · exact le_trans hz₀ (le_trans hδ₀_le hδ₁_le)
    · exact le_trans (hinv k hk_pos).1 hδ₁_le
  have hz0_ball : z 0 ∈ weightedClosedBall xStar δ := le_trans hz₀ (le_trans hδ₀_le hδ₁_le)
  have hbk := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hzk_ball
  have hb0 := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hz0_ball
  have hdiv := hbk.1
  calc weightedInfNorm xStar (z k - xStar)
      ≤ weightedInfNorm xStar (tsmResidual E F b (z k)) / (1 - c) :=
        (le_div_iff₀' h1mc_pos).mpr hdiv
    _ ≤ (((1 + c) / (1 - c)) * cBar ^ k *
          weightedInfNorm xStar (tsmResidual E F b (z 0))) / (1 - c) :=
        div_le_div_of_nonneg_right (hres k) h1mc_pos.le
    _ ≤ (((1 + c) / (1 - c)) * cBar ^ k *
          ((1 + c) * weightedInfNorm xStar (z 0 - xStar))) / (1 - c) := by
        refine div_le_div_of_nonneg_right ?_ h1mc_pos.le
        exact mul_le_mul_of_nonneg_left hb0.2 (by positivity)
    _ = ((1 + c) / (1 - c)) ^ 2 * cBar ^ k * weightedInfNorm xStar (z 0 - xStar) := by ring

/-- **Euclidean $\ell_2$ iterate error convergence**: transferring Corollary `\ref{fe2}` to the
Euclidean $\ell_2$ norm on `EuclideanSpace ℝ (Fin n)` via norm equivalence yields a constant
$K > 0$ such that
$$\|\mathbf{z}_k - \mathbf{x}^*\|_2 \le K \tau^2 \overline{c}^k \|\mathbf{z}_0 -
\mathbf{x}^*\|_2.$$ -/
theorem rtsmraa_error_linear_convergence_euclidean {ord n : ℕ} [NeZero n]
    {A E F : Hypermatrix (ord + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b)
    {δ c γ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hc_nn : 0 ≤ c) (hc_lt1 : c < 1) (hγ_pos : 0 < γ)
    (hcontr : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ,
      weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b y) ≤
        c * weightedInfNorm xStar (x - y))
    (hLip : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ, ∀ v : Fin n → ℝ,
      weightedInfNorm xStar
        (fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v) ≤
        γ * weightedInfNorm xStar (x - y) * weightedInfNorm xStar v)
    {m : ℕ} {κ_α : ℝ} (hκα : 1 ≤ κ_α)
    {θ : ℕ → ℝ} (hθ : ∀ k : ℕ, 1 ≤ k → 0 ≤ θ k ∧ θ k ≤ 1)
    {cBar : ℝ} (hc_lt_cBar : c < cBar) (hcBar_lt1 : cBar < 1) :
    ∃ (δHat₀ δHat₁ K : ℝ),
      0 < δHat₀ ∧ δHat₀ ≤ δHat₁ ∧ δHat₁ ≤ δ ∧ 0 < K ∧
      ∀ (z μ y : ℕ → Fin n → ℝ) (α : (k : ℕ) → Fin (min m k + 1) → ℝ),
        IsRtsmraaTrajectory E F b (weightedInfNorm xStar) m κ_α θ z μ y α →
        z 0 ∈ weightedClosedBall xStar δHat₀ →
        ∀ k : ℕ,
          ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z k - xStar)‖ ≤
            K * ((1 + c) / (1 - c)) ^ 2 * cBar ^ k *
              ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z 0 - xStar)‖ := by
  obtain ⟨δHat₀, δHat₁, hδ₀_pos, hδ₀_le, hδ₁_le, hconv⟩ :=
    rtsmraa_error_linear_convergence hsplit hb hxStar hsol hδ_pos hδ_lt1 hc_nn hc_lt1 hγ_pos
      hcontr hLip hκα hθ hc_lt_cBar hcBar_lt1
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hnorm_eq⟩ := weightedInfNorm_equiv_piNorm hxStar
  have hpi_le_l2 : ∀ v : Fin n → ℝ,
      ‖v‖ ≤ ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖ := fun v ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le ((WithLp.equiv 2 (Fin n → ℝ)).symm v) i
  have hl2_le_pi : ∀ v : Fin n → ℝ,
      ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖ ≤ Real.sqrt (n : ℝ) * ‖v‖ := fun v ↦ by
    rw [PiLp.norm_eq_of_L2]
    calc Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2)
        ≤ Real.sqrt (∑ _ : Fin n, ‖v‖ ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = Real.sqrt ((n : ℝ) * ‖v‖ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = Real.sqrt (n : ℝ) * Real.sqrt (‖v‖ ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt (n : ℝ) * ‖v‖ := by
          rw [Real.sqrt_sq (norm_nonneg v)]
  let K : ℝ := (Real.sqrt (n : ℝ) * C₂) / C₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hK_pos : 0 < K := by positivity
  refine ⟨δHat₀, δHat₁, K, hδ₀_pos, hδ₀_le, hδ₁_le, hK_pos, ?_⟩
  intro z μ y α htraj hz₀ k
  have herr := hconv z μ y α htraj hz₀ k
  have hcBar_pos : 0 < cBar := lt_of_le_of_lt hc_nn hc_lt_cBar
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hleft :
      ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z k - xStar)‖ ≤
        (Real.sqrt (n : ℝ) / C₁) * weightedInfNorm xStar (z k - xStar) := by
    calc ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z k - xStar)‖
        ≤ Real.sqrt (n : ℝ) * ‖z k - xStar‖ := hl2_le_pi _
      _ = (Real.sqrt (n : ℝ) / C₁) * (C₁ * ‖z k - xStar‖) := by
          field_simp [hC₁_pos.ne']
      _ ≤ (Real.sqrt (n : ℝ) / C₁) * weightedInfNorm xStar (z k - xStar) :=
          mul_le_mul_of_nonneg_left (hnorm_eq _).1 (by positivity)
  have hright :
      weightedInfNorm xStar (z 0 - xStar) ≤
        C₂ * ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z 0 - xStar)‖ :=
    (hnorm_eq _).2.trans (mul_le_mul_of_nonneg_left (hpi_le_l2 _) hC₂_pos.le)
  calc ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z k - xStar)‖
      ≤ (Real.sqrt (n : ℝ) / C₁) * weightedInfNorm xStar (z k - xStar) := hleft
    _ ≤ (Real.sqrt (n : ℝ) / C₁) *
          (((1 + c) / (1 - c)) ^ 2 * cBar ^ k * weightedInfNorm xStar (z 0 - xStar)) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
    _ ≤ (Real.sqrt (n : ℝ) / C₁) *
          (((1 + c) / (1 - c)) ^ 2 * cBar ^ k *
            (C₂ * ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z 0 - xStar)‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hright (by positivity)
    _ = K * ((1 + c) / (1 - c)) ^ 2 * cBar ^ k *
          ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (z 0 - xStar)‖ := by
        dsimp only [K]; ring

end MainConvergence

end Papers.arxiv_2211_10857
