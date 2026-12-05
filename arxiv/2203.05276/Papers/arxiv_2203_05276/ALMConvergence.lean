module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v1), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05276.Defs
public import Papers.arxiv_2203_05276.Preliminaries
public import Papers.arxiv_2203_05276.Stationarity

/-!
# Convergence Theory and Finite Termination of the Safeguarded Augmented Lagrangian Method

Convergence analysis for the safeguarded augmented Lagrangian method (Algorithm 1) applied to the
constrained composite optimization problem `(P)` from Section 3.1 and Section 3.3 of
De Marchi–Jia–Kanzow–Mehlitz (`arXiv:2203.05276v1`), proved entirely under standard Lean axioms
on general complete real Hilbert spaces (without requiring finite dimensionality).

## Main declarations

- **Feasibility of accumulation points (Proposition 3.3)**:
  `tendsto_norm_c_sub_s_zero_of_mu_bddBelow`, `prop_alm_bounded_case1`,
  `prop_alm_bounded_case1_feasible`, `prop_alm_bounded_case2`.
- **AM-stationarity and M-stationarity (Theorem 3.4 & Corollary 3.6)**:
  `thm_AMstationary`, `cor_alm_Mstationary_of_AMRegular`.
- **Feasibility and constraint-violation stationarity (Proposition 3.7)**:
  `feasProblemObj`, `feasProblemSet`, `constraintViolObj`, `constraintViolSet`,
  `isMStationary_feasProblem_iff`, `isMStationary_constraintViol_iff`,
  `prop_feasP`, `prop_feasP_locallyLipschitz`.
- **Convex constraint strengthening (Corollary 3.8)**:
  `cor_feasP_convex`, `cor_feasP_convex_locallyLipschitz`.
- **Finite termination criteria (Section 3.3)**:
  `alm_frequently_termination`, `alm_finite_termination`.

## Source correspondence

Anchored to `arXiv:2203.05276v1`:

- `lem:ALM:bounded` (`TeX/Text/ALM/Convergence.tex:28-107`):
  `tendsto_norm_c_sub_s_zero_of_mu_bddBelow`, `prop_alm_bounded_case1`,
  `prop_alm_bounded_case1_feasible`, `prop_alm_bounded_case2`.
- `thm:AMstationary` (`TeX/Text/ALM/Convergence.tex:113-148`): `thm_AMstationary`.
- Corollary 3.6 (`TeX/Text/ALM/Convergence.tex:220-228`): `cor_alm_Mstationary_of_AMRegular`.
- `lem:feasP`, `eq:feasP`, `eq:constraint_violation` (`TeX/Text/ALM/Convergence.tex:246-350`):
  `feasProblemObj`, `feasProblemSet`, `constraintViolObj`, `constraintViolSet`,
  `isMStationary_feasProblem_iff`, `isMStationary_constraintViol_iff`,
  `prop_feasP`, `prop_feasP_locallyLipschitz`.
- Corollary 3.8 (`TeX/Text/ALM/Convergence.tex:354-381`):
  `cor_feasP_convex`, `cor_feasP_convex_locallyLipschitz`.
- Finite termination (`TeX/Text/ALM/Termination.tex:6-16`):
  `alm_frequently_termination`, `alm_finite_termination`.

## Formalization Notes

In `lem:ALM:bounded` Case 1 (`TeX/Text/ALM/Convergence.tex:28-57`), boundedness of `{μ_k}` away
from zero yields `c(x*) ∈ D` and `s^k →_K c(x*)` (`prop_alm_bounded_case1`), while full
feasibility (`x* ∈ dom g`) requires the additional domain hypothesis recorded in
`prop_alm_bounded_case1_feasible`. In Case 2 (`prop_alm_bounded_case2`), the upper bound on
`L^S_{μ_k}` implies `x* ∈ dom g` automatically without any extra hypothesis. See
`README.md#formalization-notes`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2203_05276

/-! ### Private Sequence, Hilbert-Product, and Smooth Stationarity Helpers -/

section PrivateHelpers

private lemma tendsto_mu_zero_of_not_bddBelow {μ : ℕ → ℝ}
    (hμ_anti : Antitone μ) (hμ_pos : ∀ k, 0 < μ k)
    (hnot : ¬ ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ μ k) :
    Tendsto μ atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ N : ℕ, μ N < ε / 2 := by
    by_contra hno
    push Not at hno
    exact hnot ⟨ε / 2, half_pos hε, hno⟩
  rcases hex with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hμ_pos k)]
  exact (hμ_anti hk).trans_lt (hN.trans (half_lt_self hε))

private lemma exists_norm_bound_of_isBounded {Y : Type*} [SeminormedAddCommGroup Y]
    {Yset : Set Y} {yHat : ℕ → Y}
    (hY_bdd : Bornology.IsBounded Yset) (hyHat : ∀ k, yHat k ∈ Yset) :
    ∃ M ≥ (0 : ℝ), ∀ k, ‖yHat k‖ ≤ M := by
  rcases hY_bdd.subset_closedBall (0 : Y) with ⟨R, hR⟩
  refine ⟨max R 0, le_max_right R 0, fun k ↦ ?_⟩
  have hk : dist (yHat k) 0 ≤ R := Metric.mem_closedBall.mp (hR (hyHat k))
  rw [dist_zero_right] at hk
  exact hk.trans (le_max_left R 0)

private lemma norm_withLp_fst_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (v : WithLp 2 (X × Y)) : ‖v.fst‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖v.snd‖]

private lemma norm_withLp_snd_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (v : WithLp 2 (X × Y)) : ‖v.snd‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖v.fst‖]

private lemma tendsto_smul_zero_of_norm_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ → ℝ} {u : ℕ → E} {M : ℝ}
    (ht_pos : ∀ k, 0 ≤ t k) (ht_zero : Tendsto t atTop (𝓝 0))
    (hu_bdd : ∀ k, ‖u k‖ ≤ M) :
    Tendsto (fun k ↦ t k • u k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [zero_mul] using ht_zero.mul_const M)
  rw [norm_smul, Real.norm_of_nonneg (ht_pos k)]
  exact mul_le_mul_of_nonneg_left (hu_bdd k) (ht_pos k)

private lemma exists_subdiff_alm_iterates {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hD_cl : IsClosed D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε) :
    ∃ (ξ : ℕ → X) (ν : ℕ → Y),
      (∀ k, ‖ξ k‖ ≤ ε k) ∧
      (∀ k, ‖ν k‖ ≤ ε k) ∧
      (∀ k, ξ k - (fderiv ℝ c (x k)).adjoint (y k) ∈
        innerLimitingSubdiff (compositeObj f g) (x k)) ∧
      (∀ k, ν k + y k ∈ innerLimitingNormalCone D (s k)) := by
  rcases isALMIterateSeq_iff.mp hALM with
    ⟨_, _, _, _, _, _, hμ_pos, _, _, _, heps, hy_eq, _, _⟩
  choose v hv_mem hv_norm using fun k ↦ isEpsStationary_iff.mp (heps k)
  have hsub : ∀ k, (v k).fst - (μ k)⁻¹ • (fderiv ℝ c (x k)).adjoint (c (x k) + μ k • yHat k - s k) ∈
        innerLimitingSubdiff (compositeObj f g) (x k) ∧
      (v k).snd + (μ k)⁻¹ • (c (x k) + μ k • yHat k - s k) ∈ innerLimitingNormalCone D (s k) :=
    fun k ↦ (mem_innerLimitingSubdiff_augLagSlack_iff hf hc hD_cl (hμ_pos k).ne').mp (hv_mem k)
  have hy_rearr : ∀ k, (μ k)⁻¹ • (c (x k) + μ k • yHat k - s k) = y k := fun k ↦ by
    have hsum : c (x k) + μ k • yHat k - s k = μ k • yHat k + (c (x k) - s k) := by abel
    rw [hsum, smul_add, inv_smul_smul₀ (hμ_pos k).ne', hy_eq k]
  refine ⟨fun k ↦ (v k).fst, fun k ↦ (v k).snd,
    fun k ↦ (norm_withLp_fst_le (v k)).trans (hv_norm k),
    fun k ↦ (norm_withLp_snd_le (v k)).trans (hv_norm k),
    fun k ↦ by simpa only [← map_smul, hy_rearr k] using (hsub k).1,
    fun k ↦ by simpa only [hy_rearr k] using (hsub k).2⟩

private lemma isMStationary_smooth_id_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {S : Set H} {z g' : H}
    (hF_c1 : ContDiffAt ℝ 1 F z) (hgrad : HasGradientAt F g' z) :
    IsMStationary F (fun _ ↦ (0 : EReal)) id S z ↔
      z ∈ S ∧ -g' ∈ innerLimitingNormalCone S z := by
  have hcomp : compositeObj F (fun _ ↦ (0 : EReal)) = fun w ↦ (F w : EReal) := by
    ext w; simp only [compositeObj_apply, add_zero]
  have hfderiv_F : fderiv ℝ F z = innerSL ℝ g' := by
    rw [hgrad.hasFDerivAt.fderiv]; ext v; rfl
  have hfderiv_id : (fderiv ℝ (id : H → H) z).adjoint = ContinuousLinearMap.id ℝ H := by
    rw [fderiv_id, ContinuousLinearMap.adjoint_id]
  rw [isMStationary_iff, isFeasible_iff]
  have hz_dom : z ∈ effDomain (fun _ : H ↦ (0 : EReal)) := by
    rw [mem_effDomain_iff]; exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩
  simp only [hz_dom, true_and, id_eq, hcomp, hfderiv_id, ContinuousLinearMap.id_apply]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨y, hsub, hnorm⟩
    rw [mem_innerLimitingSubdiff_iff, limitingSubdiff_coe_eq_singleton_of_contDiffAt hF_c1,
      Set.mem_singleton_iff, hfderiv_F] at hsub
    have hy_eq : -y = g' := by
      refine ext_inner_right ℝ fun v ↦ ?_
      simpa only [innerSL_apply_apply] using DFunLike.congr_fun hsub v
    have hy : y = -g' := neg_eq_iff_eq_neg.mp hy_eq
    rwa [hy] at hnorm
  · intro hnorm
    refine ⟨-g', ?_, hnorm⟩
    rw [neg_neg, mem_innerLimitingSubdiff_iff,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt hF_c1, Set.mem_singleton_iff, hfderiv_F]

private def feasProblemProj (X Y : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    WithLp 2 (WithLp 2 (X × ℝ) × Y) →L[ℝ] WithLp 2 (X × Y) :=
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × ℝ)) Y).toContinuousLinearMap
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).toContinuousLinearMap
  let eOut := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap
  let pX : WithLp 2 (WithLp 2 (X × ℝ) × Y) →L[ℝ] X :=
    ((ContinuousLinearMap.fst ℝ X ℝ).comp e2).comp ((ContinuousLinearMap.fst ℝ _ Y).comp e1)
  let pY : WithLp 2 (WithLp 2 (X × ℝ) × Y) →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ _ Y).comp e1
  eOut.comp (pX.prod pY)

end PrivateHelpers

/-! ### Proposition 3.3: Feasibility of Accumulation Points -/

section Proposition33

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- If an augmented Lagrangian iterate sequence has penalty parameters `{μ_k}` bounded away from
zero, then the primal residual `‖c(x^k) - s^k‖` converges to `0`. -/
theorem tendsto_norm_c_sub_s_zero_of_mu_bddBelow
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hμ_bdd : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ μ k) :
    Tendsto (fun k ↦ ‖c (x k) - s k‖) atTop (𝓝 0) := by
  have hμ_anti : Antitone μ := hALM.antitone_mu
  rcases isALMIterateSeq_iff.mp hALM with
    ⟨_, hθ, hκ, _, _, hμ0, _, _, _, _, _, _, _, hupd⟩
  rcases hμ_bdd with ⟨μ_min, hμ_min_pos, hμ_min_le⟩
  have hev_dec : ∃ N : ℕ, ∀ k ≥ N, ‖c (x (k + 1)) - s (k + 1)‖ ≤ θ * ‖c (x k) - s k‖ := by
    by_contra hno
    push Not at hno
    have hstep : ∀ n : ℕ, ∃ k ≥ n, ¬ ‖c (x (k + 1)) - s (k + 1)‖ ≤ θ * ‖c (x k) - s k‖ :=
      fun n ↦ by
        rcases hno n with ⟨k, hk, hgt⟩
        exact ⟨k, hk, not_le.mpr hgt⟩
    choose nxt hnxt_ge hnxt_not using hstep
    let m : ℕ → ℕ := Nat.rec (nxt 0) (fun _ prev ↦ nxt (prev + 1))
    have hm_not : ∀ j, ¬ ‖c (x (m j + 1)) - s (m j + 1)‖ ≤ θ * ‖c (x (m j)) - s (m j)‖ := by
      intro j
      cases j with
      | zero => exact hnxt_not 0
      | succ j' => exact hnxt_not (m j' + 1)
    have hm_step : ∀ j, m j + 1 ≤ m (j + 1) := fun j ↦ hnxt_ge (m j + 1)
    have hμ_pow : ∀ j, μ (m j + 2) ≤ κ ^ (j + 1) * μ₀ := by
      intro j
      induction j with
      | zero =>
        have h0 := hupd (m 0)
        simp only [hm_not 0, ↓reduceIte] at h0
        have hle : μ (m 0 + 1) ≤ μ₀ := hμ0 ▸ hμ_anti (Nat.zero_le _)
        calc μ (m 0 + 2) ≤ κ * μ (m 0 + 1) := h0
          _ ≤ κ * μ₀ := mul_le_mul_of_nonneg_left hle hκ.1.le
          _ = κ ^ 1 * μ₀ := by rw [pow_one]
      | succ j' ih =>
        have hjj := hupd (m (j' + 1))
        simp only [hm_not (j' + 1), ↓reduceIte] at hjj
        have hanti : μ (m (j' + 1) + 1) ≤ μ (m j' + 2) :=
          hμ_anti (Nat.add_le_add_right (hm_step j') 1)
        calc μ (m (j' + 1) + 2) ≤ κ * μ (m (j' + 1) + 1) := hjj
          _ ≤ κ * μ (m j' + 2) := mul_le_mul_of_nonneg_left hanti hκ.1.le
          _ ≤ κ * (κ ^ (j' + 1) * μ₀) := mul_le_mul_of_nonneg_left ih hκ.1.le
          _ = κ ^ (j' + 2) * μ₀ := by rw [pow_succ']; ring
    have hpow_zero : Tendsto (fun j : ℕ ↦ κ ^ (j + 1) * μ₀) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ κ ^ (j + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hκ.1.le hκ.2).comp (tendsto_add_atTop_nat 1)
      simpa only [zero_mul] using h1.mul_const μ₀
    rcases (hpow_zero.eventually (gt_mem_nhds hμ_min_pos)).exists with ⟨j, hj⟩
    exact not_lt_of_ge ((hμ_min_le (m j + 2)).trans (hμ_pow j)) hj
  rcases hev_dec with ⟨N, hN⟩
  have hgeom : ∀ n : ℕ, ‖c (x (n + N)) - s (n + N)‖ ≤ θ ^ n * ‖c (x N) - s N‖ := by
    intro n
    induction n with
    | zero => simp only [zero_add, pow_zero, one_mul, le_rfl]
    | succ n' ih =>
      have hstep : ‖c (x (n' + N + 1)) - s (n' + N + 1)‖ ≤
          θ * ‖c (x (n' + N)) - s (n' + N)‖ := hN (n' + N) (Nat.le_add_left N n')
      have hidx : n' + 1 + N = n' + N + 1 := by omega
      rw [hidx]
      calc ‖c (x (n' + N + 1)) - s (n' + N + 1)‖
          ≤ θ * ‖c (x (n' + N)) - s (n' + N)‖ := hstep
        _ ≤ θ * (θ ^ n' * ‖c (x N) - s N‖) := mul_le_mul_of_nonneg_left ih hθ.1.le
        _ = θ ^ (n' + 1) * ‖c (x N) - s N‖ := by rw [pow_succ']; ring
  have hshift : Tendsto (fun n ↦ ‖c (x (n + N)) - s (n + N)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hgeom <| by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const ‖c (x N) - s N‖
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- When `{μ_k}` is bounded away from zero, any accumulation point `x*` of `{x^k}` along a
subsequence `φ` satisfies `c(x*) ∈ D` and `s^(φ j) → c(x*)`. -/
theorem prop_alm_bounded_case1
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X}
    (hD_cl : IsClosed D) (hc : ContinuousAt c xStar)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hμ_bdd : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ μ k)
    (hφ : StrictMono φ) (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    c xStar ∈ D ∧ Tendsto (s ∘ φ) atTop (𝓝 (c xStar)) := by
  have hsD : ∀ k, s k ∈ D := (isALMIterateSeq_iff.mp hALM).2.2.2.2.2.2.2.2.2.1
  have hdiff_norm : Tendsto (fun j ↦ ‖c (x (φ j)) - s (φ j)‖) atTop (𝓝 0) :=
    (tendsto_norm_c_sub_s_zero_of_mu_bddBelow hALM hμ_bdd).comp hφ.tendsto_atTop
  have hdiff_zero : Tendsto (fun j ↦ c (x (φ j)) - s (φ j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm
  have hcx_lim : Tendsto (fun j ↦ c (x (φ j))) atTop (𝓝 (c xStar)) := hc.tendsto.comp hx_lim
  have hs_lim : Tendsto (s ∘ φ) atTop (𝓝 (c xStar)) := by
    have hsub : Tendsto (fun j ↦ c (x (φ j)) - (c (x (φ j)) - s (φ j))) atTop (𝓝 (c xStar - 0)) :=
      hcx_lim.sub hdiff_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun j ↦ sub_sub_cancel (c (x (φ j))) (s (φ j))
  exact ⟨hD_cl.mem_of_tendsto hs_lim (Eventually.of_forall fun j ↦ hsD (φ j)), hs_lim⟩

/-- Under the hypotheses of `prop_alm_bounded_case1` together with the domain condition
`x* ∈ effDomain g`, the limit point `x*` is feasible for `(P)` and `(x*, c(x*))` is a feasible
accumulation point of `{(x^k, s^k)}` for the slack reformulation `(P_S)`. -/
theorem prop_alm_bounded_case1_feasible
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X}
    (hD_cl : IsClosed D) (hc : ContinuousAt c xStar)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hμ_bdd : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ μ k)
    (hφ : StrictMono φ) (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hx_dom : xStar ∈ effDomain g) :
    IsFeasible f g c D xStar ∧
      IsFeasible (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D)
        (WithLp.toLp 2 (xStar, c xStar)) ∧
      Tendsto (fun j ↦ WithLp.toLp 2 (x (φ j), s (φ j))) atTop
        (𝓝 (WithLp.toLp 2 (xStar, c xStar))) := by
  rcases prop_alm_bounded_case1 hD_cl hc hALM hμ_bdd hφ hx_lim with ⟨hcD, hs_lim⟩
  have hfeas : IsFeasible f g c D xStar := isFeasible_iff.mpr ⟨hx_dom, hcD⟩
  have hcont_toLp : Continuous (fun p : X × Y ↦ WithLp.toLp 2 p) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous
  exact ⟨hfeas, isFeasible_slack_iff.mpr ⟨hfeas, rfl⟩,
    (hcont_toLp.tendsto (xStar, c xStar)).comp (hx_lim.prodMk_nhds hs_lim)⟩

/-- If the augmented Lagrangian values `L^S_{μ_k}(x^k, s^k, ŷ^k)` are bounded above by some
`B ∈ ℝ` for all `k`, then every accumulation point `x*` of `{x^k}` automatically satisfies
`x* ∈ effDomain g` and is feasible for `(P)`, and `(x*, c(x*))` is a feasible accumulation point
of `{(x^k, s^k)}` for the slack reformulation `(P_S)`. -/
theorem prop_alm_bounded_case2
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X}
    (hf : ContinuousAt f xStar) (hc : ContinuousAt c xStar)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hD_cl : IsClosed D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hB : ∃ B : ℝ, ∀ k,
      augLagSlack f g c D (μ k) (yHat k) (WithLp.toLp 2 (x k, s k)) ≤ (B : EReal))
    (hφ : StrictMono φ) (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    IsFeasible f g c D xStar ∧
      IsFeasible (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D)
        (WithLp.toLp 2 (xStar, c xStar)) ∧
      Tendsto (fun j ↦ WithLp.toLp 2 (x (φ j), s (φ j))) atTop
        (𝓝 (WithLp.toLp 2 (xStar, c xStar))) := by
  have hμ_anti : Antitone μ := hALM.antitone_mu
  rcases isALMIterateSeq_iff.mp hALM with
    ⟨hμ₀_pos, _, _, _, hY_bdd, hμ0, hμ_pos, hyHat_mem, _, hsD, _, _, _, _⟩
  rcases hB with ⟨B, hB⟩
  rcases exists_norm_bound_of_isBounded hY_bdd hyHat_mem with ⟨M, hM_nn, hM_le⟩
  have hμ_le_μ₀ : ∀ k, μ k ≤ μ₀ := fun k ↦ hμ0 ▸ hμ_anti (Nat.zero_le k)
  have hg_fin : ∀ k, g (x k) ≠ ⊥ ∧ g (x k) ≠ ⊤ := fun k ↦ by
    refine ⟨hg_prop.1 (x k), fun htop ↦ ?_⟩
    have hle := hB k
    rw [augLagSlack_eq_compositeObj f g c D (hμ_pos k).ne' (yHat k),
      augLagSlackNonsmooth_apply] at hle
    change (augLagSlackSmooth f c (μ k) (yHat k) (WithLp.toLp 2 (x k, s k)) : EReal) +
        (g (x k) + charIndicator D (s k)) ≤ (B : EReal) at hle
    rw [htop, charIndicator_of_mem (hsD k), add_zero,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle
    exact EReal.coe_ne_top B (top_le_iff.mp hle)
  have hineq_real : ∀ k,
      f (x k) + (g (x k)).toReal + (1 / (2 * μ k)) * ‖c (x k) + μ k • yHat k - s k‖ ^ 2 -
        (μ k / 2) * ‖yHat k‖ ^ 2 ≤ B := fun k ↦ by
    have hle := hB k
    rw [augLagSlack_eq_compositeObj f g c D (hμ_pos k).ne' (yHat k),
      augLagSlackSmooth_apply, augLagSlackNonsmooth_apply] at hle
    change ((f (x k) + (1 / (2 * μ k)) * ‖c (x k) + μ k • yHat k - s k‖ ^ 2 -
        (μ k / 2) * ‖yHat k‖ ^ 2 : ℝ) : EReal) + (g (x k) + charIndicator D (s k)) ≤
        (B : EReal) at hle
    rw [charIndicator_of_mem (hsD k), add_zero,
      ← EReal.coe_toReal (hg_fin k).2 (hg_fin k).1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  have hq_upper : ∀ k, f (x k) + (g (x k)).toReal ≤ B + (μ₀ / 2) * M ^ 2 := fun k ↦ by
    have hpen_nn : 0 ≤ (1 / (2 * μ k)) * ‖c (x k) + μ k • yHat k - s k‖ ^ 2 := by
      have hμk := hμ_pos k; positivity
    have hnorm_sq : ‖yHat k‖ ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (yHat k)]) (hM_le k)
    have hy_term : (μ k / 2) * ‖yHat k‖ ^ 2 ≤ (μ₀ / 2) * M ^ 2 := by
      calc (μ k / 2) * ‖yHat k‖ ^ 2 ≤ (μ k / 2) * M ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm_sq (by linarith [hμ_pos k])
        _ ≤ (μ₀ / 2) * M ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [hμ_le_μ₀ k]) (sq_nonneg M)
    linarith [hineq_real k]
  have hf_lim : Tendsto (fun j ↦ f (x (φ j))) atTop (𝓝 (f xStar)) := hf.tendsto.comp hx_lim
  have hx_dom : xStar ∈ effDomain g := by
    rw [mem_effDomain_iff]
    refine ⟨hg_prop.1 xStar, fun htop ↦ ?_⟩
    set C : ℝ := B + (μ₀ / 2) * M ^ 2 - f xStar + 1
    have hg_gt : ∀ᶠ j in atTop, (C : EReal) < g (x (φ j)) :=
      hx_lim.eventually (hg_lsc xStar (C : EReal) (by
        change (C : EReal) < g xStar
        rw [htop]; exact EReal.coe_lt_top C))
    have hf_gt : ∀ᶠ j in atTop, f xStar - 1 < f (x (φ j)) :=
      hf_lim.eventually (Ioi_mem_nhds (by linarith))
    rcases (hg_gt.and hf_gt).exists with ⟨j, hjg, hjf⟩
    rw [← EReal.coe_toReal (hg_fin (φ j)).2 (hg_fin (φ j)).1, EReal.coe_lt_coe_iff] at hjg
    dsimp only [C] at hjg
    linarith [hq_upper (φ j)]
  by_cases hμ_bdd : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ μ k
  · exact prop_alm_bounded_case1_feasible hD_cl hc hALM hμ_bdd hφ hx_lim hx_dom
  · have hμ_zero : Tendsto μ atTop (𝓝 0) :=
      tendsto_mu_zero_of_not_bddBelow hμ_anti hμ_pos hμ_bdd
    have hμ_sub : Tendsto (μ ∘ φ) atTop (𝓝 0) := hμ_zero.comp hφ.tendsto_atTop
    have hg_lower : ∀ᶠ j in atTop, (g xStar).toReal - 1 < (g (x (φ j))).toReal := by
      rcases mem_effDomain_iff.mp hx_dom with ⟨hx_bot, hx_top⟩
      have hlt : (((g xStar).toReal - 1 : ℝ) : EReal) < g xStar := by
        conv_rhs => rw [← EReal.coe_toReal hx_top hx_bot]
        rw [EReal.coe_lt_coe_iff]; linarith
      filter_upwards [hx_lim.eventually (hg_lsc xStar _ hlt)] with j hj
      change (((g xStar).toReal - 1 : ℝ) : EReal) < g (x (φ j)) at hj
      rw [← EReal.coe_toReal (hg_fin (φ j)).2 (hg_fin (φ j)).1, EReal.coe_lt_coe_iff] at hj
      exact hj
    have hf_lower : ∀ᶠ j in atTop, f xStar - 1 < f (x (φ j)) :=
      hf_lim.eventually (Ioi_mem_nhds (by linarith))
    set L : ℝ := f xStar + (g xStar).toReal - 2
    have hres_sq_le : ∀ᶠ j in atTop,
        ‖c (x (φ j)) + μ (φ j) • yHat (φ j) - s (φ j)‖ ^ 2 ≤
          2 * μ (φ j) * (B - L) + (μ (φ j) * M) ^ 2 := by
      filter_upwards [hg_lower, hf_lower] with j hjg hjf
      have hμj : 0 < μ (φ j) := hμ_pos (φ j)
      have hbase := hineq_real (φ j)
      have hmul : 2 * μ (φ j) * (f (x (φ j)) + (g (x (φ j))).toReal +
          (1 / (2 * μ (φ j))) * ‖c (x (φ j)) + μ (φ j) • yHat (φ j) - s (φ j)‖ ^ 2 -
          (μ (φ j) / 2) * ‖yHat (φ j)‖ ^ 2) ≤ 2 * μ (φ j) * B :=
        mul_le_mul_of_nonneg_left hbase (by linarith)
      have hcancel : 2 * μ (φ j) * ((1 / (2 * μ (φ j))) *
          ‖c (x (φ j)) + μ (φ j) • yHat (φ j) - s (φ j)‖ ^ 2) =
          ‖c (x (φ j)) + μ (φ j) • yHat (φ j) - s (φ j)‖ ^ 2 := by
        field_simp [hμj.ne']
      have hsq_eq : 2 * μ (φ j) * ((μ (φ j) / 2) * ‖yHat (φ j)‖ ^ 2) =
          (μ (φ j) * ‖yHat (φ j)‖) ^ 2 := by ring
      have hnorm_le : (μ (φ j) * ‖yHat (φ j)‖) ^ 2 ≤ (μ (φ j) * M) ^ 2 :=
        sq_le_sq' (by nlinarith [norm_nonneg (yHat (φ j)), hM_nn])
          (mul_le_mul_of_nonneg_left (hM_le (φ j)) hμj.le)
      have hBL : B - (f (x (φ j)) + (g (x (φ j))).toReal) ≤ B - L := by dsimp only [L]; linarith
      have hBL_mul : 2 * μ (φ j) * (B - (f (x (φ j)) + (g (x (φ j))).toReal)) ≤
          2 * μ (φ j) * (B - L) := mul_le_mul_of_nonneg_left hBL (by linarith)
      linarith
    have hrhs_zero : Tendsto (fun j ↦ 2 * μ (φ j) * (B - L) + (μ (φ j) * M) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ 2 * μ (φ j) * (B - L)) atTop (𝓝 (2 * 0 * (B - L))) :=
        (hμ_sub.const_mul 2).mul_const (B - L)
      have h2 : Tendsto (fun j ↦ (μ (φ j) * M) ^ 2) atTop (𝓝 ((0 * M) ^ 2)) :=
        (hμ_sub.mul_const M).pow 2
      simpa only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] using h1.add h2
    have hres_sq_zero :
        Tendsto (fun j ↦ ‖c (x (φ j)) + μ (φ j) • yHat (φ j) - s (φ j)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hres_sq_le hrhs_zero
    have hres_zero :
        Tendsto (fun j ↦ c (x (φ j)) + μ (φ j) • yHat (φ j) - s (φ j)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hres_sq_zero
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
    have hμy_zero : Tendsto (fun j ↦ μ (φ j) • yHat (φ j)) atTop (𝓝 0) :=
      tendsto_smul_zero_of_norm_bdd (fun j ↦ (hμ_pos (φ j)).le) hμ_sub (fun j ↦ hM_le (φ j))
    have hcx_lim : Tendsto (fun j ↦ c (x (φ j))) atTop (𝓝 (c xStar)) := hc.tendsto.comp hx_lim
    have hs_lim : Tendsto (s ∘ φ) atTop (𝓝 (c xStar)) := by
      have hcomb := (hcx_lim.add hμy_zero).sub hres_zero
      rw [add_zero, sub_zero] at hcomb
      exact hcomb.congr fun j ↦ sub_sub_cancel (c (x (φ j)) + μ (φ j) • yHat (φ j)) (s (φ j))
    have hcD : c xStar ∈ D := hD_cl.mem_of_tendsto hs_lim (Eventually.of_forall fun j ↦ hsD (φ j))
    have hfeas : IsFeasible f g c D xStar := isFeasible_iff.mpr ⟨hx_dom, hcD⟩
    have hcont_toLp : Continuous (fun p : X × Y ↦ WithLp.toLp 2 p) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous
    exact ⟨hfeas, isFeasible_slack_iff.mpr ⟨hfeas, rfl⟩,
      (hcont_toLp.tendsto (xStar, c xStar)).comp (hx_lim.prodMk_nhds hs_lim)⟩

end Proposition33

/-! ### Theorem 3.4 & Corollary 3.6: AM-Stationarity and M-Stationarity -/

section Theorem34AndCorollary36

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- For an augmented Lagrangian iterate sequence with `ε_k → 0`, if `(x*, c(x*))` is a feasible
accumulation point along a subsequence `φ` with `q`-attentive convergence `x^(φ j) →_q x*` and
`s^(φ j) → c(x*)`, then `x*` is AM-stationary for `(P)`. -/
theorem thm_AMstationary
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hD_cl : IsClosed D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (hfeas : IsFeasible f g c D xStar)
    (hφ : StrictMono φ)
    (hx_att : AttentiveTendsto (compositeObj f g) (x ∘ φ) xStar)
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 (c xStar))) :
    IsAMStationary f g c D xStar := by
  rcases exists_subdiff_alm_iterates hf hc hD_cl hALM with ⟨ξ, ν, hξ_le, hν_le, hsub, hnorm⟩
  have hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar) := (attentiveTendsto_iff.mp hx_att).2.1
  have hε_sub : Tendsto (ε ∘ φ) atTop (𝓝 0) := hε_zero.comp hφ.tendsto_atTop
  have hξ_zero : Tendsto (ξ ∘ φ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hξ_le (φ j)) hε_sub
  have hν_zero : Tendsto (ν ∘ φ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hν_le (φ j)) hε_sub
  have hadj_cont : Continuous (fun z : X ↦ (fderiv ℝ c z).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := Y)).continuous.comp
      (hc.continuous_fderiv one_ne_zero)
  have hadj_lim : Tendsto (fun j ↦ (fderiv ℝ c (x (φ j))).adjoint) atTop
      (𝓝 (fderiv ℝ c xStar).adjoint) := (hadj_cont.tendsto xStar).comp hx_lim
  have hadj_ν_zero : Tendsto (fun j ↦ (fderiv ℝ c (x (φ j))).adjoint (ν (φ j))) atTop (𝓝 0) := by
    have h := (isBoundedBilinearMap_apply.continuous.tendsto
      ((fderiv ℝ c xStar).adjoint, (0 : Y))).comp (hadj_lim.prodMk_nhds hν_zero)
    simpa only [Function.comp_def, map_zero] using h
  rw [isAMStationary_iff]
  refine ⟨hfeas, x ∘ φ,
    fun j ↦ (fderiv ℝ c (x (φ j))).adjoint (ν (φ j)) + ξ (φ j),
    fun j ↦ y (φ j) + ν (φ j),
    fun j ↦ s (φ j) - c (x (φ j)),
    hx_att,
    by simpa only [Function.comp_apply, add_zero] using hadj_ν_zero.add hξ_zero,
    by simpa only [Function.comp_def, sub_self] using hs_lim.sub ((hc.continuous.tendsto xStar).comp
      hx_lim),
    fun j ↦ ⟨?_, ?_⟩⟩
  · dsimp only [Function.comp_apply]
    have hrearr :
        -((fderiv ℝ c (x (φ j))).adjoint (y (φ j) + ν (φ j))) +
          ((fderiv ℝ c (x (φ j))).adjoint (ν (φ j)) + ξ (φ j)) =
        ξ (φ j) - (fderiv ℝ c (x (φ j))).adjoint (y (φ j)) := by
      rw [map_add]; abel
    rw [hrearr]; exact hsub (φ j)
  · dsimp only [Function.comp_apply]
    have harg : c (x (φ j)) + (s (φ j) - c (x (φ j))) = s (φ j) := add_sub_cancel _ _
    have hval : y (φ j) + ν (φ j) = ν (φ j) + y (φ j) := add_comm _ _
    rw [harg, hval]
    exact hnorm (φ j)

/-- Under the hypotheses of `thm_AMstationary`, if in addition `x*` is AM-regular for `(P)`, then
`x*` is M-stationary for `(P)`. -/
theorem cor_alm_Mstationary_of_AMRegular
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hD_cl : IsClosed D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (hfeas : IsFeasible f g c D xStar)
    (hφ : StrictMono φ)
    (hx_att : AttentiveTendsto (compositeObj f g) (x ∘ φ) xStar)
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 (c xStar)))
    (hreg : IsAMRegular f g c D xStar) :
    IsMStationary f g c D xStar :=
  isMStationary_of_isAMRegular_of_isAMStationary hf hreg
    (thm_AMstationary hf hc hD_cl hALM hε_zero hfeas hφ hx_att hs_lim)

end Theorem34AndCorollary36

/-! ### Proposition 3.7 & Corollary 3.8: Feasibility and Constraint-Violation Stationarity -/

section FeasibilityProblemDefs

variable {X Y : Type*}

/-- Objective `(x, α, s) ↦ (1/2) ‖c(x) - s‖²` of the feasibility problem (`eq:feasP`). -/
noncomputable def feasProblemObj [SeminormedAddCommGroup Y] (c : X → Y)
    (p : WithLp 2 (WithLp 2 (X × ℝ) × Y)) : ℝ :=
  (1 / 2) * ‖c p.fst.fst - p.snd‖ ^ 2

/-- Definitional unfolding of `feasProblemObj`. -/
theorem feasProblemObj_def [SeminormedAddCommGroup Y] (c : X → Y) :
    feasProblemObj c =
      fun p : WithLp 2 (WithLp 2 (X × ℝ) × Y) ↦ (1 / 2) * ‖c p.fst.fst - p.snd‖ ^ 2 := by rfl

@[simp]
theorem feasProblemObj_apply [SeminormedAddCommGroup Y] (c : X → Y)
    (p : WithLp 2 (WithLp 2 (X × ℝ) × Y)) :
    feasProblemObj c p = (1 / 2) * ‖c p.fst.fst - p.snd‖ ^ 2 := by rfl

/-- Constraint set `epi q × D` of the feasibility problem (`eq:feasP`) in
`WithLp 2 (WithLp 2 (X × ℝ) × Y)`. -/
noncomputable def feasProblemSet (f : X → ℝ) (g : X → EReal) (D : Set Y) :
    Set (WithLp 2 (WithLp 2 (X × ℝ) × Y)) :=
  WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' epigraph (compositeObj f g)) ×ˢ D)

/-- Definitional unfolding of `feasProblemSet`. -/
theorem feasProblemSet_def (f : X → ℝ) (g : X → EReal) (D : Set Y) :
    feasProblemSet f g D =
      WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' epigraph (compositeObj f g)) ×ˢ D) := by rfl

@[simp]
theorem mem_feasProblemSet_iff {f : X → ℝ} {g : X → EReal} {D : Set Y}
    {p : WithLp 2 (WithLp 2 (X × ℝ) × Y)} :
    p ∈ feasProblemSet f g D ↔
      (f p.fst.fst : EReal) + g p.fst.fst ≤ (p.fst.snd : EReal) ∧ p.snd ∈ D := by
  rw [feasProblemSet_def, mem_preimage, mem_prod, mem_preimage, mem_epigraph_iff,
    compositeObj_apply]
  rfl

/-- Objective `(x, s) ↦ (1/2) ‖c(x) - s‖²` of the constraint-violation problem
(`eq:constraint_violation`). -/
noncomputable def constraintViolObj [SeminormedAddCommGroup Y] (c : X → Y)
    (p : WithLp 2 (X × Y)) : ℝ :=
  (1 / 2) * ‖c p.fst - p.snd‖ ^ 2

/-- Definitional unfolding of `constraintViolObj`. -/
theorem constraintViolObj_def [SeminormedAddCommGroup Y] (c : X → Y) :
    constraintViolObj c = fun p : WithLp 2 (X × Y) ↦ (1 / 2) * ‖c p.fst - p.snd‖ ^ 2 := by rfl

@[simp]
theorem constraintViolObj_apply [SeminormedAddCommGroup Y] (c : X → Y) (p : WithLp 2 (X × Y)) :
    constraintViolObj c p = (1 / 2) * ‖c p.fst - p.snd‖ ^ 2 := by rfl

/-- Constraint set `X × D` of the constraint-violation problem (`eq:constraint_violation`) in
`WithLp 2 (X × Y)`. -/
def constraintViolSet (D : Set Y) : Set (WithLp 2 (X × Y)) :=
  WithLp.ofLp ⁻¹' (Set.univ ×ˢ D)

/-- Definitional unfolding of `constraintViolSet`. -/
theorem constraintViolSet_def (D : Set Y) :
    (constraintViolSet D : Set (WithLp 2 (X × Y))) =
      WithLp.ofLp ⁻¹' ((Set.univ : Set X) ×ˢ D) := by rfl

@[simp]
theorem mem_constraintViolSet_iff {D : Set Y} {p : WithLp 2 (X × Y)} :
    p ∈ constraintViolSet D ↔ p.snd ∈ D := by
  rw [constraintViolSet_def, mem_preimage, mem_prod]
  exact and_iff_right trivial

end FeasibilityProblemDefs

section Proposition37AndCorollary38

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Y] in
private lemma constraintViolObj_eq_augLagSlackSmooth (c : X → Y) :
    constraintViolObj c = augLagSlackSmooth (fun _ : X ↦ (0 : ℝ)) c 1 (0 : Y) := by
  ext p
  rw [constraintViolObj_apply, augLagSlackSmooth_apply, smul_zero, add_zero, norm_zero]
  ring

private lemma hasGradientAt_constraintViolObj {c : X → Y} {p : WithLp 2 (X × Y)}
    (hc : DifferentiableAt ℝ c p.fst) :
    HasGradientAt (constraintViolObj c)
      (WithLp.toLp 2 ((fderiv ℝ c p.fst).adjoint (c p.fst - p.snd), -(c p.fst - p.snd))) p := by
  rw [constraintViolObj_eq_augLagSlackSmooth]
  have hgrad := hasGradientAt_augLagSlackSmooth (f := fun _ : X ↦ (0 : ℝ)) (c := c)
    one_ne_zero (0 : Y) (differentiableAt_const (0 : ℝ)) hc
  have hgf : gradient (fun _ : X ↦ (0 : ℝ)) p.fst = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr
      (by simpa only [map_zero] using hasFDerivAt_const (0 : ℝ) p.fst)).gradient
  simpa only [hgf, zero_add, inv_one, one_smul, smul_zero, add_zero] using hgrad

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma feasProblemObj_eq_comp (c : X → Y) :
    feasProblemObj c = constraintViolObj c ∘ feasProblemProj X Y := by
  ext p
  rw [feasProblemObj_apply, Function.comp_apply, constraintViolObj_apply]
  rfl

private lemma hasGradientAt_feasProblemObj {c : X → Y}
    {p : WithLp 2 (WithLp 2 (X × ℝ) × Y)} (hc : DifferentiableAt ℝ c p.fst.fst) :
    HasGradientAt (feasProblemObj c)
      (WithLp.toLp 2
        (WithLp.toLp 2 ((fderiv ℝ c p.fst.fst).adjoint (c p.fst.fst - p.snd), (0 : ℝ)),
          -(c p.fst.fst - p.snd))) p := by
  rw [hasGradientAt_iff_hasFDerivAt, feasProblemObj_eq_comp]
  have hcv := (hasGradientAt_constraintViolObj (p := feasProblemProj X Y p) hc).hasFDerivAt
  have hcomp := hcv.comp p (feasProblemProj X Y).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext q
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  change ⟪(fderiv ℝ c p.fst.fst).adjoint (c p.fst.fst - p.snd), q.fst.fst⟫ +
      ⟪-(c p.fst.fst - p.snd), q.snd⟫ =
    (⟪(fderiv ℝ c p.fst.fst).adjoint (c p.fst.fst - p.snd), q.fst.fst⟫ +
      ⟪(0 : ℝ), q.fst.snd⟫) + ⟪-(c p.fst.fst - p.snd), q.snd⟫
  rw [inner_zero_left, add_zero]

/-- M-stationarity characterization for the feasibility problem (`eq:feasP`) at
`(x*, q(x*), s*)`: equivalent to the paired limiting-normal inclusions into `epi q` and `D`. -/
theorem isMStationary_feasProblem_iff
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X} {sStar : Y}
    (hc : ContDiff ℝ 1 c) (hx_dom : xStar ∈ effDomain (compositeObj f g)) (hsD : sStar ∈ D) :
    IsMStationary (feasProblemObj c) (fun _ ↦ (0 : EReal)) id (feasProblemSet f g D)
        (WithLp.toLp 2 (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal), sStar)) ↔
      WithLp.toLp 2 (-((fderiv ℝ c xStar).adjoint (c xStar - sStar)), (0 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph (compositeObj f g))
          (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) ∧
      c xStar - sStar ∈ innerLimitingNormalCone D sStar := by
  have hcv_c1 : ContDiff ℝ 1 (constraintViolObj c) := by
    rw [constraintViolObj_eq_augLagSlackSmooth]
    exact contDiff_one_augLagSlackSmooth contDiff_const hc 1 0
  have hfp_c1 : ContDiff ℝ 1 (feasProblemObj c) := by
    rw [feasProblemObj_eq_comp]
    exact hcv_c1.comp (feasProblemProj X Y).contDiff
  have hgrad := hasGradientAt_feasProblemObj
    (p := WithLp.toLp 2 (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal), sStar))
    (hc.differentiable one_ne_zero xStar)
  rw [isMStationary_smooth_id_iff hfp_c1.contDiffAt hgrad]
  rcases mem_effDomain_iff.mp hx_dom with ⟨hx_bot, hx_top⟩
  have hz_mem : WithLp.toLp 2 (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal), sStar) ∈
      feasProblemSet f g D := by
    rw [mem_feasProblemSet_iff]
    refine ⟨?_, hsD⟩
    have hq_eq : (f xStar : EReal) + g xStar = ((compositeObj f g xStar).toReal : EReal) := by
      rw [← compositeObj_apply, EReal.coe_toReal hx_top hx_bot]
    exact hq_eq.le
  rw [and_iff_right hz_mem, feasProblemSet_def, mem_innerLimitingNormalCone_prodLp_iff]
  change (-(WithLp.toLp 2
      (WithLp.toLp 2 ((fderiv ℝ c xStar).adjoint (c xStar - sStar), (0 : ℝ)),
        -(c xStar - sStar)))).fst ∈
      innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph (compositeObj f g))
        (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) ∧
    (-(WithLp.toLp 2
      (WithLp.toLp 2 ((fderiv ℝ c xStar).adjoint (c xStar - sStar), (0 : ℝ)),
        -(c xStar - sStar)))).snd ∈ innerLimitingNormalCone D sStar ↔ _
  have hneg : -(WithLp.toLp 2
      (WithLp.toLp 2 ((fderiv ℝ c xStar).adjoint (c xStar - sStar), (0 : ℝ)),
        -(c xStar - sStar))) =
      WithLp.toLp 2
        (WithLp.toLp 2 (-((fderiv ℝ c xStar).adjoint (c xStar - sStar)), (0 : ℝ)),
          c xStar - sStar) :=
    WithLp.ofLp_injective 2 (Prod.ext
      (WithLp.ofLp_injective 2 (Prod.ext rfl neg_zero)) (neg_neg _))
  rw [hneg]; rfl

/-- M-stationarity characterization for the constraint-violation problem (`eq:constraint_violation`)
at `(x*, s*)`: equivalent to `∇c(x*)ᵀ (c(x*) - s*) = 0` and `c(x*) - s* ∈ N_D^{lim}(s*)`. -/
theorem isMStationary_constraintViol_iff
    {c : X → Y} {D : Set Y} {xStar : X} {sStar : Y}
    (hc : ContDiff ℝ 1 c) (hsD : sStar ∈ D) :
    IsMStationary (constraintViolObj c) (fun _ ↦ (0 : EReal)) id (constraintViolSet D)
        (WithLp.toLp 2 (xStar, sStar)) ↔
      (fderiv ℝ c xStar).adjoint (c xStar - sStar) = 0 ∧
      c xStar - sStar ∈ innerLimitingNormalCone D sStar := by
  have hcv_c1 : ContDiff ℝ 1 (constraintViolObj c) := by
    rw [constraintViolObj_eq_augLagSlackSmooth]
    exact contDiff_one_augLagSlackSmooth contDiff_const hc 1 0
  have hgrad := hasGradientAt_constraintViolObj
    (p := WithLp.toLp 2 (xStar, sStar)) (hc.differentiable one_ne_zero xStar)
  rw [isMStationary_smooth_id_iff hcv_c1.contDiffAt hgrad]
  have hz_mem : WithLp.toLp 2 (xStar, sStar) ∈ constraintViolSet D := by
    rw [mem_constraintViolSet_iff]; exact hsD
  rw [and_iff_right hz_mem, constraintViolSet_def, mem_innerLimitingNormalCone_prodLp_iff,
    innerLimitingNormalCone_univ, Set.mem_singleton_iff]
  change (-(WithLp.toLp 2
      ((fderiv ℝ c xStar).adjoint (c xStar - sStar), -(c xStar - sStar)))).fst = 0 ∧
    (-(WithLp.toLp 2
      ((fderiv ℝ c xStar).adjoint (c xStar - sStar), -(c xStar - sStar)))).snd ∈
      innerLimitingNormalCone D sStar ↔ _
  have hneg : -(WithLp.toLp 2
      ((fderiv ℝ c xStar).adjoint (c xStar - sStar), -(c xStar - sStar))) =
      WithLp.toLp 2 (-((fderiv ℝ c xStar).adjoint (c xStar - sStar)), c xStar - sStar) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg _))
  rw [hneg]
  change -((fderiv ℝ c xStar).adjoint (c xStar - sStar)) = 0 ∧
      c xStar - sStar ∈ innerLimitingNormalCone D sStar ↔ _
  rw [neg_eq_zero]

/-- For an augmented Lagrangian iterate sequence with bounded tolerances `{ε_k}`, any accumulation
point `(x*, s*)` along a subsequence `φ` with `x^(φ j) →_q x*` and `s^(φ j) → s*` satisfies
`s* ∈ D`, the limiting-normal inclusions into `epi q` and `D`, and M-stationarity of
`(x*, q(x*), s*)` for the feasibility problem (`eq:feasP`). -/
theorem prop_feasP
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X} {sStar : Y}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hD_cl : IsClosed D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_bdd : ∃ M : ℝ, ∀ k, ε k ≤ M)
    (hφ : StrictMono φ)
    (hx_att : AttentiveTendsto (compositeObj f g) (x ∘ φ) xStar)
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 sStar)) :
    sStar ∈ D ∧
      WithLp.toLp 2 (-((fderiv ℝ c xStar).adjoint (c xStar - sStar)), (0 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph (compositeObj f g))
          (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) ∧
      c xStar - sStar ∈ innerLimitingNormalCone D sStar ∧
      IsMStationary (feasProblemObj c) (fun _ ↦ (0 : EReal)) id (feasProblemSet f g D)
        (WithLp.toLp 2 (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal), sStar)) := by
  have hμ_anti : Antitone μ := hALM.antitone_mu
  rcases isALMIterateSeq_iff.mp hALM with
    ⟨_, _, _, _, hY_bdd, _, hμ_pos, hyHat_mem, _, hsD, _, hy_eq, _, _⟩
  rcases attentiveTendsto_iff_toReal.mp hx_att with ⟨hxStar_dom, hx_lim, _, hq_real⟩
  have hsStar_D : sStar ∈ D := hD_cl.mem_of_tendsto hs_lim (Eventually.of_forall fun j ↦ hsD (φ j))
  suffices hpair :
      WithLp.toLp 2 (-((fderiv ℝ c xStar).adjoint (c xStar - sStar)), (0 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph (compositeObj f g))
          (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) ∧
      c xStar - sStar ∈ innerLimitingNormalCone D sStar by
    exact ⟨hsStar_D, hpair.1, hpair.2,
      (isMStationary_feasProblem_iff hc hxStar_dom hsStar_D).mpr hpair⟩
  by_cases hμ_bdd : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ μ k
  · have hs_c := (prop_alm_bounded_case1 hD_cl hc.continuous.continuousAt hALM hμ_bdd hφ hx_lim).2
    have hs_eq : sStar = c xStar := tendsto_nhds_unique hs_lim hs_c
    rw [hs_eq, sub_self, map_zero, neg_zero]
    refine ⟨innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ ?_,
      innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ ?_⟩
    · change (0 : WithLp 2 (X × ℝ)) ∈ _
      rw [zero_mem_innerFrechetNormalCone_iff, mem_preimage, mem_epigraph_iff]
      rcases mem_effDomain_iff.mp hxStar_dom with ⟨hx_bot, hx_top⟩
      exact (EReal.coe_toReal hx_top hx_bot).symm.le
    · rw [zero_mem_innerFrechetNormalCone_iff]
      exact hs_eq ▸ hsStar_D
  · have hμ_zero : Tendsto μ atTop (𝓝 0) :=
      tendsto_mu_zero_of_not_bddBelow hμ_anti hμ_pos hμ_bdd
    have hμ_sub : Tendsto (μ ∘ φ) atTop (𝓝 0) := hμ_zero.comp hφ.tendsto_atTop
    rcases hε_bdd with ⟨Mε, hMε⟩
    rcases exists_norm_bound_of_isBounded hY_bdd hyHat_mem with ⟨My, _, hMy⟩
    rcases exists_subdiff_alm_iterates hf hc hD_cl hALM with ⟨ξ, ν, hξ_le, hν_le, hsub, hnorm⟩
    have hμξ_zero : Tendsto (fun j ↦ μ (φ j) • ξ (φ j)) atTop (𝓝 0) :=
      tendsto_smul_zero_of_norm_bdd (fun j ↦ (hμ_pos (φ j)).le) hμ_sub
        (fun j ↦ (hξ_le (φ j)).trans (hMε (φ j)))
    have hμν_zero : Tendsto (fun j ↦ μ (φ j) • ν (φ j)) atTop (𝓝 0) :=
      tendsto_smul_zero_of_norm_bdd (fun j ↦ (hμ_pos (φ j)).le) hμ_sub
        (fun j ↦ (hν_le (φ j)).trans (hMε (φ j)))
    have hμyHat_zero : Tendsto (fun j ↦ μ (φ j) • yHat (φ j)) atTop (𝓝 0) :=
      tendsto_smul_zero_of_norm_bdd (fun j ↦ (hμ_pos (φ j)).le) hμ_sub (fun j ↦ hMy (φ j))
    have hμy_eq : ∀ k, μ k • y k = μ k • yHat k + (c (x k) - s k) := fun k ↦ by
      rw [hy_eq k, smul_add, smul_inv_smul₀ (hμ_pos k).ne']
    have hμy_lim : Tendsto (fun j ↦ μ (φ j) • y (φ j)) atTop (𝓝 (c xStar - sStar)) := by
      have h := hμyHat_zero.add (((hc.continuous.tendsto xStar).comp hx_lim).sub hs_lim)
      rw [zero_add] at h
      exact h.congr fun j ↦ (hμy_eq (φ j)).symm
    have hadj_cont : Continuous (fun z : X ↦ (fderiv ℝ c z).adjoint) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := Y)).continuous.comp
        (hc.continuous_fderiv one_ne_zero)
    have hadj_lim : Tendsto (fun j ↦ (fderiv ℝ c (x (φ j))).adjoint) atTop
        (𝓝 (fderiv ℝ c xStar).adjoint) := (hadj_cont.tendsto xStar).comp hx_lim
    have hadj_μy_lim :
        Tendsto (fun j ↦ (fderiv ℝ c (x (φ j))).adjoint (μ (φ j) • y (φ j))) atTop
          (𝓝 ((fderiv ℝ c xStar).adjoint (c xStar - sStar))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto
        ((fderiv ℝ c xStar).adjoint, c xStar - sStar)).comp (hadj_lim.prodMk_nhds hμy_lim)
    have hcont_toLpXR : Continuous (fun p : X × ℝ ↦ WithLp.toLp 2 p) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.continuous
    constructor
    · refine innerLimitingNormalCone_robust
        (u := fun j ↦ WithLp.toLp 2 (x (φ j), (compositeObj f g (x (φ j))).toReal))
        (w := fun j ↦ WithLp.toLp 2
          (μ (φ j) • ξ (φ j) - (fderiv ℝ c (x (φ j))).adjoint (μ (φ j) • y (φ j)),
            -(μ (φ j)))) ?_ ?_ ?_
      · exact (hcont_toLpXR.tendsto (xStar, (compositeObj f g xStar).toReal)).comp
          (hx_lim.prodMk_nhds hq_real)
      · have h1 : Tendsto (fun j ↦ μ (φ j) • ξ (φ j) -
            (fderiv ℝ c (x (φ j))).adjoint (μ (φ j) • y (φ j))) atTop
            (𝓝 (-((fderiv ℝ c xStar).adjoint (c xStar - sStar)))) := by
          simpa only [zero_sub] using hμξ_zero.sub hadj_μy_lim
        have h2 : Tendsto (fun j ↦ -(μ (φ j))) atTop (𝓝 (0 : ℝ)) := by
          simpa only [Function.comp_apply, neg_zero] using hμ_sub.neg
        exact (hcont_toLpXR.tendsto _).comp (h1.prodMk_nhds h2)
      · intro j
        have hkj := hsub (φ j)
        have hfin : compositeObj f g (x (φ j)) = ((compositeObj f g (x (φ j))).toReal : EReal) :=
          (EReal.coe_toReal
            (ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp hkj))
            (ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp hkj))).symm
        have hepi := (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
          hfin).mp hkj
        have hsmul := smul_mem_innerLimitingNormalCone (hμ_pos (φ j)).le hepi
        have heq_vec : μ (φ j) • WithLp.toLp 2
            (ξ (φ j) - (fderiv ℝ c (x (φ j))).adjoint (y (φ j)), (-1 : ℝ)) =
            WithLp.toLp 2
              (μ (φ j) • ξ (φ j) - (fderiv ℝ c (x (φ j))).adjoint (μ (φ j) • y (φ j)),
                -(μ (φ j))) :=
          WithLp.ofLp_injective 2 (Prod.ext
            (by change μ (φ j) • (ξ (φ j) - (fderiv ℝ c (x (φ j))).adjoint (y (φ j))) = _
                rw [smul_sub, map_smul])
            (by change μ (φ j) • (-1 : ℝ) = -(μ (φ j)); ring))
        rwa [heq_vec] at hsmul
    · refine innerLimitingNormalCone_robust hs_lim
        (by simpa only [zero_add] using hμν_zero.add hμy_lim) fun j ↦ ?_
      have hsmul := smul_mem_innerLimitingNormalCone (hμ_pos (φ j)).le (hnorm (φ j))
      rwa [smul_add] at hsmul

/-- Under the hypotheses of `prop_feasP`, if in addition `q = f + g` agrees near `x*` with a
locally Lipschitz real function, then `(x*, s*)` is an M-stationary point of the
constraint-violation problem (`eq:constraint_violation`). -/
theorem prop_feasP_locallyLipschitz
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X} {sStar : Y}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hD_cl : IsClosed D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_bdd : ∃ M : ℝ, ∀ k, ε k ≤ M)
    (hφ : StrictMono φ)
    (hx_att : AttentiveTendsto (compositeObj f g) (x ∘ φ) xStar)
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 sStar))
    (hq_lip : ∃ q₀ : X → ℝ, IsLocallyLipschitzAt q₀ xStar ∧
      (∀ᶠ z in 𝓝 xStar, compositeObj f g z = (q₀ z : EReal))) :
    sStar ∈ D ∧
      (fderiv ℝ c xStar).adjoint (c xStar - sStar) = 0 ∧
      c xStar - sStar ∈ innerLimitingNormalCone D sStar ∧
      IsMStationary (constraintViolObj c) (fun _ ↦ (0 : EReal)) id (constraintViolSet D)
        (WithLp.toLp 2 (xStar, sStar)) := by
  rcases prop_feasP hf hc hD_cl hALM hε_bdd hφ hx_att hs_lim with
    ⟨hsStar_D, hnorm_epi, hnorm_D, _⟩
  rcases hq_lip with ⟨q₀, hlip, heq⟩
  have hval : (compositeObj f g xStar).toReal = q₀ xStar := by
    rw [heq.self_of_nhds, EReal.toReal_coe]
  rw [hval] at hnorm_epi
  have hadj_zero : (fderiv ℝ c xStar).adjoint (c xStar - sStar) = 0 :=
    neg_eq_zero.mp (eq_zero_of_prodLp_zero_mem_innerLimitingNormalCone_epigraph hlip heq hnorm_epi)
  exact ⟨hsStar_D, hadj_zero, hnorm_D,
    (isMStationary_constraintViol_iff hc hsStar_D).mpr ⟨hadj_zero, hnorm_D⟩⟩

/-- Under the hypotheses of `prop_feasP` with convex `D`, `s*` is a metric projection of `c(x*)`
onto `D` and `(x*, q(x*))` is an M-stationary point of minimizing `(1/2) dist_D²(c(x))` over
`epi q`. -/
theorem cor_feasP_convex
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X} {sStar : Y}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c)
    (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_bdd : ∃ M : ℝ, ∀ k, ε k ≤ M)
    (hφ : StrictMono φ)
    (hx_att : AttentiveTendsto (compositeObj f g) (x ∘ φ) xStar)
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 sStar)) :
    sStar ∈ nearestPts D (c xStar) ∧
      WithLp.toLp 2 (-(gradient (squaredDistComp c D) xStar), (0 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph (compositeObj f g))
          (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) ∧
      IsMStationary (fun p : WithLp 2 (X × ℝ) ↦ squaredDistComp c D p.fst)
        (fun _ ↦ (0 : EReal)) id (WithLp.ofLp ⁻¹' epigraph (compositeObj f g))
        (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) := by
  rcases prop_feasP hf hc hD_cl hALM hε_bdd hφ hx_att hs_lim with
    ⟨hsStar_D, hnorm_epi, hnorm_D, _⟩
  have hsStar_proj : sStar ∈ nearestPts D (c xStar) :=
    (sub_mem_innerLimitingNormalCone_iff_mem_nearestPts_of_convex hD_cl hD_conv).mpr hnorm_D
  rcases lem_squared_distance ⟨sStar, hsStar_D⟩ hD_cl hD_conv hc with ⟨hϑ_c1, hϑ_grad⟩
  rcases hϑ_grad xStar hsStar_proj with ⟨hhasGrad, hgrad_eq⟩
  rw [← hgrad_eq] at hnorm_epi
  refine ⟨hsStar_proj, hnorm_epi, ?_⟩
  let pFst : WithLp 2 (X × ℝ) →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).toContinuousLinearMap
  have hF_c1 : ContDiff ℝ 1 (fun p : WithLp 2 (X × ℝ) ↦ squaredDistComp c D p.fst) :=
    hϑ_c1.comp pFst.contDiff
  have hF_grad : HasGradientAt (fun p : WithLp 2 (X × ℝ) ↦ squaredDistComp c D p.fst)
      (WithLp.toLp 2 (gradient (squaredDistComp c D) xStar, (0 : ℝ)))
      (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hgrad_eq ▸ hhasGrad).hasFDerivAt.comp
      (WithLp.toLp 2 (xStar, (compositeObj f g xStar).toReal)) pFst.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext q
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    change ⟪gradient (squaredDistComp c D) xStar, q.fst⟫ =
      ⟪gradient (squaredDistComp c D) xStar, q.fst⟫ + ⟪(0 : ℝ), q.snd⟫
    rw [inner_zero_left, add_zero]
  rw [isMStationary_smooth_id_iff hF_c1.contDiffAt hF_grad]
  have hxStar_dom : xStar ∈ effDomain (compositeObj f g) := (attentiveTendsto_iff.mp hx_att).1
  refine ⟨?_, ?_⟩
  · rw [mem_preimage, mem_epigraph_iff]
    rcases mem_effDomain_iff.mp hxStar_dom with ⟨hx_bot, hx_top⟩
    exact (EReal.coe_toReal hx_top hx_bot).symm.le
  · have hneg : -(WithLp.toLp 2 (gradient (squaredDistComp c D) xStar, (0 : ℝ))) =
        WithLp.toLp 2 (-(gradient (squaredDistComp c D) xStar), (0 : ℝ)) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl neg_zero)
    rwa [hneg]

/-- Under the hypotheses of `cor_feasP_convex`, if `q = f + g` agrees near `x*` with a locally
Lipschitz real function, then `x*` is a stationary point of the smooth constraint violation
`x ↦ (1/2) dist_D²(c(x))`. -/
theorem cor_feasP_convex_locallyLipschitz
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X} {sStar : Y}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c)
    (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_bdd : ∃ M : ℝ, ∀ k, ε k ≤ M)
    (hφ : StrictMono φ)
    (hx_att : AttentiveTendsto (compositeObj f g) (x ∘ φ) xStar)
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 sStar))
    (hq_lip : ∃ q₀ : X → ℝ, IsLocallyLipschitzAt q₀ xStar ∧
      (∀ᶠ z in 𝓝 xStar, compositeObj f g z = (q₀ z : EReal))) :
    gradient (squaredDistComp c D) xStar = 0 ∧
      IsStationary (fun x ↦ (squaredDistComp c D x : EReal)) xStar := by
  rcases cor_feasP_convex hf hc hD_cl hD_conv hALM hε_bdd hφ hx_att hs_lim with
    ⟨hsStar_proj, hnorm_epi, _⟩
  rcases hq_lip with ⟨q₀, hlip, heq⟩
  have hval : (compositeObj f g xStar).toReal = q₀ xStar := by
    rw [heq.self_of_nhds, EReal.toReal_coe]
  rw [hval] at hnorm_epi
  have hgrad0 : gradient (squaredDistComp c D) xStar = 0 :=
    neg_eq_zero.mp (eq_zero_of_prodLp_zero_mem_innerLimitingNormalCone_epigraph hlip heq hnorm_epi)
  refine ⟨hgrad0, ?_⟩
  have hsStar_D : sStar ∈ D := (mem_nearestPts_iff.mp hsStar_proj).1
  have hϑ_c1 : ContDiff ℝ 1 (squaredDistComp c D) :=
    (lem_squared_distance ⟨sStar, hsStar_D⟩ hD_cl hD_conv hc).1
  rw [isStationary_iff, mem_innerLimitingSubdiff_iff,
    limitingSubdiff_coe_eq_singleton_of_contDiffAt hϑ_c1.contDiffAt, Set.mem_singleton_iff,
    (hϑ_c1.differentiable one_ne_zero xStar).hasGradientAt.hasFDerivAt.fderiv, hgrad0,
    map_zero, map_zero]

end Proposition37AndCorollary38

/-! ### Section 3.3: Finite Termination Criteria -/

section FiniteTermination

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- If an augmented Lagrangian iterate sequence with `ε_k → 0` has a subsequence converging to
`(x*, c(x*))`, then for any positive tolerances `ε_dual, ε_prim > 0`, the dual/primal termination
criteria `ε_k ≤ ε_dual`, `‖c(x^k) - s^k‖ ≤ ε_prim`, and subproblem `ε_dual`-stationarity hold for
infinitely many iterations `k`. -/
theorem alm_frequently_termination
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X} {ε_dual ε_prim : ℝ}
    (hc : ContinuousAt c xStar)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (hφ : StrictMono φ)
    (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 (c xStar)))
    (hdual : 0 < ε_dual) (hprim : 0 < ε_prim) :
    ∃ᶠ k in atTop,
      ε k ≤ ε_dual ∧ ‖c (x k) - s k‖ ≤ ε_prim ∧
        IsEpsStationary (augLagSlack f g c D (μ k) (yHat k)) ε_dual
          (WithLp.toLp 2 (x k, s k)) := by
  have heps := (isALMIterateSeq_iff.mp hALM).2.2.2.2.2.2.2.2.2.2.1
  have hdiff_zero : Tendsto (fun j ↦ ‖c (x (φ j)) - s (φ j)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp <| by
      simpa only [Function.comp_def, sub_self] using (hc.tendsto.comp hx_lim).sub hs_lim
  have hε_sub : Tendsto (ε ∘ φ) atTop (𝓝 0) := hε_zero.comp hφ.tendsto_atTop
  have hev_dual : ∀ᶠ j in atTop, ε (φ j) ≤ ε_dual :=
    (hε_sub.eventually (Iic_mem_nhds hdual))
  have hev_prim : ∀ᶠ j in atTop, ‖c (x (φ j)) - s (φ j)‖ ≤ ε_prim :=
    (hdiff_zero.eventually (Iic_mem_nhds hprim))
  rw [Filter.frequently_atTop]
  intro N
  have hev_ge : ∀ᶠ j in atTop, N ≤ φ j :=
    hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)
  rcases (hev_ge.and (hev_dual.and hev_prim)).exists with ⟨j, hjN, hj_dual, hj_prim⟩
  rcases isEpsStationary_iff.mp (heps (φ j)) with ⟨η, hη_mem, hη_norm⟩
  exact ⟨φ j, hjN, hj_dual, hj_prim, isEpsStationary_iff.mpr ⟨η, hη_mem, hη_norm.trans hj_dual⟩⟩

/-- Under the hypotheses of `alm_frequently_termination`, the dual/primal termination criteria
`ε_k ≤ ε_dual`, `‖c(x^k) - s^k‖ ≤ ε_prim`, and subproblem `ε_dual`-stationarity are satisfied
after finitely many iterations. -/
theorem alm_finite_termination
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    {φ : ℕ → ℕ} {xStar : X} {ε_dual ε_prim : ℝ}
    (hc : ContinuousAt c xStar)
    (hALM : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (hφ : StrictMono φ)
    (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hs_lim : Tendsto (s ∘ φ) atTop (𝓝 (c xStar)))
    (hdual : 0 < ε_dual) (hprim : 0 < ε_prim) :
    ∃ k : ℕ,
      ε k ≤ ε_dual ∧ ‖c (x k) - s k‖ ≤ ε_prim ∧
        IsEpsStationary (augLagSlack f g c D (μ k) (yHat k)) ε_dual
          (WithLp.toLp 2 (x k, s k)) :=
  (alm_frequently_termination hc hALM hε_zero hφ hx_lim hs_lim hdual hprim).exists

end FiniteTermination

end Papers.arxiv_2203_05276
