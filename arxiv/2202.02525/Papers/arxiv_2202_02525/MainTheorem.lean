module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to a
   generalized self-dual Chern-Simons equation on finite graphs", arXiv:2202.02525v3,
   https://arxiv.org/abs/2202.02525v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02525.PalaisSmale
public import PaperLib.Geometry.GeometricFlowsMinMax.MinMaxWidth

/-!
# Mountain Pass Second Solution and Main Existence Theorem (Theorem 1.1)

This module completes the proof of Theorem 1.1 (`\label{t1}`, `main.tex:105-107`) of Yuanyang Hu
(`arXiv:2202.02525v3`):

- **Second solution for $\lambda > \hat{\lambda}$ (`main.tex:424-452`)**:
  `exists_two_reducedSolutions_of_gt_criticalLambda`, combining the local minimum $v_\lambda$
  from Lemma 3.5 (`exists_localMin_reducedSolution`) with the dichotomy between non-strict
  local minimality (producing a second local minimum on a sphere) and strict local minimality
  (producing a mountain pass critical point via
  `TauCeti.IsPalaisSmale.ambrosetti_rabinowitz_mountain_pass` and Lemma 3.6
  `palaisSmale_energyFunctionalH1`).
- **Theorem 1.1 (`\label{t1}`)**: `theorem_1_1`, establishing the critical threshold
  $\hat{\lambda} \ge \frac{6^6}{5^5}\frac{4\pi N}{\mathrm{Vol}(V)}$ such that `\eqref{E1}` has at
  least two distinct solutions for $\lambda > \hat{\lambda}$, at least one solution for
  $\lambda = \hat{\lambda}$, and no solution for $0 < \lambda < \hat{\lambda}$.
- **Intended-domain non-vacuity**: `theorem_1_1_complete_graph_fin2_witness` instantiating
  Theorem 1.1 on the complete graph `K_2` with unit edge weights and unit vertex measure.

## Main declarations

- `exists_two_reducedSolutions_of_gt_criticalLambda`
- `theorem_1_1`
- `theorem_1_1_complete_graph_fin2_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02525v3`):
- Section 3, second solution (`main.tex:424-452`):
  `exists_two_reducedSolutions_of_gt_criticalLambda`
- Section 1, Theorem 1.1 (`\label{t1}`, `main.tex:105-107`): `theorem_1_1`
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2202_02525

/-! ### 1. Sphere Nonemptiness and Two Reduced Solutions for $\lambda > \hat{\lambda}$ -/

section SecondSolution

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

private lemma exists_norm_sub_eq
    [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (v₀ : GraphSobolevSpace G w μ) {r : ℝ} (hr : 0 < r) :
    ∃ z : GraphSobolevSpace G w μ, ‖z - v₀‖ = r := by
  have hnorm_pos : 0 < ‖constOneSobolev G w μ‖ := by
    rw [norm_constOneSobolev]
    exact Real.sqrt_pos.mpr (graphVol_pos hG.out)
  refine ⟨v₀ + (r / ‖constOneSobolev G w μ‖) • constOneSobolev G w μ, ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hnorm_pos),
    div_mul_cancel₀ _ hnorm_pos.ne']

/-- **Second reduced solution for $\lambda > \hat{\lambda}$ (`main.tex:424-452`).**
On a connected positive-weighted finite graph with `0 < N`, for any
`lam > criticalLambda G w μ p` and background potential `u₀` solving `\eqref{5}`, there exist
two distinct solutions `v₁ ≠ v₂` of the reduced equation `\eqref{6}`. -/
theorem exists_two_reducedSolutions_of_gt_criticalLambda
    [hG : Fact (IsPositiveWeightedGraph G w μ)]
    {N : ℕ} (hN : 0 < N) (p : Fin N → V) {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x)
    {lam : ℝ} (hlam_gt : criticalLambda G w μ p < lam) :
    ∃ v₁ v₂ : V → ℝ, v₁ ≠ v₂ ∧
      IsReducedChernSimonsSolution G w μ u₀ N lam v₁ ∧
      IsReducedChernSimonsSolution G w μ u₀ N lam v₂ := by
  obtain ⟨hcrit_ge, _, _, _⟩ := exists_critical_lambda hG.out hN p hu₀
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG.out
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcrit_pos : 0 < criticalLambda G w μ p := by
    have hlb : 0 < criticalLowerBound μ N := by rw [criticalLowerBound_def]; positivity
    exact hlb.trans_le hcrit_ge
  have hlam_pos : 0 < lam := hcrit_pos.trans hlam_gt
  obtain ⟨v_lam, hv_lam_sol, ρ₀, hρ₀_pos, hloc_min⟩ :=
    exists_localMin_reducedSolution hN p hu₀ hlam_gt
  let I_H1 := energyFunctionalH1 G w μ u₀ N lam
  have hI_cont : Continuous I_H1 := continuous_energyFunctionalH1 u₀ N lam
  have hI_c1 : ContDiff ℝ 1 I_H1 := contDiff_energyFunctionalH1 u₀ N lam
  -- Dichotomy: either there exists a sphere barrier at some ρ₁ ∈ (0, ρ₀) (Case II),
  -- or for every ρ ∈ (0, ρ₀) the sphere infimum equals I_H1 v_lam (Case I).
  by_cases hbarrier :
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < ρ₀ ∧
        ∃ α : ℝ, I_H1 v_lam < α ∧ ∀ z : GraphSobolevSpace G w μ, ‖z - v_lam‖ = ρ₁ → α ≤ I_H1 z
  · -- Case II: Strict local minimum sphere barrier -> Ambrosetti-Rabinowitz Mountain Pass
    obtain ⟨ρ₁, hρ₁_pos, _, α, hα_gt, hsphere⟩ := hbarrier
    obtain ⟨c₀, hc₀_gt, hc₀_pos, hdecay⟩ :=
      exists_sub_const_energyFunctionalH1_lt hG.out u₀ hN hlam_pos v_lam
        (ρ₁ / Real.sqrt (graphVol μ))
    let v_end : GraphSobolevSpace G w μ := v_lam - c₀ • constOneSobolev G w μ
    have hnorm_diff : ‖v_end - v_lam‖ = c₀ * Real.sqrt (graphVol μ) := by
      have heq : v_end - v_lam = (-c₀) • constOneSobolev G w μ := by
        ext x
        simp [v_end, GraphSobolevSpace.neg_toFun, GraphSobolevSpace.smul_toFun]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc₀_pos, norm_constOneSobolev]
    have hρ₁_lt_dist : ρ₁ < ‖v_end - v_lam‖ := by
      rw [hnorm_diff]
      have hdiv : ρ₁ / Real.sqrt (graphVol μ) < c₀ := hc₀_gt
      rwa [div_lt_iff₀ (Real.sqrt_pos.mpr hvol_pos)] at hdiv
    have hmax_lt : max (I_H1 v_lam) (I_H1 v_end) < α :=
      max_lt hα_gt (by linarith)
    have hps : TauCeti.IsPalaisSmale I_H1 :=
      palaisSmale_energyFunctionalH1 u₀ hN hlam_pos
    obtain ⟨_, v_mp, _, hfderiv_mp, hv_mp_ne, _⟩ :=
      hps.ambrosetti_rabinowitz_mountain_pass hI_c1 hρ₁_pos hρ₁_lt_dist hmax_lt hsphere
    have hv_mp_sol : IsReducedChernSimonsSolution G w μ u₀ N lam v_mp.toFun :=
      (fderiv_energyFunctionalH1_eq_zero_iff u₀ N lam v_mp).mp hfderiv_mp
    have hfun_ne : v_lam.toFun ≠ v_mp.toFun := by
      intro heq
      apply hv_mp_ne
      ext x
      exact congrFun heq.symm x
    exact ⟨v_lam.toFun, v_mp.toFun, hfun_ne, hv_lam_sol, hv_mp_sol⟩
  · -- Case I: No strict sphere barrier -> attain a second local minimum on the sphere of
    -- radius ρ₀ / 2
    push Not at hbarrier
    let ρ : ℝ := ρ₀ / 2
    have hρ_pos : 0 < ρ := half_pos hρ₀_pos
    have hρ_lt : ρ < ρ₀ := half_lt_self hρ₀_pos
    let S_sph : Set (GraphSobolevSpace G w μ) := {z | ‖z - v_lam‖ = ρ}
    have hS_closed : IsClosed S_sph :=
      isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
    have hS_sub_ball : S_sph ⊆ Metric.closedBall v_lam ρ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_of_eq hz
    have hS_comp : IsCompact S_sph :=
      (isCompact_closedBall v_lam ρ).of_isClosed_subset hS_closed hS_sub_ball
    have hS_ne : S_sph.Nonempty := exists_norm_sub_eq v_lam hρ_pos
    obtain ⟨v_sph, hv_sph_mem, hv_sph_min⟩ := hS_comp.exists_isMinOn hS_ne hI_cont.continuousOn
    have hv_sph_le : I_H1 v_sph ≤ I_H1 v_lam := by
      by_contra hgt
      push Not at hgt
      have hα : I_H1 v_lam < (I_H1 v_lam + I_H1 v_sph) / 2 := by linarith
      obtain ⟨z, hz, hlt⟩ := hbarrier ρ hρ_pos hρ_lt ((I_H1 v_lam + I_H1 v_sph) / 2) hα
      have hmin : I_H1 v_sph ≤ I_H1 z := hv_sph_min hz
      linarith
    have hv_sph_ge : I_H1 v_lam ≤ I_H1 v_sph :=
      hloc_min v_sph (by rw [show ‖v_sph - v_lam‖ = ρ from hv_sph_mem]; exact hρ_lt.le)
    have hv_sph_eq : I_H1 v_sph = I_H1 v_lam := le_antisymm hv_sph_le hv_sph_ge
    -- v_sph is an unconstrained local minimum on the open ball B(v_lam, ρ₀)
    have his_loc_min_sph : IsLocalMin I_H1 v_sph := by
      change ∀ᶠ z in 𝓝 v_sph, I_H1 v_sph ≤ I_H1 z
      refine Filter.mem_of_superset (Metric.ball_mem_nhds v_sph (half_pos hρ₀_pos)) fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_ball : ‖z - v_lam‖ ≤ ρ₀ := by
        have htri : ‖z - v_lam‖ ≤ ‖z - v_sph‖ + ‖v_sph - v_lam‖ := by
          simpa using norm_add_le (z - v_sph) (v_sph - v_lam)
        have hs : ‖v_sph - v_lam‖ = ρ := hv_sph_mem
        dsimp only [ρ] at hs
        linarith
      rw [hv_sph_eq]
      exact hloc_min z hz_ball
    have hfderiv_sph : fderiv ℝ I_H1 v_sph = 0 :=
      his_loc_min_sph.hasFDerivAt_eq_zero
        ((hI_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    have hv_sph_sol : IsReducedChernSimonsSolution G w μ u₀ N lam v_sph.toFun :=
      (fderiv_energyFunctionalH1_eq_zero_iff u₀ N lam v_sph).mp hfderiv_sph
    have hfun_ne : v_lam.toFun ≠ v_sph.toFun := by
      intro heq
      have hv_eq : v_sph = v_lam := by
        ext x
        exact congrFun heq.symm x
      have h0 : ‖v_sph - v_lam‖ = 0 := by simp [hv_eq]
      have hs : ‖v_sph - v_lam‖ = ρ := hv_sph_mem
      linarith
    exact ⟨v_lam.toFun, v_sph.toFun, hfun_ne, hv_lam_sol, hv_sph_sol⟩

end SecondSolution

/-! ### 2. Main Result: Theorem 1.1 (`\label{t1}`) -/

section MainResult

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- **Theorem 1.1 (`\label{t1}`, `main.tex:105-107`) — Existence and Multiplicity for the
Generalized Self-Dual Chern–Simons Equation on Finite Graphs.**
Let $G = (V, E)$ be a connected finite graph with symmetric positive edge weights $w$ and positive
vertex measure $\mu$, and let $p_1, \dots, p_N \in V$ with $N \ge 1$. Then there exists a
critical threshold
$\hat{\lambda} = \mathrm{criticalLambda}(G, w, \mu, p)
  \ge \frac{6^6}{5^5}\frac{4\pi N}{\mathrm{Vol}(V)}$
such that for the equation
$$\Delta u = \lambda e^u (e^u - 1)^5 + 4\pi \sum_{s=1}^N \delta_{p_s} \quad \text{on } V$$
with $\lambda > 0$:
1. If $\lambda > \hat{\lambda}$, the equation has at least two distinct solutions $u_1 \neq u_2$;
2. If $\lambda = \hat{\lambda}$, the equation has at least one solution;
3. If $0 < \lambda < \hat{\lambda}$, the equation admits no solution. -/
theorem theorem_1_1 (hG : IsPositiveWeightedGraph G w μ)
    {N : ℕ} (hN : 0 < N) (p : Fin N → V) :
    ∃ lam_hat : ℝ,
      criticalLowerBound μ N ≤ lam_hat ∧
      (∀ lam : ℝ, lam_hat < lam →
        ∃ u₁ u₂ : V → ℝ, u₁ ≠ u₂ ∧
          IsChernSimonsSolution G w μ p lam u₁ ∧
          IsChernSimonsSolution G w μ p lam u₂) ∧
      (∃ u : V → ℝ, IsChernSimonsSolution G w μ p lam_hat u) ∧
      (∀ lam : ℝ, 0 < lam → lam < lam_hat →
        ¬ ∃ u : V → ℝ, IsChernSimonsSolution G w μ p lam u) := by
  have hFact : Fact (IsPositiveWeightedGraph G w μ) := ⟨hG⟩
  obtain ⟨u₀, hu₀⟩ := exists_backgroundPotential hG p
  obtain ⟨hcrit_ge, ⟨U, hU_sol, _⟩, _, hno_sol⟩ := exists_critical_lambda hG hN p hu₀
  refine ⟨criticalLambda G w μ p, hcrit_ge, ?_, ?_, hno_sol⟩
  · intro lam hlam_gt
    obtain ⟨v₁, v₂, hv_ne, hv₁_sol, hv₂_sol⟩ :=
      exists_two_reducedSolutions_of_gt_criticalLambda hN p hu₀ hlam_gt
    refine ⟨u₀ + v₁, u₀ + v₂, ?_, ?_, ?_⟩
    · intro heq
      apply hv_ne
      ext x
      have hx := congrFun heq x
      simp only [Pi.add_apply] at hx
      linarith
    · exact (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀ lam v₁).mp hv₁_sol
    · exact (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀ lam v₂).mp hv₂_sol
  · exact ⟨u₀ + U,
      (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀
        (criticalLambda G w μ p) U).mp hU_sol⟩

/-- **Intended-domain non-vacuity witness for Theorem 1.1.**
Instantiates `theorem_1_1` on the connected complete graph `K_2` (`SimpleGraph (Fin 2)`) with
unit edge weights `w ≡ 1`, unit vertex measure `μ ≡ 1`, and a single Dirac source `p_1 = 0`,
confirming joint satisfiability of all hypotheses and producing concrete solutions. -/
theorem theorem_1_1_complete_graph_fin2_witness :
    ∃ (G : SimpleGraph (Fin 2)) (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ)
      (p : Fin 1 → Fin 2) (lam_hat : ℝ),
      IsPositiveWeightedGraph G w μ ∧
      criticalLowerBound μ 1 ≤ lam_hat ∧
      (∀ lam : ℝ, lam_hat < lam →
        ∃ u₁ u₂ : Fin 2 → ℝ, u₁ ≠ u₂ ∧
          IsChernSimonsSolution G w μ p lam u₁ ∧
          IsChernSimonsSolution G w μ p lam u₂) ∧
      (∃ u : Fin 2 → ℝ, IsChernSimonsSolution G w μ p lam_hat u) ∧
      (∀ lam : ℝ, 0 < lam → lam < lam_hat →
        ¬ ∃ u : Fin 2 → ℝ, IsChernSimonsSolution G w μ p lam u) := by
  have hG : IsPositiveWeightedGraph (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) (fun _ ↦ 1) :=
    ⟨SimpleGraph.connected_top, fun _ _ _ ↦ rfl, fun _ _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
  obtain ⟨lam_hat, hlb, htwo, hone, hnone⟩ := theorem_1_1 hG Nat.zero_lt_one (fun _ ↦ 0)
  exact ⟨⊤, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, lam_hat, hG, hlb, htwo, hone, hnone⟩

end MainResult

end Papers.arxiv_2202_02525
