module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02828.SpanContraction
public import Papers.arxiv_2201_02828.Verification

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Span-Contraction Fixed Point and Theorem 5.3

This module completes Section 5 (, `main.tex:674-703`) of Marcin
Pitera and Łukasz Stettner, *"Discrete-time risk sensitive portfolio optimization with
proportional transaction costs"* (`arXiv:2201.02828v1`), constructing the restricted fixed point
$(v_\delta, \lambda_\delta)$ solving `\eqref{eq:final1}` via Banach's fixed-point theorem on the
constant-quotient Banach space and extracting a stationary Bellman solution and optimal trading
strategy as $\delta_n \searrow 0$ (Theorem 5.3, ) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02828.exists_restrictedBellmanOp_fixedPoint`: fixed point
  $(v_\delta, \lambda_\delta)$ solving `\eqref{eq:final1}` for each $\delta \in (0, 1/d)$.
- `Papers.arxiv_2201_02828.exists_bellman02_of_neg_of_mixing`,
  `Papers.arxiv_2201_02828.exists_bellman0_of_neg_of_mixing`: existence of continuous bounded
  solutions to `\eqref{eq:Bellman0.2}` and `\eqref{eq:Bellman0}` for $\gamma < 0$ under
  `\eqref{A.1}` and `\eqref{A.2}` (Theorem 5.3, ).
- `Papers.arxiv_2201_02828.exists_optimal_strategy_of_neg_of_mixing`: optimal value
  $\Lambda = \lambda / \gamma = \sup_\pi J(\pi)$ and existence of an optimal admissible strategy
  attaining $J(\pi^*) = \lambda / \gamma$ (Theorem 5.3, ).

## Source correspondence

- `\eqref{eq:final1}` (`main.tex:687-693`): `exists_restrictedBellmanOp_fixedPoint`
- Theorem 5.3 (, `main.tex:676-703`): `exists_bellman02_of_neg_of_mixing`,
  `exists_bellman0_of_neg_of_mixing`, `exists_optimal_strategy_of_neg_of_mixing`
-/

public section

namespace Papers.arxiv_2201_02828

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

section MainTheorem

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def simplexExtLimit {d : ℕ} (w : C(PortfolioSimplex d, ℝ))
    (x : Fin d → ℝ) : ℝ := by
  classical exact if hx : x ∈ PortfolioSimplex d then w ⟨x, hx⟩ else 0

private lemma simplexExtLimit_of_mem {d : ℕ} (w : C(PortfolioSimplex d, ℝ)) {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) : simplexExtLimit w x = w ⟨x, hx⟩ := by
  classical simp [simplexExtLimit, hx]

/-- Fixed-point solution $(v_\delta, \lambda_\delta)$ to `\eqref{eq:final1}` (`main.tex:687`)
for each $\delta \in (0, 1/d)$, obtained via Banach's fixed-point theorem on the invariant
closed ball $\overline{B}(0, K) \subseteq C(\mathcal{S}, \mathbb{R}) / \mathbb{R}\mathbf{1}$
and normalized by $v_\delta(\hat{\pi}) = 0$. -/
theorem exists_restrictedBellmanOp_fixedPoint {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hmix : SatisfiesMixingCondition P (r 0)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹) :
    ∃ (v_δ : C(PortfolioSimplex d, ℝ)) (lam_δ : ℝ),
      v_δ ⟨uniformWeight d, uniformWeight_mem_portfolioSimplex d⟩ = 0 ∧
      ‖v_δ‖ ≤ 2 * (-|γ| * Real.log (capitalDecayLowerBound c h)) ∧
      |lam_δ| ≤ |γ| * (|Real.log (capitalDecayLowerBound c h)| +
        |entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω))| +
        |entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω))|) +
        2 * (-|γ| * Real.log (capitalDecayLowerBound c h)) ∧
      ∀ π : PortfolioSimplex d, v_δ π + lam_δ = restrictedBellmanOp P hch hγ hr hδ v_δ π := by
  have : Nonempty (PortfolioSimplex d) := nonempty_portfolioSimplex d
  let T := restrictedBellmanOp P hch hγ hr hδ
  have hT_quot : ∀ v₁ v₂ : C(PortfolioSimplex d, ℝ), (constSubmodule d).quotientRel v₁ v₂ →
      (Submodule.Quotient.mk (T v₁) : SpanQuotient d) = Submodule.Quotient.mk (T v₂) := by
    intro v₁ v₂ hrel; rw [Submodule.quotientRel_def] at hrel; rw [Submodule.Quotient.eq]
    rcases mem_constSubmodule_iff.mp hrel with ⟨a, ha⟩
    have hv₁ : v₁ = v₂ + ContinuousMap.const (PortfolioSimplex d) a := by
      ext π; have := congr_fun (congr_arg DFunLike.coe ha) π
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply] at *
      linarith
    exact mem_constSubmodule_iff.mpr ⟨a, by
      rw [hv₁]; dsimp [T]; rw [restrictedBellmanOp_add_const]; ext π; simp⟩
  let Tq : SpanQuotient d → SpanQuotient d :=
    Quot.lift (fun v ↦ (Submodule.Quotient.mk (T v) : SpanQuotient d)) hT_quot
  set K := -|γ| * Real.log (capitalDecayLowerBound c h)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    linarith [mul_nonpos_of_nonneg_of_nonpos (abs_nonneg γ)
      (Real.log_nonpos (capitalDecayLowerBound_pos hch).le (capitalDecayLowerBound_lt_one hch).le)]
  let B_K : Set (SpanQuotient d) := Metric.closedBall 0 K
  have hBK_maps : Set.MapsTo Tq B_K B_K := fun q _ ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    change dist (Submodule.Quotient.mk (T v) : SpanQuotient d) 0 ≤ K
    rw [dist_zero_right, norm_quotientMk_eq_spanSeminorm]
    exact spanSeminorm_restrictedBellmanOp_le hch hγ hr hδ v
  rcases exists_restrictedBellmanOp_local_contraction hch hγ hr hmix hδ with ⟨L, hL_mem, hL_contr⟩
  have h_contr_q : ContractingWith ⟨L K, (hL_mem K hK_nonneg).1.le⟩
      (hBK_maps.restrict Tq B_K B_K) := by
    refine ⟨(hL_mem K hK_nonneg).2, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    rcases exists_rep_norm_eq_quotientNorm q₁ with ⟨w₁, rfl, hw₁_norm⟩
    rcases exists_rep_norm_eq_quotientNorm q₂ with ⟨w₂, rfl, hw₂_norm⟩
    change dist (Submodule.Quotient.mk (T w₁) : SpanQuotient d) (Submodule.Quotient.mk (T w₂)) ≤
      L K * dist (Submodule.Quotient.mk w₁ : SpanQuotient d) (Submodule.Quotient.mk w₂)
    rw [dist_eq_norm, dist_eq_norm, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub,
      norm_quotientMk_eq_spanSeminorm, norm_quotientMk_eq_spanSeminorm]
    exact hL_contr K w₁ w₂ (hw₁_norm.trans_le (by simpa [B_K] using hq₁))
      (hw₂_norm.trans_le (by simpa [B_K] using hq₂))
  rcases ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hBK_maps h_contr_q
    (Metric.mem_closedBall_self hK_nonneg) (edist_ne_top _ _) with ⟨q_star, _, hq_fix, _⟩
  rcases exists_rep_norm_eq_quotientNorm q_star with ⟨v₀, hv₀_mk, _⟩
  have h_fix_eq : (Submodule.Quotient.mk (T v₀) : SpanQuotient d) = Submodule.Quotient.mk v₀ := by
    have h1 : Tq q_star = q_star := hq_fix; rwa [← hv₀_mk] at h1
  rw [Submodule.Quotient.eq] at h_fix_eq
  rcases mem_constSubmodule_iff.mp h_fix_eq with ⟨lam_δ, h_lam⟩
  let π_hat : PortfolioSimplex d := ⟨uniformWeight d, uniformWeight_mem_portfolioSimplex d⟩
  let v_δ : C(PortfolioSimplex d, ℝ) := v₀ + ContinuousMap.const (PortfolioSimplex d) (-v₀ π_hat)
  have hv_hat : v_δ π_hat = 0 := by simp [v_δ]
  have hv_sol : ∀ π : PortfolioSimplex d, v_δ π + lam_δ = T v_δ π := fun π ↦ by
    have h_lam_π := congr_fun (congr_arg DFunLike.coe h_lam) π
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply] at h_lam_π
    rw [show T v_δ = T v₀ + ContinuousMap.const (PortfolioSimplex d) (-v₀ π_hat) from
      restrictedBellmanOp_add_const hch hγ hr hδ v₀ (-v₀ π_hat)]
    simp only [v_δ, ContinuousMap.add_apply, ContinuousMap.const_apply]; linarith
  have hv_span : spanSeminorm v_δ ≤ K := by
    rw [← spanSeminorm_add_const v_δ lam_δ,
      show v_δ + ContinuousMap.const (PortfolioSimplex d) lam_δ = T v_δ by ext π; exact hv_sol π]
    exact spanSeminorm_restrictedBellmanOp_le hch hγ hr hδ v_δ
  have hv_norm : ‖v_δ‖ ≤ 2 * K := (ContinuousMap.norm_le _ (by linarith)).mpr fun π ↦ by
    rw [Real.norm_eq_abs]; have h_osc := abs_sub_le_two_mul_spanSeminorm v_δ π π_hat
    rw [hv_hat, sub_zero] at h_osc; linarith
  rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v_δ π_hat.2 with
    ⟨π_star, hπ_star, _, h_sel⟩
  have h_lam_eq : lam_δ = restrictedBellmanInner P c h γ (r 0) v_δ π_hat.1 π_star
      (portfolioSimplexDelta_subset d δ hπ_star) := by
    have h_at := hv_sol π_hat; rw [hv_hat, zero_add] at h_at; exact h_at.trans h_sel.symm
  exact ⟨v_δ, lam_δ, hv_hat, hv_norm, h_lam_eq ▸ (restrictedBellmanInner_bounded hch hγ hr v_δ
    π_hat.2 (portfolioSimplexDelta_subset d δ hπ_star)).trans (by linarith), hv_sol⟩

/-- **Theorem 5.3 (, `main.tex:676`, `\eqref{eq:Bellman0.2}`)**:
for $\gamma < 0$ under standing assumptions `\eqref{A.1}` and `\eqref{A.2}`, there exist
$\lambda \in \mathbb{R}$ and a continuous bounded function $v : \mathbb{R}^d \to \mathbb{R}$
solving `\eqref{eq:Bellman0.2}`. -/
theorem exists_bellman02_of_neg_of_mixing {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hmix : SatisfiesMixingCondition P (r 0)) :
    ∃ (lam : ℝ) (v : (Fin d → ℝ) → ℝ), ContinuousOn v (PortfolioSimplex d) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, |v π| ≤ M) ∧
      SatisfiesBellman02 P c h γ (r 0) lam v := by
  classical
  have : Nonempty (PortfolioSimplex d) := nonempty_portfolioSimplex d
  have hγ_ne : γ ≠ 0 := ne_of_lt hγ; have hγ_inv_neg : γ⁻¹ < 0 := inv_lt_zero.mpr hγ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let δ_seq : ℕ → ℝ := fun n ↦ ((d : ℝ) * ((n : ℝ) + 2))⁻¹
  have hδ_mem : ∀ n : ℕ, δ_seq n ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹ := fun n ↦
    ⟨inv_pos.mpr (by positivity),
      (inv_lt_inv₀ (by positivity) hd_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hδ_anti : Antitone δ_seq := fun m n hmn ↦ by
    dsimp [δ_seq]; rw [inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]
  have hδ_tendsto : Tendsto δ_seq atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (Tendsto.const_mul_atTop hd_pos
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
  choose v_seq lam_seq _ hv_norm hlam_bound hv_sol using fun n : ℕ ↦
    exists_restrictedBellmanOp_fixedPoint hch hγ hr hmix (hδ_mem n)
  set K := -|γ| * Real.log (capitalDecayLowerBound c h)
  set C_lam := |γ| * (|Real.log (capitalDecayLowerBound c h)| +
    |entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω))| +
    |entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω))|) + 2 * K
  have h_equi : Equicontinuous fun n : ℕ ↦ ⇑(v_seq n) := fun π₀ U hU ↦ by
    rcases Metric.uniformity_basis_dist.mem_iff.mp hU with ⟨ε, hε, hεU⟩
    rcases Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_log_capitalDecay hch)
      (ε / (2 * |γ|)) (div_pos hε (by positivity [abs_pos.mpr hγ_ne])) with ⟨η, hη_pos, hη⟩
    refine Metric.nhds_basis_ball.eventually_iff.mpr ⟨η, hη_pos, fun π h_dist n ↦ hεU ?_⟩
    change dist (v_seq n π₀) (v_seq n π) < ε
    rw [Real.dist_eq, abs_sub_comm, show v_seq n π - v_seq n π₀ =
      restrictedBellmanOp P hch hγ hr (hδ_mem n) (v_seq n) π -
        restrictedBellmanOp P hch hγ hr (hδ_mem n) (v_seq n) π₀ by
      linarith [hv_sol n π, hv_sol n π₀]]
    simp only [restrictedBellmanOp_apply]
    linarith [abs_restrictedBellmanFun_sub_le hch hγ hr (hδ_mem n) (v_seq n) π.2 π₀.2,
      sup_decay_osc_le_half_eps hγ π.2 π₀.2 hη_pos (Metric.mem_ball.mp h_dist) hη]
  have h_pt_compact : ∀ π : PortfolioSimplex d,
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ n : ℕ, v_seq n π ∈ Q := fun π ↦
    ⟨Set.Icc (-2 * K) (2 * K), isCompact_Icc, fun n ↦ by
      have h_abs := (Real.norm_eq_abs _ ▸ (v_seq n).norm_coe_le_norm π).trans (hv_norm n)
      exact ⟨by linarith [(abs_le.mp h_abs).1], by linarith [(abs_le.mp h_abs).2]⟩⟩
  rcases ((ArzelaAscoli.isCompact_closure_range_of_equicontinuous h_equi h_pt_compact).prod
      (isCompact_Icc (a := -C_lam) (b := C_lam))).tendsto_subseq
    (x := fun n : ℕ ↦ (v_seq n, lam_seq n)) (fun n ↦
      ⟨subset_closure (Set.mem_range_self n),
        ⟨by linarith [(abs_le.mp (hlam_bound n)).1], by linarith [(abs_le.mp (hlam_bound n)).2]⟩⟩)
    with ⟨⟨v_lim, lam_lim⟩, _, φ, hφ_mono, hφ_lim⟩
  have h_lim_T_vlim : ∀ π : PortfolioSimplex d,
      Tendsto (fun k ↦ restrictedBellmanOp P hch hγ hr (hδ_mem (φ k)) v_lim π)
        atTop (nhds (v_lim π + lam_lim)) := fun π ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
      (continuous_fst.continuousAt.tendsto.comp hφ_lim) (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (continuous_snd.continuousAt.tendsto.comp hφ_lim) (ε / 3) (by linarith)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    let d_op := restrictedBellmanOp P hch hγ hr (hδ_mem (φ k)) v_lim π -
      restrictedBellmanOp P hch hγ hr (hδ_mem (φ k)) (v_seq (φ k)) π
    have h_op : |d_op| ≤ ‖v_seq (φ k) - v_lim‖ :=
      ((Real.norm_eq_abs _ ▸ (restrictedBellmanOp P hch hγ hr (hδ_mem (φ k)) v_lim -
        restrictedBellmanOp P hch hγ hr (hδ_mem (φ k)) (v_seq (φ k))).norm_coe_le_norm π).trans
        (norm_restrictedBellmanOp_sub_le hch hγ hr (hδ_mem (φ k)) v_lim (v_seq (φ k)))).trans_eq
        (norm_sub_rev _ _)
    have h_pt := Real.norm_eq_abs _ ▸ (v_seq (φ k) - v_lim).norm_coe_le_norm π
    rw [ContinuousMap.sub_apply] at h_pt
    have hd₁ : ‖v_seq (φ k) - v_lim‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₁ k ((le_max_left _ _).trans hk)
    have hd₂ : |lam_seq (φ k) - lam_lim| < ε / 3 := by
      simpa [Real.dist_eq] using hN₂ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, show restrictedBellmanOp P hch hγ hr (hδ_mem (φ k)) v_lim π -
      (v_lim π + lam_lim) = d_op + (v_seq (φ k) π - v_lim π) + (lam_seq (φ k) - lam_lim) by
      dsimp only [d_op]; linarith [hv_sol (φ k) π]]
    linarith [abs_add_le (d_op + (v_seq (φ k) π - v_lim π)) (lam_seq (φ k) - lam_lim),
      abs_add_le d_op (v_seq (φ k) π - v_lim π)]
  let v_ext : (Fin d → ℝ) → ℝ := simplexExtLimit v_lim
  refine ⟨lam_lim, v_ext, by
    rw [continuousOn_iff_continuous_domRestrict, show (PortfolioSimplex d).domRestrict v_ext =
      v_lim by ext π; exact simplexExtLimit_of_mem v_lim π.2]; exact v_lim.continuous,
    ⟨‖v_lim‖, fun π hπ ↦ by
      dsimp [v_ext]; rw [simplexExtLimit_of_mem v_lim hπ]
      simpa [Real.norm_eq_abs] using v_lim.norm_coe_le_norm ⟨π, hπ⟩⟩, fun π hπ ↦ ?_⟩
  let Ψ : (Fin d → ℝ) → ℝ := fun π' ↦ entropicUtility P γ (fun ω ↦
    Real.log (π' ⬝ᵥ expVec (r 0 ω)) + Real.log (capitalDecay c h π π') +
      γ⁻¹ * v_ext (relativeShift π' (expVec (r 0 ω))))
  let Φ : (Fin d → ℝ) → ℝ := fun π' ↦ γ * Ψ π'
  have hΦ_eq_inner : ∀ (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d),
      Φ π' = restrictedBellmanInner P c h γ (r 0) v_lim π π' hπ' := fun π' hπ' ↦ by
    dsimp [Φ, Ψ, v_ext]
    rw [restrictedBellmanInner_def]; congr 2; ext ω
    rw [bellmanStepArg_def, shiftPt_def,
      simplexExtLimit_of_mem v_lim (relativeShift_expVec_mem_portfolioSimplex hπ' (r 0 ω))]
  have hΦ_cont : ContinuousOn Φ (PortfolioSimplex d) := by
    rw [continuousOn_iff_continuous_domRestrict, show (PortfolioSimplex d).domRestrict Φ =
      fun x : PortfolioSimplex d ↦ restrictedBellmanInner P c h γ (r 0) v_lim π x.1 x.2 by
      ext x; exact hΦ_eq_inner x.1 x.2]
    exact continuousOn_univ.mp (continuousOn_restrictedBellmanInner hch hγ hr v_lim hπ)
  have hΨ_cont : ContinuousOn Ψ (PortfolioSimplex d) := by
    rw [show Ψ = fun π' ↦ γ⁻¹ * Φ π' by
      ext π'; dsimp [Φ]; rw [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul]]
    exact hΦ_cont.const_smul γ⁻¹
  have h_bdd_S : BddAbove (Ψ '' PortfolioSimplex d) :=
    ((isCompact_portfolioSimplex d).image_of_continuousOn hΨ_cont).bddAbove
  dsimp [v_ext]; rw [simplexExtLimit_of_mem v_lim hπ]; refine le_antisymm ?_ ?_
  · have h_sup_le : sSup (Ψ '' PortfolioSimplex d) ≤ γ⁻¹ * (v_lim ⟨π, hπ⟩ + lam_lim) := by
      refine csSup_le ((portfolioSimplex_nonempty d).image Ψ) ?_; rintro _ ⟨π', hπ', rfl⟩
      have hπ'_S := hπ'
      rw [← closure_portfolioSimplexInterior d, mem_closure_iff_seq_limit] at hπ'
      rcases hπ' with ⟨u, hu_int, hu_lim⟩
      have hu_S : ∀ m, u m ∈ PortfolioSimplex d := fun m ↦
        portfolioSimplexInterior_subset d (hu_int m)
      refine le_of_tendsto' ((hΨ_cont.continuousWithinAt hπ'_S).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall hu_S))) fun m ↦ ?_
      rcases Set.mem_iUnion₂.mp (portfolioSimplexInterior_def d ▸ hu_int m) with ⟨δ₀, hδ₀, hm_del⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hδ_tendsto.comp hφ_mono.tendsto_atTop) δ₀ hδ₀.1
      have hδ_le : δ_seq (φ N) ≤ δ₀ := by
        have h1 := hN N le_rfl; dsimp only [Function.comp_apply] at h1
        rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_mem (φ N)).1] at h1; exact h1.le
      have h_TN_le_Φ : restrictedBellmanOp P hch hγ hr (hδ_mem (φ N)) v_lim ⟨π, hπ⟩ ≤ Φ (u m) := by
        rw [hΦ_eq_inner (u m) (hu_S m), restrictedBellmanOp_apply]
        rcases exists_restrictedBellmanOp_selector hch hγ hr (hδ_mem (φ N)) v_lim hπ with
          ⟨_, _, h_min, h_sel⟩
        exact h_sel ▸ h_min (u m) (portfolioSimplexDelta_antitone d hδ_le hm_del)
      have h_lim_le_TN : v_lim ⟨π, hπ⟩ + lam_lim ≤
          restrictedBellmanOp P hch hγ hr (hδ_mem (φ N)) v_lim ⟨π, hπ⟩ := by
        refine le_of_tendsto (h_lim_T_vlim ⟨π, hπ⟩) (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
        rcases exists_restrictedBellmanOp_selector hch hγ hr (hδ_mem (φ N)) v_lim hπ with
          ⟨π_N, hπ_N, _, h_sel_N⟩
        rcases exists_restrictedBellmanOp_selector hch hγ hr (hδ_mem (φ k)) v_lim hπ with
          ⟨_, _, h_min_k, h_sel_k⟩
        simp only [restrictedBellmanOp_apply]; rw [← h_sel_N, ← h_sel_k]
        exact h_min_k π_N (portfolioSimplexDelta_antitone d (hδ_anti (hφ_mono.monotone hk)) hπ_N)
      have h_mul := mul_le_mul_of_nonpos_left (h_lim_le_TN.trans h_TN_le_Φ) hγ_inv_neg.le
      dsimp [Φ] at h_mul; rwa [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul] at h_mul
    have h_mul := mul_le_mul_of_nonpos_left h_sup_le hγ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul] at h_mul
  · refine ge_of_tendsto (h_lim_T_vlim ⟨π, hπ⟩) (Eventually.of_forall fun k ↦ ?_)
    simp only [restrictedBellmanOp_apply]
    rcases exists_restrictedBellmanOp_selector hch hγ hr (hδ_mem (φ k)) v_lim hπ with
      ⟨π_star, hπ_star, _, h_sel⟩
    rw [← h_sel, ← hΦ_eq_inner π_star (portfolioSimplexDelta_subset d (δ_seq (φ k)) hπ_star)]
    exact mul_le_mul_of_nonpos_left
      (le_csSup h_bdd_S (Set.mem_image_of_mem Ψ (portfolioSimplexDelta_subset d _ hπ_star))) hγ.le

/-- **Theorem 5.3 (, `main.tex:676`, `\eqref{eq:Bellman0}`)**:
for $\gamma < 0$ under standing assumptions `\eqref{A.1}` and `\eqref{A.2}`, there exist
$\lambda \in \mathbb{R}$ and a continuous bounded function $v : \mathbb{R}^d \to \mathbb{R}$
solving `\eqref{eq:Bellman0}`. -/
theorem exists_bellman0_of_neg_of_mixing {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hmix : SatisfiesMixingCondition P (r 0)) :
    ∃ (lam : ℝ) (v : (Fin d → ℝ) → ℝ), ContinuousOn v (PortfolioSimplex d) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, |v π| ≤ M) ∧
      SatisfiesBellman0 P c h γ (r 0) lam v := by
  rcases exists_bellman02_of_neg_of_mixing hch hγ hr hmix with ⟨lam, v, hv_cont, ⟨M, hv_bdd⟩, hsol⟩
  refine ⟨γ⁻¹ * lam, fun π ↦ γ⁻¹ * v π, hv_cont.const_smul γ⁻¹, ⟨|γ⁻¹| * M, fun π hπ ↦ ?_⟩,
    satisfiesBellman0_of_satisfiesBellman02 P c h (ne_of_lt hγ) (r 0) lam v hsol⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bdd π hπ) (abs_nonneg _)

/-- **Theorem 5.3 (, `main.tex:676-683`, full Bellman solution and selector
optimality)**: for $\gamma < 0$ under standing assumptions `\eqref{A.1}` and `\eqref{A.2}`, there
exist $\lambda \in \mathbb{R}$, a continuous bounded function $v : \mathbb{R}^d \to \mathbb{R}$
solving `\eqref{eq:Bellman0.2}`, and a Borel-measurable Bellman selector
`sel : (Fin d → ℝ) → Fin d → ℝ` such that, for every initial allocation $\pi_0 \in \mathcal{S}$,
the Bellman value $\Lambda := \lambda / \gamma$ equals $\sup_\pi J(\pi)$ and is attained by the
admissible Markov feedback strategy $\pi^*$ generated by `sel`. -/
theorem exists_optimal_strategy_of_neg_of_mixing {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hmix : SatisfiesMixingCondition P (r 0)) :
    ∃ (lam : ℝ) (v : (Fin d → ℝ) → ℝ) (sel : (Fin d → ℝ) → Fin d → ℝ),
      ContinuousOn v (PortfolioSimplex d) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, |v π| ≤ M) ∧
      SatisfiesBellman02 P c h γ (r 0) lam v ∧
      Measurable sel ∧
      (∀ π, sel π ∈ PortfolioSimplex d) ∧
      (∀ π ∈ PortfolioSimplex d,
        bellmanKernel P c h γ (r 0) v π (sel π) =
          sSup ((fun π' ↦ bellmanKernel P c h γ (r 0) v π π') '' PortfolioSimplex d)) ∧
      ∀ π₀ ∈ PortfolioSimplex d, ∃ π_star : AdmissibleStrategy d,
        (∀ t ω, π_star.eval r t ω = sel (preWeight π₀ π_star r t ω)) ∧
        longRunObjective P c h γ π₀ r π_star = lam / γ ∧
        ∀ π : AdmissibleStrategy d, longRunObjective P c h γ π₀ r π ≤ lam / γ := by
  rcases exists_bellman02_of_neg_of_mixing hch hγ hr hmix with ⟨lam, v, hv_cont, hv_bdd, hsol⟩
  rcases exists_optimal_strategy_of_satisfiesBellman02 hch (ne_of_lt hγ) hr hv_cont hsol with
    ⟨sel, hsel_meas, hsel_mem, hsel_max, h_strat⟩
  exact ⟨lam, v, sel, hv_cont, hv_bdd, hsol, hsel_meas, hsel_mem, hsel_max, h_strat⟩

end MainTheorem

end Papers.arxiv_2201_02828
