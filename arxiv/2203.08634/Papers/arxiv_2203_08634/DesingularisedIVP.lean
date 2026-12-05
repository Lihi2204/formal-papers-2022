module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08634.Models
public import Papers.arxiv_2203_08634.CriticalManifold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Initial-Value Theory for the Desingularised and Reduced Slow Systems

Formalizes local and global initial-value existence, uniqueness, and slow-time reparametrization
for the desingularised reduced system (`eq:DRS`), differentiated slow ODE (`eq:slowSubs`), and
reduced slow DAE (`eq:slowsub`) of Avitabile, Desroches, and Ermentrout (`arXiv:2203.08634v1`):
- `existsUnique_isDesingularisedReducedSol_local`: local IVP existence and uniqueness on `{v ≠ 0}`;
- `existsUnique_isDesingularisedReducedSol_univ_of_neg`: global IVP existence and uniqueness on `ℝ`
  within `{v < 0}` via conservation of `Q^2 + (ηBar + ψ(v))^2` and compact trapping;
- `isReducedSlowODESol_of_desingularised_univ`, `isReducedSlowODESol_of_desingularised_local`:
  time-reparametrization `τ(σ) = τ₀ + ∫ u in σ₀..σ, -ψ'(v_drs u)` away from folds (`ψ'(v₀) ≠ 0`);
- `exists_isReducedSlowODESol_and_DAE_local`, `existsUnique_isReducedSlowODESol_and_DAE_local`:
  unconditional local IVP existence and uniqueness for `IsReducedSlowODESol` and
  `IsReducedSlowDAESol`;
- `exists_nonEquilibrium_drsSol`, `exists_nonEquilibrium_drsSol_univ`,
  `exists_nonEquilibrium_reducedSlowODESol_and_DAE`: explicit non-equilibrium benchmark witnesses.
-/

namespace Papers.arxiv_2203_08634
open Real Filter Set
open scoped Topology
public section
noncomputable section

/-! ### Desingularised Reduced System (`eq:DRS`) and Reduced Slow ODE/DAE -/

private lemma contDiffOn_mprPsi (c_r Δ J : ℝ) :
    ContDiffOn ℝ 1 (mprPsi c_r Δ J) {v : ℝ | v ≠ 0} := by
  rw [mprPsi_def]
  exact ((contDiffOn_id.pow 2).sub
    (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2))
      fun v hv ↦ mul_ne_zero (by positivity [Real.pi_pos]) (pow_ne_zero 2 hv))).sub
    (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
      fun v hv ↦ mul_ne_zero (by positivity [Real.pi_pos]) hv)

private lemma contDiffOn_mprPsiDeriv (c_r Δ J : ℝ) :
    ContDiffOn ℝ 1 (mprPsiDeriv c_r Δ J) {v : ℝ | v ≠ 0} := by
  rw [mprPsiDeriv_def]
  exact ((contDiffOn_const.mul contDiffOn_id).add
    (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 3))
      fun v hv ↦ mul_ne_zero (by positivity [Real.pi_pos]) (pow_ne_zero 3 hv))).add
    (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2))
      fun v hv ↦ mul_ne_zero (by positivity [Real.pi_pos]) (pow_ne_zero 2 hv))

/-- Local initial-value existence and uniqueness on `{v ≠ 0}` for the desingularised reduced
system (`eq:DRS`, `ade_excitability.tex`, lines 754–759). -/
theorem existsUnique_isDesingularisedReducedSol_local
    (c_r Δ J ηBar σ₀ v₀ Q₀ : ℝ) (hv₀ : v₀ ≠ 0) :
    ∃ δ > 0, ∃ v Q : ℝ → ℝ,
      v σ₀ = v₀ ∧ Q σ₀ = Q₀ ∧
      (∀ σ ∈ Set.Ioo (σ₀ - δ) (σ₀ + δ), v σ ≠ 0) ∧
      IsDesingularisedReducedSol c_r Δ J ηBar v Q
        (Set.Ioo (σ₀ - δ) (σ₀ + δ)) ∧
      ∀ v' Q' : ℝ → ℝ,
        v' σ₀ = v₀ → Q' σ₀ = Q₀ →
        (∀ σ ∈ Set.Ioo (σ₀ - δ) (σ₀ + δ), v' σ ≠ 0) →
        IsDesingularisedReducedSol c_r Δ J ηBar v' Q'
          (Set.Ioo (σ₀ - δ) (σ₀ + δ)) →
        Set.EqOn v' v (Set.Ioo (σ₀ - δ) (σ₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (σ₀ - δ) (σ₀ + δ)) := by
  have hU : IsOpen {p : ℝ × ℝ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.2, -mprPsiDeriv c_r Δ J p.1 * (ηBar + mprPsi c_r Δ J p.1))
  have hF : ContDiffOn ℝ 1 F {p : ℝ × ℝ | p.1 ≠ 0} :=
    contDiffOn_snd.prodMk
      (((contDiffOn_mprPsiDeriv c_r Δ J).comp contDiffOn_fst fun _ hp ↦ hp).neg.mul
        (contDiffOn_const.add
          ((contDiffOn_mprPsi c_r Δ J).comp contDiffOn_fst fun _ hp ↦ hp)))
  have hFat : ContDiffAt ℝ 1 F (v₀, Q₀) := hF.contDiffAt (hU.mem_nhds hv₀)
  obtain ⟨γ, hγ0, δ₀, hδ₀, hγ_sol⟩ :=
    hFat.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ σ₀
  have hγ_cont : ContinuousAt γ σ₀ := (hγ_sol σ₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (hγ_cont.eventually_mem (by rw [hγ0]; exact hU.mem_nhds hv₀))
  rw [Real.ball_eq_Ioo] at hball₁
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hsub₀ : Set.Ioo (σ₀ - δ) (σ₀ + δ) ⊆ Set.Ioo (σ₀ - δ₀) (σ₀ + δ₀) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_left δ₀ δ₁]) (by linarith [min_le_left δ₀ δ₁])
  have hsub₁ : Set.Ioo (σ₀ - δ) (σ₀ + δ) ⊆ Set.Ioo (σ₀ - δ₁) (σ₀ + δ₁) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_right δ₀ δ₁]) (by linarith [min_le_right δ₀ δ₁])
  let v : ℝ → ℝ := fun σ ↦ (γ σ).1; let Q : ℝ → ℝ := fun σ ↦ (γ σ).2
  have hv_ne : ∀ σ ∈ Set.Ioo (σ₀ - δ) (σ₀ + δ), v σ ≠ 0 := fun σ hσ ↦ hball₁ σ (hsub₁ hσ)
  refine ⟨δ, hδ, v, Q, by simp [v, hγ0], by simp [Q, hγ0], hv_ne, ?_, ?_⟩
  · rw [isDesingularisedReducedSol_iff]; intro σ hσ
    have hcomp : HasDerivAt γ (F (γ σ)) σ := hγ_sol σ (hsub₀ hσ)
    have hdv : HasDerivAt v (Q σ) σ := by
      simpa [v, Q, F, Function.comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hcomp
    have hdQ : HasDerivAt Q
        (-mprPsiDeriv c_r Δ J (v σ) * (ηBar + mprPsi c_r Δ J (v σ))) σ := by
      simpa [v, Q, F, Function.comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hcomp
    rw [← deriv_mprPsi_eq (hv_ne σ hσ)] at hdQ
    exact ⟨hv_ne σ hσ, hdv, hdQ⟩
  · intro v' Q' hv'0 hQ'0 hv'_ne hdrs'
    rw [isDesingularisedReducedSol_iff] at hdrs'
    let γ' : ℝ → ℝ × ℝ := fun σ ↦ (v' σ, Q' σ)
    have heq := isPreconnected_Ioo.ode_eqOn_of_contDiffAt (V := F ∘ Prod.snd)
      (fun σ hσ ↦ (hF.contDiffAt (hU.mem_nhds (hv'_ne σ hσ))).comp (σ, γ' σ) contDiffAt_snd)
      (show σ₀ ∈ Set.Ioo (σ₀ - δ) (σ₀ + δ) from ⟨by linarith, by linarith⟩)
      (show γ' σ₀ = γ σ₀ by simp [γ', hv'0, hQ'0, hγ0])
      (fun σ hσ ↦ by
        obtain ⟨_, hdv', hdQ'⟩ := hdrs' σ hσ
        rw [deriv_mprPsi_eq (hv'_ne σ hσ)] at hdQ'
        exact (hdv'.prodMk hdQ').hasDerivWithinAt)
      (fun σ hσ ↦ (hγ_sol σ (hsub₀ hσ)).hasDerivWithinAt)
    exact ⟨fun σ hσ ↦ congrArg Prod.fst (heq hσ), fun σ hσ ↦ congrArg Prod.snd (heq hσ)⟩

private def drsEnergy (c_r Δ J ηBar : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 + (ηBar + mprPsi c_r Δ J p.1) ^ 2

private def drsVecField (c_r Δ J ηBar s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (s * p.2, -s * mprPsiDeriv c_r Δ J p.1 * (ηBar + mprPsi c_r Δ J p.1))

private lemma contDiffOn_drsVecField (c_r Δ J ηBar s : ℝ) :
    ContDiffOn ℝ 1 (drsVecField c_r Δ J ηBar s) {p : ℝ × ℝ | p.1 < 0} :=
  (contDiffOn_const.mul contDiffOn_snd).prodMk
    ((contDiffOn_const.mul ((contDiffOn_mprPsiDeriv c_r Δ J).comp contDiffOn_fst
      fun _ hp ↦ ne_of_lt hp)).mul
      (contDiffOn_const.add ((contDiffOn_mprPsi c_r Δ J).comp contDiffOn_fst
        fun _ hp ↦ ne_of_lt hp)))

private lemma drs_mem_compactBox_of_energy_le {c_r Δ J ηBar E₀ v Q : ℝ}
    (hc : 0 < c_r) (hΔ : 0 < Δ) (hE₀ : 0 ≤ E₀) (hv : v < 0)
    (hH : drsEnergy c_r Δ J ηBar (v, Q) ≤ E₀) :
    let M : ℝ := E₀ + 1 + |ηBar|
    let A : ℝ := c_r * Δ ^ 2 / (4 * Real.pi ^ 2)
    let B : ℝ := |J * Δ| / (2 * Real.pi)
    let a : ℝ := min 1 (A / (2 * (1 + M + B)))
    let R : ℝ := max 1 (M + A + B + 1)
    (v, Q) ∈ Set.Icc (-R) (-a) ×ˢ Set.Icc (-(E₀ + 1)) (E₀ + 1) := by
  intro M A B a R
  dsimp only [drsEnergy] at hH
  have hQ_sq : Q ^ 2 ≤ E₀ := by nlinarith [sq_nonneg (ηBar + mprPsi c_r Δ J v)]
  have hψ_sq : (ηBar + mprPsi c_r Δ J v) ^ 2 ≤ E₀ := by nlinarith [sq_nonneg Q]
  have hQ_bd : -(E₀ + 1) ≤ Q ∧ Q ≤ E₀ + 1 := ⟨by nlinarith, by nlinarith⟩
  have hψ_bd : -M ≤ mprPsi c_r Δ J v ∧ mprPsi c_r Δ J v ≤ M := by
    have h1 : -(E₀ + 1) ≤ ηBar + mprPsi c_r Δ J v := by nlinarith
    have h2 : ηBar + mprPsi c_r Δ J v ≤ E₀ + 1 := by nlinarith
    exact ⟨by linarith [le_abs_self ηBar], by linarith [neg_abs_le ηBar]⟩
  set u : ℝ := -v
  have hu : 0 < u := neg_pos.mpr hv
  have hA : 0 < A := by dsimp only [A]; positivity [Real.pi_pos]
  have hB : 0 ≤ B := by dsimp only [B]; positivity [Real.pi_pos]
  have hM : 0 < M := by dsimp only [M]; linarith [abs_nonneg ηBar]
  have hJ_le : J * Δ / (2 * Real.pi) ≤ B :=
    div_le_div_of_nonneg_right (le_abs_self _) (by positivity [Real.pi_pos])
  have hJ_ge : -B ≤ J * Δ / (2 * Real.pi) := by
    dsimp only [B]; rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le (J * Δ)) (by positivity [Real.pi_pos])
  have hψ_u : mprPsi c_r Δ J v = u ^ 2 - A / u ^ 2 + (J * Δ / (2 * Real.pi)) / u := by
    rw [mprPsi_apply, show v = -u by dsimp only [u]; ring]
    dsimp only [A]; field_simp [Real.pi_ne_zero, hu.ne']; ring
  refine ⟨⟨?_, ?_⟩, hQ_bd⟩
  · by_contra hlt; push Not at hlt
    have hu_gt_R : R < u := by linarith
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR2 : M + A + B + 1 ≤ R := le_max_right _ _
    have hu1 : 1 < u := lt_of_le_of_lt hR1 hu_gt_R
    have hAu : A / u ^ 2 ≤ A := div_le_self hA.le (by nlinarith)
    have hBu : B / u ≤ B := div_le_self hB hu1.le
    have hJu : -B / u ≤ (J * Δ / (2 * Real.pi)) / u := div_le_div_of_nonneg_right hJ_ge hu.le
    have hψ_lo : u ^ 2 - A - B ≤ mprPsi c_r Δ J v := by rw [hψ_u]; linarith [neg_div u B]
    nlinarith
  · by_contra hgt; push Not at hgt
    have hu_lt_a : u < a := by linarith
    have hu_lt_1 : u < 1 := lt_of_lt_of_le hu_lt_a (min_le_left _ _)
    have hu_lt_frac : u < A / (2 * (1 + M + B)) := lt_of_lt_of_le hu_lt_a (min_le_right _ _)
    have hden : 0 < 2 * (1 + M + B) := by linarith
    have hmul_lt : 2 * (1 + M + B) * u < A := by
      have := (lt_div_iff₀ hden).mp hu_lt_frac; linarith
    have hu2_ψ : u ^ 2 * mprPsi c_r Δ J v = u ^ 4 - A + (J * Δ / (2 * Real.pi)) * u := by
      rw [hψ_u]; field_simp [hu.ne']
    have hlo : -M * u ^ 2 ≤ u ^ 2 * mprPsi c_r Δ J v := by nlinarith [hψ_bd.1]
    have hhi : u ^ 2 * mprPsi c_r Δ J v ≤ u ^ 4 - A + B * u := by rw [hu2_ψ]; nlinarith
    have hu2_le : u ^ 2 ≤ u := by nlinarith
    have hu4_le : u ^ 4 ≤ u := by nlinarith [sq_nonneg u]
    nlinarith

private lemma drsEnergy_eq_of_Ico {c_r Δ J ηBar s v₀ Q₀ T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol (drsVecField c_r Δ J ηBar s)
      {p : ℝ × ℝ | p.1 < 0} (v₀, Q₀) T γ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    drsEnergy c_r Δ J ηBar (γ t) = drsEnergy c_r Δ J ηBar (γ 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hdg : ∀ u ∈ Set.Icc 0 t,
        HasDerivWithinAt (fun x ↦ drsEnergy c_r Δ J ηBar (γ x)) 0 (Set.Icc 0 t) u := by
      intro u hu
      have huT : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      have hγu : HasDerivWithinAt γ (drsVecField c_r Δ J ηBar s (γ u)) (Set.Icc 0 t) u :=
        (hγ.hasDerivWithinAt huT).mono (Icc_subset_Icc_right ht.2)
      have hdv : HasDerivWithinAt (fun x ↦ (γ x).1) (s * (γ u).2) (Set.Icc 0 t) u := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, drsVecField] using
          hasFDerivWithinAt_iff_hasDerivWithinAt.mp hγu.hasFDerivWithinAt.fst
      have hdQ : HasDerivWithinAt (fun x ↦ (γ x).2)
          (-s * mprPsiDeriv c_r Δ J (γ u).1 * (ηBar + mprPsi c_r Δ J (γ u).1))
          (Set.Icc 0 t) u := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, drsVecField] using
          hasFDerivWithinAt_iff_hasDerivWithinAt.mp hγu.hasFDerivWithinAt.snd
      have hdψ : HasDerivWithinAt (fun x ↦ ηBar + mprPsi c_r Δ J (γ x).1)
          (mprPsiDeriv c_r Δ J (γ u).1 * (s * (γ u).2)) (Set.Icc 0 t) u := by
        simpa [Function.comp_def] using
          ((hasDerivAt_mprPsi (hγ.mem_domain huT).ne).comp_hasDerivWithinAt u hdv).const_add ηBar
      convert (hdQ.mul hdQ).add (hdψ.mul hdψ) using 1
      · ext x; simp only [drsEnergy, Pi.add_apply, Pi.mul_apply]; ring
      · ring
    exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun u hu ↦ (hdg u hu).differentiableWithinAt)
      (fun u hu ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
          (hdg u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht_pos u hu))
      ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩

private lemma existsUnique_drs_globalForward_of_neg
    (c_r Δ J ηBar s v₀ Q₀ : ℝ) (hc : 0 < c_r) (hΔ : 0 < Δ) (hv₀ : v₀ < 0) :
    ∃ γ : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (drsVecField c_r Δ J ηBar s)
        {p : ℝ × ℝ | p.1 < 0} (v₀, Q₀) γ ∧
      ∀ δ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (drsVecField c_r Δ J ηBar s)
          {p : ℝ × ℝ | p.1 < 0} (v₀, Q₀) δ →
        Set.EqOn δ γ (Set.Ici 0) := by
  let E₀ : ℝ := drsEnergy c_r Δ J ηBar (v₀, Q₀)
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀, drsEnergy]; positivity
  let M : ℝ := E₀ + 1 + |ηBar|
  let A : ℝ := c_r * Δ ^ 2 / (4 * Real.pi ^ 2)
  let B : ℝ := |J * Δ| / (2 * Real.pi)
  let a : ℝ := min 1 (A / (2 * (1 + M + B)))
  let R : ℝ := max 1 (M + A + B + 1)
  have ha : 0 < a := lt_min one_pos (div_pos (by dsimp only [A]; positivity [Real.pi_pos])
    (by dsimp only [M, B]; linarith [abs_nonneg ηBar,
      show 0 ≤ |J * Δ| / (2 * Real.pi) by positivity [Real.pi_pos]]))
  let K : Set (ℝ × ℝ) := Set.Icc (-R) (-a) ×ˢ Set.Icc (-(E₀ + 1)) (E₀ + 1)
  have hset : {p : ℝ × ℝ | p.1 < 0} = Set.Iio (0 : ℝ) ×ˢ Set.univ := by ext; simp
  have hlip : LocallyLipschitzOn {p : ℝ × ℝ | p.1 < 0} (drsVecField c_r Δ J ηBar s) :=
    (contDiffOn_drsVecField c_r Δ J ηBar s).locallyLipschitzOn
      (hset ▸ (convex_Iio 0).prod convex_univ)
  obtain ⟨γ, hγ_sol, -, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    (isOpen_Iio.preimage continuous_fst) hlip (isCompact_Icc.prod isCompact_Icc)
    (fun p hp ↦ lt_of_le_of_lt hp.1.2 (neg_lt_zero.mpr ha))
    (drs_mem_compactBox_of_energy_le hc hΔ hE₀ hv₀ le_rfl)
    (fun T _ δ hδ t ht ↦ drs_mem_compactBox_of_energy_le hc hΔ hE₀ (hδ.mem_domain ht)
      (le_of_eq ((drsEnergy_eq_of_Ico hδ ht).trans (by rw [hδ.apply_zero]))))
  exact ⟨γ, hγ_sol, huniq⟩

/-- Global initial-value existence and uniqueness on `ℝ` for the desingularised reduced system
(`eq:DRS`, `ade_excitability.tex`, lines 754–759) on `{v < 0}` whenever `c_r > 0`, `Δ > 0`, and
`v₀ < 0`, proved via conservation of `Q^2 + (ηBar + ψ(v))^2` and compact trapping forward and
backward in time. -/
theorem existsUnique_isDesingularisedReducedSol_univ_of_neg
    (c_r Δ J ηBar σ₀ v₀ Q₀ : ℝ) (hc : 0 < c_r) (hΔ : 0 < Δ) (hv₀ : v₀ < 0) :
    ∃ v Q : ℝ → ℝ,
      v σ₀ = v₀ ∧ Q σ₀ = Q₀ ∧
      (∀ σ : ℝ, v σ < 0) ∧
      IsDesingularisedReducedSol c_r Δ J ηBar v Q Set.univ ∧
      ∀ v' Q' : ℝ → ℝ,
        v' σ₀ = v₀ → Q' σ₀ = Q₀ →
        (∀ σ : ℝ, v' σ ≠ 0) →
        IsDesingularisedReducedSol c_r Δ J ηBar v' Q' Set.univ →
        v' = v ∧ Q' = Q := by
  obtain ⟨γ_pos, hpos, huniq_pos⟩ :=
    existsUnique_drs_globalForward_of_neg c_r Δ J ηBar 1 v₀ Q₀ hc hΔ hv₀
  obtain ⟨γ_neg, hneg, huniq_neg⟩ :=
    existsUnique_drs_globalForward_of_neg c_r Δ J ηBar (-1) v₀ Q₀ hc hΔ hv₀
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γ_pos t else γ_neg (-t)
  have hγ0 : γ 0 = (v₀, Q₀) := by simp [γ, hpos.apply_zero]
  have hγ_neg_val : ∀ t : ℝ, (γ t).1 < 0 := fun t ↦ by
    by_cases ht : 0 ≤ t
    · simpa [γ, ht] using hpos.mem_domain ht
    · simpa [γ, ht] using hneg.mem_domain (neg_nonneg.mpr (not_le.mp ht).le)
  have hF_neg : ∀ p : ℝ × ℝ,
      (-1 : ℝ) • drsVecField c_r Δ J ηBar (-1) p = drsVecField c_r Δ J ηBar 1 p := fun p ↦ by
    ext <;> simp only [drsVecField, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (drsVecField c_r Δ J ηBar 1 (γ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hd := (hneg.hasDerivAt (neg_pos.mpr ht)).scomp t (hasDerivAt_neg t)
      rw [hF_neg] at hd
      have hγt : γ t = γ_neg (-t) := by simp [γ, not_le.mpr ht]
      rw [hγt]
      exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht)
        fun u hu ↦ by simp [γ, not_le.mpr hu])
    · have hpos_within : HasDerivWithinAt γ (drsVecField c_r Δ J ηBar 1 (γ 0)) (Set.Ici 0) 0 := by
        simpa [γ, hpos.apply_zero] using (hpos.hasDerivWithinAt le_rfl).congr
          (fun u (hu : 0 ≤ u) ↦ by simp [hu]) (by simp)
      have hmaps : MapsTo Neg.neg (Set.Iic (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
        fun _ hu ↦ neg_nonneg.mpr hu
      have hneg0 : HasDerivWithinAt γ_neg
          (drsVecField c_r Δ J ηBar (-1) (γ_neg (-0))) (Set.Ici 0) (-0) := by
        simpa only [neg_zero] using hneg.hasDerivWithinAt le_rfl
      have hneg_at : HasDerivWithinAt (fun u ↦ γ_neg (-u))
          (drsVecField c_r Δ J ηBar 1 (γ 0)) (Set.Iic 0) 0 := by
        have hd := hneg0.scomp 0 (hasDerivAt_neg 0).hasDerivWithinAt hmaps
        simpa only [Function.comp_def, neg_zero, hF_neg, hneg.apply_zero, hγ0] using hd
      have hneg_within : HasDerivWithinAt γ (drsVecField c_r Δ J ηBar 1 (γ 0)) (Set.Iic 0) 0 := by
        refine hneg_at.congr
          (fun u (hu : u ≤ 0) ↦ ?_) (by simp [γ, hpos.apply_zero, hneg.apply_zero])
        rcases eq_or_lt_of_le hu with rfl | hlt
        · simp [γ, hpos.apply_zero, hneg.apply_zero]
        · simp [γ, not_le.mpr hlt]
      rw [hasDerivAt_iff_tendsto_slope]
      have hlt : Tendsto (slope γ 0) (𝓝[<] 0) (𝓝 (drsVecField c_r Δ J ηBar 1 (γ 0))) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hneg_within).mono_left
          (nhdsWithin_mono 0 fun _ hx ↦ ⟨le_of_lt hx, ne_of_lt hx⟩)
      have hgt : Tendsto (slope γ 0) (𝓝[>] 0) (𝓝 (drsVecField c_r Δ J ηBar 1 (γ 0))) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hpos_within).mono_left
          (nhdsWithin_mono 0 fun _ hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩)
      have hsup := hlt.sup hgt
      rwa [← nhdsWithin_union, Set.Iio_union_Ioi] at hsup
    · have hγt : γ t = γ_pos t := by simp [γ, ht.le]
      rw [hγt]
      exact (hpos.hasDerivAt ht).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht)
        fun u hu ↦ by simp [γ, hu.le])
  let v : ℝ → ℝ := fun σ ↦ (γ (σ - σ₀)).1; let Q : ℝ → ℝ := fun σ ↦ (γ (σ - σ₀)).2
  refine ⟨v, Q, by simp [v, hγ0], by simp [Q, hγ0], fun σ ↦ hγ_neg_val (σ - σ₀), ?_, ?_⟩
  · rw [isDesingularisedReducedSol_iff]; intro σ _
    have hcomp : HasDerivAt (fun u ↦ γ (u - σ₀)) (drsVecField c_r Δ J ηBar 1 (γ (σ - σ₀))) σ := by
      simpa [Function.comp_def] using (hγ_deriv (σ - σ₀)).scomp σ ((hasDerivAt_id σ).sub_const σ₀)
    have hdv : HasDerivAt v (Q σ) σ := by
      simpa [v, Q, drsVecField, Function.comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hcomp
    have hdQ : HasDerivAt Q
        (-mprPsiDeriv c_r Δ J (v σ) * (ηBar + mprPsi c_r Δ J (v σ))) σ := by
      simpa [v, Q, drsVecField, Function.comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hcomp
    rw [← deriv_mprPsi_eq (hγ_neg_val (σ - σ₀)).ne] at hdQ
    exact ⟨(hγ_neg_val (σ - σ₀)).ne, hdv, hdQ⟩
  · intro v' Q' hv'0 hQ'0 hv'_ne hdrs'
    rw [isDesingularisedReducedSol_iff] at hdrs'
    have hv'_cont : Continuous v' :=
      continuous_iff_continuousAt.mpr fun σ ↦ (hdrs' σ trivial).2.1.continuousAt
    have hv'_neg : ∀ σ : ℝ, v' σ < 0 := by
      intro σ; by_contra hge; push Not at hge
      have h0_mem : (0 : ℝ) ∈ Set.Icc (v' σ₀) (v' σ) := ⟨by linarith [hv'0], hge⟩
      rcases le_total σ₀ σ with hle | hle
      · obtain ⟨c, -, hc0⟩ := intermediate_value_Icc hle hv'_cont.continuousOn h0_mem
        exact hv'_ne c hc0
      · obtain ⟨c, -, hc0⟩ := intermediate_value_Icc' hle hv'_cont.continuousOn h0_mem
        exact hv'_ne c hc0
    let δ_pos : ℝ → ℝ × ℝ := fun t ↦ (v' (σ₀ + t), Q' (σ₀ + t))
    let δ_neg : ℝ → ℝ × ℝ := fun t ↦ (v' (σ₀ - t), Q' (σ₀ - t))
    have heq_pos : Set.EqOn δ_pos γ_pos (Set.Ici 0) :=
      huniq_pos δ_pos ⟨by simp [δ_pos, hv'0, hQ'0], fun t _ ↦ hv'_neg (σ₀ + t), fun t _ ↦ by
        obtain ⟨_, hdv', hdQ'⟩ := hdrs' (σ₀ + t) trivial
        rw [deriv_mprPsi_eq (hv'_neg (σ₀ + t)).ne] at hdQ'
        have hsh : HasDerivAt (fun u : ℝ ↦ σ₀ + u) 1 t := (hasDerivAt_id t).const_add σ₀
        simpa [δ_pos, drsVecField, Function.comp_def] using
          ((hdv'.comp t hsh).prodMk (hdQ'.comp t hsh)).hasDerivWithinAt⟩
    have heq_neg : Set.EqOn δ_neg γ_neg (Set.Ici 0) :=
      huniq_neg δ_neg ⟨by simp [δ_neg, hv'0, hQ'0], fun t _ ↦ hv'_neg (σ₀ - t), fun t _ ↦ by
        obtain ⟨_, hdv', hdQ'⟩ := hdrs' (σ₀ - t) trivial
        rw [deriv_mprPsi_eq (hv'_neg (σ₀ - t)).ne] at hdQ'
        have hsh : HasDerivAt (fun u : ℝ ↦ σ₀ - u) (-1) t := (hasDerivAt_id t).const_sub σ₀
        have hcomp : HasDerivAt δ_neg (drsVecField c_r Δ J ηBar (-1) (δ_neg t)) t := by
          refine ((hdv'.comp t hsh).prodMk (hdQ'.comp t hsh)).congr_deriv ?_
          ext <;> dsimp only [δ_neg, drsVecField] <;> ring
        exact hcomp.hasDerivWithinAt⟩
    have hpt : ∀ σ : ℝ, v' σ = v σ ∧ Q' σ = Q σ := fun σ ↦ by
      by_cases hσ : 0 ≤ σ - σ₀
      · have h := heq_pos hσ
        simp only [δ_pos, v, Q, γ, ite_eq_left hσ, add_sub_cancel, Prod.ext_iff] at h ⊢
        exact h
      · have h := heq_neg (show 0 ≤ σ₀ - σ by linarith)
        have hsub : -(σ - σ₀) = σ₀ - σ := by ring
        simp only [δ_neg, v, Q, γ, ite_eq_right hσ, hsub, sub_sub_cancel, Prod.ext_iff] at h ⊢
        exact h
    exact ⟨funext fun σ ↦ (hpt σ).1, funext fun σ ↦ (hpt σ).2⟩

/-- Global-DRS to local-reduced-slow-ODE time reparametrization on `{v < 0}` away from folds
(`c_r > 0`, `Δ > 0`, `v₀ < 0`, `ψ'(v₀) ≠ 0`), directly instantiating
`reducedSlowODE_of_desingularised_inv` and `reducedSlowODE_of_desingularised` from
`CriticalManifold.lean` on the global `Set.univ` DRS solution. -/
theorem isReducedSlowODESol_of_desingularised_univ
    (c_r Δ J ηBar τ₀ σ₀ v₀ Q₀ : ℝ) (hc : 0 < c_r) (hΔ : 0 < Δ)
    (hv₀ : v₀ < 0) (hψ'₀ : mprPsiDeriv c_r Δ J v₀ ≠ 0) :
    ∃ v_drs Q_drs τ σ : ℝ → ℝ,
      v_drs σ₀ = v₀ ∧ Q_drs σ₀ = Q₀ ∧
      (∀ s : ℝ, v_drs s < 0) ∧
      IsDesingularisedReducedSol c_r Δ J ηBar v_drs Q_drs Set.univ ∧
      τ σ₀ = τ₀ ∧ σ τ₀ = σ₀ ∧
      (∀ s : ℝ, HasDerivAt τ (-mprPsiDeriv c_r Δ J (v_drs s)) s) ∧
      ∃ δ > 0,
        (∀ t ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ),
          mprPsiDeriv c_r Δ J (v_drs (σ t)) ≠ 0 ∧
          HasDerivAt σ (-mprPsiDeriv c_r Δ J (v_drs (σ t)))⁻¹ t) ∧
        IsReducedSlowODESol c_r Δ J ηBar (v_drs ∘ σ) (Q_drs ∘ σ)
          (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        ∀ (S : Set ℝ) (σ' : ℝ → ℝ),
          (∀ t ∈ S, mprPsiDeriv c_r Δ J (v_drs (σ' t)) ≠ 0) →
          (∀ t ∈ S, HasDerivAt σ' (-mprPsiDeriv c_r Δ J (v_drs (σ' t)))⁻¹ t) →
          IsReducedSlowODESol c_r Δ J ηBar (v_drs ∘ σ') (Q_drs ∘ σ') S := by
  obtain ⟨v_drs, Q_drs, hv0, hQ0, hv_neg, hdrs, -⟩ :=
    existsUnique_isDesingularisedReducedSol_univ_of_neg c_r Δ J ηBar σ₀ v₀ Q₀ hc hΔ hv₀
  have hdrs_u := (isDesingularisedReducedSol_iff c_r Δ J ηBar v_drs Q_drs Set.univ).mp hdrs
  let f : ℝ → ℝ := fun u ↦ -mprPsiDeriv c_r Δ J (v_drs u)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦
    ((hasDerivAt_mprPsiDeriv (hv_neg u).ne).continuousAt.comp
      (hdrs_u u trivial).2.1.continuousAt).neg
  let τ : ℝ → ℝ := fun u ↦ τ₀ + ∫ s in σ₀..u, f s
  have hτ_strict : ∀ u : ℝ, HasStrictDerivAt τ (f u) u := fun u ↦ by
    simpa [τ] using (intervalIntegral.integral_hasStrictDerivAt_right
      (hf_cont.intervalIntegrable σ₀ u) (hf_cont.stronglyMeasurableAtFilter _ _)
      hf_cont.continuousAt).const_add τ₀
  have hτ₀_val : τ σ₀ = τ₀ := by simp [τ]
  have hf₀_ne : f σ₀ ≠ 0 := neg_ne_zero.mpr (by rwa [hv0])
  let φ := (hτ_strict σ₀).hasStrictFDerivAt_equiv hf₀_ne
  let Φ := φ.toOpenPartialHomeomorph τ
  let σ : ℝ → ℝ := (hτ_strict σ₀).localInverse τ (f σ₀) σ₀ hf₀_ne
  have hσ_val : σ τ₀ = σ₀ := by simpa [σ, hτ₀_val] using φ.localInverse_apply_image
  have htarget_nhds : Φ.target ∈ 𝓝 τ₀ := Φ.open_target.mem_nhds
    (by simpa [Φ, φ, hτ₀_val] using φ.image_mem_toOpenPartialHomeomorph_target)
  have hψ'_nhds : ∀ᶠ t in 𝓝 τ₀, mprPsiDeriv c_r Δ J (v_drs (σ t)) ≠ 0 := by
    have hcont_ψ' : ContinuousAt (fun u ↦ mprPsiDeriv c_r Δ J (v_drs u)) σ₀ :=
      (hasDerivAt_mprPsiDeriv (hv_neg σ₀).ne).continuousAt.comp
        (hdrs_u σ₀ trivial).2.1.continuousAt
    exact ((hσ_val.symm ▸ hcont_ψ').comp
      (by simpa [σ, hτ₀_val] using φ.localInverse_continuousAt)).eventually_ne
      (by simpa [hσ_val, hv0] using hψ'₀)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (Filter.Eventually.and htarget_nhds hψ'_nhds)
  rw [Real.ball_eq_Ioo] at hball
  have hright_inv : ∀ t ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), ∀ᶠ u in 𝓝 t, τ (σ u) = u := fun t ht ↦ by
    have hev := Φ.eventually_right_inverse' (Φ.map_target (hball t ht).1)
    rwa [Φ.right_inv (hball t ht).1] at hev
  refine ⟨v_drs, Q_drs, τ, σ, hv0, hQ0, hv_neg, hdrs, hτ₀_val, hσ_val,
    fun s ↦ (hτ_strict s).hasDerivAt, δ, hδ,
    fun t ht ↦ ⟨(hball t ht).2, (hτ_strict (σ t)).hasDerivAt.of_local_left_inverse
      (Φ.continuousAt_symm (hball t ht).1) (neg_ne_zero.mpr (hball t ht).2) (hright_inv t ht)⟩,
    reducedSlowODE_of_desingularised_inv hdrs (fun t _ ↦ (hv_neg _).ne)
      (fun t ht ↦ (hball t ht).2) (fun t _ ↦ (hτ_strict (σ t)).hasDerivAt)
      (fun t ht ↦ Φ.continuousAt_symm (hball t ht).1) hright_inv,
    fun S σ' hψ' hσ' ↦ reducedSlowODE_of_desingularised hdrs (fun t _ ↦ (hv_neg _).ne) hψ' hσ'⟩

/-- Local time-reparametrization from a local solution of `eq:DRS` (`IsDesingularisedReducedSol`)
to the differentiated reduced slow ODE (`IsReducedSlowODESol`) away from folds (`ψ'(v₀) ≠ 0`):
defining `τ(σ) = τ₀ + ∫ u in σ₀..σ, -ψ'(v_drs u)` yields `HasStrictDerivAt τ (-ψ'(v₀)) σ₀` and a
local inverse `σ` with `HasStrictDerivAt σ (-ψ'(v₀))⁻¹ τ₀` such that `(v_drs ∘ σ, Q_drs ∘ σ)`
solves `IsReducedSlowODESol` on an open interval `(τ₀ - δ, τ₀ + δ)`. -/
theorem isReducedSlowODESol_of_desingularised_local
    {c_r Δ J ηBar τ₀ σ₀ δ_drs : ℝ} {v_drs Q_drs : ℝ → ℝ}
    (hδ_drs : 0 < δ_drs)
    (hv_ne : ∀ σ ∈ Set.Ioo (σ₀ - δ_drs) (σ₀ + δ_drs), v_drs σ ≠ 0)
    (hψ'₀ : mprPsiDeriv c_r Δ J (v_drs σ₀) ≠ 0)
    (hdrs : IsDesingularisedReducedSol c_r Δ J ηBar v_drs Q_drs
      (Set.Ioo (σ₀ - δ_drs) (σ₀ + δ_drs))) :
    ∃ σ : ℝ → ℝ,
      HasStrictDerivAt
        (fun u ↦ τ₀ + ∫ s in σ₀..u, -mprPsiDeriv c_r Δ J (v_drs s))
        (-mprPsiDeriv c_r Δ J (v_drs σ₀)) σ₀ ∧
      HasStrictDerivAt σ (-mprPsiDeriv c_r Δ J (v_drs σ₀))⁻¹ τ₀ ∧
      σ τ₀ = σ₀ ∧
      ∃ δ > 0,
        (∀ t ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ),
          σ t ∈ Set.Ioo (σ₀ - δ_drs) (σ₀ + δ_drs) ∧
          v_drs (σ t) ≠ 0 ∧
          mprPsiDeriv c_r Δ J (v_drs (σ t)) ≠ 0 ∧
          HasDerivAt σ (-mprPsiDeriv c_r Δ J (v_drs (σ t)))⁻¹ t) ∧
        IsReducedSlowODESol c_r Δ J ηBar (v_drs ∘ σ) (Q_drs ∘ σ)
          (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  rw [isDesingularisedReducedSol_iff] at hdrs
  let I_drs : Set ℝ := Set.Ioo (σ₀ - δ_drs) (σ₀ + δ_drs)
  have hσ₀_mem : σ₀ ∈ I_drs := ⟨by linarith, by linarith⟩
  let f : ℝ → ℝ := fun u ↦ -mprPsiDeriv c_r Δ J (v_drs u)
  have hf_cont_at : ∀ u ∈ I_drs, ContinuousAt f u := fun u hu ↦
    ((HasDerivAt.continuousAt (hasDerivAt_mprPsiDeriv (hv_ne u hu))).comp
      (HasDerivAt.continuousAt (hdrs u hu).2.1)).neg
  have hf_cont : ContinuousOn f I_drs := fun u hu ↦ (hf_cont_at u hu).continuousWithinAt
  let τ : ℝ → ℝ := fun u ↦ τ₀ + ∫ s in σ₀..u, f s
  have hτ_strict_at : ∀ u ∈ I_drs, HasStrictDerivAt τ (f u) u := fun u hu ↦ by
    have hint := (hf_cont.mono ((convex_Ioo (σ₀ - δ_drs) (σ₀ + δ_drs)).ordConnected.uIcc_subset
      hσ₀_mem hu)).intervalIntegrable (μ := MeasureTheory.volume)
    simpa [τ] using (intervalIntegral.integral_hasStrictDerivAt_right hint
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu) (hf_cont_at u hu)).const_add τ₀
  have hτ₀_strict : HasStrictDerivAt τ (f σ₀) σ₀ := hτ_strict_at σ₀ hσ₀_mem
  have hτ₀_val : τ σ₀ = τ₀ := by simp [τ]
  have hf₀_ne : f σ₀ ≠ 0 := neg_ne_zero.mpr hψ'₀
  let φ := hτ₀_strict.hasStrictFDerivAt_equiv hf₀_ne
  let Φ := φ.toOpenPartialHomeomorph τ
  let σ : ℝ → ℝ := hτ₀_strict.localInverse τ (f σ₀) σ₀ hf₀_ne
  have hσ_strict : HasStrictDerivAt σ (f σ₀)⁻¹ τ₀ := by
    simpa [σ, hτ₀_val] using hτ₀_strict.to_localInverse hf₀_ne
  have hσ_val : σ τ₀ = σ₀ := by simpa [σ, hτ₀_val] using φ.localInverse_apply_image
  have htarget_nhds : Φ.target ∈ 𝓝 τ₀ := Φ.open_target.mem_nhds
    (by simpa [Φ, φ, hτ₀_val] using φ.image_mem_toOpenPartialHomeomorph_target)
  have hmem_nhds : ∀ᶠ t in 𝓝 τ₀, σ t ∈ I_drs :=
    (by simpa [σ, hτ₀_val] using φ.localInverse_tendsto : Tendsto σ (𝓝 τ₀) (𝓝 σ₀))
      (isOpen_Ioo.mem_nhds hσ₀_mem)
  have hψ'_nhds : ∀ᶠ t in 𝓝 τ₀, mprPsiDeriv c_r Δ J (v_drs (σ t)) ≠ 0 := by
    have hcont_ψ' : ContinuousAt (fun u ↦ mprPsiDeriv c_r Δ J (v_drs u)) σ₀ :=
      (HasDerivAt.continuousAt (hasDerivAt_mprPsiDeriv (hv_ne σ₀ hσ₀_mem))).comp
        (HasDerivAt.continuousAt (hdrs σ₀ hσ₀_mem).2.1)
    exact ((hσ_val.symm ▸ hcont_ψ').comp (by
      simpa [σ, hτ₀_val] using φ.localInverse_continuousAt)).eventually_ne
        (by simpa [hσ_val] using hψ'₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and htarget_nhds (hmem_nhds.and hψ'_nhds))
  rw [Real.ball_eq_Ioo] at hball
  have hσ_deriv : ∀ t ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ),
      σ t ∈ I_drs ∧ v_drs (σ t) ≠ 0 ∧ mprPsiDeriv c_r Δ J (v_drs (σ t)) ≠ 0 ∧
      HasDerivAt σ (-mprPsiDeriv c_r Δ J (v_drs (σ t)))⁻¹ t := by
    intro t ht; obtain ⟨ht_target, hσt_mem, hψ't⟩ := hball t ht
    have hright_inv : ∀ᶠ u in 𝓝 t, τ (σ u) = u := by
      have hev := Φ.eventually_right_inverse' (Φ.map_target ht_target)
      rwa [Φ.right_inv ht_target] at hev
    exact ⟨hσt_mem, hv_ne (σ t) hσt_mem, hψ't,
      (HasStrictDerivAt.hasDerivAt (hτ_strict_at (σ t) hσt_mem)).of_local_left_inverse
        (Φ.continuousAt_symm ht_target) (neg_ne_zero.mpr hψ't) hright_inv⟩
  refine ⟨σ, hτ₀_strict, hσ_strict, hσ_val, δ, hδ, hσ_deriv, ?_⟩
  rw [isReducedSlowODESol_iff]; intro t ht
  obtain ⟨hσt_mem, hvt_ne, hψ't, hdσ⟩ := hσ_deriv t ht
  obtain ⟨_, hdv_drs, hdQ_drs⟩ := hdrs (σ t) hσt_mem
  have hderiv_eq := deriv_mprPsi_eq (c_r := c_r) (Δ := Δ) (J := J) hvt_ne
  exact ⟨hvt_ne, Q_drs (σ t) * (-mprPsiDeriv c_r Δ J (v_drs (σ t)))⁻¹, hdv_drs.comp t hdσ,
    by simp only [Function.comp_apply, hderiv_eq]; field_simp [hψ't],
    (hdQ_drs.comp t hdσ).congr_deriv
      (by simp only [Function.comp_apply, hderiv_eq]; field_simp [hψ't])⟩

/-- Unconditional local initial-value existence for the differentiated reduced slow ODE
(`eq:slowSubs`) and reduced DAE (`eq:slowsub`) away from folds (`v₀ ≠ 0`, `ψ'(v₀) ≠ 0`). -/
theorem exists_isReducedSlowODESol_and_DAE_local
    (c_r Δ J ηBar τ₀ v₀ Q₀ : ℝ) (hv₀ : v₀ ≠ 0)
    (hψ'₀ : mprPsiDeriv c_r Δ J v₀ ≠ 0) :
    ∃ δ > 0, ∃ v K Q : ℝ → ℝ,
      v τ₀ = v₀ ∧ K τ₀ = -mprPsi c_r Δ J v₀ ∧ Q τ₀ = Q₀ ∧
      (∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), v τ ≠ 0) ∧
      IsReducedSlowODESol c_r Δ J ηBar v Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      IsReducedSlowDAESol c_r Δ J ηBar v K Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  obtain ⟨δ_drs, hδ_drs, v_drs, Q_drs, hv_drs0, hQ_drs0, hv_drs_ne, hdrs, -⟩ :=
    existsUnique_isDesingularisedReducedSol_local c_r Δ J ηBar 0 v₀ Q₀ hv₀
  obtain ⟨σ, -, -, hσ_val, δ, hδ, hσ_info, hslow⟩ :=
    isReducedSlowODESol_of_desingularised_local (τ₀ := τ₀) hδ_drs hv_drs_ne
      (by rwa [hv_drs0]) hdrs
  let v : ℝ → ℝ := v_drs ∘ σ; let K : ℝ → ℝ := fun τ ↦ -mprPsi c_r Δ J (v τ)
  let Q : ℝ → ℝ := Q_drs ∘ σ
  refine ⟨δ, hδ, v, K, Q, by simp [v, hσ_val, hv_drs0], by simp [K, v, hσ_val, hv_drs0],
    by simp [Q, hσ_val, hQ_drs0], fun τ hτ ↦ (hσ_info τ hτ).2.1, hslow, ?_⟩
  rw [isReducedSlowODESol_iff] at hslow; rw [isReducedSlowDAESol_iff]
  intro τ hτ
  obtain ⟨_, v', hdv, hv'_eq, hdQ⟩ := hslow τ hτ
  have hv_ne : v τ ≠ 0 := (hσ_info τ hτ).2.1
  have hd_psi := hasDerivAt_mprPsi (c_r := c_r) (Δ := Δ) (J := J) hv_ne
  rw [← deriv_mprPsi_eq hv_ne] at hd_psi
  have hdK : HasDerivAt K (-(deriv (mprPsi c_r Δ J) (v τ) * v')) τ := by
    simpa [K, v, Function.comp_def] using (hd_psi.comp τ hdv).fun_neg
  exact ⟨hv_ne, by simp [K],
    hdK.congr_deriv (by dsimp only [v, Q] at hv'_eq ⊢; linarith [hv'_eq]),
    hdQ.congr_deriv (by dsimp only [K]; ring)⟩

private lemma reducedSlowDAE_harmonic_unique {ηBar τ₀ δ : ℝ} {K₁ Q₁ K₂ Q₂ : ℝ → ℝ}
    (hδ : 0 < δ) (hK0 : K₁ τ₀ = K₂ τ₀) (hQ0 : Q₁ τ₀ = Q₂ τ₀)
    (h1 : ∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ),
      HasDerivAt K₁ (Q₁ τ) τ ∧ HasDerivAt Q₁ (-(K₁ τ - ηBar)) τ)
    (h2 : ∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ),
      HasDerivAt K₂ (Q₂ τ) τ ∧ HasDerivAt Q₂ (-(K₂ τ - ηBar)) τ) :
    Set.EqOn K₁ K₂ (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
    Set.EqOn Q₁ Q₂ (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  let E : ℝ → ℝ := fun τ ↦ (K₁ τ - K₂ τ) ^ 2 + (Q₁ τ - Q₂ τ) ^ 2
  have hdE : ∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), HasDerivAt E 0 τ := by
    intro τ hτ
    have hdK : HasDerivAt (fun u ↦ K₁ u - K₂ u) (Q₁ τ - Q₂ τ) τ := (h1 τ hτ).1.sub (h2 τ hτ).1
    have hdQ : HasDerivAt (fun u ↦ Q₁ u - Q₂ u) (-(K₁ τ - K₂ τ)) τ := by
      convert (h1 τ hτ).2.sub (h2 τ hτ).2 using 1; ring
    convert ((hdK.mul hdK).add (hdQ.mul hdQ)) using 1
    · ext u; simp only [E, Pi.add_apply, Pi.mul_apply]; ring
    · ring
  have hval : ∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), K₁ τ = K₂ τ ∧ Q₁ τ = Q₂ τ := by
    intro τ hτ
    have hconst := (convex_Ioo (τ₀ - δ) (τ₀ + δ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := E)
      (fun u hu ↦ (hdE u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
          (hdE u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioo _ _ u hu))
      hτ (show τ₀ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ) from ⟨by linarith, by linarith⟩)
    have hE0 : E τ = 0 := hconst.trans (by simp [E, hK0, hQ0])
    dsimp only [E] at hE0
    have hsq1 : 0 ≤ (K₁ τ - K₂ τ) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (Q₁ τ - Q₂ τ) ^ 2 := sq_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨fun τ hτ ↦ (hval τ hτ).1, fun τ hτ ↦ (hval τ hτ).2⟩

private lemma exists_open_nhd_mprPsi_injOn {c_r Δ J v₀ : ℝ}
    (hv₀ : v₀ ≠ 0) (hψ'₀ : mprPsiDeriv c_r Δ J v₀ ≠ 0) :
    ∃ U_v : Set ℝ, IsOpen U_v ∧ v₀ ∈ U_v ∧ (∀ x ∈ U_v, x ≠ 0) ∧
      Set.InjOn (mprPsi c_r Δ J) U_v := by
  have hcont : ContinuousAt (mprPsiDeriv c_r Δ J) v₀ := (hasDerivAt_mprPsiDeriv hv₀).continuousAt
  rcases lt_or_gt_of_ne hψ'₀ with hneg | hpos
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (IsOpen.mem_nhds isOpen_ne hv₀)
        (hcont.eventually_lt continuousAt_const hneg))
    rw [Real.ball_eq_Ioo] at hball
    refine ⟨Set.Ioo (v₀ - r) (v₀ + r), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      fun x hx ↦ (hball x hx).1, StrictAntiOn.injOn (strictAntiOn_of_deriv_neg
        (convex_Ioo (v₀ - r) (v₀ + r))
        (fun x hx ↦ (hasDerivAt_mprPsi (hball x hx).1).continuousAt.continuousWithinAt)
        fun x hx ↦ ?_)⟩
    rw [interior_Ioo] at hx; rw [deriv_mprPsi_eq (hball x hx).1]; exact (hball x hx).2
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (IsOpen.mem_nhds isOpen_ne hv₀)
        (continuousAt_const.eventually_lt hcont hpos))
    rw [Real.ball_eq_Ioo] at hball
    refine ⟨Set.Ioo (v₀ - r) (v₀ + r), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      fun x hx ↦ (hball x hx).1, StrictMonoOn.injOn (strictMonoOn_of_deriv_pos
        (convex_Ioo (v₀ - r) (v₀ + r))
        (fun x hx ↦ (hasDerivAt_mprPsi (hball x hx).1).continuousAt.continuousWithinAt)
        fun x hx ↦ ?_)⟩
    rw [interior_Ioo] at hx; rw [deriv_mprPsi_eq (hball x hx).1]; exact (hball x hx).2

/-- Local initial-value existence and uniqueness for the differentiated reduced slow ODE
(`eq:slowSubs`) and reduced DAE (`eq:slowsub`) away from folds (`v₀ ≠ 0`, `ψ'(v₀) ≠ 0`),
uniquely determining `(v, K, Q)` among trajectories remaining in an open neighborhood `U_v` of `v₀`
on which `ψ` is strictly monotone or strictly antitone. -/
theorem existsUnique_isReducedSlowODESol_and_DAE_local
    (c_r Δ J ηBar τ₀ v₀ Q₀ : ℝ) (hv₀ : v₀ ≠ 0)
    (hψ'₀ : mprPsiDeriv c_r Δ J v₀ ≠ 0) :
    ∃ δ > 0, ∃ U_v : Set ℝ, ∃ v K Q : ℝ → ℝ,
      IsOpen U_v ∧ v₀ ∈ U_v ∧ (∀ x ∈ U_v, x ≠ 0) ∧
      v τ₀ = v₀ ∧ K τ₀ = -mprPsi c_r Δ J v₀ ∧ Q τ₀ = Q₀ ∧
      (∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), v τ ∈ U_v) ∧
      IsReducedSlowODESol c_r Δ J ηBar v Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      IsReducedSlowDAESol c_r Δ J ηBar v K Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      (∀ v' K' Q' : ℝ → ℝ,
        v' τ₀ = v₀ → Q' τ₀ = Q₀ →
        (∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), v' τ ∈ U_v) →
        IsReducedSlowDAESol c_r Δ J ηBar v' K' Q' (Set.Ioo (τ₀ - δ) (τ₀ + δ)) →
        Set.EqOn v' v (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn K' K (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (τ₀ - δ) (τ₀ + δ))) ∧
      (∀ v' Q' : ℝ → ℝ,
        v' τ₀ = v₀ → Q' τ₀ = Q₀ →
        (∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), v' τ ∈ U_v) →
        IsReducedSlowODESol c_r Δ J ηBar v' Q' (Set.Ioo (τ₀ - δ) (τ₀ + δ)) →
        Set.EqOn v' v (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (τ₀ - δ) (τ₀ + δ))) := by
  obtain ⟨δ₀, hδ₀, v, K, Q, hv0, hK0, hQ0, _, hslow₀, hdae₀⟩ :=
    exists_isReducedSlowODESol_and_DAE_local c_r Δ J ηBar τ₀ v₀ Q₀ hv₀ hψ'₀
  rw [isReducedSlowODESol_iff] at hslow₀; rw [isReducedSlowDAESol_iff] at hdae₀
  obtain ⟨U_v, hUv_open, hv₀_mem, hUv_ne, hPsi_inj⟩ := exists_open_nhd_mprPsi_injOn hv₀ hψ'₀
  have hv_cont : ContinuousAt v τ₀ := by
    obtain ⟨-, dv, hdv, -, -⟩ := hslow₀ τ₀ ⟨by linarith, by linarith⟩
    exact hdv.continuousAt
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (hv_cont.eventually_mem (hUv_open.mem_nhds (by rwa [hv0])))
  rw [Real.ball_eq_Ioo] at hball₁
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hsub₀ : Set.Ioo (τ₀ - δ) (τ₀ + δ) ⊆ Set.Ioo (τ₀ - δ₀) (τ₀ + δ₀) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_left δ₀ δ₁]) (by linarith [min_le_left δ₀ δ₁])
  have hsub₁ : Set.Ioo (τ₀ - δ) (τ₀ + δ) ⊆ Set.Ioo (τ₀ - δ₁) (τ₀ + δ₁) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_right δ₀ δ₁]) (by linarith [min_le_right δ₀ δ₁])
  have huniq_dae : ∀ v' K' Q' : ℝ → ℝ, v' τ₀ = v₀ → Q' τ₀ = Q₀ →
      (∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), v' τ ∈ U_v) →
      IsReducedSlowDAESol c_r Δ J ηBar v' K' Q' (Set.Ioo (τ₀ - δ) (τ₀ + δ)) →
      Set.EqOn v' v (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      Set.EqOn K' K (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      Set.EqOn Q' Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
    intro v' K' Q' hv'0 hQ'0 hv'_Uv hdae'
    rw [isReducedSlowDAESol_iff] at hdae'
    have hK'0 : K' τ₀ = K τ₀ := by
      have h0 := (hdae' τ₀ ⟨by linarith, by linarith⟩).2.1; rw [hv'0] at h0; linarith [hK0]
    obtain ⟨hK_eq, hQ_eq⟩ := reducedSlowDAE_harmonic_unique hδ hK'0 (hQ'0.trans hQ0.symm)
      (fun τ hτ ↦ ⟨(hdae' τ hτ).2.2.1, (hdae' τ hτ).2.2.2⟩)
      (fun τ hτ ↦ ⟨(hdae₀ τ (hsub₀ hτ)).2.2.1, (hdae₀ τ (hsub₀ hτ)).2.2.2⟩)
    refine ⟨fun τ hτ ↦ hPsi_inj (hv'_Uv τ hτ) (hball₁ τ (hsub₁ hτ)) ?_, hK_eq, hQ_eq⟩
    have h1 := (hdae' τ hτ).2.1; have h2 := (hdae₀ τ (hsub₀ hτ)).2.1
    have hK := hK_eq hτ; linarith
  refine ⟨δ, hδ, U_v, v, K, Q, hUv_open, hv₀_mem, hUv_ne, hv0, hK0, hQ0,
    fun τ hτ ↦ hball₁ τ (hsub₁ hτ),
    by rw [isReducedSlowODESol_iff]; exact fun τ hτ ↦ hslow₀ τ (hsub₀ hτ),
    by rw [isReducedSlowDAESol_iff]; exact fun τ hτ ↦ hdae₀ τ (hsub₀ hτ),
    huniq_dae, ?_⟩
  intro v' Q' hv'0 hQ'0 hv'_Uv hslow'
  rw [isReducedSlowODESol_iff] at hslow'
  let K' : ℝ → ℝ := fun τ ↦ -mprPsi c_r Δ J (v' τ)
  have hdae' : IsReducedSlowDAESol c_r Δ J ηBar v' K' Q' (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
    rw [isReducedSlowDAESol_iff]; intro τ hτ
    obtain ⟨_, dv', hdv', hdv'_eq, hdQ'⟩ := hslow' τ hτ
    have hv'_ne : v' τ ≠ 0 := hUv_ne (v' τ) (hv'_Uv τ hτ)
    have hd_psi := hasDerivAt_mprPsi (c_r := c_r) (Δ := Δ) (J := J) hv'_ne
    rw [← deriv_mprPsi_eq hv'_ne] at hd_psi
    have hdK' : HasDerivAt K' (-(deriv (mprPsi c_r Δ J) (v' τ) * dv')) τ := by
      simpa [K', Function.comp_def] using (hd_psi.comp τ hdv').fun_neg
    exact ⟨hv'_ne, by simp [K'], hdK'.congr_deriv (by linarith),
      hdQ'.congr_deriv (by dsimp only [K']; ring)⟩
  obtain ⟨hv_eq, -, hQ_eq⟩ := huniq_dae v' K' Q' hv'0 hQ'0 hv'_Uv hdae'
  exact ⟨hv_eq, hQ_eq⟩

/-! ### Non-Equilibrium IVP Witnesses -/

private lemma exists_ne_of_hasDerivAt_ne_zero_Ioo {f : ℝ → ℝ} {δ d : ℝ} (hδ : 0 < δ)
    (hd : HasDerivAt f d 0) (hd0 : d ≠ 0) : ∃ t ∈ Set.Ioo (-δ) δ, f t ≠ f 0 := by
  by_contra hconst; push Not at hconst
  exact hd0 (hd.unique ((hasDerivAt_const 0 (f 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) hconst)))

/-- Explicit non-equilibrium benchmark witness (`c_r = π^2`, `Δ = 1`, `J = 15`, `ηBar = -5`) for
`IsDesingularisedReducedSol` starting at `(v₀, Q₀) = (-1, 1)` with `v'(0) = 1 ≠ 0`. -/
theorem exists_nonEquilibrium_drsSol :
    ∃ δ > 0, ∃ v Q : ℝ → ℝ,
      v 0 = -1 ∧ Q 0 = 1 ∧
      (∀ σ ∈ Set.Ioo (-δ) δ, v σ ≠ 0) ∧
      IsDesingularisedReducedSol (Real.pi ^ 2) 1 15 (-5) v Q (Set.Ioo (-δ) δ) ∧
      ∃ σ ∈ Set.Ioo (-δ) δ, v σ ≠ v 0 := by
  obtain ⟨δ, hδ, v, Q, hv0, hQ0, hv_ne, hdrs, -⟩ :=
    existsUnique_isDesingularisedReducedSol_local (Real.pi ^ 2) 1 15 (-5) 0 (-1) 1 (by norm_num)
  rw [zero_sub, zero_add] at hv_ne hdrs
  refine ⟨δ, hδ, v, Q, hv0, hQ0, hv_ne, hdrs, ?_⟩
  rw [isDesingularisedReducedSol_iff] at hdrs
  have hdv0 := (hdrs 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).2.1; rw [hQ0] at hdv0
  exact exists_ne_of_hasDerivAt_ne_zero_Ioo hδ hdv0 one_ne_zero

/-- Explicit global non-equilibrium benchmark witness (`c_r = π^2`, `Δ = 1`, `J = 15`, `ηBar = -5`)
for `IsDesingularisedReducedSol` on `ℝ` starting at `(v₀, Q₀) = (-1, 1)` with `v σ < 0` for all
`σ : ℝ` and `v'(0) = 1 ≠ 0`. -/
theorem exists_nonEquilibrium_drsSol_univ :
    ∃ v Q : ℝ → ℝ,
      v 0 = -1 ∧ Q 0 = 1 ∧
      (∀ σ : ℝ, v σ < 0) ∧
      IsDesingularisedReducedSol (Real.pi ^ 2) 1 15 (-5) v Q Set.univ ∧
      ∃ σ : ℝ, v σ ≠ v 0 := by
  obtain ⟨v, Q, hv0, hQ0, hv_neg, hdrs, -⟩ :=
    existsUnique_isDesingularisedReducedSol_univ_of_neg
      (Real.pi ^ 2) 1 15 (-5) 0 (-1) 1 (by positivity [Real.pi_pos]) one_pos (by norm_num)
  refine ⟨v, Q, hv0, hQ0, hv_neg, hdrs, ?_⟩
  rw [isDesingularisedReducedSol_iff] at hdrs
  have hdv0 := (hdrs 0 trivial).2.1; rw [hQ0] at hdv0
  obtain ⟨σ, -, hne⟩ := exists_ne_of_hasDerivAt_ne_zero_Ioo one_pos hdv0 one_ne_zero
  exact ⟨σ, hne⟩

/-- Explicit non-equilibrium benchmark witness (`c_r = π^2`, `Δ = 1`, `J = 15`, `ηBar = -5`) for
`IsReducedSlowODESol` and `IsReducedSlowDAESol` starting at `(v₀, Q₀) = (-1, 1)`. -/
theorem exists_nonEquilibrium_reducedSlowODESol_and_DAE :
    ∃ δ > 0, ∃ v K Q : ℝ → ℝ,
      v 0 = -1 ∧ K 0 = -mprPsi (Real.pi ^ 2) 1 15 (-1) ∧ Q 0 = 1 ∧
      (∀ τ ∈ Set.Ioo (-δ) δ, v τ ≠ 0) ∧
      IsReducedSlowODESol (Real.pi ^ 2) 1 15 (-5) v Q (Set.Ioo (-δ) δ) ∧
      IsReducedSlowDAESol (Real.pi ^ 2) 1 15 (-5) v K Q (Set.Ioo (-δ) δ) ∧
      ∃ τ ∈ Set.Ioo (-δ) δ, v τ ≠ v 0 := by
  have hψ' : mprPsiDeriv (Real.pi ^ 2) 1 15 (-1) < 0 := by
    rw [mprPsiDeriv_apply]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 15 * 1 / (2 * Real.pi * (-1) ^ 2) < 5 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : Real.pi ^ 2 * 1 ^ 2 / (2 * Real.pi ^ 2 * (-1) ^ 3) = -1 / 2 := by
      field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨δ, hδ, v, K, Q, hv0, hK0, hQ0, hv_ne, hslow, hdae⟩ :=
    exists_isReducedSlowODESol_and_DAE_local (Real.pi ^ 2) 1 15 (-5) 0 (-1) 1
      (by norm_num) hψ'.ne
  rw [zero_sub, zero_add] at hv_ne hslow hdae
  refine ⟨δ, hδ, v, K, Q, hv0, hK0, hQ0, hv_ne, hslow, hdae, ?_⟩
  obtain ⟨-, dv, hdv, hdv_eq, -⟩ :=
    (isReducedSlowODESol_iff ..).mp hslow 0 ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hdv_ne : dv ≠ 0 := by
    intro hdv0
    rw [hdv0, mul_zero, hQ0] at hdv_eq
    norm_num at hdv_eq
  exact exists_ne_of_hasDerivAt_ne_zero_Ioo hδ hdv hdv_ne

end
end
end Papers.arxiv_2203_08634
