module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11099.CharacteristicSystem

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Global Smooth Characteristic Flow, Boundedness Thresholds, and Periodic Quadrature

Formalization of the smooth global characteristic trajectory flow `charTraj`, forward boundedness
thresholds (Lemma 2 and the `d = 1` contrast), and periodic quadrature structure (Lemma 3 and
`\eqref{T}`) from Section 2 (Part 1) of Olga S. Rozanova, *On the behavior of multidimensional
radially symmetric solutions of the repulsive Euler-Poisson equations* (`arXiv:2201.11099v2`).

## Main declarations

* `charTraj`, `contDiffOn_charTraj`, `exists_isCharSolOn_Ici_bdd_iff`,
  `exists_isCharSolOn_Ici_bdd_dim_one_iff`: smooth global flow on `{G < 1 / d}` for `d ≥ 2`, sharp
  forward boundedness characterization `G₀ < 1 / d` for `d ≥ 2`, and the `d = 1` threshold
  `F₀ ^ 2 + 2 G₀ - 1 < 0`.
* `charRootNeg`, `charRootPos`, `charUpperF`, `charTrajectoryPeriod`, `ampPeriod`,
  `charTrajectoryPeriod_eq_integral`, `periodic_charTraj`, `least_period_charTraj`,
  `integral_charTraj_snd_eq_zero`: turning points, quadrature period formula, least positive
  period, and zero-mean velocity oscillation.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 2 Lemma 2 (`\label{P2}`, lines
359–370), 1D contrast (lines 372–377), and Lemma 3 (`\label{P3}`, `\eqref{T}`, lines 382–395).

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

public section

namespace Papers.arxiv_2201_11099

/-! ### 5. Smooth Global Trajectory `charTraj` and Forward Boundedness (Lemma 2) -/

private lemma one_sub_mul_pos_iff' {d : ℕ} (hd : 1 ≤ d) {G : ℝ} :
    0 < 1 - (d : ℝ) * G ↔ G < 1 / (d : ℝ) := by
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm, sub_pos]

private lemma charEnergy_le_of_compact_sublevel {d : ℕ} (hd : 2 ≤ d) (E : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧
      ∀ s : ℝ, 0 < s → newtonPotential d s ≤ E → s ∈ Icc a b := by
  obtain ⟨a₀, ha₀_pos, ha₀⟩ := eventually_nhdsWithin_iff.mp
    ((tendsto_newtonPotential_zero hd).eventually (Filter.eventually_ge_atTop (E + 1)))
    |> Metric.eventually_nhds_iff.mp
  let a := min (1 / 2 : ℝ) (a₀ / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_newtonPotential_atTop hd).eventually (Filter.eventually_ge_atTop (E + 1)))
  let b := max 1 (B₀ + 1)
  refine ⟨a, b, ha_pos, (min_le_left _ _).trans (by norm_num), le_max_left _ _,
    fun s hs_pos hsE ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt; push Not at hlt
    have hs_mem : dist s 0 < a₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
    linarith [ha₀ hs_mem hs_pos]
  · by_contra hgt; push Not at hgt
    linarith [hB₀ s (by linarith [le_max_right (1 : ℝ) (B₀ + 1)])]

private lemma isCompact_charEnergy_sublevel {d : ℕ} (hd : 2 ≤ d) (E : ℝ) :
    IsCompact {p : ℝ × ℝ | p.1 < 1 / (d : ℝ) ∧ charEnergy d p.1 p.2 ≤ E} := by
  obtain ⟨a, b, ha_pos, _, hb_ge1, hab⟩ := charEnergy_le_of_compact_sublevel hd E
  have hd1 : 1 ≤ d := by omega
  let Gmin := invNewtonCoord d a; let Gmax := invNewtonCoord d b
  let Fmax := Real.sqrt (2 * max E 0) / a
  have hK_box : IsCompact (Icc Gmin Gmax ×ˢ Icc (-Fmax) Fmax) := isCompact_Icc.prod isCompact_Icc
  have hsub : {p : ℝ × ℝ | p.1 < 1 / (d : ℝ) ∧ charEnergy d p.1 p.2 ≤ E} ⊆
      Icc Gmin Gmax ×ˢ Icc (-Fmax) Fmax := by
    rintro ⟨G, F⟩ ⟨hG, hE⟩
    have hs_pos : 0 < newtonCoord d G := newtonCoord_pos hd1 hG
    have hpot_le : newtonPotential d (newtonCoord d G) ≤ E := by
      rw [charEnergy_def] at hE
      linarith [show 0 ≤ (1 / 2 : ℝ) * (F * newtonCoord d G) ^ 2 by positivity]
    have hs_mem := hab (newtonCoord d G) hs_pos hpot_le
    have hm := (strictMonoOn_invNewtonCoord hd1).monotoneOn
    have hG_eq : invNewtonCoord d (newtonCoord d G) = G := invNewtonCoord_newtonCoord hd1 hG
    have hb_pos : 0 < b := zero_lt_one.trans_le hb_ge1
    have hG_mem : G ∈ Icc Gmin Gmax :=
      ⟨hG_eq ▸ hm ha_pos hs_pos hs_mem.1, hG_eq ▸ hm hs_pos hb_pos hs_mem.2⟩
    have hF_sq : F ^ 2 ≤ Fmax ^ 2 := by
      rw [charEnergy_def] at hE
      have hpot_nn := newtonPotential_nonneg hd1 hs_pos
      have h1 : (1 / 2 : ℝ) * (F * newtonCoord d G) ^ 2 ≤ max E 0 := by linarith [le_max_left E 0]
      have hFa : (F * a) ^ 2 ≤ (F * newtonCoord d G) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le hs_mem.1 2) (sq_nonneg F)
      have hFmax : Fmax ^ 2 = (2 * max E 0) / a ^ 2 := by
        dsimp [Fmax]; rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hFmax, le_div_iff₀ (sq_pos_of_pos ha_pos)]
      linarith [show (F * a) ^ 2 = F ^ 2 * a ^ 2 by ring]
    exact ⟨hG_mem, abs_le.mp ((sq_le_sq.mp (by simpa [sq_abs] using hF_sq)).trans_eq
      (abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) ha_pos.le)))⟩
  have hGmax_lt : Gmax < 1 / (d : ℝ) := invNewtonCoord_lt_inv_dim hd1 (zero_lt_one.trans_le hb_ge1)
  have hsub_half : Icc Gmin Gmax ×ˢ Icc (-Fmax) Fmax ⊆ {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} :=
    fun _ hp ↦ hp.1.2.trans_lt hGmax_lt
  refine IsCompact.of_isClosed_subset hK_box ?_ hsub
  have heq : {p : ℝ × ℝ | p.1 < 1 / (d : ℝ) ∧ charEnergy d p.1 p.2 ≤ E} =
      {p ∈ Icc Gmin Gmax ×ˢ Icc (-Fmax) Fmax | charEnergy d p.1 p.2 ≤ E} :=
    Set.ext fun p ↦ ⟨fun hp ↦ ⟨hsub hp, hp.2⟩, fun hp ↦ ⟨hsub_half hp.1, hp.2⟩⟩
  rw [heq]
  exact ((continuousOn_charEnergy hd1).mono hsub_half).preimage_isClosed_of_isClosed
    hK_box.isClosed isClosed_Iic

private noncomputable def energyCapRadius {d : ℕ} (hd : 2 ≤ d) (E : ℝ) : ℝ :=
  1 + max ((isCompact_charEnergy_sublevel hd E).exists_bound_of_continuousOn
    (continuous_norm.continuousOn : ContinuousOn (fun p : ℝ × ℝ ↦ ‖p‖) _)).choose 0

private lemma energyCapRadius_pos {d : ℕ} (hd : 2 ≤ d) (E : ℝ) : 0 < energyCapRadius hd E := by
  dsimp [energyCapRadius]; linarith [le_max_right
    ((isCompact_charEnergy_sublevel hd E).exists_bound_of_continuousOn
      (continuous_norm.continuousOn : ContinuousOn (fun p : ℝ × ℝ ↦ ‖p‖) _)).choose 0]

private lemma mem_box_energyCap {d : ℕ} (hd : 2 ≤ d) (E : ℝ) {p : ℝ × ℝ}
    (hp1 : p.1 < 1 / (d : ℝ)) (hpE : charEnergy d p.1 p.2 ≤ E) :
    |p.1| ≤ energyCapRadius hd E ∧ |p.2| ≤ energyCapRadius hd E := by
  let hB := (isCompact_charEnergy_sublevel hd E).exists_bound_of_continuousOn
    (continuous_norm.continuousOn : ContinuousOn (fun p : ℝ × ℝ ↦ ‖p‖) _)
  have hle : ‖‖p‖‖ ≤ hB.choose := hB.choose_spec p ⟨hp1, hpE⟩
  rw [Real.norm_of_nonneg (norm_nonneg p)] at hle
  have hR : ‖p‖ ≤ energyCapRadius hd E := by
    dsimp [energyCapRadius]; linarith [le_max_left hB.choose 0]
  exact ⟨(Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans hR,
    (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans hR⟩

private noncomputable def charBump1D {d : ℕ} (hd : 2 ≤ d) (E : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨energyCapRadius hd (E + 1), energyCapRadius hd (E + 1) + 1,
    energyCapRadius_pos hd (E + 1), by linarith⟩

private noncomputable def cutoffCharField {d : ℕ} (hd : 2 ≤ d) (E : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (charBump1D hd E p.1 * charBump1D hd E p.2) • charVecField d p

private lemma cutoffCharField_eq_of_le {d : ℕ} (hd : 2 ≤ d) (E : ℝ) {p : ℝ × ℝ}
    (hp1 : p.1 < 1 / (d : ℝ)) (hpE : charEnergy d p.1 p.2 ≤ E + 1) :
    cutoffCharField hd E p = charVecField d p := by
  have hbox := mem_box_energyCap hd (E + 1) hp1 hpE
  have h1 : p.1 ∈ Metric.closedBall (0 : ℝ) (charBump1D hd E).rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, charBump1D] using hbox.1
  have h2 : p.2 ∈ Metric.closedBall (0 : ℝ) (charBump1D hd E).rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, charBump1D] using hbox.2
  rw [cutoffCharField, (charBump1D hd E).one_of_mem_closedBall h1,
    (charBump1D hd E).one_of_mem_closedBall h2, mul_one, one_smul]

private lemma contDiff_cutoffCharField {d : ℕ} (hd : 2 ≤ d) (E : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffCharField hd E) :=
  (((charBump1D hd E).contDiff.comp contDiff_fst).mul
    ((charBump1D hd E).contDiff.comp contDiff_snd)).smul (contDiff_charVecField d)

private lemma hasCompactSupport_cutoffCharField {d : ℕ} (hd : 2 ≤ d) (E : ℝ) :
    HasCompactSupport (cutoffCharField hd E) := by
  let R := (charBump1D hd E).rOut
  refine HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-R) R ×ˢ Icc (-R) R)) fun p hp ↦ ?_
  by_cases h1 : |p.1| < R
  · by_cases h2 : |p.2| < R
    · exact False.elim (hp ⟨abs_le.mp h1.le, abs_le.mp h2.le⟩)
    · have hz := (charBump1D hd E).zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.mp h2)
      simp [cutoffCharField, hz]
  · have hz := (charBump1D hd E).zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.mp h1)
    simp [cutoffCharField, hz]

private lemma lipschitzWith_cutoffCharField {d : ℕ} (hd : 2 ≤ d) (E : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffCharField hd E) := by
  have hcs : HasCompactSupport (fderiv ℝ (cutoffCharField hd E)) :=
    (hasCompactSupport_cutoffCharField hd E).fderiv ℝ
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖fderiv ℝ (cutoffCharField hd E) p‖) :=
    ((contDiff_cutoffCharField hd E).continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := hcont.bddAbove_range_of_hasCompactSupport (hcs.comp_left norm_zero)
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  refine ⟨K, lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_cutoffCharField hd E).differentiable (by simp)) fun p ↦ ?_⟩
  change (‖fderiv ℝ (cutoffCharField hd E) p‖₊ : ℝ) ≤ (K : ℝ)
  rw [coe_nnNorm]
  exact (hC (mem_range_self p)).trans (le_max_left C 0)

private noncomputable def cutoffCharFlow {d : ℕ} (hd : 2 ≤ d) (E : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ :=
  ODE.globalSolution (cutoffCharField hd E) (lipschitzWith_cutoffCharField hd E).choose_spec p t

private lemma cutoffCharFlow_zero {d : ℕ} (hd : 2 ≤ d) (E : ℝ) (p : ℝ × ℝ) :
    cutoffCharFlow hd E p 0 = p := ODE.globalSolution_zero _ _ _

private lemma cutoffCharFlow_add {d : ℕ} (hd : 2 ≤ d) (E : ℝ) (p : ℝ × ℝ) (t u : ℝ) :
    cutoffCharFlow hd E p (t + u) = cutoffCharFlow hd E (cutoffCharFlow hd E p t) u :=
  ODE.globalSolution_add _ _ _ _ _

private lemma hasDerivAt_cutoffCharFlow {d : ℕ} (hd : 2 ≤ d) (E : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (cutoffCharFlow hd E p) (cutoffCharField hd E (cutoffCharFlow hd E p t)) t :=
  ODE.hasDerivAt_globalSolution _ _ _ _

private lemma contDiff_cutoffCharFlow {d : ℕ} (hd : 2 ≤ d) (E : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ cutoffCharFlow hd E q.1 q.2) := by
  have h := ODE.contDiff_globalSolution (n := ⊤) (cutoffCharField hd E)
    (lipschitzWith_cutoffCharField hd E).choose_spec
    (by simpa using contDiff_cutoffCharField hd E)
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  rw [htop] at h
  exact h

private lemma isCharSol_and_lt_of_cutoff {d : ℕ} (hd : 2 ≤ d) (E : ℝ) {p₀ : ℝ × ℝ}
    (hp₀_lt : p₀.1 < 1 / (d : ℝ)) (hp₀_E : charEnergy d p₀.1 p₀.2 ≤ E) :
    IsCharSol d (fun t ↦ (cutoffCharFlow hd E p₀ t).1) (fun t ↦ (cutoffCharFlow hd E p₀ t).2) ∧
      (∀ t, (cutoffCharFlow hd E p₀ t).1 < 1 / (d : ℝ)) ∧
      (∀ t, charEnergy d (cutoffCharFlow hd E p₀ t).1 (cutoffCharFlow hd E p₀ t).2 =
        charEnergy d p₀.1 p₀.2) := by
  have hd1 : 1 ≤ d := by omega
  let γ := cutoffCharFlow hd E p₀
  let G : ℝ → ℝ := fun t ↦ (γ t).1; let F : ℝ → ℝ := fun t ↦ (γ t).2
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply _ _ _
  have hγ0 : γ 0 = p₀ := cutoffCharFlow_zero hd E p₀
  let S : Set ℝ := {t : ℝ | G t < 1 / (d : ℝ) ∧ charEnergy d (G t) (F t) ≤ E}
  have hS0 : (0 : ℝ) ∈ S := by
    change (γ 0).1 < 1 / (d : ℝ) ∧ charEnergy d (γ 0).1 (γ 0).2 ≤ E
    rw [hγ0]; exact ⟨hp₀_lt, hp₀_E⟩
  have hU_open : IsOpen {p : ℝ × ℝ | p.1 < 1 / (d : ℝ) ∧ charEnergy d p.1 p.2 < E + 1} :=
    (continuousOn_charEnergy hd1).isOpen_inter_preimage
      (isOpen_lt continuous_fst continuous_const) isOpen_Iio
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
    have ht₀_U : γ t₀ ∈ {p : ℝ × ℝ | p.1 < 1 / (d : ℝ) ∧ charEnergy d p.1 p.2 < E + 1} :=
      ⟨ht₀.1, lt_of_le_of_lt ht₀.2 (by linarith)⟩
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds ht₀_U))
    refine Filter.mem_of_superset (Ioo_mem_nhds (sub_lt_self t₀ hε) (lt_add_of_pos_right t₀ hε))
      fun t ht ↦ ?_
    have hI_U : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε),
        G s < 1 / (d : ℝ) ∧ charEnergy d (G s) (F s) < E + 1 := fun s hs ↦
      hε_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hI_sol : IsCharSolOn d (Ioo (t₀ - ε) (t₀ + ε)) G F :=
        (isCharSolOn_iff d (Ioo (t₀ - ε) (t₀ + ε)) G F).mpr fun s hs ↦ by
      have hsU := hI_U s hs
      have hderiv := hasDerivAt_cutoffCharFlow hd E p₀ s
      rw [cutoffCharField_eq_of_le hd E hsU.1 hsU.2.le] at hderiv
      have hd1_s : HasDerivAt G ((charVecField d (γ s)).1) s := hderiv.fst
      have hd2_s : HasDerivAt F ((charVecField d (γ s)).2) s := hderiv.snd
      rw [charVecField_fst] at hd1_s; rw [charVecField_snd] at hd2_s
      exact ⟨hd1_s.hasDerivWithinAt, hd2_s.hasDerivWithinAt⟩
    have hE_eq := charEnergy_eq_of_isCharSolOn hd1 (convex_Ioo _ _) hI_sol
      ⟨by linarith, by linarith⟩ ht ht₀.1
    exact ⟨(hI_U t ht).1, hE_eq ▸ ht₀.2⟩
  have hS_closed : IsClosed S :=
    (isCompact_charEnergy_sublevel hd E).isClosed.preimage hγ_cont
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, hS0⟩
  have h_all : ∀ t : ℝ, G t < 1 / (d : ℝ) ∧ charEnergy d (G t) (F t) ≤ E := fun t ↦ by
    have ht : t ∈ S := by rw [hS_univ]; exact mem_univ t
    exact ht
  have hsol : IsCharSol d G F := (isCharSol_iff d G F).mpr fun t ↦ by
    have hderiv := hasDerivAt_cutoffCharFlow hd E p₀ t
    rw [cutoffCharField_eq_of_le hd E (h_all t).1 ((h_all t).2.trans (by linarith))] at hderiv
    have hd1_t : HasDerivAt G ((charVecField d (γ t)).1) t := hderiv.fst
    have hd2_t : HasDerivAt F ((charVecField d (γ t)).2) t := hderiv.snd
    rw [charVecField_fst] at hd1_t; rw [charVecField_snd] at hd2_t
    exact ⟨hd1_t, hd2_t⟩
  have hE_eq : ∀ t, charEnergy d (G t) (F t) = charEnergy d p₀.1 p₀.2 := fun t ↦ by
    have h := charEnergy_eq_of_isCharSolOn hd1 convex_univ (hsol.isCharSolOn univ)
      (mem_univ (0 : ℝ)) (mem_univ t) hS0.1
    have hG0 : G 0 = p₀.1 := congrArg Prod.fst hγ0
    have hF0 : F 0 = p₀.2 := congrArg Prod.snd hγ0
    rwa [hG0, hF0] at h
  exact ⟨hsol, fun t ↦ (h_all t).1, hE_eq⟩

private lemma cutoffCharFlow_congr {d : ℕ} (hd : 2 ≤ d) {E₁ E₂ : ℝ} {p₀ : ℝ × ℝ}
    (hp₀_lt : p₀.1 < 1 / (d : ℝ)) (hE₁ : charEnergy d p₀.1 p₀.2 ≤ E₁)
    (hE₂ : charEnergy d p₀.1 p₀.2 ≤ E₂) (t : ℝ) :
    cutoffCharFlow hd E₁ p₀ t = cutoffCharFlow hd E₂ p₀ t := by
  let E := max E₁ E₂
  have h1 := isCharSol_and_lt_of_cutoff hd E₁ hp₀_lt hE₁
  have h2 := isCharSol_and_lt_of_cutoff hd E₂ hp₀_lt hE₂
  have hcut1 : ∀ s, HasDerivAt (cutoffCharFlow hd E₁ p₀)
      (cutoffCharField hd E (cutoffCharFlow hd E₁ p₀ s)) s := fun s ↦ by
    have hle : charEnergy d (cutoffCharFlow hd E₁ p₀ s).1 (cutoffCharFlow hd E₁ p₀ s).2 ≤ E + 1 :=
      by rw [h1.2.2 s]; exact le_trans hE₁ (le_trans (le_max_left _ _) (by linarith))
    rw [cutoffCharField_eq_of_le hd E (h1.2.1 s) hle, charVecField_def]
    have h1s := (isCharSol_iff d _ _).mp h1.1 s
    exact h1s.1.prodMk h1s.2
  have hcut2 : ∀ s, HasDerivAt (cutoffCharFlow hd E₂ p₀)
      (cutoffCharField hd E (cutoffCharFlow hd E₂ p₀ s)) s := fun s ↦ by
    have hle : charEnergy d (cutoffCharFlow hd E₂ p₀ s).1 (cutoffCharFlow hd E₂ p₀ s).2 ≤ E + 1 :=
      by rw [h2.2.2 s]; exact le_trans hE₂ (le_trans (le_max_right _ _) (by linarith))
    rw [cutoffCharField_eq_of_le hd E (h2.2.1 s) hle, charVecField_def]
    have h2s := (isCharSol_iff d _ _).mp h2.1 s
    exact h2s.1.prodMk h2s.2
  have heq1 := ODE.eq_globalSolution (cutoffCharField hd E)
    (lipschitzWith_cutoffCharField hd E).choose_spec hcut1
  have heq2 := ODE.eq_globalSolution (cutoffCharField hd E)
    (lipschitzWith_cutoffCharField hd E).choose_spec hcut2
  rw [cutoffCharFlow_zero] at heq1 heq2
  rw [congrFun heq1 t, congrFun heq2 t]

/-- Canonical global trajectory `(G(t), F(t))` of the `d`-dimensional characteristic ODE
`G' = F - d F G`, `F' = -F ^ 2 - G` starting at `(G₀, F₀)` (valid on all of `ℝ` whenever
`2 ≤ d` and `G₀ < 1 / d`). -/
noncomputable def charTraj (d : ℕ) (G₀ F₀ t : ℝ) : ℝ × ℝ :=
  if hd : 2 ≤ d then cutoffCharFlow hd (charEnergy d G₀ F₀ + 1) (G₀, F₀) t else (G₀, F₀)

private lemma charTraj_eq_cutoff {d : ℕ} (hd : 2 ≤ d) {E : ℝ} {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hE : charEnergy d G₀ F₀ ≤ E) (t : ℝ) :
    charTraj d G₀ F₀ t = cutoffCharFlow hd E (G₀, F₀) t := by
  unfold charTraj
  rw [dite_eq_left hd]
  exact cutoffCharFlow_congr hd (p₀ := (G₀, F₀)) hG₀ (by dsimp; linarith) hE t

@[simp, grind =]
theorem charTraj_zero (d : ℕ) (G₀ F₀ : ℝ) : charTraj d G₀ F₀ 0 = (G₀, F₀) := by
  unfold charTraj
  by_cases hd : 2 ≤ d
  · rw [dite_eq_left hd, cutoffCharFlow_zero]
  · rw [dite_eq_right hd]

theorem isCharSol_charTraj {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) :
    IsCharSol d (fun t ↦ (charTraj d G₀ F₀ t).1) (fun t ↦ (charTraj d G₀ F₀ t).2) := by
  have heq : charTraj d G₀ F₀ = cutoffCharFlow hd (charEnergy d G₀ F₀ + 1) (G₀, F₀) :=
    funext fun t ↦ charTraj_eq_cutoff hd hG₀ (by linarith) t
  rw [heq]
  exact (isCharSol_and_lt_of_cutoff hd (charEnergy d G₀ F₀ + 1) (p₀ := (G₀, F₀)) hG₀
    (by dsimp; linarith)).1

theorem charTraj_fst_lt {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) (t : ℝ) :
    (charTraj d G₀ F₀ t).1 < 1 / (d : ℝ) := by
  rw [charTraj_eq_cutoff hd hG₀ (le_rfl : charEnergy d G₀ F₀ ≤ charEnergy d G₀ F₀) t]
  exact (isCharSol_and_lt_of_cutoff hd (charEnergy d G₀ F₀) (p₀ := (G₀, F₀)) hG₀ le_rfl).2.1 t

theorem charEnergy_charTraj {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) (t : ℝ) :
    charEnergy d (charTraj d G₀ F₀ t).1 (charTraj d G₀ F₀ t).2 = charEnergy d G₀ F₀ := by
  rw [charTraj_eq_cutoff hd hG₀ (le_rfl : charEnergy d G₀ F₀ ≤ charEnergy d G₀ F₀) t]
  exact (isCharSol_and_lt_of_cutoff hd (charEnergy d G₀ F₀) (p₀ := (G₀, F₀)) hG₀ le_rfl).2.2 t

theorem charTraj_add {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) (t u : ℝ) :
    charTraj d G₀ F₀ (t + u) =
      charTraj d (charTraj d G₀ F₀ t).1 (charTraj d G₀ F₀ t).2 u := by
  let E := charEnergy d G₀ F₀
  rw [charTraj_eq_cutoff hd hG₀ (le_rfl : charEnergy d G₀ F₀ ≤ E) (t + u),
    cutoffCharFlow_add hd E (G₀, F₀) t u]
  have ht_lt : (charTraj d G₀ F₀ t).1 < 1 / (d : ℝ) := charTraj_fst_lt hd hG₀ t
  have ht_E : charEnergy d (charTraj d G₀ F₀ t).1 (charTraj d G₀ F₀ t).2 ≤ E :=
    (charEnergy_charTraj hd hG₀ t).le
  rw [charTraj_eq_cutoff hd ht_lt ht_E u,
    ← charTraj_eq_cutoff hd hG₀ (le_rfl : charEnergy d G₀ F₀ ≤ E) t]

theorem charTraj_zero_origin (d : ℕ) (t : ℝ) : charTraj d 0 0 t = (0, 0) := by
  by_cases hd : 2 ≤ d
  · have hd1 : 1 ≤ d := by omega
    have h0 : (0 : ℝ) < 1 / (d : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
    have hE := charEnergy_charTraj hd (F₀ := 0) h0 t
    rw [charEnergy_zero] at hE
    have hpair := (charEnergy_eq_zero_iff hd1 (charTraj_fst_lt hd (F₀ := 0) h0 t)).mp hE
    exact Prod.ext hpair.1 hpair.2
  · dsimp [charTraj]; rw [dite_eq_right hd]

/-- Joint `C^∞` smoothness of `charTraj d` in initial conditions `(G₀, F₀)` and time `t` on
`{p : ℝ × ℝ | p.1 < 1 / d} ×ˢ univ` for `2 ≤ d`. -/
theorem contDiffOn_charTraj {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ charTraj d q.1.1 q.1.2 q.2)
      ({p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} ×ˢ univ) := by
  have hd1 : 1 ≤ d := by omega
  intro q₀ hq₀
  rcases q₀ with ⟨⟨G₀, F₀⟩, t₀⟩
  let E := charEnergy d G₀ F₀ + 1
  let U : Set ((ℝ × ℝ) × ℝ) :=
    {p : ℝ × ℝ | p.1 < 1 / (d : ℝ) ∧ charEnergy d p.1 p.2 < E} ×ˢ univ
  have hU_open : IsOpen U :=
    ((continuousOn_charEnergy hd1).isOpen_inter_preimage
      (isOpen_lt continuous_fst continuous_const) isOpen_Iio).prod isOpen_univ
  have hmem : ((G₀, F₀), t₀) ∈ U := ⟨⟨hq₀.1, by dsimp [E]; linarith⟩, mem_univ _⟩
  have hev : (fun q : (ℝ × ℝ) × ℝ ↦ charTraj d q.1.1 q.1.2 q.2) =ᶠ[𝓝 ((G₀, F₀), t₀)]
      (fun q : (ℝ × ℝ) × ℝ ↦ cutoffCharFlow hd E q.1 q.2) := by
    filter_upwards [hU_open.mem_nhds hmem] with q hq
    exact charTraj_eq_cutoff hd hq.1.1 hq.1.2.le q.2
  exact ((contDiff_cutoffCharFlow hd E).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Global uniqueness on `ℝ` of any characteristic solution staying in `{G < 1 / d}` for `2 ≤ d`. -/
theorem eq_charTraj_of_isCharSol {d : ℕ} (hd : 2 ≤ d) {G F : ℝ → ℝ}
    (hsol : IsCharSol d G F) (hG₀ : G 0 < 1 / (d : ℝ)) (t : ℝ) :
    charTraj d (G 0) (F 0) t = (G t, F t) := by
  have hd1 : 1 ≤ d := by omega
  let E := charEnergy d (G 0) (F 0)
  have hcut : ∀ s, HasDerivAt (fun τ ↦ (G τ, F τ)) (cutoffCharField hd E (G s, F s)) s := fun s ↦ by
    have hGs : G s < 1 / (d : ℝ) :=
      (lt_inv_dim_iff_of_isCharSolOn hd1 convex_univ (hsol.isCharSolOn univ)
        (mem_univ 0) (mem_univ s)).mpr hG₀
    have hEs : charEnergy d (G s) (F s) ≤ E + 1 := by
      have heq := charEnergy_eq_of_isCharSolOn hd1 convex_univ (hsol.isCharSolOn univ)
        (mem_univ 0) (mem_univ s) hG₀
      dsimp [E]; linarith
    rw [cutoffCharField_eq_of_le hd E hGs hEs, charVecField_def]
    have hs_sol := (isCharSol_iff d G F).mp hsol s
    exact hs_sol.1.prodMk hs_sol.2
  have heq := ODE.eq_globalSolution (cutoffCharField hd E)
    (lipschitzWith_cutoffCharField hd E).choose_spec hcut
  rw [charTraj_eq_cutoff hd hG₀ (le_rfl : charEnergy d (G 0) (F 0) ≤ E) t]
  exact (congrFun heq t).symm

/-- Uniqueness on `[0, ∞)` of any characteristic solution staying in `{G < 1 / d}` for `2 ≤ d`. -/
theorem eqOn_Ici_charTraj_of_isCharSolOn {d : ℕ} (hd : 2 ≤ d) {G F : ℝ → ℝ}
    (hsol : IsCharSolOn d (Ici 0) G F) (hG₀ : G 0 < 1 / (d : ℝ)) :
    EqOn (fun t ↦ (G t, F t)) (charTraj d (G 0) (F 0)) (Ici 0) := by
  have hU_open : IsOpen {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} :=
    isOpen_lt continuous_fst continuous_const
  have hv_c1 : ContDiffOn ℝ 1 (charVecField d) {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} :=
    (contDiff_charVecField d).contDiffOn
  have h1 : ∀ t ∈ Ici (0 : ℝ), (G t, F t) ∈ {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} ∧
      HasDerivWithinAt (fun s ↦ (G s, F s)) (charVecField d (G t, F t)) (Ici 0) t := fun t ht ↦ by
    refine ⟨(lt_inv_dim_iff_of_isCharSolOn (by omega) (convex_Ici 0) hsol le_rfl ht).mpr hG₀, ?_⟩
    rw [charVecField_def]
    exact ((isCharSolOn_iff d (Ici 0) G F).mp hsol t ht).1.prodMk
      ((isCharSolOn_iff d (Ici 0) G F).mp hsol t ht).2
  have hsol_tr := isCharSol_charTraj hd (F₀ := F 0) hG₀
  have h2 : ∀ t ∈ Ici (0 : ℝ),
      charTraj d (G 0) (F 0) t ∈ {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} ∧
      HasDerivWithinAt (charTraj d (G 0) (F 0)) (charVecField d (charTraj d (G 0) (F 0) t))
        (Ici 0) t := fun t _ ↦ by
    refine ⟨charTraj_fst_lt hd (F₀ := F 0) hG₀ t, ?_⟩
    rw [charVecField_def]
    exact (((isCharSol_iff d _ _).mp hsol_tr t).1.prodMk
      ((isCharSol_iff d _ _).mp hsol_tr t).2).hasDerivWithinAt
  exact ODE.eqOn_Ici_of_contDiffOn_open hU_open hv_c1 h1 h2 (by simp [charTraj_zero])

private lemma not_exists_isCharSolOn_Ici_of_inv_dim_le {d : ℕ} (hd : 1 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : 1 / (d : ℝ) ≤ G₀) :
    ¬ ∃ G F : ℝ → ℝ, IsCharSolOn d (Ici 0) G F ∧ G 0 = G₀ ∧ F 0 = F₀ := by
  rintro ⟨G, F, hsol, rfl, rfl⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hG_ge : ∀ t ≥ (0 : ℝ), 1 / (d : ℝ) ≤ G t := fun t ht ↦ by
    rcases eq_or_lt_of_le hG₀ with h | h
    · exact ((eq_inv_dim_iff_of_isCharSolOn hd (convex_Ici 0) hsol le_rfl ht).mpr h.symm).ge
    · exact ((gt_inv_dim_iff_of_isCharSolOn hd (convex_Ici 0) hsol le_rfl ht).mpr h).le
  let sd : ℝ := Real.sqrt d
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : sd ^ 2 = d := Real.sq_sqrt hd_pos.le
  let ψ : ℝ → ℝ := fun t ↦ Real.arctan (sd * F t)
  have hψ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt ψ (-((sd * F t) ^ 2 + (d : ℝ) * G t) / (sd * (1 + (sd * F t) ^ 2)))
        (Ici 0) t := fun t ht ↦ by
    refine ((Real.hasDerivAt_arctan (sd * F t)).comp_hasDerivWithinAt t
      (((isCharSolOn_iff d (Ici 0) G F).mp hsol t ht).2.const_mul sd)).congr_deriv ?_
    have hpos : 0 < 1 + (sd * F t) ^ 2 := by positivity
    field_simp [hsd_pos.ne', hpos.ne']; rw [hsd_sq]; ring
  have hψ_le : ∀ t ∈ Ici (0 : ℝ), ψ t ≤ ψ 0 - (1 / sd) * t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · let g : ℝ → ℝ := fun s ↦ ψ s + (1 / sd) * s
      have hg_cont : ContinuousOn g (Icc 0 t) :=
        (ContinuousOn.mono (fun s hs ↦ (hψ_deriv s hs).continuousWithinAt)
          Icc_subset_Ici_self).add (continuousOn_const.mul continuousOn_id)
      have hg_deriv : ∀ s ∈ Ioo 0 t,
          HasDerivAt g (-((sd * F s) ^ 2 + (d : ℝ) * G s) / (sd * (1 + (sd * F s) ^ 2)) +
            1 / sd) s := fun s hs ↦
        ((hψ_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).add
          (((hasDerivAt_const s (1 / sd)).mul (hasDerivAt_id s)).congr_deriv (by ring))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ ht_pos hg_cont hg_deriv
      have hdG_ge : 1 ≤ (d : ℝ) * G ξ := by
        have := mul_le_mul_of_nonneg_left (hG_ge ξ hξ.1.le) hd_pos.le
        rwa [mul_one_div_cancel hd_pos.ne'] at this
      have hden_pos : 0 < sd * (1 + (sd * F ξ) ^ 2) := by positivity
      have hderiv_nonpos :
          -((sd * F ξ) ^ 2 + (d : ℝ) * G ξ) / (sd * (1 + (sd * F ξ) ^ 2)) + 1 / sd ≤ 0 := by
        rw [show -((sd * F ξ) ^ 2 + (d : ℝ) * G ξ) / (sd * (1 + (sd * F ξ) ^ 2)) + 1 / sd =
            (1 - (d : ℝ) * G ξ) / (sd * (1 + (sd * F ξ) ^ 2)) by
          field_simp [hsd_pos.ne', (by positivity : 1 + (sd * F ξ) ^ 2 ≠ 0)]; ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
      rw [hslope, div_nonpos_iff] at hderiv_nonpos
      have hg_le : g t - g 0 ≤ 0 :=
        (hderiv_nonpos.resolve_left fun ⟨_, h⟩ ↦ by linarith [ht_pos]).1
      dsimp [g] at hg_le; linarith
  have hT_bound := hψ_le (Real.pi * sd) (mul_nonneg Real.pi_pos.le hsd_pos.le)
  rw [show (1 / sd) * (Real.pi * sd) = Real.pi by field_simp [hsd_pos.ne']] at hT_bound
  linarith [Real.arctan_lt_pi_div_two (sd * F 0),
    Real.neg_pi_div_two_lt_arctan (sd * F (Real.pi * sd))]

/-- **Lemma 2 (`\label{P2}`)**: for `2 ≤ d` and initial data `(G₀, F₀)`, there exists a forward
characteristic solution on `[0, ∞)` that is bounded on `[0, ∞)` if and only if `G₀ < 1 / d`
(moreover, for `G₀ ≥ 1 / d` no solution exists on all of `[0, ∞)` at all). -/
theorem exists_isCharSolOn_Ici_bdd_iff {d : ℕ} (hd : 2 ≤ d) (G₀ F₀ : ℝ) :
    (∃ G F : ℝ → ℝ, IsCharSolOn d (Ici 0) G F ∧ G 0 = G₀ ∧ F 0 = F₀ ∧
        BddAbove ((fun t ↦ |G t| + |F t|) '' Ici 0)) ↔
      G₀ < 1 / (d : ℝ) := by
  refine ⟨fun ⟨G, F, hsol, hG0, hF0, _⟩ ↦ ?_, fun hG₀ ↦ ?_⟩
  · by_contra hle; push Not at hle
    exact not_exists_isCharSolOn_Ici_of_inv_dim_le (by omega) hle ⟨G, F, hsol, hG0, hF0⟩
  · refine ⟨fun t ↦ (charTraj d G₀ F₀ t).1, fun t ↦ (charTraj d G₀ F₀ t).2,
      (isCharSol_charTraj hd hG₀).isCharSolOn (Ici 0), by simp [charTraj_zero],
      by simp [charTraj_zero], ?_⟩
    obtain ⟨C, hC⟩ := (isCompact_charEnergy_sublevel hd (charEnergy d G₀ F₀))
      |>.exists_bound_of_continuousOn
        ((continuous_fst.abs.add continuous_snd.abs).continuousOn :
          ContinuousOn (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) _)
    refine ⟨|C|, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have hmem : charTraj d G₀ F₀ t ∈
        {p : ℝ × ℝ | p.1 < 1 / (d : ℝ) ∧ charEnergy d p.1 p.2 ≤ charEnergy d G₀ F₀} :=
      ⟨charTraj_fst_lt hd hG₀ t, (charEnergy_charTraj hd hG₀ t).le⟩
    have hle : ‖|(charTraj d G₀ F₀ t).1| + |(charTraj d G₀ F₀ t).2|‖ ≤ C := hC _ hmem
    have hnn : 0 ≤ |(charTraj d G₀ F₀ t).1| + |(charTraj d G₀ F₀ t).2| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg hnn] at hle
    exact hle.trans (le_abs_self C)

private lemma exists_angle_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy_sq : y ^ 2 = 1 - x ^ 2 := by linarith
  rcases le_or_gt 0 y with hy | hy
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2,
      by rw [Real.sin_arccos, ← hy_sq, Real.sqrt_sq hy]⟩
  · exact ⟨-Real.arccos x, by simpa using Real.cos_arccos hx1 hx2,
      by rw [Real.sin_neg, Real.sin_arccos, ← hy_sq, Real.sqrt_sq_eq_abs, abs_of_neg hy, neg_neg]⟩

/-- Sharp `d = 1` contrast (lines 372–377): when `d = 1` and `G₀ < 1`, a global forward
characteristic solution on `[0, ∞)` exists and is bounded if and only if `F₀ ^ 2 + 2 G₀ - 1 < 0`. -/
theorem exists_isCharSolOn_Ici_bdd_dim_one_iff {G₀ F₀ : ℝ} (hG₀ : G₀ < 1) :
    (∃ G F : ℝ → ℝ, IsCharSolOn 1 (Ici 0) G F ∧ G 0 = G₀ ∧ F 0 = F₀ ∧
        BddAbove ((fun t ↦ |G t| + |F t|) '' Ici 0)) ↔
      F₀ ^ 2 + 2 * G₀ - 1 < 0 := by
  let s₀ : ℝ := (1 - G₀)⁻¹; let v₀ : ℝ := F₀ * s₀
  have hs₀_pos : 0 < s₀ := inv_pos.mpr (by linarith)
  let s : ℝ → ℝ := fun t ↦ 1 + (s₀ - 1) * Real.cos t + v₀ * Real.sin t
  let v : ℝ → ℝ := fun t ↦ -(s₀ - 1) * Real.sin t + v₀ * Real.cos t
  have hs_d : ∀ t : ℝ, HasDerivAt s (v t) t := fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_cos t).const_mul (s₀ - 1))).add
      ((Real.hasDerivAt_sin t).const_mul v₀)).congr_deriv (by dsimp [v]; ring)
  have hv_d : ∀ t : ℝ, HasDerivAt v (-newtonForceNeg 1 (s t)) t := fun t ↦ by
    refine (((Real.hasDerivAt_sin t).const_mul (-(s₀ - 1))).add
      ((Real.hasDerivAt_cos t).const_mul v₀)).congr_deriv ?_
    rw [newtonForceNeg_def]; norm_num [s]; ring
  have hid : (s₀ - 1) ^ 2 + v₀ ^ 2 - 1 = (F₀ ^ 2 + 2 * G₀ - 1) / (1 - G₀) ^ 2 := by
    dsimp [s₀, v₀]; field_simp [(by linarith : 1 - G₀ ≠ 0)]; ring
  refine ⟨fun ⟨G, F, hsol, hG0, hF0, M, hM⟩ ↦ ?_, fun hneg ↦ ?_⟩
  · by_contra hge; push Not at hge
    have hlt : ∀ t ≥ (0 : ℝ), G t < 1 := fun t ht ↦ by
      have := (lt_inv_dim_iff_of_isCharSolOn (d := 1) le_rfl (convex_Ici 0) hsol le_rfl ht).mpr
        (by simpa [hG0] using hG₀)
      simpa using this
    have hn := newton_of_isCharSolOn (d := 1) le_rfl hsol (fun t ht ↦ by simpa using hlt t ht)
    let S : ℝ → ℝ := fun t ↦ newtonCoord 1 (G t)
    let V : ℝ → ℝ := fun t ↦ F t * S t
    have hSV_eq : ∀ t ≥ (0 : ℝ), S t = s t ∧ V t = v t := fun t ht ↦ by
      let W₁ : ℝ → ℝ := fun τ ↦ (S τ - s τ) ^ 2 + (V τ - v τ) ^ 2
      have hW_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt W₁ 0 (Ici 0) τ := fun τ hτ ↦ by
        refine ((((hn τ hτ).2.1.sub (hs_d τ).hasDerivWithinAt).pow 2).add
          (((hn τ hτ).2.2.sub (hv_d τ).hasDerivWithinAt).pow 2)).congr_deriv ?_
        rw [newtonForceNeg_def, newtonForceNeg_def]; norm_num; ring
      have hW0 : W₁ 0 = 0 := by
        have hS0 : S 0 = s₀ := by simp [S, newtonCoord_def, hG0, s₀, Real.rpow_neg_one]
        have hV0 : V 0 = v₀ := by simp [V, hF0, hS0, v₀]
        simp [W₁, hS0, hV0, s, v]
      have hWt : W₁ t = 0 := by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · exact hW0
        · have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := W₁)
            (fun τ hτ ↦ ((hW_deriv τ hτ.1).mono Icc_subset_Ici_self).differentiableWithinAt)
            (fun τ hτ ↦ by
              have hd := ((hW_deriv τ hτ.1).mono
                Icc_subset_Ici_self).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht_pos τ hτ)
              simpa using hd)
            ⟨ht_pos.le, le_rfl⟩ ⟨le_rfl, ht_pos.le⟩
          rw [hconst, hW0]
      have hnn1 : 0 ≤ (S t - s t) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ (V t - v t) ^ 2 := sq_nonneg _
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [W₁] at hWt; linarith)),
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [W₁] at hWt; linarith))⟩
    have hs_pos_t : ∀ t ≥ (0 : ℝ), 0 < s t := fun t ht ↦ by
      rw [← (hSV_eq t ht).1]; exact (hn t ht).1
    let A := s₀ - 1; let R := Real.sqrt (A ^ 2 + v₀ ^ 2)
    have hamp_ge : 1 ≤ A ^ 2 + v₀ ^ 2 := by
      have hdiv : 0 ≤ (F₀ ^ 2 + 2 * G₀ - 1) / (1 - G₀) ^ 2 := div_nonneg hge (sq_nonneg _)
      dsimp [A]; linarith
    have hR1 : 1 ≤ R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hamp_ge
    have hRpos : 0 < R := zero_lt_one.trans_le hR1
    have hunit : (-A / R) ^ 2 + (-v₀ / R) ^ 2 = 1 := by
      have hRsq : R ^ 2 = A ^ 2 + v₀ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hRpos.ne']; linarith [hRsq]
    obtain ⟨θ, hθ⟩ := exists_angle_cos_sin hunit
    let k : ℤ := -⌊θ / (2 * Real.pi)⌋
    let t₁ : ℝ := θ + (k : ℝ) * (2 * Real.pi)
    have ht₁_nn : 0 ≤ t₁ := by
      have hpi : 0 < 2 * Real.pi := by positivity
      have h1 := (le_div_iff₀ hpi).mp (Int.floor_le (θ / (2 * Real.pi)))
      dsimp [t₁, k]; push_cast; linarith
    have hcos : Real.cos t₁ = -A / R := by
      rw [show t₁ = θ + k * (2 * Real.pi) by rfl, Real.cos_add_int_mul_two_pi, hθ.1]
    have hsin : Real.sin t₁ = -v₀ / R := by
      rw [show t₁ = θ + k * (2 * Real.pi) by rfl, Real.sin_add_int_mul_two_pi, hθ.2]
    have hst₁ : s t₁ = 1 - R := by
      dsimp [s]; rw [hcos, hsin]
      have hRsq : R ^ 2 = A ^ 2 + v₀ ^ 2 := Real.sq_sqrt (by positivity)
      change 1 + A * (-A / R) + v₀ * (-v₀ / R) = 1 - R
      field_simp [hRpos.ne']; linarith [hRsq]
    linarith [hs_pos_t t₁ ht₁_nn]
  · have hamp_lt : (s₀ - 1) ^ 2 + v₀ ^ 2 < 1 := by
      have hdiv : (F₀ ^ 2 + 2 * G₀ - 1) / (1 - G₀) ^ 2 < 0 :=
        div_neg_of_neg_of_pos hneg (sq_pos_of_pos (by linarith))
      linarith
    let R := Real.sqrt ((s₀ - 1) ^ 2 + v₀ ^ 2)
    have hR1 : R < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hamp_lt
    have hs_ge : ∀ t : ℝ, 1 - R ≤ s t := fun t ↦ by
      have hcs : ((s₀ - 1) * Real.cos t + v₀ * Real.sin t) ^ 2 ≤
          ((s₀ - 1) ^ 2 + v₀ ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
        nlinarith [sq_nonneg ((s₀ - 1) * Real.sin t - v₀ * Real.cos t)]
      rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
      have habs : |(s₀ - 1) * Real.cos t + v₀ * Real.sin t| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
      dsimp [s]; linarith [(abs_le.mp habs).1]
    have hs_pos : ∀ t : ℝ, 0 < s t := fun t ↦ by linarith [hs_ge t]
    obtain ⟨hsol, _⟩ := isCharSolOn_of_newton (d := 1) le_rfl (I := univ)
      (fun t _ ↦ hs_pos t) (fun t _ ↦ (hs_d t).hasDerivWithinAt)
      (fun t _ ↦ (hv_d t).hasDerivWithinAt)
    refine ⟨fun t ↦ invNewtonCoord 1 (s t), fun t ↦ v t / s t, hsol.mono (subset_univ _),
      ?_, ?_, ?_⟩
    · simp [invNewtonCoord_def, s, s₀]
    · simp [s, v, s₀, v₀]; field_simp [hs₀_pos.ne']
    · refine ⟨1 + (1 - R)⁻¹ + (|s₀ - 1| + |v₀|) / (1 - R), ?_⟩
      rintro _ ⟨t, _, rfl⟩
      have hG_abs : |invNewtonCoord 1 (s t)| ≤ 1 + (1 - R)⁻¹ := by
        rw [invNewtonCoord_def]; norm_num
        have hsinv : (s t)⁻¹ ≤ (1 - R)⁻¹ := inv_anti₀ (by linarith) (hs_ge t)
        have h1 : 1 - (s t)⁻¹ ≤ 1 := by linarith [inv_pos.mpr (hs_pos t)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hV_abs : |v t| ≤ |s₀ - 1| + |v₀| := by
        dsimp [v]
        have h1 : |-(s₀ - 1) * Real.sin t| ≤ |s₀ - 1| := by
          rw [abs_mul, abs_neg]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        have h2 : |v₀ * Real.cos t| ≤ |v₀| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        linarith [abs_add_le (-(s₀ - 1) * Real.sin t) (v₀ * Real.cos t)]
      have hF_abs : |v t / s t| ≤ (|s₀ - 1| + |v₀|) / (1 - R) := by
        rw [abs_div, abs_of_pos (hs_pos t)]
        calc |v t| / s t ≤ (|s₀ - 1| + |v₀|) / s t :=
              div_le_div_of_nonneg_right hV_abs (hs_pos t).le
          _ ≤ (|s₀ - 1| + |v₀|) / (1 - R) :=
              div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
                (by linarith) (hs_ge t)
      linarith

/-! ### 6. Periodic Orbits, Quadrature Period Formula, and Zero-Mean Velocity (Lemma 3) -/

/-- Auxiliary `C¹` extension of `2 * newtonPotential d` across `x ≤ c` (`c > 0`) so `U` is
everywhere differentiable on `ℝ` while agreeing with `2 * newtonPotential d` on `[c, ∞)`. -/
private noncomputable def wellPotentialU (d : ℕ) (c : ℝ) (x : ℝ) : ℝ :=
  if c ≤ x then 2 * newtonPotential d x
  else 2 * newtonPotential d c + 2 * newtonForceNeg d c * (x - c)

private noncomputable def wellForceQ (d : ℕ) (c : ℝ) (x : ℝ) : ℝ :=
  if c ≤ x then -newtonForceNeg d x else -newtonForceNeg d c

private lemma hasDerivAt_wellPotentialU {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (wellPotentialU d c) (-2 * wellForceQ d c x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hev : wellPotentialU d c =ᶠ[𝓝 x]
        fun u ↦ 2 * newtonPotential d c + 2 * newtonForceNeg d c * (u - c) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      simp [wellPotentialU, not_le.mpr hu]
    have hd1 : HasDerivAt (fun u ↦ 2 * newtonPotential d c + 2 * newtonForceNeg d c * (u - c))
        (2 * newtonForceNeg d c) x :=
      ((hasDerivAt_const x _).add
        (((hasDerivAt_id x).sub_const c).const_mul _)).congr_deriv (by ring)
    exact (hd1.congr_of_eventuallyEq hev).congr_deriv (by simp [wellForceQ, not_le.mpr hlt])
  · rw [hasDerivAt_iff_tendsto_slope]
    have hpot : HasDerivAt (fun u ↦ 2 * newtonPotential d u) (2 * newtonForceNeg d x) x :=
      (hasDerivAt_newtonPotential hd hc).const_mul 2
    have hsl := hasDerivAt_iff_tendsto_slope.mp hpot
    have hlin : HasDerivAt (fun u ↦ 2 * newtonPotential d x + 2 * newtonForceNeg d x * (u - x))
        (2 * newtonForceNeg d x) x :=
      ((hasDerivAt_const x _).add
        (((hasDerivAt_id x).sub_const x).const_mul _)).congr_deriv (by ring)
    have hsl_lin := hasDerivAt_iff_tendsto_slope.mp hlin
    rw [Metric.tendsto_nhds] at hsl hsl_lin ⊢
    intro ε hε
    filter_upwards [hsl ε hε, hsl_lin ε hε] with u hu₁ hu₂
    by_cases hle : x ≤ u
    · simpa [slope_def_field, wellPotentialU, hle, wellForceQ] using hu₁
    · simpa [slope_def_field, wellPotentialU, hle, le_rfl, wellForceQ] using hu₂
  · have hev : wellPotentialU d c =ᶠ[𝓝 x] fun u ↦ 2 * newtonPotential d u := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      simp [wellPotentialU, hu.le]
    exact (((hasDerivAt_newtonPotential hd (hc.trans hgt)).const_mul 2).congr_of_eventuallyEq
      hev).congr_deriv (by simp [wellForceQ, hgt.le])

private lemma continuous_wellForceQ {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Continuous (wellForceQ d c) := by
  have heq : wellForceQ d c =
      fun x ↦ -((max x c - (max x c) ^ (1 - (d : ℤ))) / (d : ℝ)) := by
    ext x
    by_cases hx : c ≤ x
    · rw [max_eq_left hx]; simp [wellForceQ, newtonForceNeg_def, hx]
    · rw [max_eq_right (le_of_not_ge hx)]; simp [wellForceQ, newtonForceNeg_def, hx]
  rw [heq]
  have hmax : Continuous (fun x : ℝ ↦ max x c) := continuous_id.max continuous_const
  have hz : Continuous (fun x : ℝ ↦ (max x c) ^ (1 - (d : ℤ))) :=
    hmax.zpow₀ _ fun x ↦ Or.inl (lt_of_lt_of_le hc (le_max_right x c)).ne'
  exact ((hmax.sub hz).div_const _).neg

private lemma existsUnique_newtonRootNeg {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    ∃! s : ℝ, s ∈ Ioo 0 1 ∧ newtonPotential d s = E := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨a₀, ha₀_pos, ha₀⟩ := eventually_nhdsWithin_iff.mp
    ((tendsto_newtonPotential_zero hd).eventually (Filter.eventually_ge_atTop (E + 1)))
    |> Metric.eventually_nhds_iff.mp
  let a := min (1 / 2 : ℝ) (a₀ / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_lt1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ha_ge : E + 1 ≤ newtonPotential d a := ha₀
    (by rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; linarith [min_le_right (1 / 2) (a₀ / 2)])
    ha_pos
  obtain ⟨s, hs_m, hs_eq⟩ := intermediate_value_Icc' ha_lt1.le
    ((continuousOn_newtonPotential hd1).mono fun x hx ↦ ha_pos.trans_le hx.1)
    (show E ∈ Icc (newtonPotential d 1) (newtonPotential d a) from
      ⟨by rw [newtonPotential_one]; exact hE.le, by linarith⟩)
  have hs_gt : 0 < s := ha_pos.trans_le hs_m.1
  have hs_lt1 : s < 1 := lt_of_le_of_ne hs_m.2 fun h1 ↦ by
    rw [h1, newtonPotential_one] at hs_eq; linarith
  exact ⟨s, ⟨⟨hs_gt, hs_lt1⟩, hs_eq⟩, fun s' ⟨hs', hs'_eq⟩ ↦
    (strictAntiOn_newtonPotential_Ioc hd1).injOn ⟨hs'.1, hs'.2.le⟩ ⟨hs_gt, hs_lt1.le⟩
      (hs'_eq.trans hs_eq.symm)⟩

private lemma existsUnique_newtonRootPos {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    ∃! s : ℝ, 1 < s ∧ newtonPotential d s = E := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_newtonPotential_atTop hd).eventually (Filter.eventually_ge_atTop (E + 1)))
  let b := max 2 (B₀ + 1)
  have hb_gt1 : 1 < b := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hb_ge : E + 1 ≤ newtonPotential d b := hB₀ b (by linarith [le_max_right 2 (B₀ + 1)])
  obtain ⟨s, hs_m, hs_eq⟩ := intermediate_value_Icc hb_gt1.le
    ((continuousOn_newtonPotential hd1).mono fun x hx ↦ zero_lt_one.trans_le hx.1)
    (show E ∈ Icc (newtonPotential d 1) (newtonPotential d b) from
      ⟨by rw [newtonPotential_one]; exact hE.le, by linarith⟩)
  have hs_gt1 : 1 < s := lt_of_le_of_ne hs_m.1 fun h1 ↦ by
    rw [← h1, newtonPotential_one] at hs_eq; linarith
  exact ⟨s, ⟨hs_gt1, hs_eq⟩, fun s' ⟨hs', hs'_eq⟩ ↦
    (strictMonoOn_newtonPotential_Ici hd1).injOn hs'.le hs_gt1.le (hs'_eq.trans hs_eq.symm)⟩

/-- Lesser root `G_- < 0` of `charEnergy d G 0 = charEnergy d G₀ F₀` (equivalently `F(G) = 0`) on
`(-∞, 1 / d)` for `2 ≤ d`, `G₀ < 1 / d`, `(G₀, F₀) ≠ (0, 0)` (returning `0` at `(0, 0)`). -/
noncomputable def charRootNeg (d : ℕ) (G₀ F₀ : ℝ) : ℝ := by
  classical
  exact if h : 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) then
    invNewtonCoord d (existsUnique_newtonRootNeg h.1 (lt_of_le_of_ne
      (charEnergy_nonneg (by omega) h.2.1 F₀)
      (Ne.symm ((not_congr (charEnergy_eq_zero_iff (by omega) h.2.1)).mpr
        fun hc ↦ h.2.2 (Prod.ext hc.1 hc.2))))).choose
  else 0

/-- Greater root `0 < G_+ < 1 / d` of `charEnergy d G 0 = charEnergy d G₀ F₀` (equivalently
`F(G) = 0`) on `(-∞, 1 / d)` for `2 ≤ d`, `G₀ < 1 / d`, `(G₀, F₀) ≠ (0, 0)` (returning `0` at
`(0, 0)`). -/
noncomputable def charRootPos (d : ℕ) (G₀ F₀ : ℝ) : ℝ := by
  classical
  exact if h : 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) then
    invNewtonCoord d (existsUnique_newtonRootPos h.1 (lt_of_le_of_ne
      (charEnergy_nonneg (by omega) h.2.1 F₀)
      (Ne.symm ((not_congr (charEnergy_eq_zero_iff (by omega) h.2.1)).mpr
        fun hc ↦ h.2.2 (Prod.ext hc.1 hc.2))))).choose
  else 0

theorem charEnergy_pos_of_ne_zero {d : ℕ} (hd : 1 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) : 0 < charEnergy d G₀ F₀ :=
  lt_of_le_of_ne (charEnergy_nonneg hd hG₀ F₀)
    (Ne.symm fun h0 ↦ hne (Prod.ext ((charEnergy_eq_zero_iff hd hG₀).mp h0).1
      ((charEnergy_eq_zero_iff hd hG₀).mp h0).2))

theorem charRootNeg_spec {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) :
    charRootNeg d G₀ F₀ < 0 ∧
      charEnergy d (charRootNeg d G₀ F₀) 0 = charEnergy d G₀ F₀ := by
  have hd1 : 1 ≤ d := by omega
  have hcond : 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) := ⟨hd, hG₀, hne⟩
  have hE := charEnergy_pos_of_ne_zero hd1 hG₀ hne
  have hex := (existsUnique_newtonRootNeg hd hE).choose_spec.1
  have heq : charRootNeg d G₀ F₀ = invNewtonCoord d (existsUnique_newtonRootNeg hd hE).choose := by
    dsimp [charRootNeg]; rw [dite_eq_left hcond]
  rw [heq]
  have hlt : invNewtonCoord d (existsUnique_newtonRootNeg hd hE).choose < 1 / (d : ℝ) :=
    invNewtonCoord_lt_inv_dim hd1 hex.1.1
  refine ⟨?_, ?_⟩
  · rw [← newtonCoord_lt_one_iff hd1 hlt, newtonCoord_invNewtonCoord hd1 hex.1.1]
    exact hex.1.2
  · rw [charEnergy_def, zero_mul, zero_pow two_ne_zero, mul_zero, zero_add,
      newtonCoord_invNewtonCoord hd1 hex.1.1, hex.2]

theorem charRootPos_spec {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) :
    0 < charRootPos d G₀ F₀ ∧ charRootPos d G₀ F₀ < 1 / (d : ℝ) ∧
      charEnergy d (charRootPos d G₀ F₀) 0 = charEnergy d G₀ F₀ := by
  have hd1 : 1 ≤ d := by omega
  have hcond : 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) := ⟨hd, hG₀, hne⟩
  have hE := charEnergy_pos_of_ne_zero hd1 hG₀ hne
  have hex := (existsUnique_newtonRootPos hd hE).choose_spec.1
  have heq : charRootPos d G₀ F₀ = invNewtonCoord d (existsUnique_newtonRootPos hd hE).choose := by
    dsimp [charRootPos]; rw [dite_eq_left hcond]
  rw [heq]
  have hs_pos : 0 < (existsUnique_newtonRootPos hd hE).choose := zero_lt_one.trans hex.1
  have hlt : invNewtonCoord d (existsUnique_newtonRootPos hd hE).choose < 1 / (d : ℝ) :=
    invNewtonCoord_lt_inv_dim hd1 hs_pos
  refine ⟨?_, hlt, ?_⟩
  · rw [← one_lt_newtonCoord_iff hd1 hlt, newtonCoord_invNewtonCoord hd1 hs_pos]
    exact hex.1
  · rw [charEnergy_def, zero_mul, zero_pow two_ne_zero, mul_zero, zero_add,
      newtonCoord_invNewtonCoord hd1 hs_pos, hex.2]

/-- Uniqueness of the turning points `charRootNeg` and `charRootPos` in `{G < 1 / d}`: the only
solutions of `charEnergy d G 0 = charEnergy d G₀ F₀` in `{G < 1 / d}` are `charRootNeg d G₀ F₀`
and `charRootPos d G₀ F₀`. -/
theorem charEnergy_zero_snd_eq_iff {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ G : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0)) (hG : G < 1 / (d : ℝ)) :
    charEnergy d G 0 = charEnergy d G₀ F₀ ↔
      G = charRootNeg d G₀ F₀ ∨ G = charRootPos d G₀ F₀ := by
  have hd1 : 1 ≤ d := by omega
  have hneg := charRootNeg_spec hd hG₀ hne
  have hpos := charRootPos_spec hd hG₀ hne
  refine ⟨fun hEq ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hneg.2) (fun e ↦ e ▸ hpos.2.2)⟩
  have hE := charEnergy_pos_of_ne_zero hd1 hG₀ hne
  have hs_pos : 0 < newtonCoord d G := newtonCoord_pos hd1 hG
  have hpot : newtonPotential d (newtonCoord d G) = charEnergy d G₀ F₀ := by
    simpa [charEnergy_def] using hEq
  rcases lt_trichotomy (newtonCoord d G) 1 with hlt | heq1 | hgt
  · left
    have hpot_neg : newtonPotential d (newtonCoord d (charRootNeg d G₀ F₀)) = charEnergy d G₀ F₀ :=
      by simpa [charEnergy_def] using hneg.2
    have hlt_neg : charRootNeg d G₀ F₀ < 1 / (d : ℝ) :=
      hneg.1.trans (div_pos zero_lt_one (Nat.cast_pos.mpr (by omega)))
    have hs_eq := (strictAntiOn_newtonPotential_Ioc hd1).injOn
      ⟨hs_pos, hlt.le⟩
      ⟨newtonCoord_pos hd1 hlt_neg, ((newtonCoord_lt_one_iff hd1 hlt_neg).mpr hneg.1).le⟩
      (hpot.trans hpot_neg.symm)
    exact (strictMonoOn_newtonCoord hd1).injOn hG hlt_neg hs_eq
  · rw [heq1, newtonPotential_one] at hpot; linarith
  · right
    have hpot_pos : newtonPotential d (newtonCoord d (charRootPos d G₀ F₀)) = charEnergy d G₀ F₀ :=
      by simpa [charEnergy_def] using hpos.2.2
    have hs_eq := (strictMonoOn_newtonPotential_Ici hd1).injOn
      hgt.le ((one_lt_newtonCoord_iff hd1 hpos.2.1).mpr hpos.1).le
      (hpot.trans hpot_pos.symm)
    exact (strictMonoOn_newtonCoord hd1).injOn hG hpos.2.1 hs_eq

/-- Positive upper velocity branch `F(η) ≥ 0` on the energy curve `charEnergy d η (F(η)) =
charEnergy d G₀ F₀`, matching `\eqref{fiRad2}` (`d = 2`) and `\eqref{fiRad3}` (`d ≥ 3`). -/
noncomputable def charUpperF (d : ℕ) (G₀ F₀ η : ℝ) : ℝ :=
  Real.sqrt (2 * (charEnergy d G₀ F₀ - newtonPotential d (newtonCoord d η))) / newtonCoord d η

theorem charUpperF_def (d : ℕ) (G₀ F₀ η : ℝ) :
    charUpperF d G₀ F₀ η =
      Real.sqrt (2 * (charEnergy d G₀ F₀ - newtonPotential d (newtonCoord d η))) /
        newtonCoord d η := by rfl

theorem charUpperF_pos {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ η : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) (hη : η ∈ Ioo (charRootNeg d G₀ F₀) (charRootPos d G₀ F₀)) :
    0 < charUpperF d G₀ F₀ η := by
  have hd1 : 1 ≤ d := by omega
  have hneg := charRootNeg_spec hd hG₀ hne
  have hpos := charRootPos_spec hd hG₀ hne
  have hη_lt : η < 1 / (d : ℝ) := hη.2.trans hpos.2.1
  have hs_pos : 0 < newtonCoord d η := newtonCoord_pos hd1 hη_lt
  have hlt_pot : newtonPotential d (newtonCoord d η) < charEnergy d G₀ F₀ := by
    rcases le_total (newtonCoord d η) 1 with hle1 | hge1
    · have hlt_neg : charRootNeg d G₀ F₀ < 1 / (d : ℝ) :=
        hneg.1.trans (div_pos zero_lt_one (Nat.cast_pos.mpr (by omega)))
      have hs_gt : newtonCoord d (charRootNeg d G₀ F₀) < newtonCoord d η :=
        strictMonoOn_newtonCoord hd1 hlt_neg hη_lt hη.1
      have hpot_neg : newtonPotential d (newtonCoord d (charRootNeg d G₀ F₀)) =
          charEnergy d G₀ F₀ := by simpa [charEnergy_def] using hneg.2
      rw [← hpot_neg]
      exact strictAntiOn_newtonPotential_Ioc hd1 ⟨newtonCoord_pos hd1 hlt_neg, hs_gt.le.trans hle1⟩
        ⟨hs_pos, hle1⟩ hs_gt
    · have hs_lt : newtonCoord d η < newtonCoord d (charRootPos d G₀ F₀) :=
        strictMonoOn_newtonCoord hd1 hη_lt hpos.2.1 hη.2
      have hpot_pos : newtonPotential d (newtonCoord d (charRootPos d G₀ F₀)) =
          charEnergy d G₀ F₀ := by simpa [charEnergy_def] using hpos.2.2
      rw [← hpot_pos]
      exact strictMonoOn_newtonPotential_Ici hd1 hge1 (hge1.trans hs_lt.le) hs_lt
  rw [charUpperF_def]
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) hs_pos

theorem charUpperF_sq_eq {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ η : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) (hη : η ∈ Icc (charRootNeg d G₀ F₀) (charRootPos d G₀ F₀)) :
    charEnergy d η (charUpperF d G₀ F₀ η) = charEnergy d G₀ F₀ := by
  have hd1 : 1 ≤ d := by omega
  have hneg := charRootNeg_spec hd hG₀ hne
  have hpos := charRootPos_spec hd hG₀ hne
  have hη_lt : η < 1 / (d : ℝ) := hη.2.trans_lt hpos.2.1
  have hs_pos : 0 < newtonCoord d η := newtonCoord_pos hd1 hη_lt
  have hle_pot : newtonPotential d (newtonCoord d η) ≤ charEnergy d G₀ F₀ := by
    rcases eq_or_lt_of_le hη.1 with rfl | hgt1
    · simpa [charEnergy_def] using hneg.2.le
    · rcases eq_or_lt_of_le hη.2 with rfl | hlt2
      · simpa [charEnergy_def] using hpos.2.2.le
      · have h := charUpperF_pos hd hG₀ hne ⟨hgt1, hlt2⟩
        rw [charUpperF_def, div_pos_iff_of_pos_right hs_pos, Real.sqrt_pos] at h
        linarith
  rw [charEnergy_def, charUpperF_def, div_mul_cancel₀ _ hs_pos.ne',
    Real.sq_sqrt (by linarith)]
  ring

/-- Period `T` of the characteristic trajectory starting at `(G₀, F₀)` (equal to `2 * π` at the
equilibrium `(0, 0)`), defined canonically via the Newtonian quadrature integral. -/
noncomputable def charTrajectoryPeriod (d : ℕ) (G₀ F₀ : ℝ) : ℝ := by
  classical
  exact if 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) then
    2 * ∫ s in newtonCoord d (charRootNeg d G₀ F₀)..newtonCoord d (charRootPos d G₀ F₀),
      (Real.sqrt (2 * charEnergy d G₀ F₀ - 2 * newtonPotential d s))⁻¹
  else 2 * Real.pi

theorem charTrajectoryPeriod_def (d : ℕ) (G₀ F₀ : ℝ)
    [Decidable (2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0))] :
    charTrajectoryPeriod d G₀ F₀ =
      if 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) then
        2 * ∫ s in newtonCoord d (charRootNeg d G₀ F₀)..newtonCoord d (charRootPos d G₀ F₀),
          (Real.sqrt (2 * charEnergy d G₀ F₀ - 2 * newtonPotential d s))⁻¹
      else 2 * Real.pi := by
  unfold charTrajectoryPeriod; convert rfl

@[simp, grind =]
theorem charTrajectoryPeriod_zero (d : ℕ) : charTrajectoryPeriod d 0 0 = 2 * Real.pi := by
  simp [charTrajectoryPeriod]

/-- Amplitude-parametrized period `T(G_+) = charTrajectoryPeriod d G_+ 0` for trajectories starting
at `(G_+, 0)` with `G_+ ∈ (0, 1 / d)`. -/
noncomputable def ampPeriod (d : ℕ) (Gp : ℝ) : ℝ :=
  charTrajectoryPeriod d Gp 0

theorem ampPeriod_def (d : ℕ) (Gp : ℝ) : ampPeriod d Gp = charTrajectoryPeriod d Gp 0 := by rfl

@[simp, grind =]
theorem ampPeriod_zero (d : ℕ) : ampPeriod d 0 = 2 * Real.pi := charTrajectoryPeriod_zero d

private lemma newton_well_setup {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) :
    let y := newtonCoord d (charRootNeg d G₀ F₀)
    let z := newtonCoord d (charRootPos d G₀ F₀)
    let c := y / 2
    let E₂ := 2 * charEnergy d G₀ F₀
    0 < c ∧ c < y ∧ y < 1 ∧ 1 < z ∧
      (∀ x, HasDerivAt (wellPotentialU d c) (-2 * wellForceQ d c x) x) ∧
      Continuous (wellForceQ d c) ∧
      (∀ x ∈ Ioo y z, wellPotentialU d c x < E₂) ∧
      wellPotentialU d c y = E₂ ∧ wellPotentialU d c z = E₂ ∧
      0 < wellForceQ d c y ∧ wellForceQ d c z < 0 ∧
      ODE.quadratureTime (wellPotentialU d c) E₂ y z =
        ODE.quadratureTime (fun s ↦ 2 * newtonPotential d s) E₂ y z ∧
      charTrajectoryPeriod d G₀ F₀ = 2 * ODE.quadratureTime (wellPotentialU d c) E₂ y z := by
  have hd1 : 1 ≤ d := by omega
  have hneg := charRootNeg_spec hd hG₀ hne
  have hpos := charRootPos_spec hd hG₀ hne
  have hlt_neg : charRootNeg d G₀ F₀ < 1 / (d : ℝ) :=
    hneg.1.trans (div_pos zero_lt_one (Nat.cast_pos.mpr (by omega)))
  set y := newtonCoord d (charRootNeg d G₀ F₀)
  set z := newtonCoord d (charRootPos d G₀ F₀)
  set c := y / 2
  set E₂ := 2 * charEnergy d G₀ F₀
  have hy_pos : 0 < y := newtonCoord_pos hd1 hlt_neg
  have hy_lt1 : y < 1 := (newtonCoord_lt_one_iff hd1 hlt_neg).mpr hneg.1
  have hz_gt1 : 1 < z := (one_lt_newtonCoord_iff hd1 hpos.2.1).mpr hpos.1
  have hc_pos : 0 < c := half_pos hy_pos
  have hcy : c < y := half_lt_self hy_pos
  have hy_pot : 2 * newtonPotential d y = E₂ := by
    have : newtonPotential d y = charEnergy d G₀ F₀ := by simpa [charEnergy_def, y] using hneg.2
    dsimp [E₂]; linarith
  have hz_pot : 2 * newtonPotential d z = E₂ := by
    have : newtonPotential d z = charEnergy d G₀ F₀ := by simpa [charEnergy_def, z] using hpos.2.2
    dsimp [E₂]; linarith
  have hwell_eq : ∀ x ≥ y, wellPotentialU d c x = 2 * newtonPotential d x := fun x hx ↦ by
    simp [wellPotentialU, hcy.le.trans hx]
  have hlt_Ioo : ∀ x ∈ Ioo y z, wellPotentialU d c x < E₂ := fun x hx ↦ by
    rw [hwell_eq x hx.1.le]
    rcases le_total x 1 with hle1 | hge1
    · have hlt := strictAntiOn_newtonPotential_Ioc hd1
        ⟨hy_pos, hy_lt1.le⟩ ⟨hy_pos.trans hx.1, hle1⟩ hx.1
      linarith [hy_pot]
    · have hgt := strictMonoOn_newtonPotential_Ici hd1 hge1 (hge1.trans hx.2.le) hx.2
      linarith [hz_pot]
  have hQy : 0 < wellForceQ d c y := by
    simp only [wellForceQ, hcy.le, ↓reduceIte, neg_pos]
    exact newtonForceNeg_neg_of_lt_one hd1 hy_pos hy_lt1
  have hQz : wellForceQ d c z < 0 := by
    simp only [wellForceQ, (hcy.le.trans (hy_lt1.trans hz_gt1).le), ↓reduceIte, neg_neg_iff_pos]
    exact newtonForceNeg_pos_of_one_lt hd1 hz_gt1
  have hquad_eq : ODE.quadratureTime (wellPotentialU d c) E₂ y z =
      ODE.quadratureTime (fun s ↦ 2 * newtonPotential d s) E₂ y z := by
    rw [ODE.quadratureTime_def, ODE.quadratureTime_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (hy_lt1.trans hz_gt1).le] at hu
    rw [hwell_eq u hu.1]
  have hcond : 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) := ⟨hd, hG₀, hne⟩
  have hper_eq : charTrajectoryPeriod d G₀ F₀ =
      2 * ODE.quadratureTime (wellPotentialU d c) E₂ y z := by
    rw [hquad_eq]; unfold charTrajectoryPeriod
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond), ODE.quadratureTime_def]
  exact ⟨hc_pos, hcy, hy_lt1, hz_gt1, hasDerivAt_wellPotentialU hd1 hc_pos,
    continuous_wellForceQ hc_pos, hlt_Ioo, (hwell_eq y le_rfl).trans hy_pot,
    (hwell_eq z (hy_lt1.trans hz_gt1).le).trans hz_pot, hQy, hQz, hquad_eq, hper_eq⟩

/-- Strict positivity of `charTrajectoryPeriod` on `{G₀ < 1 / d}` for `2 ≤ d`. -/
theorem charTrajectoryPeriod_pos {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) :
    0 < charTrajectoryPeriod d G₀ F₀ := by
  by_cases hne : (G₀, F₀) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    rw [charTrajectoryPeriod_zero]; positivity
  · obtain ⟨_, _, hy_lt1, hz_gt1, hU, _, hlt_Ioo, hyU, hzU, hQy, hQz, _, hper_eq⟩ :=
      newton_well_setup hd (F₀ := F₀) hG₀ hne
    rw [hper_eq]
    have hyz : newtonCoord d (charRootNeg d G₀ F₀) < newtonCoord d (charRootPos d G₀ F₀) :=
      hy_lt1.trans hz_gt1
    have hint := ODE.intervalIntegrable_inv_sqrt_two_turning hyz hU hlt_Ioo hyU hzU hQy hQz
    have hUcont : Continuous _ := continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt
    exact mul_pos two_pos (ODE.quadratureTime_pos hyz hUcont hint hlt_Ioo)

/-- **Quadrature period formula `\eqref{T}` (Lemma 3, Part 1)**: for `2 ≤ d`, `G₀ < 1 / d`, and
`(G₀, F₀) ≠ (0, 0)`, the characteristic period equals
`2 * ∫ η in charRootNeg d G₀ F₀..charRootPos d G₀ F₀, ((1 - d * η) * charUpperF d G₀ F₀ η)⁻¹`
(with the improper integral integrable over `[G_-, G_+]`). -/
theorem charTrajectoryPeriod_eq_integral {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0)) :
    IntervalIntegrable (fun η ↦ ((1 - (d : ℝ) * η) * charUpperF d G₀ F₀ η)⁻¹) volume
        (charRootNeg d G₀ F₀) (charRootPos d G₀ F₀) ∧
      charTrajectoryPeriod d G₀ F₀ =
        2 * ∫ η in charRootNeg d G₀ F₀..charRootPos d G₀ F₀,
          ((1 - (d : ℝ) * η) * charUpperF d G₀ F₀ η)⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, _, hy_lt1, hz_gt1, hU, _, hlt_Ioo, hyU, hzU, hQy, hQz, _⟩ :=
    newton_well_setup hd (F₀ := F₀) hG₀ hne
  set Gm := charRootNeg d G₀ F₀
  set Gp := charRootPos d G₀ F₀
  set y := newtonCoord d Gm
  set z := newtonCoord d Gp
  set E₂ := 2 * charEnergy d G₀ F₀
  have hneg := charRootNeg_spec hd hG₀ hne
  have hpos := charRootPos_spec hd hG₀ hne
  have hGm_lt : Gm < Gp := hneg.1.trans hpos.1
  have hyz : y < z := hy_lt1.trans hz_gt1
  have hint_well := ODE.intervalIntegrable_inv_sqrt_two_turning hyz hU hlt_Ioo hyU hzU hQy hQz
  have hint_s : IntervalIntegrable (fun s ↦ (Real.sqrt (E₂ - 2 * newtonPotential d s))⁻¹)
      volume y z := by
    refine hint_well.congr fun u hu ↦ ?_
    rw [uIoc_of_le hyz.le] at hu
    have hcu : y / 2 ≤ u := (half_lt_self (newtonCoord_pos hd1
      (hneg.1.trans (div_pos zero_lt_one (Nat.cast_pos.mpr (by omega)))))).le.trans hu.1.le
    simp [wellPotentialU, hcu]
  let f : ℝ → ℝ := newtonCoord d
  let f' : ℝ → ℝ := fun η ↦ newtonCoord d η / (1 - (d : ℝ) * η)
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (E₂ - 2 * newtonPotential d s))⁻¹
  have hf_eq : f = fun x ↦ (1 - (d : ℝ) * x) ^ (-1 / (d : ℝ)) := funext (newtonCoord_def d)
  have hf_cont : ContinuousOn f (uIcc Gm Gp) := by
    rw [uIcc_of_le hGm_lt.le, hf_eq]
    refine ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun η hη ↦ Or.inl ((one_sub_mul_pos_iff' hd1).mpr (hη.2.trans_lt hpos.2.1)).ne'
  have hf_deriv : ∀ η ∈ Ioo (min Gm Gp) (max Gm Gp), HasDerivAt f (f' η) η := fun η hη ↦ by
    rw [min_eq_left hGm_lt.le, max_eq_right hGm_lt.le] at hη
    have hp : 0 < 1 - (d : ℝ) * η := (one_sub_mul_pos_iff' hd1).mpr (hη.2.trans hpos.2.1)
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - (d : ℝ) * x) (-(d : ℝ)) η :=
      ((hasDerivAt_const η (1 : ℝ)).sub ((hasDerivAt_id η).const_mul (d : ℝ))).congr_deriv (by ring)
    rw [hf_eq]
    refine (h1.rpow_const (p := -1 / (d : ℝ)) (Or.inl hp.ne')).congr_deriv ?_
    dsimp [f']
    have hmul : (1 - (d : ℝ) * η) ^ (-1 / (d : ℝ) - 1) * (1 - (d : ℝ) * η) = newtonCoord d η := by
      rw [newtonCoord_def, ← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [← hmul]; field_simp [hd_ne, hp.ne']
  have hf'_nn : ∀ η ∈ Ioo (min Gm Gp) (max Gm Gp), 0 ≤ f' η := fun η hη ↦ by
    rw [min_eq_left hGm_lt.le, max_eq_right hGm_lt.le] at hη
    have hlt := hη.2.trans hpos.2.1
    exact div_nonneg (newtonCoord_pos hd1 hlt).le ((one_sub_mul_pos_iff' hd1).mpr hlt).le
  have hint_comp : IntervalIntegrable (fun η ↦ (g ∘ f) η * f' η) volume Gm Gp :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf_cont hf_deriv hf'_nn).mpr
      hint_s
  have hpt_eq : ∀ η ∈ uIoc Gm Gp,
      (g ∘ f) η * f' η = ((1 - (d : ℝ) * η) * charUpperF d G₀ F₀ η)⁻¹ := fun η hη ↦ by
    rw [uIoc_of_le hGm_lt.le] at hη
    have hlt := hη.2.trans_lt hpos.2.1
    have hp : 0 < 1 - (d : ℝ) * η := (one_sub_mul_pos_iff' hd1).mpr hlt
    have hs_pos : 0 < newtonCoord d η := newtonCoord_pos hd1 hlt
    dsimp [g, f, f', E₂]
    rw [charUpperF_def, show 2 * charEnergy d G₀ F₀ - 2 * newtonPotential d (newtonCoord d η) =
      2 * (charEnergy d G₀ F₀ - newtonPotential d (newtonCoord d η)) by ring]
    set sq := Real.sqrt (2 * (charEnergy d G₀ F₀ - newtonPotential d (newtonCoord d η)))
    by_cases hsq : sq = 0
    · simp [hsq]
    · field_simp [hp.ne', hs_pos.ne', hsq]
  have hint_target : IntervalIntegrable
      (fun η ↦ ((1 - (d : ℝ) * η) * charUpperF d G₀ F₀ η)⁻¹) volume Gm Gp :=
    hint_comp.congr hpt_eq
  have hint_val : (∫ η in Gm..Gp, ((1 - (d : ℝ) * η) * charUpperF d G₀ F₀ η)⁻¹) =
      ∫ s in y..z, g s := by
    have hcongr : (∫ η in Gm..Gp, ((1 - (d : ℝ) * η) * charUpperF d G₀ F₀ η)⁻¹) =
        ∫ η in Gm..Gp, (g ∘ f) η * f' η :=
      intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun η hη ↦ (hpt_eq η hη).symm)
    rw [hcongr]
    exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hf_cont hf_deriv hf'_nn
  have hcond : 2 ≤ d ∧ G₀ < 1 / (d : ℝ) ∧ (G₀, F₀) ≠ (0, 0) := ⟨hd, hG₀, hne⟩
  have hper : charTrajectoryPeriod d G₀ F₀ = 2 * ∫ s in y..z, g s := by
    unfold charTrajectoryPeriod
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)]
  exact ⟨hint_target, by rw [hper, hint_val]⟩

private lemma exists_shift_asymmPeriodicSol {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0)) :
    let y := newtonCoord d (charRootNeg d G₀ F₀)
    let z := newtonCoord d (charRootPos d G₀ F₀)
    let c := y / 2
    let E₂ := 2 * charEnergy d G₀ F₀
    ∃ θ : ℝ, ∀ t : ℝ,
      newtonCoord d (charTraj d G₀ F₀ t).1 =
        ODE.asymmPeriodicSol (wellPotentialU d c) E₂ y z (t - θ) ∧
      (charTraj d G₀ F₀ t).2 * newtonCoord d (charTraj d G₀ F₀ t).1 =
        ODE.asymmPeriodicSolDeriv (wellPotentialU d c) E₂ y z (t - θ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨_, hcy, hy_lt1, hz_gt1, hU, hQcont, hlt_Ioo, hyU, hzU, hQy, hQz, _⟩ :=
    newton_well_setup hd (F₀ := F₀) hG₀ hne
  set y := newtonCoord d (charRootNeg d G₀ F₀)
  set z := newtonCoord d (charRootPos d G₀ F₀)
  set c := y / 2
  set E₂ := 2 * charEnergy d G₀ F₀
  have hyz : y < z := hy_lt1.trans hz_gt1
  let s : ℝ → ℝ := fun t ↦ newtonCoord d (charTraj d G₀ F₀ t).1
  let v : ℝ → ℝ := fun t ↦ (charTraj d G₀ F₀ t).2 * s t
  have hsol := isCharSol_charTraj hd (F₀ := F₀) hG₀
  have hnewt := newton_of_isCharSolOn hd1 (hsol.isCharSolOn univ)
    (fun t _ ↦ charTraj_fst_lt hd hG₀ t)
  have hs_d : ∀ t, HasDerivAt s (v t) t := fun t ↦ by simpa using (hnewt t trivial).2.1
  have hs_ge_y : ∀ t, y ≤ s t ∧ s t ≤ z := fun t ↦ by
    have hEt := charEnergy_charTraj hd (F₀ := F₀) hG₀ t
    have hpot_le : newtonPotential d (s t) ≤ charEnergy d G₀ F₀ := by
      rw [← hEt, charEnergy_def]
      linarith [show 0 ≤ (1 / 2 : ℝ) * ((charTraj d G₀ F₀ t).2 * s t) ^ 2 by positivity]
    have hneg := charRootNeg_spec hd hG₀ hne
    have hpos := charRootPos_spec hd hG₀ hne
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hy_lt1' : s t < 1 := hlt.trans hy_lt1
      have hgt := strictAntiOn_newtonPotential_Ioc hd1 ⟨(hnewt t trivial).1, hy_lt1'.le⟩
        ⟨(hnewt t trivial).1.trans hlt, hy_lt1.le⟩ hlt
      have hy_pot : newtonPotential d y = charEnergy d G₀ F₀ := by
        simpa [charEnergy_def, y] using hneg.2
      linarith
    · by_contra hgt; push Not at hgt
      have hlt' := strictMonoOn_newtonPotential_Ici hd1 hz_gt1.le (hz_gt1.trans hgt).le hgt
      have hz_pot : newtonPotential d z = charEnergy d G₀ F₀ := by
        simpa [charEnergy_def, z] using hpos.2.2
      linarith
  have hv_d : ∀ t, HasDerivAt v (wellForceQ d c (s t)) t := fun t ↦ by
    have hvd := (by simpa using (hnewt t trivial).2.2 : HasDerivAt v (-newtonForceNeg d (s t)) t)
    have hcs : c ≤ s t := hcy.le.trans (hs_ge_y t).1
    simpa [wellForceQ, hcs] using hvd
  have hE0 : v 0 ^ 2 + wellPotentialU d c (s 0) = E₂ := by
    have hcs0 : c ≤ s 0 := hcy.le.trans (hs_ge_y 0).1
    have hwp : wellPotentialU d c (s 0) = 2 * newtonPotential d (s 0) := by
      simp [wellPotentialU, hcs0]
    rw [hwp]
    dsimp [v, s, E₂]
    rw [charTraj_zero, charEnergy_def]
    ring
  obtain ⟨_, θ, hθ⟩ := ODE.asymmPeriodicSol_unique_shift hyz hU hlt_Ioo hyU hzU hQy hQz hs_d hv_d
    hE0 (hs_ge_y 0)
  refine ⟨θ, fun t ↦ ⟨hθ t, ?_⟩⟩
  have hasymm_d := (ODE.asymmPeriodicSol_hasDerivAt hyz hU hlt_Ioo hyU hzU hQy hQz hQcont (t - θ)).1
  have hshift : HasDerivAt (fun u ↦ ODE.asymmPeriodicSol (wellPotentialU d c) E₂ y z (u - θ))
      (ODE.asymmPeriodicSolDeriv (wellPotentialU d c) E₂ y z (t - θ)) t := by
    simpa [Function.comp_def] using hasymm_d.comp t ((hasDerivAt_id t).sub_const θ)
  rw [← funext hθ] at hshift
  exact (hs_d t).unique hshift

private lemma newton_well_period_data {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0)) :
    let y := newtonCoord d (charRootNeg d G₀ F₀)
    let z := newtonCoord d (charRootPos d G₀ F₀)
    let c := y / 2
    let E₂ := 2 * charEnergy d G₀ F₀
    let T₂ := 2 * ODE.quadratureTime (wellPotentialU d c) E₂ y z
    charTrajectoryPeriod d G₀ F₀ = T₂ ∧
      Function.Periodic (ODE.asymmPeriodicSol (wellPotentialU d c) E₂ y z) T₂ ∧
      Function.Periodic (ODE.asymmPeriodicSolDeriv (wellPotentialU d c) E₂ y z) T₂ ∧
      (∀ P : ℝ, 0 < P → Function.Periodic (ODE.asymmPeriodicSol (wellPotentialU d c) E₂ y z) P →
        T₂ ≤ P ∧ ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * T₂) ∧
      ∃ θ : ℝ, ∀ t : ℝ,
        newtonCoord d (charTraj d G₀ F₀ t).1 =
          ODE.asymmPeriodicSol (wellPotentialU d c) E₂ y z (t - θ) ∧
        (charTraj d G₀ F₀ t).2 * newtonCoord d (charTraj d G₀ F₀ t).1 =
          ODE.asymmPeriodicSolDeriv (wellPotentialU d c) E₂ y z (t - θ) := by
  obtain ⟨_, _, hy_lt1, hz_gt1, hU, _, hlt_Ioo, hyU, hzU, hQy, hQz, _, hT_eq⟩ :=
    newton_well_setup hd (F₀ := F₀) hG₀ hne
  obtain ⟨θ, hθ⟩ := exists_shift_asymmPeriodicSol hd hG₀ hne
  set y := newtonCoord d (charRootNeg d G₀ F₀)
  set z := newtonCoord d (charRootPos d G₀ F₀)
  set c := y / 2
  set E₂ := 2 * charEnergy d G₀ F₀
  have hyz : y < z := hy_lt1.trans hz_gt1
  have hint := ODE.intervalIntegrable_inv_sqrt_two_turning hyz hU hlt_Ioo hyU hzU hQy hQz
  have hUcont : Continuous _ := continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt
  have hT_half := ODE.quadratureTime_pos hyz hUcont hint hlt_Ioo
  exact ⟨hT_eq, ODE.asymmPeriodicSol_periodic hT_half,
    ODE.asymmPeriodicSolDeriv_periodic hT_half,
    fun _ hP hp ↦ ODE.asymmPeriodicSol_least_period hyz hUcont hint hlt_Ioo hP hp, θ, hθ⟩

/-- **Periodicity of `charTraj` (Lemma 3, Part 2)**: for `2 ≤ d` and `G₀ < 1 / d`,
`charTraj d G₀ F₀` is periodic with period `charTrajectoryPeriod d G₀ F₀`. -/
theorem periodic_charTraj {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) :
    Function.Periodic (charTraj d G₀ F₀) (charTrajectoryPeriod d G₀ F₀) := by
  have hd1 : 1 ≤ d := by omega
  by_cases hne : (G₀, F₀) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    intro t; simp [charTraj_zero_origin]
  · obtain ⟨hT_eq, hper_s, hper_v, _, θ, hθ⟩ := newton_well_period_data hd hG₀ hne
    intro t
    have hs_per : newtonCoord d (charTraj d G₀ F₀ (t + charTrajectoryPeriod d G₀ F₀)).1 =
        newtonCoord d (charTraj d G₀ F₀ t).1 := by
      rw [(hθ _).1, (hθ t).1, hT_eq, add_sub_right_comm]
      exact hper_s (t - θ)
    have hv_per : (charTraj d G₀ F₀ (t + charTrajectoryPeriod d G₀ F₀)).2 *
        newtonCoord d (charTraj d G₀ F₀ (t + charTrajectoryPeriod d G₀ F₀)).1 =
        (charTraj d G₀ F₀ t).2 * newtonCoord d (charTraj d G₀ F₀ t).1 := by
      rw [(hθ _).2, (hθ t).2, hT_eq, add_sub_right_comm]
      exact hper_v (t - θ)
    have hG_eq := (strictMonoOn_newtonCoord hd1).injOn (charTraj_fst_lt hd hG₀ _)
      (charTraj_fst_lt hd hG₀ t) hs_per
    rw [hs_per] at hv_per
    exact Prod.ext hG_eq
      (mul_right_cancel₀ (newtonCoord_pos hd1 (charTraj_fst_lt hd hG₀ t)).ne' hv_per)

/-- **Least positive period of `charTraj` (Lemma 3, Part 3)**: for `2 ≤ d`, `G₀ < 1 / d`, and
`(G₀, F₀) ≠ (0, 0)`, `charTrajectoryPeriod d G₀ F₀` is the least positive period of
`charTraj d G₀ F₀` (and every positive period is a positive integer multiple of it). -/
theorem least_period_charTraj {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ P : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0)) (hP : 0 < P)
    (hper : Function.Periodic (charTraj d G₀ F₀) P) :
    charTrajectoryPeriod d G₀ F₀ ≤ P ∧
      ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * charTrajectoryPeriod d G₀ F₀ := by
  obtain ⟨hT_eq, _, _, hleast, θ, hθ⟩ := newton_well_period_data hd hG₀ hne
  rw [hT_eq]
  refine hleast P hP fun u ↦ ?_
  have h1 := (hθ (u + θ + P)).1
  have h2 := (hθ (u + θ)).1
  rw [show u + θ + P - θ = u + P by ring] at h1
  rw [show u + θ - θ = u by ring] at h2
  rw [← h1, ← h2, hper (u + θ)]

/-- **Zero-mean velocity over a period (Lemma 3, Part 4)**: for `2 ≤ d` and `G₀ < 1 / d`,
`∫ τ in 0..charTrajectoryPeriod d G₀ F₀, (charTraj d G₀ F₀ τ).2 = 0`. -/
theorem integral_charTraj_snd_eq_zero {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) :
    (∫ τ in (0 : ℝ)..charTrajectoryPeriod d G₀ F₀, (charTraj d G₀ F₀ τ).2) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T := charTrajectoryPeriod d G₀ F₀
  have hsol := isCharSol_charTraj hd (F₀ := F₀) hG₀
  have hper := periodic_charTraj hd (F₀ := F₀) hG₀ (0 : ℝ)
  rw [zero_add] at hper
  have hG_per : (charTraj d G₀ F₀ T).1 = G₀ := by
    have := congrArg Prod.fst hper; rwa [charTraj_zero] at this
  have hexp := one_sub_mul_G_eq_exp convex_univ (hsol.isCharSolOn univ) (mem_univ (0 : ℝ))
    (mem_univ T)
  have hG0_eq : (charTraj d G₀ F₀ 0).1 = G₀ := by simp [charTraj_zero]
  rw [hG_per, hG0_eq] at hexp
  have hp : 0 < 1 - (d : ℝ) * G₀ := (one_sub_mul_pos_iff' hd1).mpr hG₀
  have hexp1 : Real.exp (-(d : ℝ) * ∫ τ in (0 : ℝ)..T, (charTraj d G₀ F₀ τ).2) = 1 :=
    mul_left_cancel₀ hp.ne' (hexp.symm.trans (mul_one _).symm)
  have harg0 : -(d : ℝ) * (∫ τ in (0 : ℝ)..T, (charTraj d G₀ F₀ τ).2) = 0 := by
    simpa using congrArg Real.log hexp1
  exact (mul_eq_zero.mp harg0).resolve_left (neg_ne_zero.mpr hd_ne)

end Papers.arxiv_2201_11099
