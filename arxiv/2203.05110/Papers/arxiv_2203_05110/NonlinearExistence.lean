module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Fečkan, Marko Kostić, Daniel
   Velinov, "$(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive
   equations on Banach space", arXiv:2203.05110, https://arxiv.org/abs/2203.05110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05110.GreenOperator

import Papers.arxiv_2203_05110.LinearImpulsive
import Papers.arxiv_2203_05110.GreenRepresentation
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Existence and Uniqueness of $(\omega, \rho)$-Periodic Solutions (Section 3)

This module formalizes Section 3 of Fečkan, Kostić, and Velinov (`arXiv:2203.05110`), proving
existence and uniqueness of $(\omega, \rho)$-periodic mild solutions $y \in \Phi_{\omega, \rho}$
on $[0, \infty)$ to the abstract semilinear integro-differential impulsive evolution equation:
$$\dot{y}(t) = A y(t) + f\Bigl(t, y(t), \int_0^t g(t, s, y(t))\,ds\Bigr), \quad t \neq \tau_k,$$
$$\Delta y|_{t = \tau_k} = B_k y(\tau_k) + d_k, \quad k \in \mathbb{N}.$$

## Main declarations

- `Papers.arxiv_2203_05110.nemytskiiIntegro`: the composite integro-differential forcing
  $t \mapsto f(t, y(t), \int_0^t g(t, s, y(t))\,ds)$.
- `Papers.arxiv_2203_05110.isOmegaRhoPeriodic_nemytskiiIntegro`: preservation of
  $(\omega, \rho)$-periodicity under `nemytskiiIntegro` assuming `(A5)` and `(A6)`.
- `Papers.arxiv_2203_05110.aestronglyMeasurable_nemytskiiIntegro_of_ball_lip`: Carathéodory
  measurability of `nemytskiiIntegro` on a closed ball under local Lipschitz continuity `(A7)`.
- `Papers.arxiv_2203_05110.existsUnique_omegaRhoPeriodic_contraction` (Theorem 3.1,
  lines 587–641): existence, uniqueness, and a priori norm bound
  $\|y\| \le (\|f\|_0 C_2 + C_1) / (1 - L C_2)$ via the Banach contraction mapping principle.
- `Papers.arxiv_2203_05110.exists_omegaRhoPeriodic_schauder` (Theorem 3.2): existence of an
  $(\omega, \rho)$-periodic mild solution in finite dimensions via Schauder's fixed-point theorem.

## Source correspondence

- `main.tex` (`arXiv:2203.05110`), Section 3 (Theorem 3.1,
  lines 587–641; Theorem 3.2, lines 645–736).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2203_05110

section CompositeForcing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The composite integro-differential nonlinearity
$F_y(\tau) = f(\tau, y(\tau), \int_0^\tau g(\tau, s, y(\tau))\,ds)$. -/
@[expose] noncomputable def nemytskiiIntegro (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X)
    (y : ℝ → X) (τ : ℝ) : X :=
  f τ (y τ) (∫ s in (0 : ℝ)..τ, g τ s (y τ))

lemma nemytskiiIntegro_def (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X)
    (y : ℝ → X) (τ : ℝ) :
    nemytskiiIntegro f g y τ = f τ (y τ) (∫ s in (0 : ℝ)..τ, g τ s (y τ)) :=
  rfl

omit [NormedSpace ℂ X] in
/-- Carathéodory measurability: if `F : ℝ → Y → X` is `AEStronglyMeasurable` in `t` for every
`w : Y` and continuous in `w` for every `t`, and `p : ℝ → Y` is `AEStronglyMeasurable`, then
`t ↦ F t (p t)` is `AEStronglyMeasurable`. -/
lemma aestronglyMeasurable_caratheodory {Y : Type*} [PseudoMetricSpace Y]
    {μ : Measure ℝ} {F : ℝ → Y → X} {p : ℝ → Y}
    (hF_meas : ∀ w : Y, AEStronglyMeasurable (fun t ↦ F t w) μ)
    (hF_cont : ∀ t : ℝ, Continuous (F t))
    (hp : AEStronglyMeasurable p μ) :
    AEStronglyMeasurable (fun t ↦ F t (p t)) μ := by
  let p' : ℝ → Y := hp.mk p
  have hp'_meas : StronglyMeasurable p' := hp.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc ℝ Y := hp'_meas.approx
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun t ↦ F t (s n t)) μ := by
    intro n
    have hsum : (fun t ↦ F t (s n t)) =
        fun t ↦ ∑ w ∈ (s n).range, (s n ⁻¹' {w}).indicator (fun r ↦ F r w) t := by
      funext t
      rw [Finset.sum_eq_single (s n t)]
      · simp [Set.indicator_of_mem]
      · intro w _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro hnot; exact absurd (SimpleFunc.mem_range_self (s n) t) hnot
    rw [hsum]
    have hfin : ∀ (S : Finset Y),
        AEStronglyMeasurable (fun t ↦ ∑ w ∈ S, (s n ⁻¹' {w}).indicator (fun r ↦ F r w) t) μ := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => simp [aestronglyMeasurable_const]
      | insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hF_meas a).indicator ((s n).measurableSet_fiber a)).add ih
    exact hfin (s n).range
  refine (aestronglyMeasurable_of_tendsto_ae atTop hs_meas (ae_of_all μ fun t ↦
    ((hF_cont t).tendsto (p' t)).comp (hp'_meas.tendsto_approx t))).congr ?_
  filter_upwards [hp.ae_eq_mk] with t ht; rw [ht]

/-- Continuity of `τ ↦ ∫_0^τ g(τ, s, y(τ)) ds` on each continuity piece `G.pieceSet k` of
`y : PiecewiseContOn G X`. -/
lemma continuousOn_integro_piece (G : ImpulsiveGrid) {g : ℝ → ℝ → X → X}
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (y : PiecewiseContOn G X) (k : Fin (G.numImpulses + 1)) :
    ContinuousOn (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, g τ s (y τ)) (G.pieceSet k) := by
  have hsub : G.pieceSet k ⊆ Icc 0 G.omega := G.pieceSet_subset_Icc k
  let K_img : Set X := y.pieceExt k '' Icc (G.node k.castSucc) (G.node k.succ)
  let B_box : Set ((ℝ × ℝ) × X) := (Icc 0 G.omega ×ˢ Icc 0 G.omega) ×ˢ K_img
  have hg_B : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2) B_box :=
    hg_cont.mono fun _ hq ↦ ⟨⟨hq.1.1.1, hq.1.2.1⟩, trivial⟩
  have hB_comp : IsCompact B_box := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.image_of_continuousOn (y.continuousOn_pieceExt k))
  obtain ⟨M_g, hM_g⟩ := hB_comp.exists_bound_of_continuousOn hg_B
  have hy_mem_K : ∀ τ ∈ G.pieceSet k, y τ ∈ K_img := fun τ hτ ↦
    ⟨τ, by by_cases hk0 : k = 0
           · subst hk0; rw [G.pieceSet_zero] at hτ; exact hτ
           · rw [G.pieceSet_of_ne_zero hk0] at hτ; exact ⟨hτ.1.le, hτ.2⟩,
      y.pieceExt_eq_of_mem_pieceSet k hτ⟩
  intro τ₀ hτ₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let η : ℝ := (ε / 2) / (G.omega + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by linarith [G.omega_pos])
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hB_comp.uniformContinuousOn_of_continuous hg_B) η hη
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (y.continuousOn_piece k τ₀ hτ₀) δ₁ hδ₁_pos
  have hden_M : 0 < |M_g| + 1 := by positivity
  let δ₃ : ℝ := (ε / 2) / (|M_g| + 1)
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁_pos hδ₂_pos) (div_pos (half_pos hε) hden_M),
    fun τ hτ hdist ↦ ?_⟩
  have hdist₁ : dist τ τ₀ < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy_dist : dist (y τ) (y τ₀) < δ₁ :=
    hδ₂ hτ (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hdist₃ : dist τ τ₀ < δ₃ := hdist.trans_le (min_le_right _ _)
  have hτ_icc := hsub hτ; have hτ₀_icc := hsub hτ₀
  have hg_slice : ∀ {a : ℝ}, a ∈ G.pieceSet k →
      ContinuousOn (fun s : ℝ ↦ g a s (y a)) (Icc 0 G.omega) := fun {a} ha ↦
    hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨(hsub ha).1, hs.1⟩, trivial⟩
  have hint_0_τ₀ : IntervalIntegrable (fun s ↦ g τ s (y τ)) volume 0 τ₀ :=
    ((hg_slice hτ).intervalIntegrable_of_Icc G.omega_pos.le).mono_set (by
      rw [uIcc_of_le hτ₀_icc.1, uIcc_of_le G.omega_pos.le]; exact Icc_subset_Icc_right hτ₀_icc.2)
  have hint_τ₀_τ : IntervalIntegrable (fun s ↦ g τ s (y τ)) volume τ₀ τ :=
    ((hg_slice hτ).intervalIntegrable_of_Icc G.omega_pos.le).mono_set
      (by rw [uIcc_of_le G.omega_pos.le]; exact uIcc_subset_Icc hτ₀_icc hτ_icc)
  have hint_0_τ₀' : IntervalIntegrable (fun s ↦ g τ₀ s (y τ₀)) volume 0 τ₀ :=
    ((hg_slice hτ₀).intervalIntegrable_of_Icc G.omega_pos.le).mono_set (by
      rw [uIcc_of_le hτ₀_icc.1, uIcc_of_le G.omega_pos.le]; exact Icc_subset_Icc_right hτ₀_icc.2)
  have hdiff_split :
      (∫ s in (0 : ℝ)..τ, g τ s (y τ)) - (∫ s in (0 : ℝ)..τ₀, g τ₀ s (y τ₀)) =
        (∫ s in (0 : ℝ)..τ₀, (g τ s (y τ) - g τ₀ s (y τ₀))) + (∫ s in τ₀..τ, g τ s (y τ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_τ₀ hint_τ₀_τ,
      intervalIntegral.integral_sub hint_0_τ₀ hint_0_τ₀']; abel
  have hterm1 : ‖∫ s in (0 : ℝ)..τ₀, (g τ s (y τ) - g τ₀ s (y τ₀))‖ ≤ ε / 2 := by
    calc ‖∫ s in (0 : ℝ)..τ₀, (g τ s (y τ) - g τ₀ s (y τ₀))‖
      _ ≤ ∫ s in (0 : ℝ)..τ₀, ‖g τ s (y τ) - g τ₀ s (y τ₀)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hτ₀_icc.1
      _ ≤ ∫ _ in (0 : ℝ)..τ₀, η := by
          refine intervalIntegral.integral_mono_on hτ₀_icc.1
            ((((hg_slice hτ).sub (hg_slice hτ₀)).norm.mono
              (Icc_subset_Icc_right hτ₀_icc.2)).intervalIntegrable_of_Icc hτ₀_icc.1)
            (continuous_const.intervalIntegrable 0 τ₀) fun s hs ↦ ?_
          have hs_icc : s ∈ Icc 0 G.omega := ⟨hs.1, hs.2.trans hτ₀_icc.2⟩
          have hp_dist : dist ((τ, s), y τ) ((τ₀, s), y τ₀) < δ₁ := by
            rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
            exact ⟨⟨hdist₁, by simpa using hδ₁_pos⟩, hy_dist⟩
          exact (dist_eq_norm _ _).symm.trans_le
            (hδ₁ ((τ, s), y τ) ⟨⟨hτ_icc, hs_icc⟩, hy_mem_K τ hτ⟩
              ((τ₀, s), y τ₀) ⟨⟨hτ₀_icc, hs_icc⟩, hy_mem_K τ₀ hτ₀⟩ hp_dist).le
      _ = η * τ₀ := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ η * (G.omega + 1) := mul_le_mul_of_nonneg_left (by linarith [hτ₀_icc.2]) hη.le
      _ = ε / 2 := by dsimp [η]; field_simp [(by linarith [G.omega_pos] : G.omega + 1 ≠ 0)]
  have hterm2 : ‖∫ s in τ₀..τ, g τ s (y τ)‖ < ε / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := |M_g|)
      (a := τ₀) (b := τ) (f := fun s ↦ g τ s (y τ)) fun s hs ↦
        (hM_g ((τ, s), y τ)
          ⟨⟨hτ_icc, uIcc_subset_Icc hτ₀_icc hτ_icc (uIoc_subset_uIcc hs)⟩, hy_mem_K τ hτ⟩).trans
          (le_abs_self M_g)
    rw [(Real.dist_eq τ τ₀).symm] at hle
    calc ‖∫ s in τ₀..τ, g τ s (y τ)‖
      _ ≤ |M_g| * dist τ τ₀ := hle
      _ ≤ (|M_g| + 1) * dist τ τ₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (|M_g| + 1) * δ₃ := mul_lt_mul_of_pos_left hdist₃ hden_M
      _ = ε / 2 := by dsimp [δ₃]; field_simp [hden_M.ne']
  rw [dist_eq_norm, hdiff_split]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hterm1 hterm2).trans_eq (add_halves ε))

private lemma aestronglyMeasurable_on_Icc_of_pieceSet {Y : Type*} [PseudoMetricSpace Y]
    (G : ImpulsiveGrid) {q : ℝ → Y}
    (hq : ∀ k : Fin (G.numImpulses + 1), ContinuousOn q (G.pieceSet k)) :
    AEStronglyMeasurable q (volume.restrict (Icc 0 G.omega)) := by
  have hunion : Icc 0 G.omega ⊆ ⋃ k : Fin (G.numImpulses + 1), G.pieceSet k := fun τ hτ ↦ by
    obtain ⟨k, hk, -⟩ := G.existsUnique_mem_pieceSet hτ; exact mem_iUnion.mpr ⟨k, hk⟩
  refine (aestronglyMeasurable_iUnion_iff.mpr fun k ↦ (hq k).aestronglyMeasurable ?_).mono_measure
    (Measure.restrict_mono hunion le_rfl)
  by_cases hk0 : k = 0
  · subst hk0; rw [G.pieceSet_zero]; exact measurableSet_Icc
  · rw [G.pieceSet_of_ne_zero hk0]; exact measurableSet_Ioc

/-- Strong measurability of `nemytskiiIntegro f g y` on `[0, G.omega]` for any
`y : PiecewiseContOn G X`, continuous `g` on `[0, ∞) × [0, ∞) × X`, and Carathéodory `f`. -/
lemma aestronglyMeasurable_nemytskiiIntegro (G : ImpulsiveGrid)
    {f : ℝ → X → X → X} {g : ℝ → ℝ → X → X}
    (hf_meas : ∀ x z : X, AEStronglyMeasurable (fun τ ↦ f τ x z) (volume.restrict (Icc 0 G.omega)))
    (hf_cont : ∀ τ ∈ Icc 0 G.omega, Continuous (fun p : X × X ↦ f τ p.1 p.2))
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (y : PiecewiseContOn G X) :
    AEStronglyMeasurable (nemytskiiIntegro f g y) (volume.restrict (Icc 0 G.omega)) := by
  let p : ℝ → X × X := fun τ ↦ (y τ, ∫ s in (0 : ℝ)..τ, g τ s (y τ))
  have hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 G.omega)) :=
    aestronglyMeasurable_on_Icc_of_pieceSet G fun k ↦
      (y.continuousOn_piece k).prodMk (continuousOn_integro_piece G hg_cont y k)
  let F : ℝ → X × X → X := fun τ w ↦ if τ ∈ Icc 0 G.omega then f τ w.1 w.2 else 0
  have hF_meas : ∀ w : X × X,
      AEStronglyMeasurable (fun τ ↦ F τ w) (volume.restrict (Icc 0 G.omega)) := fun w ↦
    (hf_meas w.1 w.2).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; simp only [F, hτ, ↓reduceIte])
  have hF_cont : ∀ τ : ℝ, Continuous (F τ) := fun τ ↦ by
    dsimp only [F]; split_ifs with hτ
    · exact hf_cont τ hτ
    · exact continuous_const
  refine (aestronglyMeasurable_caratheodory hF_meas hF_cont hp_meas).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  simp only [F, hτ, ↓reduceIte, nemytskiiIntegro, p]

/-- Under `(A5)` and `(A6)`, if `y` is $(\omega, \rho)$-periodic then the composite
integro-differential forcing `nemytskiiIntegro f g y` is also $(\omega, \rho)$-periodic. -/
lemma isOmegaRhoPeriodic_nemytskiiIntegro [CompleteSpace X] (G : ImpulsiveGrid)
    (ρ : X ≃L[ℂ] X) (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X)
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (hA5 : ∀ t ≥ 0, ∀ z : X,
      f (t + G.omega) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + G.omega), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)))
    (hA6 : ∀ t ≥ 0, ∀ s ∈ Icc 0 (t + G.omega), ∀ z : X,
      g (t + G.omega) s (ρ z) = ρ (g t s z))
    {y : ℝ → X} (hy : IsOmegaRhoPeriodic G.omega ρ y) :
    IsOmegaRhoPeriodic G.omega ρ (nemytskiiIntegro f g y) := by
  intro t ht
  dsimp only [nemytskiiIntegro]; rw [hy t ht]
  let rhoR : X →L[ℝ] X := ρ.toContinuousLinearMap.restrictScalars ℝ
  have hslice : ContinuousOn (fun s : ℝ ↦ g t s (y t)) (Icc 0 (t + G.omega)) :=
    hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨ht, hs.1⟩, trivial⟩
  have hint_eq :
      (∫ s in (0 : ℝ)..(t + G.omega), g (t + G.omega) s (ρ (y t))) =
        ρ (∫ s in (0 : ℝ)..(t + G.omega), g t s (y t)) := by
    have hcongr : EqOn (fun s ↦ g (t + G.omega) s (ρ (y t)))
        (fun s ↦ rhoR (g t s (y t))) (uIcc 0 (t + G.omega)) := fun s hs ↦ by
      rw [uIcc_of_le (by linarith [G.omega_pos])] at hs; exact hA6 t ht s hs (y t)
    rw [intervalIntegral.integral_congr hcongr,
      rhoR.intervalIntegral_comp_comm
        (hslice.intervalIntegrable_of_Icc (by linarith [G.omega_pos]))]
    rfl
  rw [hint_eq]; exact hA5 t ht (y t)

/-- Strong measurability of `nemytskiiIntegro f g y` on `[0, G.omega]` for any
`y : PiecewiseContOn G X` whose values and Volterra integrals stay in `Metric.closedBall 0 ν`,
using only measurability in `t`, continuity of `g` on `[0, ∞) × [0, ∞) × X`, and a.e. local
Lipschitz continuity `(A7)` of `f` on `closedBall 0 ν`. -/
lemma aestronglyMeasurable_nemytskiiIntegro_of_ball_lip (G : ImpulsiveGrid)
    {f : ℝ → X → X → X} {g : ℝ → ℝ → X → X} {L_f ν : ℝ} (hLf : 0 ≤ L_f)
    (hf_meas : ∀ x z : X, AEStronglyMeasurable (fun τ ↦ f τ x z) (volume.restrict (Icc 0 G.omega)))
    (hf_lip : ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ∀ x₁ x₂ z₁ z₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (y : PiecewiseContOn G X)
    (hy_ν : ∀ τ ∈ Icc 0 G.omega, ‖y τ‖ ≤ ν)
    (hz_ν : ∀ τ ∈ Icc 0 G.omega, ‖∫ s in (0 : ℝ)..τ, g τ s (y τ)‖ ≤ ν) :
    AEStronglyMeasurable (nemytskiiIntegro f g y) (volume.restrict (Icc 0 G.omega)) := by
  let B := Metric.closedBall (0 : X) ν
  let Y := B × B
  have h0ν : (0 : X) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]
    exact (norm_nonneg (y 0)).trans (hy_ν 0 ⟨le_rfl, G.omega_pos.le⟩)
  let p : ℝ → Y := fun τ ↦
    if hτ : τ ∈ Icc 0 G.omega then
      (⟨y τ, by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_ν τ hτ⟩,
       ⟨∫ s in (0 : ℝ)..τ, g τ s (y τ),
         by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_ν τ hτ⟩)
    else (⟨0, h0ν⟩, ⟨0, h0ν⟩)
  have hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 G.omega)) := by
    refine aestronglyMeasurable_on_Icc_of_pieceSet G fun k τ₀ hτ₀ ↦ ?_
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp
      (((y.continuousOn_piece k).prodMk (continuousOn_integro_piece G hg_cont y k)) τ₀ hτ₀) ε hε
    refine ⟨δ, hδ, fun τ hτ hdist ↦ ?_⟩
    have h1 := G.pieceSet_subset_Icc k hτ; have h0 := G.pieceSet_subset_Icc k hτ₀
    have hlt := h hτ hdist; rw [Prod.dist_eq] at hlt
    dsimp only [p, Y]; simp only [h1, h0, ↓reduceDIte, Prod.dist_eq, Subtype.dist_eq]
    exact hlt
  classical
  let F : ℝ → Y → X := fun τ w ↦
    if _hτ : τ ∈ Icc 0 G.omega ∧
        (∀ x₁ x₂ z₁ z₂ : X, ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
          ‖f τ x₁ z₁ - f τ x₂ z₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) then
      f τ w.1.1 w.2.1
    else 0
  have hF_meas : ∀ w : Y, AEStronglyMeasurable (fun τ ↦ F τ w) (volume.restrict (Icc 0 G.omega)) :=
    fun w ↦ (hf_meas w.1.1 w.2.1).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hf_lip] with τ hτ hlip
      dsimp only [F]; split_ifs with h <;> first | rfl | exact absurd ⟨hτ, hlip⟩ h)
  have hF_cont : ∀ τ : ℝ, Continuous (F τ) := by
    intro τ; dsimp only [F]; split_ifs with hτ
    · refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * L_f, by linarith⟩) fun w₁ w₂ ↦ ?_).continuous
      have h1 : ‖w₁.1.1‖ ≤ ν := (dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp w₁.1.2)
      have h2 : ‖w₂.1.1‖ ≤ ν := (dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp w₂.1.2)
      have h3 : ‖w₁.2.1‖ ≤ ν := (dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp w₁.2.2)
      have h4 : ‖w₂.2.1‖ ≤ ν := (dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp w₂.2.2)
      calc dist (f τ w₁.1.1 w₁.2.1) (f τ w₂.1.1 w₂.2.1)
        _ = ‖f τ w₁.1.1 w₁.2.1 - f τ w₂.1.1 w₂.2.1‖ := dist_eq_norm _ _
        _ ≤ L_f * (‖w₁.1.1 - w₂.1.1‖ + ‖w₁.2.1 - w₂.2.1‖) := hτ.2 _ _ _ _ h1 h2 h3 h4
        _ = L_f * (dist w₁.1 w₂.1 + dist w₁.2 w₂.2) := by
            rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        _ ≤ L_f * (dist w₁ w₂ + dist w₁ w₂) := mul_le_mul_of_nonneg_left
            (add_le_add (le_max_left _ _) (le_max_right _ _)) hLf
        _ = (2 * L_f) * dist w₁ w₂ := by ring
    · exact continuous_const
  refine (aestronglyMeasurable_caratheodory hF_meas hF_cont hp_meas).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hf_lip] with τ hτ hlip
  dsimp only [F, nemytskiiIntegro]
  split_ifs with h
  · simp only [p, hτ, ↓reduceDIte]
  · exact absurd ⟨hτ, hlip⟩ h

end CompositeForcing

section MildSolutionBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma continuous_realOperator_uncurry [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    S.tendsto_realOperator_apply continuous_fst.continuousAt continuous_snd.continuousAt

private lemma aestronglyMeasurable_impulseProd_apply (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) {μ : Measure ℝ}
    {P : ℝ → Fin G.numImpulses → Prop} [∀ τ, DecidablePred (P τ)]
    (hP : ∀ i : Fin G.numImpulses, MeasurableSet {τ : ℝ | P τ i})
    {h : ℝ → X} (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun τ ↦ impulseProd G B (P τ) (h τ)) μ := by
  have hfold : ∀ (l : List (Fin G.numImpulses)) (acc : ℝ → X →L[ℝ] X),
      (∀ {v : ℝ → X}, AEStronglyMeasurable v μ → AEStronglyMeasurable (fun τ ↦ acc τ (v τ)) μ) →
      ∀ {v : ℝ → X}, AEStronglyMeasurable v μ →
        AEStronglyMeasurable (fun τ ↦
          (l.foldl (fun a i ↦ if P τ i then
            a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ) else a)
            (acc τ)) (v τ)) μ := by
    intro l; induction l with
    | nil => intro acc hacc v hv; exact hacc hv
    | cons i t ih =>
      intro acc hacc v hv; simp only [List.foldl_cons]
      refine ih _ (fun {w} hw ↦ ?_) hv
      have hstep := (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ).continuous
      refine (((hacc (hstep.comp_aestronglyMeasurable hw)).mono_measure
        Measure.restrict_le_self).piecewise (hP i).nullMeasurableSet
        ((hacc hw).mono_measure Measure.restrict_le_self)).congr ?_
      filter_upwards with τ; by_cases hτ : P τ i <;> simp [Set.piecewise, hτ]
  refine (hfold (List.finRange G.numImpulses).reverse (fun _ ↦ ContinuousLinearMap.id ℝ X)
    (fun hv ↦ hv) hh).congr ?_
  filter_upwards with τ; rw [impulseProd_def]; congr 1
  have hfilter : ∀ (l : List (Fin G.numImpulses)) (acc : X →L[ℝ] X),
      l.foldl (fun a i ↦ if P τ i then
        a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ) else a) acc =
      (l.filter (fun i ↦ decide (P τ i))).foldl
        (fun a i ↦ a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ)) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons i t ih =>
      intro acc; simp only [List.filter_cons, List.foldl_cons, decide_eq_true_eq]
      split_ifs <;> exact ih _
  exact hfilter _ _

private lemma aestronglyMeasurable_greenKernel_apply [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X) (t : ℝ)
    {h : ℝ → X} (hh : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega))) :
    AEStronglyMeasurable (fun τ ↦ greenKernel G S B Rinv t τ (h τ))
      (volume.restrict (Ioc 0 G.omega)) := by
  have hh_ioc := hh.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hjoint := continuous_realOperator_uncurry S
  let L₁ : X →L[ℝ] X :=
    (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
      (Rinv.comp ((S.realOperator (G.omega - t)).comp
        (impulseProd G B (fun i ↦ t ≤ G.tau i))))) +
      ContinuousLinearMap.id ℝ X
  let L₂ : X →L[ℝ] X :=
    (S.realOperator t).comp (impulseProd G B (fun i ↦ G.tau i < t))
  have hm1 := aestronglyMeasurable_impulseProd_apply G B
    (P := fun τ i ↦ τ < G.tau i ∧ G.tau i < t)
    (fun i ↦ by
      by_cases h : G.tau i < t
      · have : {τ : ℝ | τ < G.tau i ∧ G.tau i < t} = Iio (G.tau i) := by ext τ; simp [h]
        rw [this]; exact measurableSet_Iio
      · have : {τ : ℝ | τ < G.tau i ∧ G.tau i < t} = ∅ := by ext τ; simp [h]
        rw [this]; exact MeasurableSet.empty) hh_ioc
  have hm2 := aestronglyMeasurable_impulseProd_apply G B
    (P := fun τ i ↦ τ < G.tau i) (fun _ ↦ measurableSet_Iio) hh_ioc
  have hb1 : AEStronglyMeasurable (fun τ ↦ L₁ (S.realOperator (t - τ)
      (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (h τ))))
      (volume.restrict (Ioc 0 G.omega)) :=
    L₁.continuous.comp_aestronglyMeasurable (hjoint.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hm1))
  have hb2 : AEStronglyMeasurable (fun τ ↦ L₂ (Rinv (S.realOperator (G.omega - τ)
      (impulseProd G B (fun i ↦ τ < G.tau i) (h τ)))))
      (volume.restrict (Ioc 0 G.omega)) :=
    L₂.continuous.comp_aestronglyMeasurable (Rinv.continuous.comp_aestronglyMeasurable
      (hjoint.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hm2)))
  refine ((hb1.mono_measure Measure.restrict_le_self).piecewise
    (measurableSet_Iio (a := t)).nullMeasurableSet
    (hb2.mono_measure Measure.restrict_le_self)).congr ?_
  filter_upwards with τ
  rw [greenKernel_def]
  simp only [Set.piecewise, Set.mem_Iio, L₁, L₂, ContinuousLinearMap.comp_apply]
  split_ifs <;> rfl

omit [NormedSpace ℂ X] in
private lemma nonneg_of_ae_norm_le' (G : ImpulsiveGrid) {h : ℝ → X} {K : ℝ}
    (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K) : 0 ≤ K := by
  have hne : volume.restrict (Icc 0 G.omega) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith [G.omega_pos]
  have : NeZero (volume.restrict (Icc 0 G.omega)) := ⟨hne⟩
  obtain ⟨τ, hτ⟩ := hh_bdd.exists
  exact (norm_nonneg (h τ)).trans hτ

private lemma intervalIntegrable_semigroup_impulseProd_of_meas [CompleteSpace X]
    (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X)
    (P : ℝ → Fin G.numImpulses → Prop) [∀ τ, DecidablePred (P τ)]
    (hP : ∀ i : Fin G.numImpulses, MeasurableSet {τ : ℝ | P τ i})
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    {K : ℝ} (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ c) (hc : c ≤ G.omega) :
    IntervalIntegrable
      (fun τ ↦ S.realOperator (c - τ) (impulseProd G B (P τ) (h τ))) volume a b := by
  obtain ⟨γ, M, hS⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  have hK : 0 ≤ K := nonneg_of_ae_norm_le' G hh_bdd
  let E := max (Real.exp (γ * G.omega)) 1
  have hE : 0 ≤ E := zero_le_one.trans (le_max_right _ _)
  have hsub_ab : Icc a b ⊆ Icc 0 G.omega := fun τ hτ ↦ ⟨ha.trans hτ.1, hτ.2.trans (hb.trans hc)⟩
  have hmeas_ab : AEStronglyMeasurable h (volume.restrict (Icc a b)) :=
    hh_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl)
  have himp_ab : AEStronglyMeasurable (fun τ ↦ impulseProd G B (P τ) (h τ))
      (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_impulseProd_apply G B hP hmeas_ab
  have hae : AEStronglyMeasurable
      (fun τ ↦ S.realOperator (c - τ) (impulseProd G B (P τ) (h τ))) (volume.restrict (Icc a b)) :=
    (continuous_realOperator_uncurry S).comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk himp_ab)
  have hbdd_ioc : ∀ᵐ τ ∂volume.restrict (Ioc a b), ‖h τ‖ ≤ K :=
    hh_bdd.filter_mono (ae_mono
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub_ab) le_rfl))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := M * E * impulseProdBound G B * K)).mono'
    (hae.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hbdd_ioc] with τ hτ hKτ
  have hτ_icc : τ ∈ Icc a b := Ioc_subset_Icc_self hτ
  have hct_nn : 0 ≤ c - τ := sub_nonneg.mpr (hτ_icc.2.trans hb)
  have hct_le : c - τ ≤ G.omega := by linarith [ha.trans hτ_icc.1, hc]
  have hSop : ‖S.realOperator (c - τ)‖ ≤ M * E :=
    (hS.bound (c - τ) hct_nn).trans (mul_le_mul_of_nonneg_left (exp_mul_le_max hct_nn hct_le) hM)
  calc ‖S.realOperator (c - τ) (impulseProd G B (P τ) (h τ))‖
    _ ≤ ‖S.realOperator (c - τ)‖ * (‖impulseProd G B (P τ)‖ * ‖h τ‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ (M * E) * (impulseProdBound G B * K) :=
        mul_le_mul hSop (mul_le_mul (norm_impulseProd_le G B (P τ)) hKτ
          (norm_nonneg _) (zero_le_one.trans (one_le_impulseProdBound G B)))
          (by positivity) (mul_nonneg hM hE)
    _ = M * E * impulseProdBound G B * K := by ring

/-- Algebraic expansion of Green's formula into the mild variation-of-constants expression for
any strongly measurable a.e.-bounded forcing `h` on `[0, G.omega]`. -/
lemma greenKernel_expansion_identity_of_meas [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (Rinv : X →L[ℝ] X) (hSB : CommutesSemigroupImpulse G S B)
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    {K : ℝ} (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    S.realOperator t (impulseProd G B (fun i ↦ G.tau i < t) (Rinv ((∫ τ in (0 : ℝ)..G.omega,
          S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))) +
        ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
            (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))))) +
    (∫ τ in (0 : ℝ)..t,
      S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (h τ))) +
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t), S.realOperator (t - G.tau i)
        (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j < t) (d i)) =
    greenOpApply G S B Rinv d h t := by
  let K_int : ℝ → X := fun τ ↦
    S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))
  let Lt : X →L[ℝ] X := (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp Rinv)
  have hK_int_integrable : IntervalIntegrable K_int volume 0 G.omega :=
    intervalIntegrable_semigroup_impulseProd_of_meas G S B
      (fun τ i ↦ τ < G.tau i) (fun _ ↦ measurableSet_Iio)
      hh_meas hh_bdd le_rfl G.omega_pos.le le_rfl le_rfl
  have hLt_integrable : IntervalIntegrable (fun τ ↦ Lt (K_int τ)) volume 0 G.omega :=
    ⟨Lt.integrable_comp hK_int_integrable.1, Lt.integrable_comp hK_int_integrable.2⟩
  have hLt_0t : IntervalIntegrable (fun τ ↦ Lt (K_int τ)) volume 0 t := hLt_integrable.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le G.omega_pos.le]; exact fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩)
  have hLt_tw : IntervalIntegrable (fun τ ↦ Lt (K_int τ)) volume t G.omega :=
    hLt_integrable.mono_set
      (by rw [uIcc_of_le ht.2, uIcc_of_le G.omega_pos.le]; exact fun τ hτ ↦ ⟨ht.1.trans hτ.1, hτ.2⟩)
  have h_kernel_lt : ∀ {τ : ℝ} (hτt : τ < t) (x : X),
      Lt (S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) x)) +
        S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) x) =
      greenKernel G S B Rinv t τ x := by
    intro τ hτt x
    have hwt_nn : 0 ≤ G.omega - t := sub_nonneg.mpr ht.2
    have htr_nn : 0 ≤ t - τ := sub_nonneg.mpr hτt.le
    have hp_split : impulseProd G B (fun i ↦ τ < G.tau i) =
        (impulseProd G B (fun i ↦ t ≤ G.tau i)).comp
          (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)) := by
      rw [← impulseProd_congr G B (P := fun i ↦ τ < G.tau i ∧ G.tau i < G.omega)
            (Q := fun i ↦ τ < G.tau i) (fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩),
          ← impulseProd_congr G B (P := fun i ↦ t ≤ G.tau i ∧ G.tau i < G.omega)
            (Q := fun i ↦ t ≤ G.tau i) (fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩)]
      exact (impulseProd_split_at_tau G B hτt.le ht.2 (fun heq ↦ absurd heq hτt.ne)).symm
    have hcomm_tr := DFunLike.congr_fun
      (commute_impulseProd G B (fun i ↦ t ≤ G.tau i) (hSB (t - τ) htr_nn))
      ((impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)) x)
    simp only [ContinuousLinearMap.comp_apply] at hcomm_tr
    rw [greenKernel_def]
    simp only [hτt, ↓reduceIte, Lt, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [show G.omega - τ = (G.omega - t) + (t - τ) by ring,
      S.realOperator_add_apply (G.omega - t) (t - τ) hwt_nn htr_nn, hp_split,
      ContinuousLinearMap.comp_apply, hcomm_tr]
  have h_kernel_ge : ∀ {τ : ℝ} (htτ : ¬ (τ < t)) (x : X),
      Lt (S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) x)) =
      greenKernel G S B Rinv t τ x := fun htτ x ↦ by
    rw [greenKernel_def]; simp only [htτ, ↓reduceIte, Lt, ContinuousLinearMap.comp_apply]
  have hae_0t : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t →
      Lt (K_int τ) + S.realOperator (t - τ)
        (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (h τ)) =
      greenKernel G S B Rinv t τ (h τ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with τ hne hτ
    rw [uIoc_of_le ht.1] at hτ; exact h_kernel_lt (lt_of_le_of_ne hτ.2 hne) (h τ)
  have hae_tw : ∀ᵐ τ ∂volume, τ ∈ uIoc t G.omega →
      Lt (K_int τ) = greenKernel G S B Rinv t τ (h τ) :=
    Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le ht.2] at hτ; exact h_kernel_ge (not_lt_of_gt hτ.1) (h τ)
  have h_f_0t := intervalIntegrable_semigroup_impulseProd_of_meas G S B
    (fun τ i ↦ τ < G.tau i ∧ G.tau i < t)
    (fun i ↦ by
      by_cases h : G.tau i < t
      · have : {τ : ℝ | τ < G.tau i ∧ G.tau i < t} = Iio (G.tau i) := by ext τ; simp [h]
        rw [this]; exact measurableSet_Iio
      · have : {τ : ℝ | τ < G.tau i ∧ G.tau i < t} = ∅ := by ext τ; simp [h]
        rw [this]; exact MeasurableSet.empty)
    hh_meas hh_bdd le_rfl ht.1 le_rfl ht.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals hLt_0t hLt_tw
  have hLt_int : Lt (∫ τ in (0 : ℝ)..G.omega, K_int τ) = ∫ τ in (0 : ℝ)..G.omega, Lt (K_int τ) :=
    (Lt.intervalIntegral_comp_comm hK_int_integrable).symm
  have hint_f : (∫ τ in (0 : ℝ)..t, Lt (K_int τ)) + (∫ τ in t..G.omega, Lt (K_int τ)) +
      (∫ τ in (0 : ℝ)..t,
        S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (h τ))) =
      ∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (h τ) := by
    rw [add_right_comm, ← intervalIntegral.integral_add hLt_0t h_f_0t,
      intervalIntegral.integral_congr_ae hae_0t, intervalIntegral.integral_congr_ae hae_tw,
      intervalIntegral.integral_add_adjacent_intervals
        ((hLt_0t.add h_f_0t).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_0t))
        (hLt_tw.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_tw))]
  have hsum_d :
      (∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t), Lt (S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)))) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (G.tau i < t)), Lt (S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)))) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t), S.realOperator (t - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j < t) (d i))) =
      ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i) := by
    rw [add_right_comm, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i hi ↦ h_kernel_lt (Finset.mem_filter.mp hi).2 (d i),
      Finset.sum_congr rfl fun i hi ↦ h_kernel_ge (Finset.mem_filter.mp hi).2 (d i),
      Finset.sum_filter_add_sum_filter_not]
  change Lt ((∫ τ in (0 : ℝ)..G.omega, K_int τ) + _) + _ + _ =
    (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (h τ)) +
      ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i)
  rw [map_add, hLt_int, map_sum, ← hadj,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ G.tau i < t), ← hint_f, ← hsum_d]
  abel

/-- Any fixed point `y : PiecewiseContOn G X` of `greenOpPiecewise` satisfies the boundary
condition `y G.omega = ρ (y 0)`, extends to `periodicExtend G ρ y ∈ PhiOmegaRho G ρ`, and
solves the mild impulsive variation-of-constants equation on `[0, G.omega]`. -/
lemma fixedPoint_greenOpPiecewise_imp_mildSol [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hSB : CommutesSemigroupImpulse G S B)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    {K : ℝ} (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K)
    {y : PiecewiseContOn G X}
    (hfix : greenOpPiecewise G S B Rinv d h hh_meas ⟨K, hh_bdd⟩ = y) :
    y G.omega = ρ (y 0) ∧
      periodicExtend G ρ y ∈ PhiOmegaRho G ρ ∧
      IsLinearImpulsiveMildSolOn G S B d h (periodicExtend G ρ y) := by
  have hy_eq : ∀ t ∈ Icc 0 G.omega, y t = greenOpApply G S B Rinv d h t := by
    intro t ht
    rw [← hfix, greenOpPiecewise_apply_of_mem G S B Rinv d h hh_meas ⟨K, hh_bdd⟩ ht]
  have hy0_eq : y 0 =
      Rinv ((∫ τ in (0 : ℝ)..G.omega,
          S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))) +
        ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))) := by
    have h0 := hy_eq 0 ⟨le_rfl, G.omega_pos.le⟩
    have hexp0 := greenKernel_expansion_identity_of_meas G S B d Rinv hSB hh_meas hh_bdd
      ⟨le_rfl, G.omega_pos.le⟩
    have hfilt0 : (Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < 0)) = ∅ := by
      ext i; simp [not_lt_of_ge (G.tau_pos i).le]
    simp only [impulseProd_eq_id_of_forall_not G B fun i ↦ not_lt_of_ge (G.tau_pos i).le,
      hfilt0, S.realOperator_zero, ContinuousLinearMap.id_apply,
      intervalIntegral.integral_same, Finset.sum_empty, add_zero] at hexp0
    exact h0.trans hexp0.symm
  have hend : y G.omega = ρ (y 0) := by
    rw [hy_eq G.omega ⟨G.omega_pos.le, le_rfl⟩, hy_eq 0 ⟨le_rfl, G.omega_pos.le⟩]
    change (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv G.omega τ (h τ)) +
        ∑ i : Fin G.numImpulses, greenKernel G S B Rinv G.omega (G.tau i) (d i) =
      ρ ((∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv 0 τ (h τ)) +
        ∑ i : Fin G.numImpulses, greenKernel G S B Rinv 0 (G.tau i) (d i))
    rw [map_add]
    have hint_ω :
        (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv G.omega τ (h τ)) =
          ρ (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv 0 τ (h τ)) := by
      let Lρ : X →L[ℝ] X := ρ.toContinuousLinearMap.restrictScalars ℝ
      have hK0 :
          IntervalIntegrable (fun τ ↦ greenKernel G S B Rinv 0 τ (h τ)) volume 0 G.omega := by
        have hcongr :
            (fun τ ↦ greenKernel G S B Rinv 0 τ (h τ)) =ᶠ[ae (volume.restrict (uIoc 0 G.omega))]
              fun τ ↦ Rinv (S.realOperator (G.omega - τ)
                (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))) := by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
          rw [uIoc_of_le G.omega_pos.le] at hτ
          rw [greenKernel_def]
          simp only [not_lt_of_ge hτ.1.le, ↓reduceIte,
            impulseProd_eq_id_of_forall_not G B fun i ↦ not_lt_of_ge (G.tau_pos i).le,
            S.realOperator_zero, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply]
        have hmeas_int := intervalIntegrable_semigroup_impulseProd_of_meas G S B
          (fun τ i ↦ τ < G.tau i) (fun _ ↦ measurableSet_Iio)
          hh_meas hh_bdd le_rfl G.omega_pos.le le_rfl le_rfl
        have hRinv_int : IntervalIntegrable
            (fun τ ↦ Rinv (S.realOperator (G.omega - τ)
              (impulseProd G B (fun i ↦ τ < G.tau i) (h τ)))) volume 0 G.omega :=
          ⟨Rinv.integrable_comp hmeas_int.1, Rinv.integrable_comp hmeas_int.2⟩
        exact hRinv_int.congr_ae hcongr.symm
      have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 G.omega →
          greenKernel G S B Rinv G.omega τ (h τ) = Lρ (greenKernel G S B Rinv 0 τ (h τ)) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton G.omega)] with τ hne hτ
        rw [uIoc_of_le G.omega_pos.le] at hτ
        have hco : τ ∈ Ico 0 G.omega := ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hne⟩
        exact DFunLike.congr_fun (greenKernel_omega_eq_rho_zero G S B ρ Rinv hRinv_r hco) (h τ)
      rw [intervalIntegral.integral_congr_ae hae, Lρ.intervalIntegral_comp_comm hK0]
      rfl
    have hsum_ω :
        (∑ i : Fin G.numImpulses, greenKernel G S B Rinv G.omega (G.tau i) (d i)) =
          ρ (∑ i : Fin G.numImpulses, greenKernel G S B Rinv 0 (G.tau i) (d i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hco : G.tau i ∈ Ico 0 G.omega := ⟨(G.tau_pos i).le, G.tau_lt_omega i⟩
      exact DFunLike.congr_fun (greenKernel_omega_eq_rho_zero G S B ρ Rinv hRinv_r hco) (d i)
    rw [hint_ω, hsum_ω]
  refine ⟨hend, periodicExtend_mem_phiOmegaRho G ρ y hend, ?_⟩
  rw [isLinearImpulsiveMildSolOn_iff]
  intro t ht
  rw [periodicExtend_of_mem_Icc G ρ y ht,
    periodicExtend_of_mem_Icc G ρ y ⟨le_rfl, G.omega_pos.le⟩, hy_eq t ht, hy0_eq]
  exact (greenKernel_expansion_identity_of_meas G S B d Rinv hSB hh_meas hh_bdd ht).symm

/-- Any mild solution `y' ∈ PhiOmegaRho G ρ` on `[0, G.omega]` for a strongly measurable
a.e.-bounded forcing `h` satisfies Green's representation `y' t = greenOpApply G S B Rinv d h t`
on `Icc 0 G.omega`. -/
lemma mildSol_eq_greenOpApply_on_Icc [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (hSB : CommutesSemigroupImpulse G S B)
    (hRinv_l : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ X)
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    {K : ℝ} (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K)
    {y' : ℝ → X} (hy'_phi : y' ∈ PhiOmegaRho G ρ)
    (hy'_mild : IsLinearImpulsiveMildSolOn G S B d h y') :
    ∀ t ∈ Icc 0 G.omega, y' t = greenOpApply G S B Rinv d h t := by
  have hy'_end : y' G.omega = ρ (y' 0) := by
    simpa [zero_add] using hy'_phi.2 0 le_rfl
  have hy'_w : y' G.omega =
      S.realOperator G.omega (impulseProd G B (fun _ ↦ True) (y' 0)) +
      ((∫ τ in (0 : ℝ)..G.omega,
          S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))) +
        ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))) := by
    have hw := (isLinearImpulsiveMildSolOn_iff G S B d h y').mp hy'_mild
      G.omega ⟨G.omega_pos.le, le_rfl⟩
    have hp1 : impulseProd G B (fun i ↦ G.tau i < G.omega) = impulseProd G B (fun _ ↦ True) :=
      impulseProd_congr G B fun i ↦ ⟨fun _ ↦ trivial, fun _ ↦ G.tau_lt_omega i⟩
    have hp2 : ∀ τ : ℝ, impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < G.omega) =
        impulseProd G B (fun i ↦ τ < G.tau i) := fun τ ↦
      impulseProd_congr G B fun i ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.tau_lt_omega i⟩⟩
    have hfilt : (Finset.univ.filter (fun i : Fin G.numImpulses ↦ G.tau i < G.omega)) =
        Finset.univ := by
      ext i; simp [G.tau_lt_omega i]
    rw [hw, hp1, hfilt]
    simp only [hp2]
    abel
  have hmon : monodromyOp G S B ρ (y' 0) =
      (∫ τ in (0 : ℝ)..G.omega,
          S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))) +
        ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i)) := by
    rw [monodromyOp_def]
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    change ρ (y' 0) - S.realOperator G.omega (impulseProd G B (fun _ ↦ True) (y' 0)) = _
    rw [← hy'_end, hy'_w, add_sub_cancel_left]
  have hy'0 : y' 0 = Rinv ((∫ τ in (0 : ℝ)..G.omega,
        S.realOperator (G.omega - τ) (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))) +
      ∑ i : Fin G.numImpulses, S.realOperator (G.omega - G.tau i)
        (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))) := by
    rw [← hmon, ← ContinuousLinearMap.comp_apply, hRinv_l, ContinuousLinearMap.id_apply]
  intro t ht
  rw [(isLinearImpulsiveMildSolOn_iff G S B d h y').mp hy'_mild t ht, hy'0]
  exact greenKernel_expansion_identity_of_meas G S B d Rinv hSB hh_meas hh_bdd ht

private lemma intervalIntegrable_greenKernel_apply_of_meas [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    (hh_bdd : ∃ K' : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K')
    {t : ℝ} (ht0 : 0 ≤ t) (htw : t ≤ G.omega) :
    IntervalIntegrable (fun τ ↦ greenKernel G S B Rinv t τ (h τ)) volume 0 G.omega := by
  obtain ⟨K', hK'⟩ := hh_bdd
  have hK'_nn : 0 ≤ K' := nonneg_of_ae_norm_le' G hK'
  obtain ⟨k, hk, -⟩ := G.existsUnique_mem_pieceSet ⟨ht0, htw⟩
  have ht_icc : t ∈ Icc (G.node k.castSucc) (G.node k.succ) := by
    by_cases hk0 : k = 0
    · subst hk0; rw [G.pieceSet_zero] at hk; exact hk
    · rw [G.pieceSet_of_ne_zero hk0] at hk; exact ⟨hk.1.le, hk.2⟩
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP : 0 ≤ P := zero_le_one.trans (one_le_impulseProdBound G B)
  let E := max (Real.exp (γ * G.omega)) 1
  let C_op := (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * (M * P * E)
  have hCop : 0 ≤ C_op := by positivity
  have hK'_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 G.omega), ‖h τ‖ ≤ K' :=
    hK'.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le G.omega_pos.le]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C_op * K')).mono'
    (aestronglyMeasurable_greenKernel_apply G S B Rinv t hh_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hK'_ioc] with τ hτ hKτ
  rw [← pieceKernelOp_eq_greenKernel G S B Rinv k hk τ]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (norm_pieceKernelOp_le G S B Rinv hS k ht_icc (Ioc_subset_Icc_self hτ))
      hKτ (norm_nonneg _) hCop)

private lemma norm_greenOpPiecewise_sub_le [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) {M γ K : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : CommutesSemigroupImpulse G S B) (hK : 0 ≤ K) {h₁ h₂ : ℝ → X}
    (hh₁_meas : AEStronglyMeasurable h₁ (volume.restrict (Icc 0 G.omega)))
    (hh₂_meas : AEStronglyMeasurable h₂ (volume.restrict (Icc 0 G.omega)))
    (hh₁_bdd : ∃ K₁ : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h₁ τ‖ ≤ K₁)
    (hh₂_bdd : ∃ K₂ : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h₂ τ‖ ≤ K₂)
    (hdiff_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h₁ τ - h₂ τ‖ ≤ K) :
    ‖greenOpPiecewise G S B Rinv d h₁ hh₁_meas hh₁_bdd -
      greenOpPiecewise G S B Rinv d h₂ hh₂_meas hh₂_bdd‖ ≤ K * boundC2 G B Rinv M γ := by
  let hdiff : ℝ → X := fun τ ↦ h₁ τ - h₂ τ
  have hdiff_meas : AEStronglyMeasurable hdiff (volume.restrict (Icc 0 G.omega)) :=
    hh₁_meas.sub hh₂_meas
  have heq :
      greenOpPiecewise G S B Rinv d h₁ hh₁_meas hh₁_bdd -
        greenOpPiecewise G S B Rinv d h₂ hh₂_meas hh₂_bdd =
      greenOpPiecewise G S B Rinv 0 hdiff hdiff_meas ⟨K, hdiff_bdd⟩ := by
    refine PiecewiseContOn.ext_Icc fun t ht ↦ ?_
    rw [PiecewiseContOn.sub_apply, greenOpPiecewise_apply_of_mem G S B Rinv d _ _ _ ht,
      greenOpPiecewise_apply_of_mem G S B Rinv d _ _ _ ht,
      greenOpPiecewise_apply_of_mem G S B Rinv 0 _ _ _ ht]
    change ((∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (h₁ τ)) +
          ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i)) -
        ((∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (h₂ τ)) +
          ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i)) =
      (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (h₁ τ - h₂ τ)) +
        ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) ((0 : Fin G.numImpulses → X) i)
    have hi1 :=
      intervalIntegrable_greenKernel_apply_of_meas G S B Rinv hS hh₁_meas hh₁_bdd ht.1 ht.2
    have hi2 :=
      intervalIntegrable_greenKernel_apply_of_meas G S B Rinv hS hh₂_meas hh₂_bdd ht.1 ht.2
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
    rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub (greenKernel G S B Rinv t τ) _ _).symm
  rw [heq]
  have hbound := norm_greenOpPiecewise_le G S B Rinv 0 hS (fun i s hs ↦ hcomm s hs i)
    hK hdiff hdiff_meas hdiff_bdd
  have hC1_zero : boundC1 G B Rinv (0 : Fin G.numImpulses → X) M γ = 0 := by
    rw [boundC1_def]; split_ifs <;> simp
  rwa [hC1_zero, add_zero] at hbound

private lemma isSemilinearImpulsiveMildSol_of_fixedPoint [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X) (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X)
    (hSB : CommutesSemigroupImpulse G S B) (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (hA5 : ∀ t ≥ 0, ∀ z : X,
      f (t + G.omega) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + G.omega), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)))
    (hA6 : ∀ t ≥ 0, ∀ s ∈ Icc 0 (t + G.omega), ∀ z : X, g (t + G.omega) s (ρ z) = ρ (g t s z))
    {yStar : PiecewiseContOn G X}
    (hmeas : AEStronglyMeasurable (nemytskiiIntegro f g yStar) (volume.restrict (Icc 0 G.omega)))
    {K : ℝ} (hbdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖nemytskiiIntegro f g yStar τ‖ ≤ K)
    (hfix : greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g yStar) hmeas ⟨K, hbdd⟩ = yStar) :
    IsSemilinearImpulsiveMildSol G S B d ρ f g (periodicExtend G ρ yStar) := by
  obtain ⟨-, hy_phi, hy_mild_raw⟩ :=
    fixedPoint_greenOpPiecewise_imp_mildSol G S B d ρ Rinv hSB hRinv_r hmeas hbdd hfix
  let y : ℝ → X := periodicExtend G ρ yStar
  have heq_on : ∀ τ ∈ Icc 0 G.omega, nemytskiiIntegro f g y τ = nemytskiiIntegro f g yStar τ :=
    fun τ hτ ↦ by dsimp only [nemytskiiIntegro, y]; rw [periodicExtend_of_mem_Icc G ρ yStar hτ]
  have hy_on : IsLinearImpulsiveMildSolOn G S B d (nemytskiiIntegro f g y) y := by
    rw [isLinearImpulsiveMildSolOn_iff] at hy_mild_raw ⊢; intro t ht
    rw [show (∫ τ in (0 : ℝ)..t, S.realOperator (t - τ)
          (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (nemytskiiIntegro f g y τ))) =
        ∫ τ in (0 : ℝ)..t, S.realOperator (t - τ)
          (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (nemytskiiIntegro f g yStar τ))
      from intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ; rw [heq_on τ ⟨hτ.1, hτ.2.trans ht.2⟩]]
    exact hy_mild_raw t ht
  exact ⟨hy_phi, isLinearImpulsiveMildSol_of_mildSolOn G S B d ρ hSB hSρ hBρ
    (isOmegaRhoPeriodic_nemytskiiIntegro G ρ f g hg_cont hA5 hA6 hy_phi.2)
    (hmeas.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact (heq_on τ hτ).symm))
    ⟨K, by filter_upwards [ae_restrict_mem measurableSet_Icc, hbdd] with τ hτ hKτ
           rw [heq_on τ hτ]; exact hKτ⟩
    hy_phi.2 hy_on⟩

private lemma mildSolOn_nemytskiiIntegro_of_eqOn (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X) {y' z' : ℝ → X}
    (hy'_sol : IsSemilinearImpulsiveMildSol G S B d ρ f g y')
    (hz'_eq : ∀ s ∈ Icc 0 G.omega, z' s = y' s) :
    IsLinearImpulsiveMildSolOn G S B d (nemytskiiIntegro f g z') y' := by
  have hy'_on := isLinearImpulsiveMildSolOn_of_mildSol G S B d ρ hy'_sol.2
  rw [isLinearImpulsiveMildSolOn_iff] at hy'_on ⊢; intro s hs
  rw [show (∫ τ in (0 : ℝ)..s, S.realOperator (s - τ)
        (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < s) (nemytskiiIntegro f g z' τ))) =
      ∫ τ in (0 : ℝ)..s, S.realOperator (s - τ)
        (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < s) (nemytskiiIntegro f g y' τ)) from
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hs.1] at hτ; dsimp only [nemytskiiIntegro]
      rw [hz'_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩]]
  exact hy'_on s hs

end MildSolutionBridge

/-! ### Theorem 3.1: Contraction Mapping Existence and Uniqueness -/

section ContractionTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_integro_le_of_lip (G : ImpulsiveGrid) {g : ℝ → ℝ → X → X}
    {L_g g0 ν : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ∀ x₁ x₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖g t s x₁ - g t s x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hg0_bound : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ‖g t s 0‖ ≤ g0)
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    {y : ℝ → X} {r : ℝ} (hr : 0 ≤ r) (hr_ν : r ≤ ν)
    (hy_bdd : ∀ t ∈ Icc 0 G.omega, ‖y t‖ ≤ r) :
    ∀ t ∈ Icc 0 G.omega, ‖∫ s in (0 : ℝ)..t, g t s (y t)‖ ≤ G.omega * (L_g * r + g0) := by
  intro t ht
  have h0_le_ν : (0 : ℝ) ≤ ν := hr.trans hr_ν
  have hg_slice : ContinuousOn (fun s : ℝ ↦ g t s (y t)) (Icc 0 t) :=
    hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨ht.1, hs.1⟩, trivial⟩
  have hg0_nonneg : 0 ≤ g0 := (norm_nonneg (g t 0 0)).trans (hg0_bound t ht 0 ⟨le_rfl, ht.1⟩)
  calc ‖∫ s in (0 : ℝ)..t, g t s (y t)‖
    _ ≤ ∫ s in (0 : ℝ)..t, ‖g t s (y t)‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ _ in (0 : ℝ)..t, (L_g * r + g0) := by
        refine intervalIntegral.integral_mono_on ht.1
          (hg_slice.norm.intervalIntegrable_of_Icc ht.1)
          (continuous_const.intervalIntegrable 0 t) fun s hs ↦ ?_
        have htri : ‖g t s (y t)‖ ≤ ‖g t s (y t) - g t s 0‖ + ‖g t s 0‖ :=
          (norm_le_insert' _ _).trans_eq (add_comm _ _)
        have hlip := hg_lip t ht s hs (y t) 0 ((hy_bdd t ht).trans hr_ν) (by simpa using h0_le_ν)
        simp only [sub_zero] at hlip
        exact htri.trans (add_le_add
          (hlip.trans (mul_le_mul_of_nonneg_left (hy_bdd t ht) hLg)) (hg0_bound t ht s hs))
    _ = (L_g * r + g0) * t := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    _ ≤ (L_g * r + g0) * G.omega := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ = G.omega * (L_g * r + g0) := by ring

private lemma nemytskiiIntegro_norm_le_of_lip (G : ImpulsiveGrid)
    {f : ℝ → X → X → X} {g : ℝ → ℝ → X → X}
    {L_f L_g f0 g0 ν : ℝ} (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g)
    (hf_lip : ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ∀ x₁ x₂ z₁ z₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ∀ x₁ x₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖g t s x₁ - g t s x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hf0_bound : ∀ t ∈ Icc 0 G.omega, ‖f t 0 (∫ s in (0 : ℝ)..t, g t s 0)‖ ≤ f0)
    (hg0_bound : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ‖g t s 0‖ ≤ g0)
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    {y : ℝ → X} {r : ℝ} (hr : 0 ≤ r) (hr_ν : r ≤ ν)
    (hrg_ν : G.omega * (L_g * r + g0) ≤ ν)
    (hy_bdd : ∀ t ∈ Icc 0 G.omega, ‖y t‖ ≤ r) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)),
      ‖nemytskiiIntegro f g y t‖ ≤ L_f * (1 + G.omega * L_g) * r + f0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, hf_lip] with t ht hft
  have h0_le_ν : (0 : ℝ) ≤ ν := hr.trans hr_ν
  have hg_slice : ∀ x : X, ContinuousOn (fun s : ℝ ↦ g t s x) (Icc 0 t) := fun x ↦
    hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨ht.1, hs.1⟩, trivial⟩
  have hz_diff :
      ‖(∫ s in (0 : ℝ)..t, g t s (y t)) - (∫ s in (0 : ℝ)..t, g t s 0)‖ ≤
        G.omega * L_g * r := by
    rw [← intervalIntegral.integral_sub
      ((hg_slice (y t)).intervalIntegrable_of_Icc ht.1)
      ((hg_slice 0).intervalIntegrable_of_Icc ht.1)]
    calc ‖∫ s in (0 : ℝ)..t, (g t s (y t) - g t s 0)‖
      _ ≤ ∫ s in (0 : ℝ)..t, ‖g t s (y t) - g t s 0‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, L_g * r := by
          refine intervalIntegral.integral_mono_on ht.1
            (((hg_slice (y t)).sub (hg_slice 0)).norm.intervalIntegrable_of_Icc ht.1)
            (continuous_const.intervalIntegrable 0 t) fun s hs ↦ ?_
          exact (hg_lip t ht s hs (y t) 0 ((hy_bdd t ht).trans hr_ν) (by simpa using h0_le_ν)).trans
            (by simpa using mul_le_mul_of_nonneg_left (hy_bdd t ht) hLg)
      _ = (L_g * r) * t := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      _ ≤ (L_g * r) * G.omega := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hLg hr)
      _ = G.omega * L_g * r := by ring
  have hz0_norm : ‖∫ s in (0 : ℝ)..t, g t s 0‖ ≤ ν :=
    (norm_integro_le_of_lip G hLg hg_lip hg0_bound hg_cont hr hr_ν
      (y := fun _ ↦ (0 : X)) (fun _ _ ↦ by simpa using hr) t ht).trans hrg_ν
  have hzy_norm : ‖∫ s in (0 : ℝ)..t, g t s (y t)‖ ≤ ν :=
    (norm_integro_le_of_lip G hLg hg_lip hg0_bound hg_cont hr hr_ν hy_bdd t ht).trans hrg_ν
  have hdiff := hft (y t) 0 (∫ s in (0 : ℝ)..t, g t s (y t)) (∫ s in (0 : ℝ)..t, g t s 0)
    ((hy_bdd t ht).trans hr_ν) (by simpa using h0_le_ν) hzy_norm hz0_norm
  simp only [sub_zero] at hdiff
  have htri_f : ‖nemytskiiIntegro f g y t‖ ≤
      ‖f t (y t) (∫ s in (0 : ℝ)..t, g t s (y t)) - f t 0 (∫ s in (0 : ℝ)..t, g t s 0)‖ +
        ‖f t 0 (∫ s in (0 : ℝ)..t, g t s 0)‖ :=
    (norm_le_insert' _ _).trans_eq (add_comm _ _)
  calc ‖nemytskiiIntegro f g y t‖
    _ ≤ L_f * (‖y t‖ + ‖(∫ s in (0 : ℝ)..t, g t s (y t)) - (∫ s in (0 : ℝ)..t, g t s 0)‖) +
          f0 := htri_f.trans (add_le_add hdiff (hf0_bound t ht))
    _ ≤ L_f * (r + G.omega * L_g * r) + f0 := by
        linarith [mul_le_mul_of_nonneg_left (add_le_add (hy_bdd t ht) hz_diff) hLf]
    _ = L_f * (1 + G.omega * L_g) * r + f0 := by ring

private lemma nemytskiiIntegro_sub_norm_le_of_lip (G : ImpulsiveGrid)
    {f : ℝ → X → X → X} {g : ℝ → ℝ → X → X}
    {L_f L_g g0 ν : ℝ} (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g)
    (hf_lip : ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ∀ x₁ x₂ z₁ z₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ∀ x₁ x₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖g t s x₁ - g t s x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hg0_bound : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ‖g t s 0‖ ≤ g0)
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    {y₁ y₂ : PiecewiseContOn G X} {r : ℝ} (hr : 0 ≤ r) (hr_ν : r ≤ ν)
    (hrg_ν : G.omega * (L_g * r + g0) ≤ ν)
    (hy₁ : ‖y₁‖ ≤ r) (hy₂ : ‖y₂‖ ≤ r) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)),
      ‖nemytskiiIntegro f g y₁ t - nemytskiiIntegro f g y₂ t‖ ≤
        L_f * (1 + G.omega * L_g) * ‖y₁ - y₂‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, hf_lip] with t ht hft
  have hg_slice : ∀ x : X, ContinuousOn (fun s : ℝ ↦ g t s x) (Icc 0 t) := fun x ↦
    hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨ht.1, hs.1⟩, trivial⟩
  have hy₁_t : ‖y₁ t‖ ≤ r := (y₁.norm_apply_le ht).trans hy₁
  have hy₂_t : ‖y₂ t‖ ≤ r := (y₂.norm_apply_le ht).trans hy₂
  have hz_diff :
      ‖(∫ s in (0 : ℝ)..t, g t s (y₁ t)) - (∫ s in (0 : ℝ)..t, g t s (y₂ t))‖ ≤
        G.omega * L_g * ‖y₁ - y₂‖ := by
    rw [← intervalIntegral.integral_sub
      ((hg_slice (y₁ t)).intervalIntegrable_of_Icc ht.1)
      ((hg_slice (y₂ t)).intervalIntegrable_of_Icc ht.1)]
    have hy12_t : ‖y₁ t - y₂ t‖ ≤ ‖y₁ - y₂‖ := (y₁ - y₂).norm_apply_le ht
    calc ‖∫ s in (0 : ℝ)..t, (g t s (y₁ t) - g t s (y₂ t))‖
      _ ≤ ∫ s in (0 : ℝ)..t, ‖g t s (y₁ t) - g t s (y₂ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, L_g * ‖y₁ - y₂‖ := by
          refine intervalIntegral.integral_mono_on ht.1
            (((hg_slice (y₁ t)).sub (hg_slice (y₂ t))).norm.intervalIntegrable_of_Icc ht.1)
            (continuous_const.intervalIntegrable 0 t) fun s hs ↦ ?_
          exact (hg_lip t ht s hs (y₁ t) (y₂ t)
            (hy₁_t.trans hr_ν) (hy₂_t.trans hr_ν)).trans (mul_le_mul_of_nonneg_left hy12_t hLg)
      _ = (L_g * ‖y₁ - y₂‖) * t := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      _ ≤ (L_g * ‖y₁ - y₂‖) * G.omega :=
          mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hLg (norm_nonneg _))
      _ = G.omega * L_g * ‖y₁ - y₂‖ := by ring
  have hdiff := hft (y₁ t) (y₂ t)
    (∫ s in (0 : ℝ)..t, g t s (y₁ t)) (∫ s in (0 : ℝ)..t, g t s (y₂ t))
    (hy₁_t.trans hr_ν) (hy₂_t.trans hr_ν)
    ((norm_integro_le_of_lip G hLg hg_lip hg0_bound hg_cont hr hr_ν
      (fun s hs ↦ (y₁.norm_apply_le hs).trans hy₁) t ht).trans hrg_ν)
    ((norm_integro_le_of_lip G hLg hg_lip hg0_bound hg_cont hr hr_ν
      (fun s hs ↦ (y₂.norm_apply_le hs).trans hy₂) t ht).trans hrg_ν)
  have hy12_t : ‖y₁ t - y₂ t‖ ≤ ‖y₁ - y₂‖ := (y₁ - y₂).norm_apply_le ht
  calc ‖nemytskiiIntegro f g y₁ t - nemytskiiIntegro f g y₂ t‖
    _ ≤ L_f * (‖y₁ t - y₂ t‖ +
          ‖(∫ s in (0 : ℝ)..t, g t s (y₁ t)) - (∫ s in (0 : ℝ)..t, g t s (y₂ t))‖) := hdiff
    _ ≤ L_f * (‖y₁ - y₂‖ + G.omega * L_g * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hy12_t hz_diff) hLf
    _ = L_f * (1 + G.omega * L_g) * ‖y₁ - y₂‖ := by ring

/-- **Theorem 3.1 (Existence, uniqueness, and a priori norm bound via Banach contraction)**
(lines 587–641): Under `(A1)–(A7)` and `(A9)`, if $0 < L C_2 < 1$ where
$L = L_f(\nu)(1 + \omega L_g(\nu))$ and the ball radius $r = (\|f\|_0 C_2 + C_1)/(1 - L C_2)$
lies inside the Lipschitz ball $\nu$, then there exists an $(\omega, \rho)$-periodic mild
solution $y \in \Phi_{\omega, \rho}$ on $[0, \infty)$ satisfying
$\|y(t)\| \le (\|f\|_0 C_2 + C_1)/(1 - L C_2)$ on $[0, \omega]$, and $y$ is unique among all
$(\omega, \rho)$-periodic mild solutions in that ball. -/
theorem existsUnique_omegaRhoPeriodic_contraction [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X)
    {M γ L_f L_g f0 g0 ν : ℝ}
    (hS : S.HasGrowthBound γ M)
    (hcomm : CommutesSemigroupImpulse G S B)
    (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ)
    (hRinv_l : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ X)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    (hA5 : ∀ t ≥ 0, ∀ z : X,
      f (t + G.omega) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + G.omega), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)))
    (hA6 : ∀ t ≥ 0, ∀ s ∈ Icc 0 (t + G.omega), ∀ z : X,
      g (t + G.omega) s (ρ z) = ρ (g t s z))
    (hf_meas : ∀ x z : X, AEStronglyMeasurable (fun t ↦ f t x z) (volume.restrict (Icc 0 G.omega)))
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g)
    (hf_lip : ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ∀ x₁ x₂ z₁ z₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ∀ x₁ x₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖g t s x₁ - g t s x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hf0 : 0 ≤ f0)
    (hf0_bound : ∀ t ∈ Icc 0 G.omega, ‖f t 0 (∫ s in (0 : ℝ)..t, g t s 0)‖ ≤ f0)
    (hg0_bound : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ‖g t s 0‖ ≤ g0)
    (hLC2_pos : 0 < L_f * (1 + G.omega * L_g) * boundC2 G B Rinv M γ)
    (hLC2_lt : L_f * (1 + G.omega * L_g) * boundC2 G B Rinv M γ < 1)
    (hr_le_ν : (f0 * boundC2 G B Rinv M γ + boundC1 G B Rinv d M γ) /
      (1 - L_f * (1 + G.omega * L_g) * boundC2 G B Rinv M γ) ≤ ν)
    (hrg_le_ν : G.omega * (L_g * ((f0 * boundC2 G B Rinv M γ + boundC1 G B Rinv d M γ) /
      (1 - L_f * (1 + G.omega * L_g) * boundC2 G B Rinv M γ)) + g0) ≤ ν) :
    let L := L_f * (1 + G.omega * L_g)
    let C1 := boundC1 G B Rinv d M γ
    let C2 := boundC2 G B Rinv M γ
    let r := (f0 * C2 + C1) / (1 - L * C2)
    ∃ y : ℝ → X,
      IsSemilinearImpulsiveMildSol G S B d ρ f g y ∧
      (∀ t ∈ Icc 0 G.omega, ‖y t‖ ≤ r) ∧
      ∀ y' : ℝ → X, IsSemilinearImpulsiveMildSol G S B d ρ f g y' →
        (∀ t ∈ Icc 0 G.omega, ‖y' t‖ ≤ r) → ∀ t : ℝ, 0 ≤ t → y' t = y t := by
  intro L C1 C2 r
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  have hC1 : 0 ≤ C1 := boundC1_nonneg G B Rinv d hM γ
  have hC2 : 0 ≤ C2 := boundC2_nonneg G B Rinv hM γ
  have hL : 0 ≤ L := mul_nonneg hLf (by linarith [mul_nonneg G.omega_pos.le hLg])
  have h1mLC2 : 0 < 1 - L * C2 := sub_pos.mpr hLC2_lt
  have hr : 0 ≤ r := div_nonneg (by positivity) h1mLC2.le
  let B_r : Set (PiecewiseContOn G X) := Metric.closedBall 0 r
  have hmeas_ball : ∀ {y : PiecewiseContOn G X}, ‖y‖ ≤ r →
      AEStronglyMeasurable (nemytskiiIntegro f g y) (volume.restrict (Icc 0 G.omega)) := by
    intro y hy
    have hy_r : ∀ τ ∈ Icc 0 G.omega, ‖y τ‖ ≤ r := fun τ hτ ↦ (y.norm_apply_le hτ).trans hy
    exact aestronglyMeasurable_nemytskiiIntegro_of_ball_lip G hLf hf_meas hf_lip hg_cont y
      (fun τ hτ ↦ (hy_r τ hτ).trans hr_le_ν)
      (fun τ hτ ↦ (norm_integro_le_of_lip G hLg hg_lip hg0_bound hg_cont hr hr_le_ν hy_r τ hτ).trans
        hrg_le_ν)
  have hbdd_ball : ∀ {y : PiecewiseContOn G X}, ‖y‖ ≤ r →
      ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ‖nemytskiiIntegro f g y t‖ ≤ L * r + f0 :=
    fun {y} hy ↦ nemytskiiIntegro_norm_le_of_lip G hLf hLg hf_lip hg_lip hf0_bound hg0_bound
      hg_cont hr hr_le_ν hrg_le_ν (fun s hs ↦ (y.norm_apply_le hs).trans hy)
  let R_op : PiecewiseContOn G X → PiecewiseContOn G X := fun y ↦
    if hy : ‖y‖ ≤ r then
      greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g y) (hmeas_ball hy)
        ⟨L * r + f0, hbdd_ball hy⟩
    else 0
  have hR_eq : ∀ {y : PiecewiseContOn G X} (hy : ‖y‖ ≤ r),
      R_op y = greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g y) (hmeas_ball hy)
        ⟨L * r + f0, hbdd_ball hy⟩ := fun hy ↦ by simp only [R_op, hy, ↓reduceDIte]
  have hmaps : MapsTo R_op B_r B_r := by
    intro y hy; rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢; rw [hR_eq hy]
    have hnorm := norm_greenOpPiecewise_le G S B Rinv d hS (fun i s hs ↦ hcomm s hs i)
      (by positivity : 0 ≤ L * r + f0) (nemytskiiIntegro f g y) (hmeas_ball hy) (hbdd_ball hy)
    exact hnorm.trans_eq (by dsimp [r]; field_simp [h1mLC2.ne']; ring)
  have hsub_diff : ∀ {y₁ y₂ : PiecewiseContOn G X}, ‖y₁‖ ≤ r → ‖y₂‖ ≤ r →
      ‖R_op y₁ - R_op y₂‖ ≤ (L * C2) * ‖y₁ - y₂‖ := by
    intro y₁ y₂ hy₁ hy₂; rw [hR_eq hy₁, hR_eq hy₂]
    exact (norm_greenOpPiecewise_sub_le G S B Rinv d hS hcomm (mul_nonneg hL (norm_nonneg _))
      (hmeas_ball hy₁) (hmeas_ball hy₂) ⟨L * r + f0, hbdd_ball hy₁⟩ ⟨L * r + f0, hbdd_ball hy₂⟩
      (nemytskiiIntegro_sub_norm_le_of_lip G hLf hLg hf_lip hg_lip hg0_bound hg_cont
        hr hr_le_ν hrg_le_ν hy₁ hy₂)).trans_eq (by change L * ‖y₁ - y₂‖ * C2 = _; ring)
  let K_lip : ℝ≥0 := ⟨L * C2, hLC2_pos.le⟩
  have hcontr : ContractingWith K_lip (hmaps.restrict R_op B_r B_r) := by
    refine ⟨NNReal.coe_lt_coe.mp hLC2_lt, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    change dist (R_op a.1) (R_op b.1) ≤ (L * C2) * dist a.1 b.1; rw [dist_eq_norm, dist_eq_norm]
    exact hsub_diff ((dist_zero_right a.1).symm.trans_le (Metric.mem_closedBall.mp a.2))
      ((dist_zero_right b.1).symm.trans_le (Metric.mem_closedBall.mp b.2))
  obtain ⟨yStar, hyStar_mem, hyStar_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (by rw [Metric.mem_closedBall, dist_self]; exact hr) (edist_ne_top 0 (R_op 0))
  have hyStar_le : ‖yStar‖ ≤ r :=
    (dist_zero_right yStar).symm.trans_le (Metric.mem_closedBall.mp hyStar_mem)
  have hyStar_green :
      greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g yStar) (hmeas_ball hyStar_le)
        ⟨L * r + f0, hbdd_ball hyStar_le⟩ = yStar := by rw [← hR_eq hyStar_le]; exact hyStar_fix
  let y : ℝ → X := periodicExtend G ρ yStar
  have hy_mild : IsSemilinearImpulsiveMildSol G S B d ρ f g y :=
    isSemilinearImpulsiveMildSol_of_fixedPoint G S B d ρ Rinv f g hcomm hSρ hBρ hRinv_r
      hg_cont hA5 hA6 (hmeas_ball hyStar_le) (hbdd_ball hyStar_le) hyStar_green
  have hy_bound : ∀ t ∈ Icc 0 G.omega, ‖y t‖ ≤ r := fun t ht ↦ by
    dsimp only [y]; rw [periodicExtend_of_mem_Icc G ρ yStar ht]
    exact (yStar.norm_apply_le ht).trans hyStar_le
  refine ⟨y, hy_mild, hy_bound, fun y' hy'_sol hy'_bound t ht ↦ ?_⟩
  obtain ⟨z', hz'⟩ := hy'_sol.1.1 0
  have hz'_eq : ∀ s ∈ Icc 0 G.omega, z' s = y' s := fun s hs ↦ by
    have h := hz' s hs; simp only [Nat.cast_zero, zero_mul, add_zero] at h; exact h.symm
  have hz'_le : ‖z'‖ ≤ r :=
    PiecewiseContOn.norm_le_of_forall hr fun s hs ↦ by rw [hz'_eq s hs]; exact hy'_bound s hs
  have hz'_mild := mildSolOn_nemytskiiIntegro_of_eqOn G S B d ρ f g hy'_sol hz'_eq
  have hz'_fix : R_op z' = z' := by
    rw [hR_eq hz'_le]; refine PiecewiseContOn.ext_Icc fun s hs ↦ ?_
    rw [greenOpPiecewise_apply_of_mem G S B Rinv d _ _ _ hs, hz'_eq s hs]
    exact (mildSol_eq_greenOpApply_on_Icc G S B d ρ Rinv hcomm hRinv_l
      (hmeas_ball hz'_le) (hbdd_ball hz'_le) hy'_sol.1 hz'_mild s hs).symm
  have hz'_eq_yStar : z' = yStar := by
    have hdist : ‖z' - yStar‖ ≤ (L * C2) * ‖z' - yStar‖ := by
      calc ‖z' - yStar‖ = ‖R_op z' - R_op yStar‖ := by rw [hz'_fix, hyStar_fix]
        _ ≤ (L * C2) * ‖z' - yStar‖ := hsub_diff hz'_le hyStar_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by nlinarith : (1 - L * C2) * ‖z' - yStar‖ ≤ 0) h1mLC2)
      (norm_nonneg _)))
  have hy'_icc : ∀ s ∈ Icc 0 G.omega, y' s = y s := fun s hs ↦ by
    dsimp only [y]; rw [periodicExtend_of_mem_Icc G ρ yStar hs, ← hz'_eq_yStar, hz'_eq s hs]
  have hpow_eq : ∀ (n : ℕ) (s : ℝ), s ∈ Icc 0 G.omega →
      y' (s + (n : ℝ) * G.omega) = y (s + (n : ℝ) * G.omega) := by
    intro n; induction n with
    | zero => intro s hs; simpa using hy'_icc s hs
    | succ n ih =>
      intro s hs; have hnn : 0 ≤ s + (n : ℝ) * G.omega :=
        add_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg n) G.omega_pos.le)
      rw [show s + ((n + 1 : ℕ) : ℝ) * G.omega = (s + (n : ℝ) * G.omega) + G.omega by
        push_cast; ring, hy'_sol.1.2 _ hnn, hy_mild.1.2 _ hnn, ih s hs]
  set n : ℕ := Nat.floor (t / G.omega)
  have hrem : t - (n : ℝ) * G.omega ∈ Icc 0 G.omega :=
    ⟨sub_nonneg.mpr ((le_div_iff₀ G.omega_pos).mp (Nat.floor_le (div_nonneg ht G.omega_pos.le))),
      by have := (div_lt_iff₀ G.omega_pos).mp (Nat.lt_floor_add_one (t / G.omega)); linarith⟩
  simpa [n] using hpow_eq n (t - (n : ℝ) * G.omega) hrem

/-- Global uniqueness specialization of Theorem 3.1 when the Lipschitz bounds on `f` and `g` hold
globally on `X`: any two $(\omega, \rho)$-periodic mild solutions agree on all of $[0, \infty)$. -/
theorem existsUnique_omegaRhoPeriodic_contraction_global [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X)
    {M γ L_f L_g f0 : ℝ}
    (hS : S.HasGrowthBound γ M)
    (hcomm : CommutesSemigroupImpulse G S B)
    (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ)
    (hRinv_l : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ X)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    (hA5 : ∀ t ≥ 0, ∀ z : X,
      f (t + G.omega) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + G.omega), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)))
    (hA6 : ∀ t ≥ 0, ∀ s ∈ Icc 0 (t + G.omega), ∀ z : X,
      g (t + G.omega) s (ρ z) = ρ (g t s z))
    (hf_meas : ∀ x z : X, AEStronglyMeasurable (fun t ↦ f t x z) (volume.restrict (Icc 0 G.omega)))
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g)
    (hf_lip : ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ∀ x₁ x₂ z₁ z₂ : X,
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ∀ x₁ x₂ : X,
      ‖g t s x₁ - g t s x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hf0 : 0 ≤ f0)
    (hf0_bound : ∀ t ∈ Icc 0 G.omega, ‖f t 0 (∫ s in (0 : ℝ)..t, g t s 0)‖ ≤ f0)
    (hLC2_pos : 0 < L_f * (1 + G.omega * L_g) * boundC2 G B Rinv M γ)
    (hLC2_lt : L_f * (1 + G.omega * L_g) * boundC2 G B Rinv M γ < 1) :
    let L := L_f * (1 + G.omega * L_g)
    let C1 := boundC1 G B Rinv d M γ
    let C2 := boundC2 G B Rinv M γ
    let r := (f0 * C2 + C1) / (1 - L * C2)
    ∃ y : ℝ → X,
      IsSemilinearImpulsiveMildSol G S B d ρ f g y ∧
      (∀ t ∈ Icc 0 G.omega, ‖y t‖ ≤ r) ∧
      ∀ y' : ℝ → X, IsSemilinearImpulsiveMildSol G S B d ρ f g y' →
        ∀ t : ℝ, 0 ≤ t → y' t = y t := by
  intro L C1 C2 r
  obtain ⟨g0_raw, hg0_raw⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := G.omega)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := G.omega))).exists_bound_of_continuousOn
      (hg_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : X)))).continuousOn
        fun p hp ↦ ⟨⟨hp.1.1, hp.2.1⟩, trivial⟩)
  set g0 : ℝ := max g0_raw 0
  have hg0_bound : ∀ t ∈ Icc 0 G.omega, ∀ s ∈ Icc 0 t, ‖g t s 0‖ ≤ g0 := fun t ht s hs ↦
    (hg0_raw (t, s) ⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩).trans (le_max_left _ _)
  have hf_lip_ball : ∀ ν : ℝ, ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ∀ x₁ x₂ z₁ z₂ : X,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := fun _ ↦
    hf_lip.mono fun _ hft x₁ x₂ z₁ z₂ _ _ _ _ ↦ hft x₁ x₂ z₁ z₂
  obtain ⟨y, hy_sol, hy_bnd, hy_uniq⟩ :=
    existsUnique_omegaRhoPeriodic_contraction G S B d ρ Rinv f g hS hcomm hSρ hBρ hRinv_l hRinv_r
      hA5 hA6 hf_meas hg_cont hLf hLg (hf_lip_ball _)
      (fun t ht s hs x₁ x₂ _ _ ↦ hg_lip t ht s hs x₁ x₂) hf0 hf0_bound hg0_bound hLC2_pos hLC2_lt
      (ν := max r (G.omega * (L_g * r + g0))) (le_max_left _ _) (le_max_right _ _)
  refine ⟨y, hy_sol, hy_bnd, fun y' hy'_sol t ht ↦ ?_⟩
  obtain ⟨z', hz'⟩ := hy'_sol.1.1 0
  have hz'_eq : ∀ s ∈ Icc 0 G.omega, z' s = y' s := fun s hs ↦ by
    have h := hz' s hs; simp only [Nat.cast_zero, zero_mul, add_zero] at h; exact h.symm
  have hL : 0 ≤ L := mul_nonneg hLf (by linarith [mul_nonneg G.omega_pos.le hLg])
  have h1mLC2 : 0 < 1 - L * C2 := sub_pos.mpr hLC2_lt
  let ν' := max ‖z'‖ (G.omega * (L_g * ‖z'‖ + g0))
  have hmeas_z' :
      AEStronglyMeasurable (nemytskiiIntegro f g z') (volume.restrict (Icc 0 G.omega)) :=
    aestronglyMeasurable_nemytskiiIntegro_of_ball_lip G hLf hf_meas (hf_lip_ball ν') hg_cont z'
      (fun s hs ↦ (z'.norm_apply_le hs).trans (le_max_left _ _))
      (fun s hs ↦ (norm_integro_le_of_lip G hLg
        (fun u hu v hv x₁ x₂ _ _ ↦ hg_lip u hu v hv x₁ x₂) hg0_bound hg_cont (norm_nonneg z')
        (ν := ν') (le_max_left _ _) (fun u hu ↦ z'.norm_apply_le hu) s hs).trans (le_max_right _ _))
  have hz'_mild := mildSolOn_nemytskiiIntegro_of_eqOn G S B d ρ f g hy'_sol hz'_eq
  have hy'_apriori : ∀ s ∈ Icc 0 G.omega, ‖y' s‖ ≤ r := by
    have hz'_norm_le : ‖z'‖ ≤ r := by
      have hbdd_self : ∀ᵐ s ∂(volume.restrict (Icc 0 G.omega)),
          ‖nemytskiiIntegro f g z' s‖ ≤ L * ‖z'‖ + f0 :=
        nemytskiiIntegro_norm_le_of_lip G hLf hLg (hf_lip_ball ν')
          (fun s hs u hu x₁ x₂ _ _ ↦ hg_lip s hs u hu x₁ x₂) hf0_bound hg0_bound hg_cont
          (norm_nonneg z') (le_max_left _ _) (le_max_right _ _) fun s hs ↦ z'.norm_apply_le hs
      have hg_eq' : z' = greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g z') hmeas_z'
          ⟨L * ‖z'‖ + f0, hbdd_self⟩ := by
        refine PiecewiseContOn.ext_Icc fun s hs ↦ ?_
        rw [hz'_eq s hs, greenOpPiecewise_apply_of_mem G S B Rinv d _ _ _ hs]
        exact mildSol_eq_greenOpApply_on_Icc G S B d ρ Rinv hcomm hRinv_l
          hmeas_z' hbdd_self hy'_sol.1 hz'_mild s hs
      have hnorm_z' : ‖z'‖ ≤ (L * ‖z'‖ + f0) * C2 + C1 :=
        (congrArg Norm.norm hg_eq').trans_le
          (norm_greenOpPiecewise_le G S B Rinv d hS (fun i s hs ↦ hcomm s hs i)
            (by positivity) _ hmeas_z' hbdd_self)
      exact (le_div_iff₀ h1mLC2).mpr (by linarith)
    intro s hs; rw [← hz'_eq s hs]; exact (z'.norm_apply_le hs).trans hz'_norm_le
  exact hy_uniq y' hy'_sol hy'_apriori t ht

end ContractionTheorem

/-! ### Theorem 3.2: Schauder Fixed-Point Existence in Finite Dimensions -/

section SchauderTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma uniformContinuous_nemytskiiIntegro_ball [FiniteDimensional ℂ X] (G : ImpulsiveGrid)
    {f : ℝ → X → X → X} {g : ℝ → ℝ → X → X}
    (hf_cont : ContinuousOn (fun p : ℝ × X × X ↦ f p.1 p.2.1 p.2.2) (Ici (0 : ℝ) ×ˢ univ))
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    {l : ℝ} (y : PiecewiseContOn G X) (hy : ‖y‖ ≤ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : PiecewiseContOn G X, ‖z‖ ≤ l → ‖z - y‖ < δ →
      ∀ t ∈ Icc 0 G.omega, ‖nemytskiiIntegro f g z t - nemytskiiIntegro f g y t‖ < ε := by
  have : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ ℂ X
  let K_g : Set ((ℝ × ℝ) × X) := (Icc 0 G.omega ×ˢ Icc 0 G.omega) ×ˢ Metric.closedBall (0 : X) l
  have hKg_comp : IsCompact K_g :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall 0 l)
  have hg_Kg : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2) K_g :=
    hg_cont.mono fun _ hq ↦ ⟨⟨hq.1.1.1, hq.1.2.1⟩, trivial⟩
  obtain ⟨M_g, hM_g⟩ := hKg_comp.exists_bound_of_continuousOn hg_Kg
  let M_g' : ℝ := max M_g 0
  have hint_bnd : ∀ {w : PiecewiseContOn G X}, ‖w‖ ≤ l → ∀ t ∈ Icc 0 G.omega,
      ‖∫ s in (0 : ℝ)..t, g t s (w t)‖ ≤ G.omega * M_g' := by
    intro w hw t ht
    have hslice : ContinuousOn (fun s : ℝ ↦ g t s (w t)) (Icc 0 t) :=
      hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨ht.1, hs.1⟩, trivial⟩
    calc ‖∫ s in (0 : ℝ)..t, g t s (w t)‖
      _ ≤ ∫ s in (0 : ℝ)..t, ‖g t s (w t)‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, M_g' :=
          intervalIntegral.integral_mono_on ht.1 (hslice.norm.intervalIntegrable_of_Icc ht.1)
            (continuous_const.intervalIntegrable 0 t) fun s hs ↦
              (hM_g ((t, s), w t) ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact (w.norm_apply_le ht).trans hw⟩).trans (le_max_left _ _)
      _ = t * M_g' := by simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ G.omega * M_g' := mul_le_mul_of_nonneg_right ht.2 (le_max_right _ _)
  let K_f : Set (ℝ × X × X) :=
    Icc 0 G.omega ×ˢ (Metric.closedBall (0 : X) l ×ˢ Metric.closedBall (0 : X) (G.omega * M_g'))
  have hKf_comp : IsCompact K_f :=
    isCompact_Icc.prod ((isCompact_closedBall 0 l).prod (isCompact_closedBall 0 (G.omega * M_g')))
  have hf_Kf : ContinuousOn (fun p : ℝ × X × X ↦ f p.1 p.2.1 p.2.2) K_f :=
    hf_cont.mono fun _ hp ↦ ⟨hp.1.1, trivial⟩
  obtain ⟨δ_f, hδf_pos, hδf⟩ := Metric.uniformContinuousOn_iff.mp
    (hKf_comp.uniformContinuousOn_of_continuous hf_Kf) ε hε
  let η : ℝ := δ_f / (G.omega + 1)
  have hη_pos : 0 < η := div_pos hδf_pos (by linarith [G.omega_pos])
  obtain ⟨δ_g, hδg_pos, hδg⟩ := Metric.uniformContinuousOn_iff.mp
    (hKg_comp.uniformContinuousOn_of_continuous hg_Kg) η hη_pos
  refine ⟨min δ_f δ_g, lt_min hδf_pos hδg_pos, fun z hz hzy t ht ↦ ?_⟩
  have hzt_yt : ‖z t - y t‖ < min δ_f δ_g := ((z - y).norm_apply_le ht).trans_lt hzy
  have hdist_xy : dist (z t) (y t) < δ_f :=
    (dist_eq_norm _ _).trans_lt (hzt_yt.trans_le (min_le_left _ _))
  have hdist_xy_g : dist (z t) (y t) < δ_g :=
    (dist_eq_norm _ _).trans_lt (hzt_yt.trans_le (min_le_right _ _))
  have hslice_z : ContinuousOn (fun s : ℝ ↦ g t s (z t)) (Icc 0 t) :=
    hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨ht.1, hs.1⟩, trivial⟩
  have hslice_y : ContinuousOn (fun s : ℝ ↦ g t s (y t)) (Icc 0 t) :=
    hg_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨ht.1, hs.1⟩, trivial⟩
  have hdist_int :
      dist (∫ s in (0 : ℝ)..t, g t s (z t)) (∫ s in (0 : ℝ)..t, g t s (y t)) < δ_f := by
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      (hslice_z.intervalIntegrable_of_Icc ht.1) (hslice_y.intervalIntegrable_of_Icc ht.1)]
    calc ‖∫ s in (0 : ℝ)..t, (g t s (z t) - g t s (y t))‖
      _ ≤ ∫ s in (0 : ℝ)..t, ‖g t s (z t) - g t s (y t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, η := by
          refine intervalIntegral.integral_mono_on ht.1
            ((hslice_z.sub hslice_y).norm.intervalIntegrable_of_Icc ht.1)
            (continuous_const.intervalIntegrable 0 t) fun s hs ↦ ?_
          have hp_dist : dist ((t, s), z t) ((t, s), y t) < δ_g := by
            rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simp [hδg_pos], hdist_xy_g⟩
          exact (dist_eq_norm _ _).symm.trans_le
            (hδg ((t, s), z t) ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, by
                rw [Metric.mem_closedBall, dist_zero_right]; exact (z.norm_apply_le ht).trans hz⟩
              ((t, s), y t) ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, by
                rw [Metric.mem_closedBall, dist_zero_right]; exact (y.norm_apply_le ht).trans hy⟩
              hp_dist).le
      _ = t * η := by simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ G.omega * η := mul_le_mul_of_nonneg_right ht.2 hη_pos.le
      _ < (G.omega + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη_pos
      _ = δ_f := by dsimp [η]; field_simp [(by linarith [G.omega_pos] : G.omega + 1 ≠ 0)]
  have hmem_z : (t, z t, ∫ s in (0 : ℝ)..t, g t s (z t)) ∈ K_f :=
    ⟨ht, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (z.norm_apply_le ht).trans hz,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hint_bnd hz t ht⟩⟩
  have hmem_y : (t, y t, ∫ s in (0 : ℝ)..t, g t s (y t)) ∈ K_f :=
    ⟨ht, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (y.norm_apply_le ht).trans hy,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hint_bnd hy t ht⟩⟩
  have hp_dist : dist (t, z t, ∫ s in (0 : ℝ)..t, g t s (z t))
      (t, y t, ∫ s in (0 : ℝ)..t, g t s (y t)) < δ_f := by
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    exact ⟨by simp [hδf_pos], hdist_xy, hdist_int⟩
  exact (dist_eq_norm _ _).symm.trans_lt (hδf _ hmem_z _ hmem_y hp_dist)

/-- **Theorem 3.2 (Schauder fixed-point existence in finite dimensions)** (lines 645–736):
Under `(A1)–(A6)` and `(A8)–(A10)` (`[FiniteDimensional ℂ X]`), with `f` jointly continuous on
`[0, ∞) × X × X` and `g` jointly continuous on `[0, ∞) × [0, ∞) × X`, if $0 \le \beta$ and
$\beta C_2 < 1$, then there exists an $(\omega, \rho)$-periodic mild solution
$y \in \Phi_{\omega, \rho}$ on $[0, \infty)$ satisfying
$\|y(t)\| \le (\alpha C_2 + C_1)/(1 - \beta C_2)$ on $[0, \omega]$. -/
theorem exists_omegaRhoPeriodic_schauder [FiniteDimensional ℂ X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X)
    {M γ α β : ℝ}
    (hS : S.HasGrowthBound γ M)
    (hcomm : CommutesSemigroupImpulse G S B)
    (hSρ : CommutesSemigroupRho S ρ)
    (hBρ : CommutesImpulseRho G B ρ)
    (hRinv_r : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X)
    (hA5 : ∀ t ≥ 0, ∀ z : X,
      f (t + G.omega) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + G.omega), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)))
    (hA6 : ∀ t ≥ 0, ∀ s ∈ Icc 0 (t + G.omega), ∀ z : X,
      g (t + G.omega) s (ρ z) = ρ (g t s z))
    (hf_cont : ContinuousOn (fun p : ℝ × X × X ↦ f p.1 p.2.1 p.2.2) (Ici (0 : ℝ) ×ˢ univ))
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ g q.1.1 q.1.2 q.2)
      ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ univ))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hβC2 : β * boundC2 G B Rinv M γ < 1)
    (hF_sublin : ∀ y : PiecewiseContOn G X, ∀ t ∈ Icc 0 G.omega,
      ‖nemytskiiIntegro f g y t‖ ≤ α + β * ‖y‖) :
    let C1 := boundC1 G B Rinv d M γ
    let C2 := boundC2 G B Rinv M γ
    let l := (α * C2 + C1) / (1 - β * C2)
    ∃ y : ℝ → X,
      IsSemilinearImpulsiveMildSol G S B d ρ f g y ∧
      ∀ t ∈ Icc 0 G.omega, ‖y t‖ ≤ l := by
  intro C1 C2 l
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  have : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ ℂ X
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  have hC1 : 0 ≤ C1 := boundC1_nonneg G B Rinv d hM γ
  have hC2 : 0 ≤ C2 := boundC2_nonneg G B Rinv hM γ
  have h1mβC2 : 0 < 1 - β * C2 := sub_pos.mpr hβC2
  have hl : 0 ≤ l := div_nonneg (by positivity) h1mβC2.le
  have hF_meas : ∀ y : PiecewiseContOn G X,
      AEStronglyMeasurable (nemytskiiIntegro f g y) (volume.restrict (Icc 0 G.omega)) := fun y ↦
    aestronglyMeasurable_nemytskiiIntegro G
      (fun x z ↦ ((hf_cont.comp (continuous_id.prodMk (continuous_const (y := (x, z)))).continuousOn
        (s := Icc 0 G.omega) fun τ hτ ↦ ⟨hτ.1, trivial⟩).aestronglyMeasurable measurableSet_Icc))
      (fun τ hτ ↦ continuousOn_univ.mp
        (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (s := univ) fun _ _ ↦ ⟨hτ.1, trivial⟩))
      hg_cont y
  have hF_sublin_ae : ∀ y : PiecewiseContOn G X,
      ∀ᵐ t ∂(volume.restrict (Icc 0 G.omega)), ‖nemytskiiIntegro f g y t‖ ≤ α + β * ‖y‖ :=
    fun y ↦ (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (hF_sublin y))
  let B_l : Set (PiecewiseContOn G X) := Metric.closedBall 0 l
  let R_op : PiecewiseContOn G X → PiecewiseContOn G X := fun y ↦
    greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g y) (hF_meas y)
      ⟨α + β * ‖y‖, hF_sublin_ae y⟩
  have hmaps : MapsTo R_op B_l B_l := by
    intro y hy; rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have hnorm := norm_greenOpPiecewise_le G S B Rinv d hS (fun i s hs ↦ hcomm s hs i)
      (by positivity : 0 ≤ α + β * ‖y‖) (nemytskiiIntegro f g y) (hF_meas y) (hF_sublin_ae y)
    have hmono : (α + β * ‖y‖) * C2 + C1 ≤ (α + β * l) * C2 + C1 :=
      add_le_add
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hβ)) hC2)
        le_rfl
    exact hnorm.trans (hmono.trans_eq (by dsimp [l]; field_simp [h1mβC2.ne']; ring))
  have hcont : ContinuousOn R_op B_l := by
    rw [Metric.continuousOn_iff]; intro y hy ε hε
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hden : 0 < C2 + 1 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      uniformContinuous_nemytskiiIntegro_ball G hf_cont hg_cont y hy (div_pos hε hden)
    refine ⟨δ, hδ_pos, fun z hz hdist ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [dist_eq_norm] at hdist ⊢
    have hbound := norm_greenOpPiecewise_sub_le G S B Rinv d hS hcomm
      (div_nonneg hε.le hden.le) (hF_meas z) (hF_meas y)
      ⟨α + β * ‖z‖, hF_sublin_ae z⟩ ⟨α + β * ‖y‖, hF_sublin_ae y⟩
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (ae_of_all _ fun τ hτ ↦ (hδ z hz hdist τ hτ).le))
    calc ‖R_op z - R_op y‖ ≤ ε / (C2 + 1) * C2 := hbound
      _ < ε / (C2 + 1) * (C2 + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)
      _ = ε := div_mul_cancel₀ ε hden.ne'
  have hcomp : IsCompact (closure (R_op '' B_l)) := by
    refine PiecewiseContOn.isCompact_closure_of_piecewise_equicontinuous (R := l) ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩; have hmem := hmaps hy
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    · intro k
      have hbdd_l : ∀ y : B_l, ∀ᵐ τ ∂(volume.restrict (Icc 0 G.omega)),
          ‖nemytskiiIntegro f g y.1 τ‖ ≤ α + β * l := fun y ↦
        (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun τ hτ ↦
          (hF_sublin y.1 τ hτ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            ((dist_zero_right y.1).symm.trans_le (Metric.mem_closedBall.mp y.2)) hβ)))
      have hequi_raw := equicontinuous_greenOpPiecewise_toPieceCont G S B Rinv d
        (by positivity : 0 ≤ α + β * l) (ι := B_l)
        (fun y : B_l ↦ nemytskiiIntegro f g y.1) (fun y : B_l ↦ hF_meas y.1) hbdd_l k
      let ψ : (R_op '' B_l) → B_l := fun w ↦ ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
      have hψ_eq : ∀ w : (R_op '' B_l),
          (w.1.toPieceCont k : Icc (G.node k.castSucc) (G.node k.succ) → X) =
            ((greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g (ψ w).1)
              (hF_meas (ψ w).1) ⟨α + β * l, hbdd_l (ψ w)⟩).toPieceCont k :
              Icc (G.node k.castSucc) (G.node k.succ) → X) := fun w ↦ by
        ext t; exact (congrArg (fun z : PiecewiseContOn G X ↦ z.pieceExt k t.1)
          (Classical.choose_spec w.2).2).symm
      rw [show (fun w : (R_op '' B_l) ↦
            (w.1.toPieceCont k : Icc (G.node k.castSucc) (G.node k.succ) → X)) =
          (fun y : B_l ↦
            ((greenOpPiecewise G S B Rinv d (nemytskiiIntegro f g y.1)
              (hF_meas y.1) ⟨α + β * l, hbdd_l y⟩).toPieceCont k :
              Icc (G.node k.castSucc) (G.node k.succ) → X)) ∘ ψ from funext hψ_eq]
      exact hequi_raw.comp ψ
  obtain ⟨yStar, hyStar_mem, hyStar_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    Metric.isClosed_closedBall (convex_closedBall 0 l)
    (Metric.nonempty_closedBall.mpr hl) hcont hmaps hcomp
  let y : ℝ → X := periodicExtend G ρ yStar
  refine ⟨y, isSemilinearImpulsiveMildSol_of_fixedPoint G S B d ρ Rinv f g hcomm hSρ hBρ hRinv_r
    hg_cont hA5 hA6 (hF_meas yStar) (hF_sublin_ae yStar) hyStar_fix, fun t ht ↦ ?_⟩
  dsimp only [y]; rw [periodicExtend_of_mem_Icc G ρ yStar ht]
  rw [Metric.mem_closedBall, dist_zero_right] at hyStar_mem
  exact (yStar.norm_apply_le ht).trans hyStar_mem

end SchauderTheorem

end Papers.arxiv_2203_05110

end
