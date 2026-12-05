module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08164.VariationalMatrix
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Smoothness of Nonlocal Integral Functional & Implicit-Function Local BVP Family
(`arXiv:2209.08164`)

Parametric `C^1` regularity of the integral boundary term and local Implicit Function Theorem
solvability for Section 3 (, `main.tex:197-433`) of `arXiv:2209.08164`:
- `hasFDerivAt_ivpSol_primitive` and `contDiffAt_ivpSol_integral`: joint `C^1` smoothness of
  `(ξ, Δ, ρ, γ) ↦ ∫ s in ξ..Δ, ρ * ivpSol n f a b x₀ γ s` on `Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ`.
- `BVPParam`, `shootResidual`, `contDiffAt_shootResidual`, and
  `isInvertible_fderiv_shootResidual_snd`: joint `C^1` smoothness and partial invertibility of the
  packed boundary shooting residual under Condition `(v)`.
- `bvpInitJet`, `bvpSol`, `bvpInitJet_self`, `contDiffAt_bvpInitJet`, `eventually_bvpSol_spec`,
  and `contDiffAt_jetVec_bvpSol`: `C^1` local BVP solution family `u(s; θ)` near `θ₀`.

## Main declarations

- `Papers.arxiv_2209_08164.hasFDerivAt_ivpSol_primitive`
- `Papers.arxiv_2209_08164.contDiffAt_ivpSol_integral`
- `Papers.arxiv_2209_08164.BVPParam`, `Papers.arxiv_2209_08164.shootResidual`
- `Papers.arxiv_2209_08164.contDiffAt_shootResidual`
- `Papers.arxiv_2209_08164.isInvertible_fderiv_shootResidual_snd`
- `Papers.arxiv_2209_08164.bvpInitJet`, `Papers.arxiv_2209_08164.bvpSol`
- `Papers.arxiv_2209_08164.eventually_bvpSol_spec`
- `Papers.arxiv_2209_08164.contDiffAt_jetVec_bvpSol`

## Source correspondence

- `main.tex` (`arXiv:2209.08164`):
  - Local `C^1` dependence of BVP solutions on
    `(x_1, ..., x_k, y_{01}, ..., y_{m_k-1,k}, p, c, d)` (`main.tex:197-249`):
    `bvpInitJet`, `bvpSol`, `eventually_bvpSol_spec`, `contDiffAt_jetVec_bvpSol`.
-/

public section

open Filter Function intervalIntegral Matrix MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. Joint `C^1` Smoothness of the Nonlocal Integral Functional -/

section JointIntegralSmoothness

private lemma continuousOn_alphaSol_primitive {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (j : Fin n) :
    ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ ∫ s in x₀..q.1, alphaSol n f a b x₀ q.2 j s)
      (Ioo a b ×ˢ univ) := by
  have hα_cont : ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ alphaSol n f a b x₀ q.2 j q.1)
      (Ioo a b ×ˢ univ) := by
    have heq : EqOn (fun q : ℝ × (Fin n → ℝ) ↦ alphaSol n f a b x₀ q.2 j q.1)
        (fun q : ℝ × (Fin n → ℝ) ↦
          (fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') q.1) q.2 (Pi.single j 1)) ⟨0, hn⟩)
        (Ioo a b ×ˢ univ) := by
      intro q hq
      have hval := fderiv_jetVec_ivpSol_single hn hI hII hIII hx₀ hq.1 q.2 j ⟨0, hn⟩
      rw [iteratedDeriv_zero] at hval
      exact hval.symm
    refine ContinuousOn.congr ?_ heq
    exact (continuous_apply ⟨0, hn⟩).comp_continuousOn
      ((continuousOn_fderiv_jetVec_ivpSol hn hI hII hIII hx₀).clm_apply continuousOn_const)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨⟨ξ₁, γ₁⟩, ⟨hξ₁, _⟩⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let α : ℝ := (a + min x₀ ξ₁) / 2
  let β : ℝ := (max x₀ ξ₁ + b) / 2
  have hmin : a < min x₀ ξ₁ := lt_min hx₀.1 hξ₁.1
  have hmax : max x₀ ξ₁ < b := max_lt hx₀.2 hξ₁.2
  have hαβ : Icc α β ⊆ Ioo a b := fun t ⟨ht1, ht2⟩ ↦ by
    dsimp only [α, β] at ht1 ht2
    exact ⟨by linarith, by linarith⟩
  have hx₀_oo : x₀ ∈ Ioo α β := by
    dsimp only [α, β]
    exact ⟨by linarith [min_le_left x₀ ξ₁], by linarith [le_max_left x₀ ξ₁]⟩
  have hξ₁_oo : ξ₁ ∈ Ioo α β := by
    dsimp only [α, β]
    exact ⟨by linarith [min_le_right x₀ ξ₁], by linarith [le_max_right x₀ ξ₁]⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hα_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t (ht : t ∈ Icc α β) ↦ ⟨hαβ ht, mem_univ _⟩)
  set M := max M₀ 0
  have hL_pos : 0 < |β - α| + 1 := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds hξ₁_oo.1 hξ₁_oo.2)
  have hα_prod_cont : ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ alphaSol n f a b x₀ q.2 j q.1)
      (Icc α β ×ˢ Metric.closedBall γ₁ 1) :=
    hα_cont.mono (Set.prod_mono hαβ (subset_univ _))
  have hunif :=
    (isCompact_Icc.prod (ProperSpace.isCompact_closedBall γ₁ 1)).uniformContinuousOn_of_continuous
      hα_prod_cont
  obtain ⟨δ₂, hδ₂_pos, hδ₂_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (ε / (2 * (|β - α| + 1))) (by positivity)
  set δ := min (min (min δ₁ δ₂) 1) (ε / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one) (by positivity)
  refine ⟨δ, hδ_pos, fun ⟨⟨ξ, γ⟩, ⟨hξ, _⟩⟩ hdist ↦ ?_⟩
  have hξ_dist : dist ξ ξ₁ < δ := (le_max_left _ _).trans_lt hdist
  have hγ_dist : dist γ γ₁ < δ := (le_max_right _ _).trans_lt hdist
  have hξ_cc : ξ ∈ Icc α β := hδ₁_sub (hξ_dist.trans_le
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hγ_cb : γ ∈ Metric.closedBall γ₁ 1 :=
    (hγ_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hγ₁_cb : γ₁ ∈ Metric.closedBall γ₁ 1 := Metric.mem_closedBall_self zero_le_one
  have hi1 : IntervalIntegrable (alphaSol n f a b x₀ γ j) volume x₀ ξ :=
    ((hα_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, mem_univ _⟩).mono (ordConnected_Ioo.uIcc_subset hx₀ hξ)).intervalIntegrable
  have hi2 : IntervalIntegrable (alphaSol n f a b x₀ γ₁ j) volume x₀ ξ :=
    ((hα_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, mem_univ _⟩).mono (ordConnected_Ioo.uIcc_subset hx₀ hξ)).intervalIntegrable
  have hi3 : IntervalIntegrable (alphaSol n f a b x₀ γ₁ j) volume x₀ ξ₁ :=
    ((hα_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, mem_univ _⟩).mono (ordConnected_Ioo.uIcc_subset hx₀ hξ₁)).intervalIntegrable
  have hi4 : IntervalIntegrable (alphaSol n f a b x₀ γ₁ j) volume ξ₁ ξ :=
    ((hα_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, mem_univ _⟩).mono (ordConnected_Ioo.uIcc_subset hξ₁ hξ)).intervalIntegrable
  have hsplit : (∫ s in x₀..ξ, alphaSol n f a b x₀ γ₁ j s) =
      (∫ s in x₀..ξ₁, alphaSol n f a b x₀ γ₁ j s) +
        ∫ s in ξ₁..ξ, alphaSol n f a b x₀ γ₁ j s :=
    (intervalIntegral.integral_add_adjacent_intervals hi3 hi4).symm
  change ‖(∫ s in x₀..ξ, alphaSol n f a b x₀ γ j s) -
    ∫ s in x₀..ξ₁, alphaSol n f a b x₀ γ₁ j s‖ < ε
  rw [show (∫ s in x₀..ξ, alphaSol n f a b x₀ γ j s) -
        ∫ s in x₀..ξ₁, alphaSol n f a b x₀ γ₁ j s =
      (∫ s in x₀..ξ, (alphaSol n f a b x₀ γ j s - alphaSol n f a b x₀ γ₁ j s)) +
        ∫ s in ξ₁..ξ, alphaSol n f a b x₀ γ₁ j s by
    rw [intervalIntegral.integral_sub hi1 hi2, hsplit]; ring]
  have hb1 : ‖∫ s in x₀..ξ, (alphaSol n f a b x₀ γ j s - alphaSol n f a b x₀ γ₁ j s)‖ ≤
      (ε / (2 * (|β - α| + 1))) * |ξ - x₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_cc : s ∈ Icc α β := uIcc_subset_Icc (Ioo_subset_Icc_self hx₀_oo) hξ_cc
      (uIoc_subset_uIcc hs)
    have hd_pair : dist (s, γ) (s, γ₁) < δ₂ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hγ_dist.trans_le
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    exact (hδ₂_unif (s, γ) ⟨hs_cc, hγ_cb⟩ (s, γ₁) ⟨hs_cc, hγ₁_cb⟩ hd_pair).le
  have hb2 : ‖∫ s in ξ₁..ξ, alphaSol n f a b x₀ γ₁ j s‖ ≤ M * |ξ - ξ₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_cc : s ∈ Icc α β := uIcc_subset_Icc (Ioo_subset_Icc_self hξ₁_oo) hξ_cc
      (uIoc_subset_uIcc hs)
    exact (hM₀ s hs_cc).trans (le_max_left M₀ 0)
  have hlen : |ξ - x₀| ≤ |β - α| + 1 := by
    have h1 : α ≤ ξ := hξ_cc.1
    have h2 : ξ ≤ β := hξ_cc.2
    have h3 : α ≤ x₀ := hx₀_oo.1.le
    have h4 : x₀ ≤ β := hx₀_oo.2.le
    have h5 : |ξ - x₀| ≤ β - α := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [le_abs_self (β - α)]
  have ht1 : (ε / (2 * (|β - α| + 1))) * |ξ - x₀| ≤ ε / 2 := by
    calc (ε / (2 * (|β - α| + 1))) * |ξ - x₀|
        ≤ (ε / (2 * (|β - α| + 1))) * (|β - α| + 1) := by gcongr
      _ = ε / 2 := by field_simp [hL_pos.ne']
  have ht2 : M * |ξ - ξ₁| < ε / 2 := by
    have hM_nn : 0 ≤ M := le_max_right M₀ 0
    have hξ_lt : |ξ - ξ₁| < ε / (2 * (M + 1)) := by
      rw [← Real.dist_eq]
      exact hξ_dist.trans_le (min_le_right _ _)
    calc M * |ξ - ξ₁|
        < (M + 1) * (ε / (2 * (M + 1))) := by
          nlinarith [abs_nonneg (ξ - ξ₁), show 0 < ε / (2 * (M + 1)) by positivity]
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  linarith [norm_add_le
    (∫ s in x₀..ξ, (alphaSol n f a b x₀ γ j s - alphaSol n f a b x₀ γ₁ j s))
    (∫ s in ξ₁..ξ, alphaSol n f a b x₀ γ₁ j s)]

/-- Total Fréchet derivative of `(ξ, γ) ↦ ∫ s in x₀..ξ, ivpSol n f a b x₀ γ s` at `(ξ₀, γ₀)`. -/
theorem hasFDerivAt_ivpSol_primitive {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Ioo a b) (γ₀ : Fin n → ℝ) :
    HasFDerivAt (fun p : ℝ × (Fin n → ℝ) ↦ ∫ s in x₀..p.1, ivpSol n f a b x₀ p.2 s)
      ((ContinuousLinearMap.toSpanSingleton ℝ (ivpSol n f a b x₀ γ₀ ξ₀)).coprod
        (∑ j : Fin n, (∫ s in x₀..ξ₀, alphaSol n f a b x₀ γ₀ j s) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j))
      (ξ₀, γ₀) := by
  let P : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ ∫ s in x₀..p.1, ivpSol n f a b x₀ p.2 s
  let Lξ : ℝ × (Fin n → ℝ) → ℝ →L[ℝ] ℝ := fun p ↦
    ContinuousLinearMap.toSpanSingleton ℝ (ivpSol n f a b x₀ p.2 p.1)
  let Lγ : ℝ × (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := fun p ↦
    ∑ j : Fin n, (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j s) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hjet_cont := continuousOn_jetVec_ivpSol hn hI hII hIII hx₀
  have hLξ_cont : ContinuousOn Lξ (Ioo a b ×ˢ univ) := by
    have hval_eq : (fun p : ℝ × (Fin n → ℝ) ↦ ivpSol n f a b x₀ p.2 p.1) =
        fun p ↦ jetVec n (ivpSol n f a b x₀ p.2) p.1 ⟨0, hn⟩ := by
      ext p; simp [jetVec_apply]
    have hval_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ ivpSol n f a b x₀ p.2 p.1)
        (Ioo a b ×ˢ univ) := by
      rw [hval_eq]
      exact (continuous_apply ⟨0, hn⟩).comp_continuousOn hjet_cont
    exact isBoundedLinearMap_toSpanSingleton.continuous.comp_continuousOn hval_cont
  have hLγ_cont : ContinuousOn Lγ (Ioo a b ×ˢ univ) := by
    have h_ind : ∀ s₀ : Finset (Fin n), ContinuousOn
        (fun p : ℝ × (Fin n → ℝ) ↦ ∑ j ∈ s₀, (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j s) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) (Ioo a b ×ˢ univ) := by
      intro s₀
      induction s₀ using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert j s' hnm ih_c =>
        simp only [Finset.sum_insert hnm]
        exact ((continuousOn_alphaSol_primitive hn hI hII hIII hx₀ j).smul
          continuousOn_const).add ih_c
    exact h_ind Finset.univ
  have hx_fderiv : ∀ p ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ)),
      HasFDerivAt (fun ξ : ℝ ↦ P (ξ, p.2)) (Lξ p) p.1 := by
    intro p hp
    have hcont_p := (isNthOrderODESol_ivpSol hIII hx₀ p.2).1.continuousOn
    have hs_ftc := intervalIntegral.integral_hasStrictDerivAt_right
      ((hcont_p.mono (ordConnected_Ioo.uIcc_subset hx₀ hp.1)).intervalIntegrable)
      (hcont_p.stronglyMeasurableAtFilter isOpen_Ioo p.1 hp.1)
      (hcont_p.continuousAt (Ioo_mem_nhds hp.1.1 hp.1.2))
    exact hs_ftc.hasDerivAt.hasFDerivAt
  have hy_fderiv : ∀ p ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ)),
      HasFDerivAt (fun γ : Fin n → ℝ ↦ P (p.1, γ)) (Lγ p) p.2 := by
    intro p hp
    rw [hasFDerivAt_iff_isLittleO]
    have hray_j : ∀ j : Fin n, ∀ γ : Fin n → ℝ,
        HasDerivAt (fun h : ℝ ↦ P (p.1, γ + h • Pi.single j 1))
          (∫ s in x₀..p.1, alphaSol n f a b x₀ γ j s) 0 := by
      intro j γ
      let ray : ℝ → Fin n → ℝ := fun h ↦ γ + h • Pi.single j 1
      have hray_deriv : ∀ h : ℝ, HasDerivAt ray (Pi.single j 1) h := fun h ↦ by
        simpa [ray] using ((hasDerivAt_id' h).smul_const (Pi.single j (1 : ℝ))).const_add γ
      let G : ℝ → ℝ → ℝ := fun h s ↦ ivpSol n f a b x₀ (ray h) s
      let G' : ℝ → ℝ → ℝ := fun h s ↦ alphaSol n f a b x₀ (ray h) j s
      have hG_deriv : ∀ h : ℝ, ∀ s ∈ Ioo a b, HasDerivAt (fun h' ↦ G h' s) (G' h s) h := by
        intro h s hs
        have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨0, hn⟩).hasFDerivAt.comp_hasDerivAt h
          (((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hs (ray h)).differentiableAt
            one_ne_zero).hasFDerivAt.comp_hasDerivAt h (hray_deriv h))
        have hval := fderiv_jetVec_ivpSol_single hn hI hII hIII hx₀ hs (ray h) j ⟨0, hn⟩
        rw [iteratedDeriv_zero] at hval
        simpa only [G, G', Function.comp_def, ContinuousLinearMap.proj_apply, jetVec_apply,
          Fin.val_zero, iteratedDeriv_zero, hval] using hd
      have hG'_cont : ContinuousOn (uncurry G') (univ ×ˢ Ioo a b) := by
        have heq_g : EqOn (uncurry G')
            (fun q : ℝ × ℝ ↦
              (fderiv ℝ (fun γ' ↦ jetVec n (ivpSol n f a b x₀ γ') q.2) (ray q.1)
                (Pi.single j 1)) ⟨0, hn⟩)
            (univ ×ˢ Ioo a b) := by
          intro q hq
          have hval := fderiv_jetVec_ivpSol_single hn hI hII hIII hx₀ hq.2 (ray q.1) j ⟨0, hn⟩
          rw [iteratedDeriv_zero] at hval
          exact hval.symm
        refine ContinuousOn.congr ?_ heq_g
        have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.2, ray q.1)) :=
          continuous_snd.prodMk (continuous_const.add (continuous_fst.smul continuous_const))
        have hclm := (continuousOn_fderiv_jetVec_ivpSol hn hI hII hIII hx₀).comp
          hmap.continuousOn fun q (hq : q ∈ (univ : Set ℝ) ×ˢ Ioo a b) ↦ ⟨hq.2, mem_univ _⟩
        exact (continuous_apply ⟨0, hn⟩).comp_continuousOn (hclm.clm_apply continuousOn_const)
      have huIcc_sub : uIcc x₀ p.1 ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx₀ hp.1
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        isCompact_uIcc).exists_bound_of_continuousOn
        (hG'_cont.mono (Set.prod_mono (subset_univ _) huIcc_sub))
      have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (F := G) (F' := G') (x₀ := (0 : ℝ)) (a := x₀) (b := p.1)
        (s := Ioo (-1 : ℝ) 1) (bound := fun _ ↦ max M 0)
        (Ioo_mem_nhds (by norm_num) (by norm_num))
        (Filter.Eventually.of_forall fun h ↦
          (((isNthOrderODESol_ivpSol hIII hx₀ (ray h)).1.continuousOn).mono
            (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable measurableSet_uIoc)
        ((((isNthOrderODESol_ivpSol hIII hx₀ (ray 0)).1.continuousOn).mono
          huIcc_sub).intervalIntegrable)
        (((hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨mem_univ _, hs⟩).mono (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable
          measurableSet_uIoc)
        (Filter.Eventually.of_forall fun s hs h hh ↦
          (hM (h, s) ⟨Ioo_subset_Icc_self hh, uIoc_subset_uIcc hs⟩).trans (le_max_left _ _))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun s hs h _ ↦ hG_deriv h s (huIcc_sub (uIoc_subset_uIcc hs)))
      have hG'0 : G' 0 = fun s ↦ alphaSol n f a b x₀ γ j s := by
        ext s; simp [G', ray]
      simpa [P, G, ray, hG'0] using hint_deriv.2
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' : 0 < c / (n : ℝ) := div_pos hc (by exact_mod_cast (by omega : 0 < n))
    have hcoeff_cont : ∀ j : Fin n,
        Continuous (fun γ : Fin n → ℝ ↦ ∫ s in x₀..p.1, alphaSol n f a b x₀ γ j s) := by
      intro j
      exact (continuousOn_alphaSol_primitive hn hI hII hIII hx₀ j).comp_continuous
        (continuous_const.prodMk continuous_id) fun γ ↦ ⟨hp.1, mem_univ γ⟩
    choose δ hδ_pos hδ_bound using fun j : Fin n ↦
      Metric.continuousAt_iff.mp ((hcoeff_cont j).continuousAt (x := p.2)) (c / (n : ℝ)) hc'
    let δ_min : ℝ := if hne : (Finset.univ : Finset (Fin n)).Nonempty then
      (Finset.univ : Finset (Fin n)).inf' hne δ else 1
    have hδ_min_pos : 0 < δ_min := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      simp only [δ_min, hne, ↓reduceDIte, Finset.lt_inf'_iff]
      intro j _
      exact hδ_pos j
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds p.2 hδ_min_pos) fun γ hγ ↦ ?_
    have hγ_dist : dist γ p.2 < δ_min := hγ
    let prefixVec : ℕ → Fin n → ℝ := fun m ↦ fun r : Fin n ↦ if (r : ℕ) < m then γ r else p.2 r
    have hpref_0 : prefixVec 0 = p.2 := by ext r; simp [prefixVec]
    have hpref_n : prefixVec n = γ := by ext r; simp [prefixVec, r.isLt]
    have hstep : ∀ (m : ℕ) (hm : m < n),
        ‖P (p.1, prefixVec (m + 1)) - P (p.1, prefixVec m) -
          (γ ⟨m, hm⟩ - p.2 ⟨m, hm⟩) * (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 ⟨m, hm⟩ s)‖ ≤
        (c / (n : ℝ)) * ‖γ - p.2‖ := by
      intro m hm
      let j₀ : Fin n := ⟨m, hm⟩
      let φ : ℝ → ℝ := fun t ↦
        P (p.1, Function.update (prefixVec m) j₀ t) -
          t * (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j₀ s)
      have hpref_succ : prefixVec (m + 1) = Function.update (prefixVec m) j₀ (γ j₀) := by
        ext r
        simp only [prefixVec, Function.update_apply, j₀]
        by_cases hrm : (r : ℕ) = m
        · have hrj : r = ⟨m, hm⟩ := Fin.ext hrm
          subst hrj
          simp
        · have hrj : r ≠ ⟨m, hm⟩ := fun h ↦ hrm (congrArg Fin.val h)
          simp only [hrj, ↓reduceIte]
          split_ifs with h1 h2 <;> first | rfl | omega
      have hpref_self : prefixVec m = Function.update (prefixVec m) j₀ (p.2 j₀) := by
        ext r
        simp only [prefixVec, Function.update_apply, j₀]
        by_cases hrm : (r : ℕ) = m
        · have hrj : r = ⟨m, hm⟩ := Fin.ext hrm
          subst hrj
          simp
        · have hrj : r ≠ ⟨m, hm⟩ := fun h ↦ hrm (congrArg Fin.val h)
          simp [hrj]
      have hdiff_φ : ∀ t ∈ uIcc (p.2 j₀) (γ j₀),
          HasDerivAt φ
            ((∫ s in x₀..p.1, alphaSol n f a b x₀ (Function.update (prefixVec m) j₀ t) j₀ s) -
              (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j₀ s)) t := by
        intro t _
        have hupd_eq : ∀ h : ℝ,
            Function.update (prefixVec m) j₀ (t + h) =
              Function.update (prefixVec m) j₀ t + h • Pi.single j₀ 1 := by
          intro h; ext r; simp [Function.update_apply, Pi.single_apply]; split_ifs <;> ring
        have hd1 : HasDerivAt (fun t' : ℝ ↦ P (p.1, Function.update (prefixVec m) j₀ t'))
            (∫ s in x₀..p.1, alphaSol n f a b x₀ (Function.update (prefixVec m) j₀ t) j₀ s) t := by
          rw [hasDerivAt_iff_tendsto_slope]
          have h0 :=
            hasDerivAt_iff_tendsto_slope.mp (hray_j j₀ (Function.update (prefixVec m) j₀ t))
          have hshift : Tendsto (fun t' : ℝ ↦ t' - t) (𝓝[≠] t) (𝓝[≠] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_nhdsWithin_of_tendsto_nhds
                (by simpa using (tendsto_id.sub tendsto_const_nhds :
                  Tendsto (fun t' : ℝ ↦ t' - t) (𝓝 t) (𝓝 (t - t)))))
              (eventually_nhdsWithin_of_forall fun _ hx ↦ sub_ne_zero.mpr hx)
          have hcomp := h0.comp hshift
          have heq_f : (slope (fun h : ℝ ↦ P (p.1, Function.update (prefixVec m) j₀ t +
              h • Pi.single j₀ 1)) 0 ∘ fun t' : ℝ ↦ t' - t) =
              slope (fun t' : ℝ ↦ P (p.1, Function.update (prefixVec m) j₀ t')) t := by
            ext t'
            simp only [Function.comp_def, slope_def_field, ← hupd_eq, add_sub_cancel, add_zero,
              sub_zero]
          rwa [heq_f] at hcomp
        convert hd1.sub ((hasDerivAt_id' t).mul_const _) using 1
        ring
      have hbound_φ : ∀ t ∈ uIcc (p.2 j₀) (γ j₀),
          ‖(∫ s in x₀..p.1, alphaSol n f a b x₀ (Function.update (prefixVec m) j₀ t) j₀ s) -
            (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j₀ s)‖ ≤ c / (n : ℝ) := by
        intro t ht_u
        have hdist_upd : dist (Function.update (prefixVec m) j₀ t) p.2 < δ j₀ := by
          have hle_γ : dist (Function.update (prefixVec m) j₀ t) p.2 ≤ dist γ p.2 := by
            rw [dist_pi_le_iff dist_nonneg]
            intro r
            by_cases hrj : r = j₀
            · subst hrj
              simp only [Function.update_self, Real.dist_eq]
              have hr_le : |γ j₀ - p.2 j₀| ≤ ‖γ - p.2‖ := by
                simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (γ - p.2) j₀
              rcases mem_uIcc.mp ht_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (by linarith)]
                exact (by linarith : t - p.2 j₀ ≤ γ j₀ - p.2 j₀).trans ((le_abs_self _).trans hr_le)
              · rw [abs_of_nonpos (by linarith)]
                exact (by linarith : -(t - p.2 j₀) ≤ -(γ j₀ - p.2 j₀)).trans
                  ((neg_le_abs _).trans hr_le)
            · simp only [Function.update_of_ne hrj, prefixVec]
              split_ifs
              · exact norm_le_pi_norm (γ - p.2) r
              · simp
          have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          exact hle_γ.trans_lt (hγ_dist.trans_le (by
            simp only [δ_min, hne, ↓reduceDIte]
            exact Finset.inf'_le δ (Finset.mem_univ j₀)))
        simpa only [dist_eq_norm] using (hδ_bound j₀ hdist_upd).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hdiff_φ t ht).hasDerivWithinAt) hbound_φ
        (convex_uIcc (p.2 j₀) (γ j₀)) left_mem_uIcc right_mem_uIcc
      have hφ_diff : φ (γ j₀) - φ (p.2 j₀) =
          P (p.1, prefixVec (m + 1)) - P (p.1, prefixVec m) -
            (γ j₀ - p.2 j₀) * (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j₀ s) := by
        simp only [φ]
        rw [← hpref_succ, ← hpref_self]
        ring
      rw [hφ_diff] at hmvt
      have hcoord_le : ‖γ j₀ - p.2 j₀‖ ≤ ‖γ - p.2‖ := norm_le_pi_norm (γ - p.2) j₀
      exact hmvt.trans (mul_le_mul_of_nonneg_left hcoord_le hc'.le)
    have htele : P (p.1, γ) - P (p.1, p.2) - Lγ p (γ - p.2) =
        ∑ m ∈ Finset.range n,
          (if hm : m < n then
            P (p.1, prefixVec (m + 1)) - P (p.1, prefixVec m) -
              (γ ⟨m, hm⟩ - p.2 ⟨m, hm⟩) * (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 ⟨m, hm⟩ s)
          else 0) := by
      have hsum1 : (∑ m ∈ Finset.range n, (P (p.1, prefixVec (m + 1)) - P (p.1, prefixVec m))) =
          P (p.1, γ) - P (p.1, p.2) := by
        rw [Finset.sum_range_sub (fun m ↦ P (p.1, prefixVec m)) n, hpref_n, hpref_0]
      have hsum2 : (∑ m ∈ Finset.range n,
          (if hm : m < n then
            (γ ⟨m, hm⟩ - p.2 ⟨m, hm⟩) * (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 ⟨m, hm⟩ s)
          else 0)) = Lγ p (γ - p.2) := by
        have hbij : (∑ m ∈ Finset.range n,
            (if hm : m < n then
              (γ ⟨m, hm⟩ - p.2 ⟨m, hm⟩) * (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 ⟨m, hm⟩ s)
            else 0)) =
            ∑ j : Fin n,
              (γ j - p.2 j) * (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j s) :=
          Finset.sum_bij (fun (m : ℕ) (hm : m ∈ Finset.range n) ↦
              (⟨m, Finset.mem_range.mp hm⟩ : Fin n))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ hab ↦ congrArg Fin.val hab)
            (fun j _ ↦ ⟨(j : ℕ), Finset.mem_range.mpr j.isLt, rfl⟩)
            (fun m hm ↦ by simp [Finset.mem_range.mp hm])
        rw [hbij]
        simp only [Lγ, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hsum1, ← hsum2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
      have hm : m < n := Finset.mem_range.mp hm_mem
      simp only [hm, ↓reduceDIte]
    rw [htele]
    calc ‖∑ m ∈ Finset.range n, _‖
        ≤ ∑ m ∈ Finset.range n, (c / (n : ℝ)) * ‖γ - p.2‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm_mem ↦ ?_)
          have hm : m < n := Finset.mem_range.mp hm_mem
          simp only [hm, ↓reduceDIte]
          exact hstep m hm
      _ = c * ‖γ - p.2‖ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp
  exact hasFDerivAt_of_continuous_partials isOpen_Ioo isOpen_univ hx_fderiv hy_fderiv hLξ_cont
    (⟨hξ₀, mem_univ γ₀⟩ : (ξ₀, γ₀) ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ)))

/-- Joint `C^1` smoothness of `(ξ, Δ, ρ, γ) ↦ ∫ s in ξ..Δ, ρ * ivpSol n f a b x₀ γ s` on
`Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ`. -/
theorem contDiffAt_ivpSol_integral {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    {ξ₀ Δ₀ : ℝ} (hξ₀ : ξ₀ ∈ Ioo a b) (hΔ₀ : Δ₀ ∈ Ioo a b) (ρ₀ : ℝ) (γ₀ : Fin n → ℝ) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ ∫ s in q.1..q.2.1, q.2.2.1 * ivpSol n f a b x₀ q.2.2.2 s)
      (ξ₀, Δ₀, ρ₀, γ₀) := by
  let P : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ ∫ s in x₀..p.1, ivpSol n f a b x₀ p.2 s
  let Lξ : ℝ × (Fin n → ℝ) → ℝ →L[ℝ] ℝ := fun p ↦
    ContinuousLinearMap.toSpanSingleton ℝ (ivpSol n f a b x₀ p.2 p.1)
  let Lγ : ℝ × (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := fun p ↦
    ∑ j : Fin n, (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j s) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hjet_cont := continuousOn_jetVec_ivpSol hn hI hII hIII hx₀
  have hLξ_cont : ContinuousOn Lξ (Ioo a b ×ˢ univ) := by
    have hval_eq : (fun p : ℝ × (Fin n → ℝ) ↦ ivpSol n f a b x₀ p.2 p.1) =
        fun p ↦ jetVec n (ivpSol n f a b x₀ p.2) p.1 ⟨0, hn⟩ := by
      ext p; simp [jetVec_apply]
    have hval_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ ivpSol n f a b x₀ p.2 p.1)
        (Ioo a b ×ˢ univ) := by
      rw [hval_eq]
      exact (continuous_apply ⟨0, hn⟩).comp_continuousOn hjet_cont
    exact isBoundedLinearMap_toSpanSingleton.continuous.comp_continuousOn hval_cont
  have hLγ_cont : ContinuousOn Lγ (Ioo a b ×ˢ univ) := by
    have h_ind : ∀ s₀ : Finset (Fin n), ContinuousOn
        (fun p : ℝ × (Fin n → ℝ) ↦ ∑ j ∈ s₀, (∫ s in x₀..p.1, alphaSol n f a b x₀ p.2 j s) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) (Ioo a b ×ˢ univ) := by
      intro s₀
      induction s₀ using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert j s' hnm ih_c =>
        simp only [Finset.sum_insert hnm]
        exact ((continuousOn_alphaSol_primitive hn hI hII hIII hx₀ j).smul
          continuousOn_const).add ih_c
    exact h_ind Finset.univ
  have hLP_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ (Lξ p).coprod (Lγ p))
      (Ioo a b ×ˢ univ) :=
    (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp_continuousOn (hLξ_cont.prodMk hLγ_cont)
  have hP_cd : ∀ (ξ : ℝ), ξ ∈ Ioo a b → ∀ (γ : Fin n → ℝ), ContDiffAt ℝ 1 P (ξ, γ) := fun ξ hξ γ ↦
    contDiffAt_one_iff.mpr ⟨fun p ↦ (Lξ p).coprod (Lγ p), Ioo a b ×ˢ univ,
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hξ, mem_univ _⟩, hLP_cont,
      fun p hp ↦ hasFDerivAt_ivpSol_primitive hn hI hII hIII hx₀ hp.1 p.2⟩
  have hcd_Δ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ P (q.2.1, q.2.2.2))
      (ξ₀, Δ₀, ρ₀, γ₀) :=
    (hP_cd Δ₀ hΔ₀ γ₀).comp (ξ₀, Δ₀, ρ₀, γ₀)
      (contDiff_snd.fst.prodMk contDiff_snd.snd.snd).contDiffAt
  have hcd_ξ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ P (q.1, q.2.2.2))
      (ξ₀, Δ₀, ρ₀, γ₀) :=
    (hP_cd ξ₀ hξ₀ γ₀).comp (ξ₀, Δ₀, ρ₀, γ₀)
      (contDiff_fst.prodMk contDiff_snd.snd.snd).contDiffAt
  have hcd_ρ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ q.2.2.1)
      (ξ₀, Δ₀, ρ₀, γ₀) :=
    contDiff_snd.snd.fst.contDiffAt
  have h_prod_cd : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ q.2.2.1 * (P (q.2.1, q.2.2.2) - P (q.1, q.2.2.2)))
      (ξ₀, Δ₀, ρ₀, γ₀) :=
    hcd_ρ.mul (hcd_Δ.sub hcd_ξ)
  refine h_prod_cd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_univ.prod isOpen_univ))).mem_nhds
    ⟨hξ₀, hΔ₀, mem_univ ρ₀, mem_univ γ₀⟩] with q hq
  rcases q with ⟨ξ, Δ, ρ, γ⟩
  rcases hq with ⟨hξ, hΔ, _, _⟩
  dsimp only [P]
  have hcont_γ := (isNthOrderODESol_ivpSol hIII hx₀ γ).1.continuousOn
  have hi1 : IntervalIntegrable (ivpSol n f a b x₀ γ) volume ξ x₀ :=
    (hcont_γ.mono (ordConnected_Ioo.uIcc_subset hξ hx₀)).intervalIntegrable
  have hi2 : IntervalIntegrable (ivpSol n f a b x₀ γ) volume x₀ Δ :=
    (hcont_γ.mono (ordConnected_Ioo.uIcc_subset hx₀ hΔ)).intervalIntegrable
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_symm x₀ ξ]
  ring

end JointIntegralSmoothness

/-! ### 2. Implicit Function Theorem Local BVP Solution Family -/

section LocalBVPFamily

/-- Parameter tuple `(t, ξ, Δ, ρ, y_bc)` for the nonlocal multipoint BVP `(\ref{eq2})`. -/
abbrev BVPParam (k : ℕ) (m : Fin k → ℕ) :=
  (Fin k → ℝ) × ℝ × ℝ × ℝ × BoundaryVec k m

/-- Shooting residual mapping `(θ, γ) = ((t, ξ, Δ, ρ, y_bc), γ)` to the packed boundary mismatch
`boundaryPackCLE m hm (boundaryEval k hk m t ξ Δ ρ (ivpSol n f a b x₀ γ) - y_bc)`. -/
noncomputable def shootResidual {n k : ℕ} (hk : 2 ≤ k) (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    (f : ℝ → (Fin n → ℝ) → ℝ) (a b x₀ : ℝ) :
    BVPParam k m × (Fin n → ℝ) → (Fin n → ℝ) :=
  fun ⟨⟨t, ξ, Δ, ρ, y_bc⟩, γ⟩ ↦
    boundaryPackCLE m hm (boundaryEval k hk m t ξ Δ ρ (ivpSol n f a b x₀ γ) - y_bc)

/-- Joint `C^1` smoothness of `shootResidual` at any interior parameter-jet pair `(θ₀, γ₀)`. -/
theorem contDiffAt_shootResidual {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b) (γ₀ : Fin n → ℝ) :
    ContDiffAt ℝ 1 (shootResidual hk m hm f a b x₀) (θ₀, γ₀) := by
  have hbe : ContDiffAt ℝ 1
      (fun q : BVPParam k m × (Fin n → ℝ) ↦
        boundaryEval k hk m q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1
          (ivpSol n f a b x₀ q.2) - q.1.2.2.2.2) (θ₀, γ₀) := by
    refine ContDiffAt.sub ?_ contDiff_fst.snd.snd.snd.snd.contDiffAt
    refine contDiffAt_pi.mpr fun j ↦ contDiffAt_pi.mpr fun i ↦ ?_
    simp only [boundaryEval_apply]
    split_ifs with hlt
    · have hlt_n : (i : ℕ) < n := by
        have hle_sum : m j ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      have h_eq : (fun q : BVPParam k m × (Fin n → ℝ) ↦
          iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ q.2) (q.1.1 j)) =
          fun q : BVPParam k m × (Fin n → ℝ) ↦
            jetVec n (ivpSol n f a b x₀ q.2) (q.1.1 j) ⟨i, hlt_n⟩ := by
        ext q; simp [jetVec_apply]
      rw [h_eq]
      have hjet_cd := (contDiffAt_jetVec_ivpSol_joint hn hI hII hIII hx₀ (ht₀ j) γ₀).1
      have harg_cd : ContDiffAt ℝ 1 (fun q : BVPParam k m × (Fin n → ℝ) ↦ (q.1.1 j, q.2))
          (θ₀, γ₀) :=
        ((contDiff_pi.mp contDiff_fst.fst j).prodMk contDiff_snd).contDiffAt
      exact (contDiff_pi.mp contDiff_id ⟨i, hlt_n⟩).contDiffAt.comp (θ₀, γ₀)
        (hjet_cd.comp (θ₀, γ₀) harg_cd)
    · have hlt_n : (i : ℕ) < n := by
        have hle_sum : m ⟨k - 1, by omega⟩ ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        have hj : j = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; have := j.isLt; omega)
        have hi : (i : ℕ) < m ⟨k - 1, by omega⟩ := hj ▸ i.isLt
        omega
      have h_eq : (fun q : BVPParam k m × (Fin n → ℝ) ↦
          iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ q.2) (q.1.1 ⟨k - 1, by omega⟩) +
            ∫ s in q.1.2.1..q.1.2.2.1, q.1.2.2.2.1 * ivpSol n f a b x₀ q.2 s) =
          fun q : BVPParam k m × (Fin n → ℝ) ↦
            jetVec n (ivpSol n f a b x₀ q.2) (q.1.1 ⟨k - 1, by omega⟩) ⟨i, hlt_n⟩ +
              ∫ s in q.1.2.1..q.1.2.2.1, q.1.2.2.2.1 * ivpSol n f a b x₀ q.2 s := by
        ext q; simp [jetVec_apply]
      rw [h_eq]
      have hjet_cd :=
        (contDiffAt_jetVec_ivpSol_joint hn hI hII hIII hx₀ (ht₀ ⟨k - 1, by omega⟩) γ₀).1
      have harg1_cd : ContDiffAt ℝ 1
          (fun q : BVPParam k m × (Fin n → ℝ) ↦ (q.1.1 ⟨k - 1, by omega⟩, q.2)) (θ₀, γ₀) :=
        ((contDiff_pi.mp contDiff_fst.fst (⟨k - 1, by omega⟩ : Fin k)).prodMk
          contDiff_snd).contDiffAt
      have ht1 : ContDiffAt ℝ 1
          (fun q : BVPParam k m × (Fin n → ℝ) ↦
            jetVec n (ivpSol n f a b x₀ q.2) (q.1.1 ⟨k - 1, by omega⟩) ⟨(i : ℕ), hlt_n⟩)
          (θ₀, γ₀) := by
        simpa only [Function.comp_def, id_eq] using
          ((contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (fun x : Fin n → ℝ ↦ x))
            ⟨(i : ℕ), hlt_n⟩).contDiffAt).comp (θ₀, γ₀)
            (hjet_cd.comp (θ₀, γ₀) harg1_cd)
      have hint_cd := contDiffAt_ivpSol_integral hn hI hII hIII hx₀ hξ₀ hΔ₀ θ₀.2.2.2.1 γ₀
      have harg2_cd : ContDiffAt ℝ 1
          (fun q : BVPParam k m × (Fin n → ℝ) ↦
            (q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.2)) (θ₀, γ₀) :=
        (contDiff_fst.snd.fst.prodMk
          (contDiff_fst.snd.snd.fst.prodMk
            (contDiff_fst.snd.snd.snd.fst.prodMk contDiff_snd))).contDiffAt
      have ht2 : ContDiffAt ℝ 1
          (fun q : BVPParam k m × (Fin n → ℝ) ↦
            ∫ s in q.1.2.1..q.1.2.2.1, q.1.2.2.2.1 * ivpSol n f a b x₀ q.2 s) (θ₀, γ₀) := by
        simpa only [Function.comp_def] using hint_cd.comp (θ₀, γ₀) harg2_cd
      exact ht1.add ht2
  exact (boundaryPackCLE m hm).contDiff.contDiffAt.comp (θ₀, γ₀) hbe

/-- Under Condition `(v)` at `(θ₀.1, θ₀.2.1, θ₀.2.2.1, θ₀.2.2.2.1)`, the partial Fréchet
derivative `D_γ (shootResidual) (θ₀, γ₀)` is a continuous linear isomorphism on `Fin n → ℝ`. -/
theorem isInvertible_fderiv_shootResidual_snd {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    (γ₀ : Fin n → ℝ) :
    (fderiv ℝ (shootResidual hk m hm f a b x₀) (θ₀, γ₀) ∘L
      ContinuousLinearMap.inr ℝ (BVPParam k m) (Fin n → ℝ)).IsInvertible := by
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fderiv ℝ (shootResidual hk m hm f a b x₀) (θ₀, γ₀) ∘L
      ContinuousLinearMap.inr ℝ (BVPParam k m) (Fin n → ℝ)
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hcd := contDiffAt_shootResidual hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ γ₀
    have hmk_fderiv : HasFDerivAt (Prod.mk θ₀)
        (ContinuousLinearMap.inr ℝ (BVPParam k m) (Fin n → ℝ)) γ₀ :=
      ((hasFDerivAt_const (x := γ₀) θ₀).prodMk (hasFDerivAt_id γ₀)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hbe_differ : DifferentiableAt ℝ
        (fun γ : Fin n → ℝ ↦
          boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ)) γ₀ := by
      have h1 := ((boundaryPackCLE m hm).symm.differentiableAt).comp γ₀
        ((hcd.differentiableAt one_ne_zero).comp γ₀ hmk_fderiv.differentiableAt)
      have heq_f : ((boundaryPackCLE m hm).symm ∘
          (shootResidual hk m hm f a b x₀ ∘ Prod.mk θ₀)) =
          fun γ ↦
            boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ) -
              θ₀.2.2.2.2 := by
        ext γ; simp [shootResidual]
      rw [heq_f] at h1
      simpa using h1.add_const θ₀.2.2.2.2
    have hA_eq : A v =
        boundaryPackCLE m hm
          (fderiv ℝ (fun γ : Fin n → ℝ ↦
            boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ)) γ₀ v) := by
      have hcomp := (hcd.differentiableAt one_ne_zero).hasFDerivAt.comp γ₀ hmk_fderiv
      have hcomp2 :=
        (boundaryPackCLE m hm).hasFDerivAt.comp γ₀ (hbe_differ.hasFDerivAt.sub_const θ₀.2.2.2.2)
      have huniq := hcomp.unique hcomp2
      exact congrFun (congrArg DFunLike.coe huniq) v
    rw [hA_eq] at hv
    have hfd_zero := (boundaryPackCLE m hm).injective (by simpa using hv)
    let w : ℝ → ℝ := ∑ r : Fin n, v r • alphaSol n f a b x₀ γ₀ r
    have hw_var : IsVariationalSol n f a b (ivpSol n f a b x₀ γ₀) w :=
      IsVariationalSol.sum Finset.univ fun r _ ↦
        ((peano_part_a hn hI hII hIII hx₀ γ₀ r).2.1).smul _
    have hderiv_w : ∀ (q : ℕ), q < n → ∀ t ∈ Ioo a b,
        iteratedDeriv q w t = ∑ r : Fin n, v r *
          iteratedDeriv q (alphaSol n f a b x₀ γ₀ r) t := by
      intro q hq t ht
      have hcd_r : ∀ r ∈ (Finset.univ : Finset (Fin n)),
          ContDiffAt ℝ q (v r • alphaSol n f a b x₀ γ₀ r) t := fun r _ ↦
        ((isOpen_Ioo.contDiffOn_iff.mp
          (peano_part_a hn hI hII hIII hx₀ γ₀ r).2.1.1) ht).of_le
          (Nat.cast_le.mpr hq.le) |>.const_smul (v r)
      rw [iteratedDeriv_sum hcd_r]
      simp only [iteratedDeriv_const_smul_field, smul_eq_mul]
    have hv_expand : v = ∑ r : Fin n, v r • Pi.single r 1 := by
      ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hw_bc : SatisfiesBoundaryConds k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 0 w := by
      rw [satisfiesBoundaryConds_iff]
      refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
      · have hlt_n : (i : ℕ) < n := by
          have hle_sum : m j ≤ ∑ r : Fin k, m r :=
            Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        have hcomp_ji : fderiv ℝ (fun γ : Fin n → ℝ ↦
            boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ)) γ₀ v j i =
            0 := congrFun (congrFun hfd_zero j) i
        have hdiff_eval : HasFDerivAt
            (fun γ : Fin n → ℝ ↦
              boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ) j i)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ), hlt_n⟩).comp
              (fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) (θ₀.1 j)) γ₀)) γ₀ := by
          have h_eq : (fun γ : Fin n → ℝ ↦
              boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ) j i) =
              fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) (θ₀.1 j) ⟨(i : ℕ), hlt_n⟩ := by
            ext γ; simp [boundaryEval_apply, hlt, jetVec_apply]
          rw [h_eq]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            ⟨(i : ℕ), hlt_n⟩).hasFDerivAt.comp γ₀
            ((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ (ht₀ j) γ₀).differentiableAt
              one_ne_zero).hasFDerivAt
        have hd_proj := ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (m j) ↦ ℝ) i).hasFDerivAt.comp γ₀
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun r : Fin k ↦ Fin (m r) → ℝ) j).hasFDerivAt.comp γ₀ hbe_differ.hasFDerivAt))
        have hfd_eq := hd_proj.unique hdiff_eval
        have hval0 :
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ), hlt_n⟩).comp
              (fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) (θ₀.1 j)) γ₀)) v = 0 := by
          have := congrFun (congrArg DFunLike.coe hfd_eq) v
          simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            hcomp_ji] using this.symm
        rw [hderiv_w (i : ℕ) hlt_n (θ₀.1 j) (ht₀ j)]
        conv_lhs at hval0 => rw [hv_expand]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          map_sum, map_smul, smul_eq_mul] at hval0
        have hsum_eq : (∑ r : Fin n, v r *
            iteratedDeriv (i : ℕ) (alphaSol n f a b x₀ γ₀ r) (θ₀.1 j)) =
            ∑ r : Fin n, v r *
              (fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) (θ₀.1 j)) γ₀ (Pi.single r 1))
                ⟨(i : ℕ), hlt_n⟩ :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [fderiv_jetVec_ivpSol_single hn hI hII hIII hx₀ (ht₀ j) γ₀ r ⟨(i : ℕ), hlt_n⟩]
        rw [hsum_eq, hval0]
        rfl
      · let j_last : Fin k := ⟨k - 1, by omega⟩
        have hlt_n : (i : ℕ) < n := by
          have hle_sum : m j_last ≤ ∑ r : Fin k, m r :=
            Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j_last)
          have hi_lt : (i : ℕ) < m j_last := i.isLt
          omega
        have hcomp_li : fderiv ℝ (fun γ : Fin n → ℝ ↦
            boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ)) γ₀
              v j_last i = 0 := congrFun (congrFun hfd_zero j_last) i
        let ray : ℝ → Fin n → ℝ := fun h ↦ γ₀ + h • v
        have hray_deriv : HasDerivAt ray v 0 := by
          simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add γ₀
        have hd_eval : HasDerivAt
            (fun h : ℝ ↦
              boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1
                (ivpSol n f a b x₀ (ray h)) j_last i) 0 0 := by
          have hd_b := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (m j_last) ↦ ℝ) i).hasFDerivAt.comp γ₀
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun r : Fin k ↦ Fin (m r) → ℝ) j_last).hasFDerivAt.comp γ₀
              hbe_differ.hasFDerivAt))
          have hray0 : ray 0 = γ₀ := by simp [ray]
          rw [← hray0] at hd_b
          have hd1 := hd_b.comp_hasDerivAt 0 hray_deriv
          rw [hray0] at hd1
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, hcomp_li] using hd1
        have hd_pt : HasDerivAt
            (fun h : ℝ ↦ jetVec n (ivpSol n f a b x₀ (ray h)) (θ₀.1 j_last) ⟨(i : ℕ), hlt_n⟩)
            (iteratedDeriv (i : ℕ) w (θ₀.1 j_last)) 0 := by
          have hd_j := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ), hlt_n⟩).hasFDerivAt.comp γ₀
            ((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀
              (ht₀ j_last) γ₀).differentiableAt one_ne_zero).hasFDerivAt)
          have hray0 : ray 0 = γ₀ := by simp [ray]
          rw [← hray0] at hd_j
          have hd1 := hd_j.comp_hasDerivAt 0 hray_deriv
          rw [hray0] at hd1
          have hval_eq : ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ), hlt_n⟩).comp
              (fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) (θ₀.1 j_last)) γ₀)) v =
              iteratedDeriv (i : ℕ) w (θ₀.1 j_last) := by
            rw [hderiv_w (i : ℕ) hlt_n (θ₀.1 j_last) (ht₀ j_last)]
            conv_lhs => rw [hv_expand]
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
              map_sum, map_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [fderiv_jetVec_ivpSol_single hn hI hII hIII hx₀ (ht₀ j_last) γ₀ r ⟨(i : ℕ), hlt_n⟩]
          simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, hval_eq] using hd1
        have hd_int : HasDerivAt
            (fun h : ℝ ↦ ∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * ivpSol n f a b x₀ (ray h) s)
            (∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * w s) 0 := by
          let G : ℝ → ℝ → ℝ := fun h s ↦ θ₀.2.2.2.1 * ivpSol n f a b x₀ (ray h) s
          let G' : ℝ → ℝ → ℝ := fun h s ↦ θ₀.2.2.2.1 *
            ((fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) s) (ray h)) v) ⟨0, hn⟩
          have hG_deriv : ∀ h : ℝ, ∀ s ∈ Ioo a b, HasDerivAt (fun h' ↦ G h' s) (G' h s) h := by
            intro h s hs
            have hray_h : HasDerivAt ray v h := by
              simpa [ray] using ((hasDerivAt_id' h).smul_const v).const_add γ₀
            have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              ⟨0, hn⟩).hasFDerivAt.comp_hasDerivAt h
              (((contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hs (ray h)).differentiableAt
                one_ne_zero).hasFDerivAt.comp_hasDerivAt h hray_h)
            simpa only [G, G', Function.comp_def, ContinuousLinearMap.proj_apply,
              jetVec_apply, Fin.val_zero, iteratedDeriv_zero] using hd.const_mul θ₀.2.2.2.1
          have hG'_cont : ContinuousOn (uncurry G') (univ ×ˢ Ioo a b) := by
            have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.2, ray q.1)) :=
              continuous_snd.prodMk (continuous_const.add (continuous_fst.smul continuous_const))
            have hclm := (continuousOn_fderiv_jetVec_ivpSol hn hI hII hIII hx₀).comp
              hmap.continuousOn fun q (hq : q ∈ (univ : Set ℝ) ×ˢ Ioo a b) ↦ ⟨hq.2, mem_univ _⟩
            have hvec : ContinuousOn (fun q : ℝ × ℝ ↦
                (fderiv ℝ (fun γ ↦ jetVec n (ivpSol n f a b x₀ γ) q.2) (ray q.1)) v)
                (univ ×ˢ Ioo a b) :=
              hclm.clm_apply (continuousOn_const (c := v))
            exact continuousOn_const.mul
              ((continuous_apply (ι := Fin n) (A := fun _ : Fin n ↦ ℝ)
                ⟨0, hn⟩).comp_continuousOn hvec)
          have huIcc_sub : uIcc θ₀.2.1 θ₀.2.2.1 ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hξ₀ hΔ₀
          obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
            isCompact_uIcc).exists_bound_of_continuousOn
            (hG'_cont.mono (Set.prod_mono (subset_univ _) huIcc_sub))
          have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (μ := volume) (F := G) (F' := G') (x₀ := (0 : ℝ)) (a := θ₀.2.1) (b := θ₀.2.2.1)
            (s := Ioo (-1 : ℝ) 1) (bound := fun _ ↦ max M 0)
            (Ioo_mem_nhds (by norm_num) (by norm_num))
            (Filter.Eventually.of_forall fun h ↦
              ((continuousOn_const.mul
                  ((isNthOrderODESol_ivpSol hIII hx₀ (ray h)).1.continuousOn)).mono
                (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable measurableSet_uIoc)
            (((continuousOn_const.mul
                ((isNthOrderODESol_ivpSol hIII hx₀ (ray 0)).1.continuousOn)).mono
              huIcc_sub).intervalIntegrable)
            (((hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun s hs ↦ ⟨mem_univ _, hs⟩).mono
              (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable measurableSet_uIoc)
            (Filter.Eventually.of_forall fun s hs h hh ↦
              (hM (h, s) ⟨Ioo_subset_Icc_self hh, uIoc_subset_uIcc hs⟩).trans (le_max_left _ _))
            intervalIntegrable_const
            (Filter.Eventually.of_forall fun s hs h _ ↦
              hG_deriv h s (huIcc_sub (uIoc_subset_uIcc hs)))
          have hint_congr : (∫ s in θ₀.2.1..θ₀.2.2.1, G' 0 s) =
              ∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * w s := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            have hs_oo : s ∈ Ioo a b := huIcc_sub hs
            simp only [G', ray, zero_smul, add_zero, w, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
            congr 1
            conv_lhs => rw [hv_expand]
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [fderiv_jetVec_ivpSol_single hn hI hII hIII hx₀ hs_oo γ₀ r ⟨0, hn⟩,
              iteratedDeriv_zero]
          have h2 := hint_deriv.2
          dsimp only [G] at h2
          rwa [hint_congr] at h2
        have hsum_deriv := hd_pt.add hd_int
        have hfun_eq : (fun h : ℝ ↦
            boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1
              (ivpSol n f a b x₀ (ray h)) j_last i) =
            fun h : ℝ ↦
              jetVec n (ivpSol n f a b x₀ (ray h)) (θ₀.1 j_last) ⟨(i : ℕ), hlt_n⟩ +
                ∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * ivpSol n f a b x₀ (ray h) s := by
          ext h; simp [boundaryEval_apply, jetVec_apply, j_last]
        rw [hfun_eq] at hd_eval
        exact (hd_eval.unique hsum_deriv).symm
    have hw_zero : EqOn w 0 (Ioo a b) :=
      hV (ivpSol n f a b x₀ γ₀) w (isNthOrderODESol_ivpSol hIII hx₀ γ₀) hw_var hw_bc
    have hev_x₀ : w =ᶠ[𝓝 x₀] 0 :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) hw_zero
    ext r
    have hr_deriv : iteratedDeriv (r : ℕ) w x₀ = 0 := by
      simpa using (hev_x₀.iteratedDeriv (r : ℕ)).eq_of_nhds
    rw [hderiv_w (r : ℕ) r.isLt x₀ hx₀] at hr_deriv
    have hsum_r : (∑ r' : Fin n,
        v r' * iteratedDeriv (r : ℕ) (alphaSol n f a b x₀ γ₀ r') x₀) = v r := by
      rw [Finset.sum_eq_single r]
      · simp [(peano_part_a hn hI hII hIII hx₀ γ₀ r).2.2 r]
      · intro r' _ hne
        simp [(peano_part_a hn hI hII hIII hx₀ γ₀ r').2.2 r, hne]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
    rw [hsum_r] at hr_deriv
    exact hr_deriv
  have hbij : Function.Bijective A.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv
  have he : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
      fderiv ℝ (shootResidual hk m hm f a b x₀) (θ₀, γ₀) ∘L
        ContinuousLinearMap.inr ℝ (BVPParam k m) (Fin n → ℝ) := by
    ext v; rfl
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Local `C^1` initial-jet map `θ ↦ bvpInitJet θ` at `x₀` constructed by the Implicit Function
Theorem near `θ₀ = (x, c, d, p, y_bc)`. -/
noncomputable def bvpInitJet {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    (γ₀ : Fin n → ℝ) : BVPParam k m → (Fin n → ℝ) :=
  (contDiffAt_shootResidual hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ γ₀).implicitFunction
    one_ne_zero
    (isInvertible_fderiv_shootResidual_snd hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀)

/-- Local `C^1` family of BVP solutions `u(s; θ) = ivpSol n f a b x₀ (bvpInitJet ... θ) s` near
`θ₀ = (x, c, d, p, y_bc)`. -/
@[expose] noncomputable def bvpSol {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    (γ₀ : Fin n → ℝ) (θ : BVPParam k m) : ℝ → ℝ :=
  ivpSol n f a b x₀ (bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀ θ)

theorem bvpSol_apply {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    (γ₀ : Fin n → ℝ) (θ : BVPParam k m) :
    bvpSol hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀ θ =
      ivpSol n f a b x₀ (bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀ θ) :=
  rfl

theorem bvpInitJet_self {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    (γ₀ : Fin n → ℝ) :
    bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀ θ₀ = γ₀ :=
  ContDiffAt.implicitFunction_apply_self _ _ _

theorem contDiffAt_bvpInitJet {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    (γ₀ : Fin n → ℝ) :
    ContDiffAt ℝ 1 (bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀) θ₀ :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

/-- For `θ` in a neighborhood of `θ₀`, `bvpSol ... θ` solves `(\ref{eq1})` on `(a, b)` and
satisfies the perturbed boundary conditions `(\ref{eq2})` at `θ`. -/
theorem eventually_bvpSol_spec {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y)
    (hy_bc : SatisfiesBoundaryConds k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 θ₀.2.2.2.2 y) :
    let γ₀ := jetVec n y x₀
    let u := bvpSol hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀
    EqOn (u θ₀) y (Ioo a b) ∧
    ∀ᶠ θ in 𝓝 θ₀,
      IsNthOrderODESol n f a b (u θ) ∧
      SatisfiesBoundaryConds k hk m θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 (u θ) := by
  intro γ₀ u
  have hy_eq : EqOn y (ivpSol n f a b x₀ γ₀) (Ioo a b) :=
    eqOn_ivpSol_of_isNthOrderODESol hI hII hIII hx₀ hy
  have hu0 : EqOn (u θ₀) y (Ioo a b) := by
    intro s hs
    simp only [u, bvpSol, bvpInitJet_self]
    exact (hy_eq hs).symm
  have hres0 : shootResidual hk m hm f a b x₀ (θ₀, γ₀) = 0 := by
    have hev_y : boundaryEval k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 (ivpSol n f a b x₀ γ₀) =
        θ₀.2.2.2.2 := by
      have hbe_y := (satisfiesBoundaryConds_iff_boundaryEval_eq k hk m
        θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1 θ₀.2.2.2.2 y).mp hy_bc
      rw [← hbe_y]
      ext j i
      simp only [boundaryEval_apply]
      split_ifs with hlt
      · exact ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds (ht₀ j).1 (ht₀ j).2)
          hy_eq.symm).iteratedDeriv (i : ℕ)).eq_of_nhds
      · have h1 := ((Filter.eventuallyEq_of_mem
            (Ioo_mem_nhds (ht₀ ⟨k - 1, by omega⟩).1 (ht₀ ⟨k - 1, by omega⟩).2)
            hy_eq.symm).iteratedDeriv (i : ℕ)).eq_of_nhds
        have h2 : ∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * ivpSol n f a b x₀ γ₀ s =
            ∫ s in θ₀.2.1..θ₀.2.2.1, θ₀.2.2.2.1 * y s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [hy_eq (ordConnected_Ioo.uIcc_subset hξ₀ hΔ₀ hs)]
        rw [h1, h2]
    simp [shootResidual, hev_y]
  refine ⟨hu0, ?_⟩
  filter_upwards [ContDiffAt.eventually_apply_implicitFunction
    (contDiffAt_shootResidual hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ γ₀) one_ne_zero
    (isInvertible_fderiv_shootResidual_snd hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀)]
    with θ hθ
  refine ⟨isNthOrderODESol_ivpSol hIII hx₀ _, ?_⟩
  rw [satisfiesBoundaryConds_iff_boundaryEval_eq]
  rw [hres0] at hθ
  have hsub0 : boundaryEval k hk m θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 (u θ) - θ.2.2.2.2 = 0 :=
    (boundaryPackCLE m hm).injective (by
      dsimp only [shootResidual, u, bvpSol] at hθ ⊢
      rwa [map_zero])
  exact sub_eq_zero.mp hsub0

/-- For every `s ∈ Ioo a b`, the parameter-to-jet map `θ ↦ jetVec n (bvpSol ... θ) s` is `C^1`
at `θ₀`. -/
theorem contDiffAt_jetVec_bvpSol {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {θ₀ : BVPParam k m} (ht₀ : ∀ j : Fin k, θ₀.1 j ∈ Ioo a b)
    (hξ₀ : θ₀.2.1 ∈ Ioo a b) (hΔ₀ : θ₀.2.2.1 ∈ Ioo a b)
    (hV : SatisfiesCondV n f a b k hk m θ₀.1 θ₀.2.1 θ₀.2.2.1 θ₀.2.2.2.1)
    (γ₀ : Fin n → ℝ) {s : ℝ} (hs : s ∈ Ioo a b) :
    ContDiffAt ℝ 1
      (fun θ : BVPParam k m ↦
        jetVec n (bvpSol hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀ θ) s) θ₀ := by
  have hjet := (contDiffAt_jetVec_ivpSol_joint hn hI hII hIII hx₀ hs γ₀).1
  have hinit := contDiffAt_bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀
  have harg : ContDiffAt ℝ 1
      (fun θ : BVPParam k m ↦
        (s, bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀ θ)) θ₀ :=
    contDiffAt_const.prodMk hinit
  have hself : (s, bvpInitJet hn hk m hm hI hII hIII hx₀ ht₀ hξ₀ hΔ₀ hV γ₀ θ₀) = (s, γ₀) := by
    rw [bvpInitJet_self]
  rw [← hself] at hjet
  exact hjet.comp θ₀ harg

end LocalBVPFamily

end Papers.arxiv_2209_08164
