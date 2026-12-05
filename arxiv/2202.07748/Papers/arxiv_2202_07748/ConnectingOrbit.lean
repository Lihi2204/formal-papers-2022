module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07748.ZetaBoundary

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Connecting Orbit and Nullcline Crossing

Formalization of the connecting orbit $\xi \mapsto (M(\xi), S(\xi))$, Theorem 3.3, unique
nullcline crossing $S^\dagger \in (s^*, 1)$, and Corollary 3.3.1 in Mitra, Hughes, Sonner,
Eberl, and Dockery (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.connectingXiBot`, `Papers.arxiv_2202_07748.connectingS`,
  `Papers.arxiv_2202_07748.connectingM`
* `Papers.arxiv_2202_07748.connectingS_mem_Ioo_and_zeta`,
  `Papers.arxiv_2202_07748.connectingS_zetaMap`
* `Papers.arxiv_2202_07748.connectingOrbit_mem_phaseRect`,
  `Papers.arxiv_2202_07748.connectingOrbit_hasDerivAt`
* `Papers.arxiv_2202_07748.theo_01`
* `Papers.arxiv_2202_07748.exists_unique_nullcline_crossing`,
  `Papers.arxiv_2202_07748.cor_orbit`

## Source correspondence

- `ms.tex`:
  - Section 3.2 (, , `ms.tex:679-781`): ODE `(2.11)` for
    $(M(\xi), S(\xi)) = (\mathfrak{M}(S(\xi)), \zeta^{-1}(\xi))$.
  - Section 3.2 (, `ms.tex:783-786`): entry time $\underline{\xi} \in
    \mathbb{R}^- \cup \{-\infty\}$, unique nullcline intersection $S^\dagger > s^*$, and
    monotonicity of $(M, S)$ on $\mathfrak{R} \cap \{s \ge s_*\}$.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

section ConnectingOrbit

/-- Lower $\xi$-boundary $\underline{\xi} \in \mathbb{R}^- \cup \{-\infty\}$ (`WithBot ℝ`)
of the connecting orbit. -/
noncomputable def connectingXiBot (D f : ℝ → ℝ) (lam γ v : ℝ) : WithBot ℝ :=
  let _ := Classical.propDecidable
  if orbitExitS D f lam γ v = sMinusInf f lam ∧
      limitMMap D f lam γ v (sMinusInf f lam) = 0 then
    ⊥
  else
    (zetaMap D f lam γ v (orbitExitS D f lam γ v) : WithBot ℝ)

/-- Exact `⊥` criterion for `connectingXiBot`. -/
theorem connectingXiBot_eq_bot {D f : ℝ → ℝ} {lam γ v : ℝ}
    (hex : orbitExitS D f lam γ v = sMinusInf f lam)
    (h0 : limitMMap D f lam γ v (sMinusInf f lam) = 0) :
    connectingXiBot D f lam γ v = ⊥ := by
  rw [connectingXiBot]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd ⟨hex, h0⟩ h

/-- Finite value formula for `connectingXiBot` when the orbit exits before `(0, s_{-∞})`. -/
theorem connectingXiBot_eq_coe {D f : ℝ → ℝ} {lam γ v : ℝ}
    (h : ¬ (orbitExitS D f lam γ v = sMinusInf f lam ∧
      limitMMap D f lam γ v (sMinusInf f lam) = 0)) :
    connectingXiBot D f lam γ v = (zetaMap D f lam γ v (orbitExitS D f lam γ v) : WithBot ℝ) := by
  rw [connectingXiBot]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd hn h

/-- Strict negativity $\underline{\xi} < 0$. -/
theorem connectingXiBot_lt_zero {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : connectingXiBot D f lam γ v < 0 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  rw [connectingXiBot]
  split_ifs with hcase
  · exact WithBot.bot_lt_coe 0
  · refine WithBot.coe_lt_coe.mpr ?_
    have hnot : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
        sMinusInf f lam < orbitExitS D f lam γ v := by
      by_contra hneg; push Not at hneg
      exact hcase ⟨le_antisymm hneg.2 hexit.1, le_antisymm hneg.1 limitMMap_mem_Ico.1⟩
    let s₀ := orbitExitS D f lam γ v
    let sₘ := (s₀ + 1) / 2
    let sᵣ := (sₘ + 1) / 2
    have hsₘ_gt : s₀ < sₘ := by dsimp [sₘ]; linarith [hexit.2]
    have hsᵣ_gt : sₘ < sᵣ := by dsimp [sₘ, sᵣ]; linarith [hexit.2]
    have hsᵣ_lt1 : sᵣ < 1 := by dsimp [sₘ, sᵣ]; linarith [hexit.2]
    have hsub_mr : Icc sₘ sᵣ ⊆ Ioo s₀ 1 := fun _ hρ ↦
      ⟨hsₘ_gt.trans_le hρ.1, hρ.2.trans_lt hsᵣ_lt1⟩
    let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
    have hφ_pos : ∀ ρ ∈ Ioo s₀ 1, 0 < φ ρ := fun ρ hρ ↦ inv_pos.mpr (mul_pos
      (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hexit.1.trans_lt hρ.1), hρ.2.le⟩)
      (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hρ))
    have hφ_cont : ContinuousOn φ (Icc sₘ sᵣ) := ContinuousOn.inv₀
      ((hf.base.continuousOn.mono fun ρ hρ ↦
        ⟨(hf.sMinusInf_mem_Ioo.1.trans (hexit.1.trans_lt (hsub_mr hρ).1)).le,
          (hsub_mr hρ).2.le⟩).mul
        ((limitMMap_continuousOn hD hf hreg hv).mono fun ρ hρ ↦
          ⟨(hexit.1.trans_lt (hsub_mr hρ).1).le, (hsub_mr hρ).2.le⟩))
      fun ρ hρ ↦ (inv_pos.mp (hφ_pos ρ (hsub_mr hρ))).ne'
    have hpos_int : 0 < ∫ ρ in sₘ..sᵣ, φ ρ := intervalIntegral.integral_pos hsᵣ_gt hφ_cont
      (fun ρ hρ ↦ (hφ_pos ρ (hsub_mr (Ioc_subset_Icc_self hρ))).le)
      ⟨sₘ, left_mem_Icc.mpr hsᵣ_gt.le, hφ_pos sₘ ⟨hsₘ_gt, hsᵣ_gt.trans hsᵣ_lt1⟩⟩
    have hint := limitMMap_inv_integrableOn_of_exitS hD hf hreg hv hnot
    have hle_int := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo
      fun ρ hρ ↦ (hφ_pos ρ hρ).le)
      (Filter.Eventually.of_forall fun ρ (hρ : ρ ∈ Ioc sₘ sᵣ) ↦ hsub_mr (Ioc_subset_Icc_self hρ))
    rw [intervalIntegral.integral_of_le hsᵣ_gt.le] at hpos_int
    rw [zetaMap_apply]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hv hγ)) (hpos_int.trans_le hle_int)

/-- Substrate component $S(\xi)$ of the connecting orbit, inverse to $\zeta$
on $(\underline{\xi}, 0)$ and constant $1$ on $[0, \infty)$. -/
noncomputable def connectingS (D f : ℝ → ℝ) (lam γ v ξ : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if 0 ≤ ξ then 1
  else if ∃ s ∈ Ioo (orbitExitS D f lam γ v) 1, zetaMap D f lam γ v s ≤ ξ then
    sInf {s ∈ Ioo (orbitExitS D f lam γ v) 1 | ξ ≤ zetaMap D f lam γ v s}
  else orbitExitS D f lam γ v

/-- Biomass component $M(\xi) = \mathfrak{M}(S(\xi))$ of the connecting orbit. -/
noncomputable def connectingM (D f : ℝ → ℝ) (lam γ v ξ : ℝ) : ℝ :=
  limitMMap D f lam γ v (connectingS D f lam γ v ξ)

/-- Defining equality for `connectingM`. -/
theorem connectingM_def (D f : ℝ → ℝ) (lam γ v : ℝ) :
    connectingM D f lam γ v = fun ξ ↦ limitMMap D f lam γ v (connectingS D f lam γ v ξ) := by
  rfl

/-- Pointwise evaluation formula for `connectingM`. -/
@[simp]
theorem connectingM_apply (D f : ℝ → ℝ) (lam γ v ξ : ℝ) :
    connectingM D f lam γ v ξ = limitMMap D f lam γ v (connectingS D f lam γ v ξ) := by
  rfl

/-- On $[0, \infty)$, `connectingS = 1`. -/
@[simp]
theorem connectingS_of_nonneg (D f : ℝ → ℝ) (lam γ v : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    connectingS D f lam γ v ξ = 1 := by
  rw [connectingS]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hξ h

/-- On $[0, \infty)$, `connectingM = 0`. -/
theorem connectingM_of_nonneg {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    connectingM D f lam γ v ξ = 0 := by
  rw [connectingM, connectingS_of_nonneg D f lam γ v hξ, limitMMap_one hD hf hreg hv]

private lemma exists_zetaMap_eq_of_mem_Ioo {D f : ℝ → ℝ} {a b κ lam γ v ξ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hlo : connectingXiBot D f lam γ v < (ξ : WithBot ℝ)) (hhi : ξ < 0) :
    ∃! s ∈ Ioo (orbitExitS D f lam γ v) 1, zetaMap D f lam γ v s = ξ := by
  let s₀ := orbitExitS D f lam γ v
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  have hex_lo : ∃ s₁ ∈ Ioo s₀ 1, zetaMap D f lam γ v s₁ < ξ := by
    by_cases hcase : s₀ = sMinusInf f lam ∧ limitMMap D f lam γ v (sMinusInf f lam) = 0
    · have hlim := zetaMap_tendsto_atBot_of_exitS_eq hD hf hreg hv hcase.1 hcase.2
      have h1 : sMinusInf f lam < 1 := hf.sMinusInf_mem_Ioo_one.2
      obtain ⟨s₁, hs₁_lt, hs₁_oo⟩ := ((hlim.eventually (Iio_mem_atBot ξ)).and
        (Ioo_mem_nhdsGT h1)).exists
      exact ⟨s₁, hcase.1.symm ▸ hs₁_oo, hs₁_lt⟩
    · have hnot : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨ sMinusInf f lam < s₀ := by
        by_contra hneg; push Not at hneg
        exact hcase ⟨le_antisymm hneg.2 hexit.1, le_antisymm hneg.1 limitMMap_mem_Ico.1⟩
      have hξ_gt : zetaMap D f lam γ v s₀ < ξ := by
        rw [connectingXiBot] at hlo
        split_ifs at hlo with hif
        · exact absurd hif hcase
        · exact WithBot.coe_lt_coe.mp hlo
      have hlim := zetaMap_tendsto_exitS hD hf hreg hv hnot
      obtain ⟨s₁, hs₁_lt, hs₁_oo⟩ := ((hlim.eventually (Iio_mem_nhds hξ_gt)).and
        (Ioo_mem_nhdsGT hexit.2)).exists
      exact ⟨s₁, hs₁_oo, hs₁_lt⟩
  obtain ⟨s₁, hs₁_oo, hs₁_lt⟩ := hex_lo
  have hlim1 : Tendsto (zetaMap D f lam γ v) (𝓝[<] 1) (𝓝 0) :=
    (zetaMap_tendsto_one hD hf hreg hv).mono_left (nhdsWithin_mono 1 fun _ h ↦ le_of_lt h)
  obtain ⟨s₂, hs₂_gt, hs₂_oo⟩ := ((hlim1.eventually (Ioi_mem_nhds hhi)).and
    (Ioo_mem_nhdsLT hs₁_oo.2)).exists
  have hs₁₂ : s₁ < s₂ := hs₂_oo.1
  have hcont : ContinuousOn (zetaMap D f lam γ v) (Icc s₁ s₂) := fun s hs ↦
    (zetaMap_hasDerivAt hD hf hreg hv ⟨hexit.1.trans_lt (hs₁_oo.1.trans_le hs.1),
      hs.2.trans_lt hs₂_oo.2⟩ (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv
      ⟨hs₁_oo.1.trans_le hs.1, hs.2.trans_lt hs₂_oo.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨s, hs_cc, hs_eq⟩ := intermediate_value_Icc hs₁₂.le hcont ⟨hs₁_lt.le, hs₂_gt.le⟩
  refine ⟨s, ⟨⟨hs₁_oo.1.trans_le hs_cc.1, hs_cc.2.trans_lt hs₂_oo.2⟩, hs_eq⟩,
    fun r ⟨hr_oo, hr_eq⟩ ↦ ?_⟩
  exact (zetaMap_strictMonoOn hD hf hreg hv).injOn (Ioo_subset_Ioc_self hr_oo)
    ⟨hs₁_oo.1.trans_le hs_cc.1, (hs_cc.2.trans_lt hs₂_oo.2).le⟩ (hr_eq.trans hs_eq.symm)

/-- For $\xi \in (\underline{\xi}, 0)$, $S(\xi) \in (s_0, 1)$ and $\zeta(S(\xi)) = \xi$. -/
theorem connectingS_mem_Ioo_and_zeta {D f : ℝ → ℝ} {a b κ lam γ v ξ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hlo : connectingXiBot D f lam γ v < (ξ : WithBot ℝ)) (hhi : ξ < 0) :
    connectingS D f lam γ v ξ ∈ Ioo (orbitExitS D f lam γ v) 1 ∧
      zetaMap D f lam γ v (connectingS D f lam γ v ξ) = ξ := by
  obtain ⟨s, ⟨hs_oo, hs_eq⟩, _⟩ := exists_zetaMap_eq_of_mem_Ioo hD hf hreg hv hlo hhi
  have hex : ∃ r ∈ Ioo (orbitExitS D f lam γ v) 1, zetaMap D f lam γ v r ≤ ξ :=
    ⟨s, hs_oo, hs_eq.le⟩
  have hset : {r ∈ Ioo (orbitExitS D f lam γ v) 1 | ξ ≤ zetaMap D f lam γ v r} = Ico s 1 := by
    ext r; constructor
    · rintro ⟨hr_oo, hle⟩
      exact ⟨not_lt.mp fun hlt ↦ hle.not_gt
        (hs_eq ▸ zetaMap_strictMonoOn hD hf hreg hv (Ioo_subset_Ioc_self hr_oo)
          (Ioo_subset_Ioc_self hs_oo) hlt), hr_oo.2⟩
    · rintro hr
      have hr_oo : r ∈ Ioo (orbitExitS D f lam γ v) 1 := ⟨hs_oo.1.trans_le hr.1, hr.2⟩
      exact ⟨hr_oo, hs_eq ▸ (zetaMap_strictMonoOn hD hf hreg hv).monotoneOn
        (Ioo_subset_Ioc_self hs_oo) (Ioo_subset_Ioc_self hr_oo) hr.1⟩
  have hcs : connectingS D f lam γ v ξ = s := by
    rw [connectingS]
    split_ifs with h0
    · exact absurd hhi h0.not_gt
    · rw [hset, csInf_Ico hs_oo.2]
  exact hcs ▸ ⟨hs_oo, hs_eq⟩

/-- Left inverse property: `connectingS (zetaMap s) = s` for $s \in (s_0, 1)$. -/
theorem connectingS_zetaMap {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Ioo (orbitExitS D f lam γ v) 1) :
    connectingS D f lam γ v (zetaMap D f lam γ v s) = s := by
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  have hhi : zetaMap D f lam γ v s < 0 := by
    rw [← zetaMap_one D f lam γ v]
    exact zetaMap_strictMonoOn hD hf hreg hv (Ioo_subset_Ioc_self hs) ⟨hexit.2, le_rfl⟩ hs.2
  have hlo : connectingXiBot D f lam γ v < (zetaMap D f lam γ v s : WithBot ℝ) := by
    rw [connectingXiBot]
    split_ifs with hcase
    · exact WithBot.bot_lt_coe _
    · refine WithBot.coe_lt_coe.mpr ?_
      have hnot : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
          sMinusInf f lam < orbitExitS D f lam γ v := by
        by_contra hneg; push Not at hneg
        exact hcase ⟨le_antisymm hneg.2 hexit.1, le_antisymm hneg.1 limitMMap_mem_Ico.1⟩
      have hlim := zetaMap_tendsto_exitS hD hf hreg hv hnot
      let sₘ := (orbitExitS D f lam γ v + s) / 2
      have hsₘ_gt : orbitExitS D f lam γ v < sₘ := by dsimp [sₘ]; linarith [hs.1]
      have hsₘ_lt : sₘ < s := by dsimp [sₘ]; linarith [hs.1]
      have hsₘ_lt1 : sₘ < 1 := hsₘ_lt.trans hs.2
      have h_le : zetaMap D f lam γ v (orbitExitS D f lam γ v) ≤ zetaMap D f lam γ v sₘ :=
        le_of_tendsto hlim (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ioi (orbitExitS D f lam γ v)) (Iio_mem_nhds hsₘ_gt))
          fun r hr ↦ (zetaMap_strictMonoOn hD hf hreg hv
            ⟨hr.1, (hr.2.trans hsₘ_lt1).le⟩ ⟨hsₘ_gt, hsₘ_lt1.le⟩ hr.2).le)
      have hlt_m := zetaMap_strictMonoOn hD hf hreg hv ⟨hsₘ_gt, hsₘ_lt1.le⟩
        (Ioo_subset_Ioc_self hs) hsₘ_lt
      exact h_le.trans_lt hlt_m
  obtain ⟨hS_oo, hzeta_S⟩ := connectingS_mem_Ioo_and_zeta hD hf hreg hv hlo hhi
  exact (zetaMap_strictMonoOn hD hf hreg hv).injOn (Ioo_subset_Ioc_self hS_oo)
    (Ioo_subset_Ioc_self hs) hzeta_S

/-- Phase-plane membership $(M(\xi), S(\xi)) \in \mathfrak{R}$ for all $\xi \ge \underline{\xi}$. -/
theorem connectingOrbit_mem_phaseRect {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {ξ : ℝ} (hξ : connectingXiBot D f lam γ v ≤ (ξ : WithBot ℝ)) :
    (connectingM D f lam γ v ξ, connectingS D f lam γ v ξ) ∈ phaseRect (sMinusInf f lam) := by
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  refine mem_phaseRect_iff.mpr ⟨limitMMap_mem_Ico, ?_⟩
  rcases le_or_gt 0 ξ with hnonneg | hneg
  · rw [connectingS_of_nonneg D f lam γ v hnonneg]
    exact ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩
  · rcases eq_or_lt_of_le hξ with heq | hlt
    · rw [connectingS]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hneg h.not_gt]
      split_ifs with hex
      · obtain ⟨s, hs_oo, hs_le⟩ := hex
        exfalso
        have hcase : ¬ (orbitExitS D f lam γ v = sMinusInf f lam ∧
            limitMMap D f lam γ v (sMinusInf f lam) = 0) := by
          intro h0; rw [connectingXiBot] at heq
          split_ifs at heq
          exact WithBot.bot_ne_coe heq
        have hxi_eq : zetaMap D f lam γ v (orbitExitS D f lam γ v) = ξ := by
          rw [connectingXiBot] at heq
          split_ifs at heq
          exact WithBot.coe_eq_coe.mp heq
        have hnot : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
            sMinusInf f lam < orbitExitS D f lam γ v := by
          by_contra hneg2; push Not at hneg2
          exact hcase ⟨le_antisymm hneg2.2 hexit.1, le_antisymm hneg2.1 limitMMap_mem_Ico.1⟩
        let sₘ := (orbitExitS D f lam γ v + s) / 2
        have hsₘ_gt : orbitExitS D f lam γ v < sₘ := by dsimp [sₘ]; linarith [hs_oo.1]
        have hsₘ_lt : sₘ < s := by dsimp [sₘ]; linarith [hs_oo.1]
        have hsₘ_lt1 : sₘ < 1 := hsₘ_lt.trans hs_oo.2
        have hlim := zetaMap_tendsto_exitS hD hf hreg hv hnot
        have hle_m : zetaMap D f lam γ v (orbitExitS D f lam γ v) ≤ zetaMap D f lam γ v sₘ :=
          le_of_tendsto hlim (Filter.mem_of_superset
            (inter_mem_nhdsWithin (Ioi (orbitExitS D f lam γ v)) (Iio_mem_nhds hsₘ_gt))
            fun r hr ↦ (zetaMap_strictMonoOn hD hf hreg hv
              ⟨hr.1, (hr.2.trans hsₘ_lt1).le⟩ ⟨hsₘ_gt, hsₘ_lt1.le⟩ hr.2).le)
        have hlt_ms := zetaMap_strictMonoOn hD hf hreg hv ⟨hsₘ_gt, hsₘ_lt1.le⟩
          (Ioo_subset_Ioc_self hs_oo) hsₘ_lt
        linarith
      · exact ⟨hexit.1, hexit.2.le⟩
    · have hS := (connectingS_mem_Ioo_and_zeta hD hf hreg hv hlt hneg).1
      exact ⟨hexit.1.trans hS.1.le, hS.2.le⟩

/-- Derivatives of $(M(\xi), S(\xi))$ on $(\underline{\xi}, 0)$: they satisfy ODE `(2.11)`. -/
theorem connectingOrbit_hasDerivAt {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {ξ : ℝ} (hlo : connectingXiBot D f lam γ v < (ξ : WithBot ℝ)) (hhi : ξ < 0) :
    HasDerivAt (connectingS D f lam γ v)
      ((γ / v) * f (connectingS D f lam γ v ξ) * connectingM D f lam γ v ξ) ξ ∧
    HasDerivAt (connectingM D f lam γ v)
      ((v / (γ * D (connectingM D f lam γ v ξ))) *
        ((1 - connectingS D f lam γ v ξ - lam * cumulRecip f (connectingS D f lam γ v ξ)) -
          γ * connectingM D f lam γ v ξ)) ξ := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hexit := orbitExitS_mem_Ico hD hf hreg hv
  obtain ⟨hS_oo, hzeta_S⟩ := connectingS_mem_Ioo_and_zeta hD hf hreg hv hlo hhi
  have hS_oo_si : connectingS D f lam γ v ξ ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨hexit.1.trans_lt hS_oo.1, hS_oo.2⟩
  have hM_pos : 0 < connectingM D f lam γ v ξ :=
    limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hS_oo
  have hM_oo : connectingM D f lam γ v ξ ∈ Ioo 0 1 := ⟨hM_pos, limitMMap_mem_Ico.2⟩
  let s₁ := (orbitExitS D f lam γ v + connectingS D f lam γ v ξ) / 2
  let s₂ := (connectingS D f lam γ v ξ + 1) / 2
  have hs₁_lt : orbitExitS D f lam γ v < s₁ := by dsimp [s₁]; linarith [hS_oo.1]
  have hs₁_lt_S : s₁ < connectingS D f lam γ v ξ := by dsimp [s₁]; linarith [hS_oo.1]
  have hs₂_gt_S : connectingS D f lam γ v ξ < s₂ := by dsimp [s₂]; linarith [hS_oo.2]
  have hs₂_lt1 : s₂ < 1 := by dsimp [s₂]; linarith [hS_oo.2]
  have hs₁_oo : s₁ ∈ Ioo (orbitExitS D f lam γ v) 1 :=
    ⟨hs₁_lt, (hs₁_lt_S.trans hs₂_gt_S).trans hs₂_lt1⟩
  have hs₂_oo : s₂ ∈ Ioo (orbitExitS D f lam γ v) 1 :=
    ⟨hS_oo.1.trans hs₂_gt_S, hs₂_lt1⟩
  have hz₁_lt : zetaMap D f lam γ v s₁ < ξ := hzeta_S ▸
    zetaMap_strictMonoOn hD hf hreg hv (Ioo_subset_Ioc_self hs₁_oo)
      (Ioo_subset_Ioc_self hS_oo) hs₁_lt_S
  have hz₂_gt : ξ < zetaMap D f lam γ v s₂ := hzeta_S ▸
    zetaMap_strictMonoOn hD hf hreg hv (Ioo_subset_Ioc_self hS_oo)
      (Ioo_subset_Ioc_self hs₂_oo) hs₂_gt_S
  have hz₂_neg : zetaMap D f lam γ v s₂ < 0 := by
    rw [← zetaMap_one D f lam γ v]
    exact zetaMap_strictMonoOn hD hf hreg hv (Ioo_subset_Ioc_self hs₂_oo) ⟨hexit.2, le_rfl⟩ hs₂_lt1
  have hz₁_gt_bot : connectingXiBot D f lam γ v < (zetaMap D f lam γ v s₁ : WithBot ℝ) := by
    by_cases hcase : orbitExitS D f lam γ v = sMinusInf f lam ∧
        limitMMap D f lam γ v (sMinusInf f lam) = 0
    · rw [connectingXiBot]
      split_ifs
      exact WithBot.bot_lt_coe _
    · rw [connectingXiBot]
      split_ifs
      rw [WithBot.coe_lt_coe]
      have hnot : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
          sMinusInf f lam < orbitExitS D f lam γ v := by
        by_contra hneg; push Not at hneg
        exact hcase ⟨le_antisymm hneg.2 hexit.1, le_antisymm hneg.1 limitMMap_mem_Ico.1⟩
      let sₘ := (orbitExitS D f lam γ v + s₁) / 2
      have hsₘ_gt : orbitExitS D f lam γ v < sₘ := by dsimp [sₘ]; linarith [hs₁_oo.1]
      have hsₘ_lt : sₘ < s₁ := by dsimp [sₘ]; linarith [hs₁_oo.1]
      have hsₘ_lt1 : sₘ < 1 := hsₘ_lt.trans hs₁_oo.2
      have hlim := zetaMap_tendsto_exitS hD hf hreg hv hnot
      have h_le : zetaMap D f lam γ v (orbitExitS D f lam γ v) ≤ zetaMap D f lam γ v sₘ :=
        le_of_tendsto hlim (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ioi (orbitExitS D f lam γ v)) (Iio_mem_nhds hsₘ_gt))
          fun r hr ↦ (zetaMap_strictMonoOn hD hf hreg hv
            ⟨hr.1, (hr.2.trans hsₘ_lt1).le⟩ ⟨hsₘ_gt, hsₘ_lt1.le⟩ hr.2).le)
      have hlt_m := zetaMap_strictMonoOn hD hf hreg hv ⟨hsₘ_gt, hsₘ_lt1.le⟩
        (Ioo_subset_Ioc_self hs₁_oo) hsₘ_lt
      exact h_le.trans_lt hlt_m
  have hS_cont : ContinuousAt (connectingS D f lam γ v) ξ := by
    have hsub_12 : Icc s₁ s₂ ⊆ Ioc (orbitExitS D f lam γ v) 1 := fun r hr ↦
      ⟨hs₁_oo.1.trans_le hr.1, hr.2.trans hs₂_oo.2.le⟩
    have hc := ODE.strictMono_inv_continuousOn
      (g := connectingS D f lam γ v)
      ((zetaMap_strictMonoOn hD hf hreg hv).mono hsub_12)
      (T := Icc (zetaMap D f lam γ v s₁) (zetaMap D f lam γ v s₂))
      (fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
        · rw [connectingS_zetaMap hD hf hreg hv hs₁_oo]
          exact left_mem_Icc.mpr (hs₁_lt_S.trans hs₂_gt_S).le
        · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
          · rw [connectingS_zetaMap hD hf hreg hv hs₂_oo]
            exact right_mem_Icc.mpr (hs₁_lt_S.trans hs₂_gt_S).le
          · have hy_oo := connectingS_mem_Ioo_and_zeta hD hf hreg hv
              (hz₁_gt_bot.trans (WithBot.coe_lt_coe.mpr hy_gt)) (hy_lt.trans hz₂_neg)
            refine ⟨not_lt.mp fun hlt ↦ hy_gt.not_ge ?_, not_lt.mp fun hlt ↦ hy_lt.not_ge ?_⟩
            · exact hy_oo.2 ▸ (zetaMap_strictMonoOn hD hf hreg hv).monotoneOn
                (Ioo_subset_Ioc_self hy_oo.1) (Ioo_subset_Ioc_self hs₁_oo) hlt.le
            · exact hy_oo.2 ▸ (zetaMap_strictMonoOn hD hf hreg hv).monotoneOn
                (Ioo_subset_Ioc_self hs₂_oo) (Ioo_subset_Ioc_self hy_oo.1) hlt.le)
      (fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
        · rw [connectingS_zetaMap hD hf hreg hv hs₁_oo]
        · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
          · rw [connectingS_zetaMap hD hf hreg hv hs₂_oo]
          · exact (connectingS_mem_Ioo_and_zeta hD hf hreg hv
              (hz₁_gt_bot.trans (WithBot.coe_lt_coe.mpr hy_gt)) (hy_lt.trans hz₂_neg)).2)
      (convex_Icc s₁ s₂)
    exact hc.continuousAt (Icc_mem_nhds hz₁_lt hz₂_gt)
  have hS_inv_ev : ∀ᶠ y in 𝓝 ξ, zetaMap D f lam γ v (connectingS D f lam γ v y) = y := by
    filter_upwards [Ioo_mem_nhds hz₁_lt hz₂_gt] with y hy
    exact (connectingS_mem_Ioo_and_zeta hD hf hreg hv
      (hz₁_gt_bot.trans (WithBot.coe_lt_coe.mpr hy.1)) (hy.2.trans hz₂_neg)).2
  have hz_der := zetaMap_hasDerivAt hD hf hreg hv hS_oo_si hM_pos
  have hf_pos := hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans hS_oo_si.1, hS_oo_si.2.le⟩
  have hS_der : HasDerivAt (connectingS D f lam γ v)
      ((γ / v) * f (connectingS D f lam γ v ξ) * connectingM D f lam γ v ξ) ξ := by
    have hinv := HasDerivAt.of_local_left_inverse hS_cont hz_der
      (mul_pos (div_pos hv hγ) (inv_pos.mpr (mul_pos hf_pos hM_pos))).ne' hS_inv_ev
    refine hinv.congr_deriv ?_
    rw [connectingM]; field_simp [hv.ne', hγ.ne', hf_pos.ne', hM_pos.ne']
  have hM_der := (limitMMap_hasDerivAt hD hf hreg hv hS_oo_si hM_pos).comp ξ hS_der
  refine ⟨hS_der, hM_der.congr_deriv ?_⟩
  have hM_eq : limitMMap D f lam γ v (connectingS D f lam γ v ξ) = connectingM D f lam γ v ξ := rfl
  have hD_ne : D (connectingM D f lam γ v ξ) ≠ 0 := (hD.pos _ hM_oo).ne'
  rw [hM_eq, ell_apply]
  field_simp [hv.ne', hγ.ne', hf_pos.ne', hM_pos.ne', hD_ne]

/-- Connecting orbit construction: existence of the connecting $\mathfrak{M}$-mapping
$\mathfrak{M} : [s_{-\infty}, 1] \to [0, 1)$, convergence $\mathfrak{M}^\varepsilon \to
\mathfrak{M}$, ODE `(3.10)`, properties of the $\zeta$-mapping `(3.14)` (differentiability,
strict monotonicity, $\zeta \le 0$, and $\zeta(1^-) = 0$), and the connecting orbit
$\xi \mapsto (M(\xi), S(\xi))$ solving `(2.11)`. -/
theorem theo_01 {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    limitMMap D f lam γ v 1 = 0 ∧
    (∀ s ∈ Icc (sMinusInf f lam) 1,
      Tendsto (fun ε ↦ epsMMap D f lam γ v ε s) (𝓝[>] 0) (𝓝 (limitMMap D f lam γ v s))) ∧
    (∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < limitMMap D f lam γ v s →
      HasDerivAt (limitMMap D f lam γ v)
        ((v ^ 2 / γ) * (ell f lam γ s - limitMMap D f lam γ v s) /
          (f s * limitMMap D f lam γ v s * D (limitMMap D f lam γ v s))) s) ∧
    (∀ s ∈ Ioo (orbitExitS D f lam γ v) 1,
      HasDerivAt (zetaMap D f lam γ v)
        ((v / γ) * (f s * limitMMap D f lam γ v s)⁻¹) s) ∧
    StrictMonoOn (zetaMap D f lam γ v) (Ioc (orbitExitS D f lam γ v) 1) ∧
    (∀ s ∈ Ioo (sMinusInf f lam) 1, zetaMap D f lam γ v s ≤ 0) ∧
    Tendsto (zetaMap D f lam γ v) (𝓝[≤] 1) (𝓝 0) ∧
    (∀ ξ : ℝ, connectingXiBot D f lam γ v < (ξ : WithBot ℝ) → ξ < 0 →
      connectingS D f lam γ v ξ ∈ Ioo (orbitExitS D f lam γ v) 1 ∧
      connectingM D f lam γ v ξ = limitMMap D f lam γ v (connectingS D f lam γ v ξ) ∧
      zetaMap D f lam γ v (connectingS D f lam γ v ξ) = ξ ∧
      HasDerivAt (connectingS D f lam γ v)
        ((γ / v) * f (connectingS D f lam γ v ξ) * connectingM D f lam γ v ξ) ξ ∧
      HasDerivAt (connectingM D f lam γ v)
        ((v / (γ * D (connectingM D f lam γ v ξ))) *
          ((1 - connectingS D f lam γ v ξ - lam * cumulRecip f (connectingS D f lam γ v ξ)) -
            γ * connectingM D f lam γ v ξ)) ξ) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  refine ⟨limitMMap_one hD hf hreg hv,
    fun s hs ↦ tendsto_epsMMap_limitMMap hD hf hreg hv hs,
    fun s hs hpos ↦ limitMMap_hasDerivAt hD hf hreg hv hs hpos,
    fun s hs ↦ zetaMap_hasDerivAt hD hf hreg hv
      ⟨(orbitExitS_mem_Ico hD hf hreg hv).1.trans_lt hs.1, hs.2⟩
      (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hs),
    zetaMap_strictMonoOn hD hf hreg hv,
    fun s hs ↦ zetaMap_nonpos hf.base hγ hv (hf.sMinusInf_mem_Ioo.1.trans hs.1).le,
    zetaMap_tendsto_one hD hf hreg hv,
    fun ξ hlo hhi ↦ ?_⟩
  obtain ⟨hS_oo, hzeta⟩ := connectingS_mem_Ioo_and_zeta hD hf hreg hv hlo hhi
  obtain ⟨hS_der, hM_der⟩ := connectingOrbit_hasDerivAt hD hf hreg hv hlo hhi
  exact ⟨hS_oo, rfl, hzeta, hS_der, hM_der⟩

/-- Unique nullcline crossing $S^\dagger \in (s^*, 1)$ where $\mathfrak{M}(S^\dagger) =
\ell(S^\dagger)$, with $\mathfrak{M} < \ell$ on $[s_*, S^\dagger)$ and $\ell < \mathfrak{M}$
on $(S^\dagger, 1)$. -/
theorem exists_unique_nullcline_crossing {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    ∃ S_dag ∈ Ioo (sUpperStar f lam γ) 1,
      limitMMap D f lam γ v S_dag = ell f lam γ S_dag ∧
      (∀ s ∈ Ico (sLowerStar f lam γ) S_dag, limitMMap D f lam γ v s < ell f lam γ s) ∧
      (∀ s ∈ Ioo S_dag 1, ell f lam γ s < limitMMap D f lam γ v s) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hsu := sUpperStar_mem_Ioo hf hreg
  have hsl := sLowerStar_mem_Ioo hf hreg
  obtain ⟨s_lo, hs_lo, hlb⟩ := limitMMap_lower_bound hD hf hreg hv
  let s_hi := max s_lo ((sUpperStar f lam γ + 1) / 2)
  have hs_hi_gt : sUpperStar f lam γ < s_hi := lt_max_of_lt_right (by linarith [hsu.2])
  have hs_hi_lt1 : s_hi < 1 := max_lt hs_lo.2 (by linarith [hsu.2])
  have hs_hi_above : ell f lam γ s_hi < limitMMap D f lam γ v s_hi := by
    have h := hlb s_hi ⟨le_max_left _ _, hs_hi_lt1⟩
    exact h.1.trans_le h.2
  let Z : Set ℝ := {s ∈ Icc (sUpperStar f lam γ) s_hi | ell f lam γ s ≤ limitMMap D f lam γ v s}
  have hsub_si : Icc (sUpperStar f lam γ) s_hi ⊆ Icc (sMinusInf f lam) 1 := fun s hs ↦
    ⟨(hf.sMinusInf_mem_Ioo.2.trans hsu.1).le.trans hs.1, hs.2.trans hs_hi_lt1.le⟩
  have hsub_oc : Icc (sUpperStar f lam γ) s_hi ⊆ Ioc 0 1 := fun s hs ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hsub_si hs).1, (hsub_si hs).2⟩
  have hcont_diff : ContinuousOn (fun s ↦ limitMMap D f lam γ v s - ell f lam γ s)
      (Icc (sUpperStar f lam γ) s_hi) :=
    ((limitMMap_continuousOn hD hf hreg hv).mono hsub_si).sub
      ((hf.base.continuousOn_ell lam γ).mono hsub_oc)
  have hZ_cl : IsClosed Z := by
    convert hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
      using 1
    ext s; simp [Z]
  have hs_hi_Z : s_hi ∈ Z := ⟨⟨hs_hi_gt.le, le_rfl⟩, hs_hi_above.le⟩
  let S_dag := sInf Z
  have hS_dag_Z : S_dag ∈ Z := hZ_cl.csInf_mem ⟨s_hi, hs_hi_Z⟩ ⟨sUpperStar f lam γ, fun _ h ↦ h.1.1⟩
  have hS_dag_gt : sUpperStar f lam γ < S_dag := lt_of_le_of_ne hS_dag_Z.1.1 fun h ↦ by
    have hle := h ▸ hS_dag_Z.2
    rw [ell_sUpperStar hf hreg] at hle
    exact limitMMap_mem_Ico.2.not_ge hle
  have hS_dag_lt1 : S_dag < 1 := hS_dag_Z.1.2.trans_lt hs_hi_lt1
  have hbelow_right : ∀ s ∈ Ioo (sUpperStar f lam γ) S_dag,
      limitMMap D f lam γ v s < ell f lam γ s := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact hs.2.not_ge (csInf_le ⟨sUpperStar f lam γ, fun _ h ↦ h.1.1⟩
      ⟨⟨hs.1.le, hs.2.le.trans hS_dag_Z.1.2⟩, hge⟩)
  have hS_dag_eq : limitMMap D f lam γ v S_dag = ell f lam γ S_dag := by
    refine le_antisymm ?_ hS_dag_Z.2
    have hle_nhds : 𝓝[<] S_dag ≤ 𝓝[Icc (sUpperStar f lam γ) s_hi] S_dag := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Iio S_dag) (Ioi_mem_nhds hS_dag_gt))
        fun s hs ↦ ⟨hs.2.le, hs.1.le.trans hS_dag_Z.1.2⟩)
    exact le_of_tendsto_of_tendsto
      (((limitMMap_continuousOn hD hf hreg hv).mono hsub_si S_dag hS_dag_Z.1).tendsto.mono_left
        hle_nhds)
      (((hf.base.continuousOn_ell lam γ).mono hsub_oc S_dag hS_dag_Z.1).tendsto.mono_left
        hle_nhds)
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Iio S_dag) (Ioi_mem_nhds hS_dag_gt))
        fun s hs ↦ (hbelow_right s ⟨hs.2, hs.1⟩).le)
  have hbelow_all : ∀ s ∈ Ico (sLowerStar f lam γ) S_dag,
      limitMMap D f lam γ v s < ell f lam γ s := fun s hs ↦ by
    rcases le_or_gt s (sUpperStar f lam γ) with hle | hgt
    · have hell_ge1 : 1 ≤ ell f lam γ s := by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt_l
        · rw [ell_sLowerStar hf hreg]
        · rcases eq_or_lt_of_le hle with rfl | hlt_u
          · rw [ell_sUpperStar hf hreg]
          · exact (one_lt_ell_on_Ioo hf hreg s ⟨hgt_l, hlt_u⟩).le
      exact limitMMap_mem_Ico.2.trans_le hell_ge1
    · exact hbelow_right s ⟨hgt, hs.2⟩
  have hS_dag_oo : S_dag ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans hS_dag_gt), hS_dag_lt1⟩
  have hcrossing_pos_deriv : ∀ u ∈ Ioo (sUpperStar f lam γ) 1,
      limitMMap D f lam γ v u = ell f lam γ u →
      ∃ d > (0 : ℝ), HasDerivAt (fun s ↦ limitMMap D f lam γ v s - ell f lam γ s) d u := by
    intro u hu heq_u
    have hu_oo : u ∈ Ioo (sMinusInf f lam) 1 :=
      ⟨hf.sMinusInf_mem_Ioo.2.trans (hsu.1.trans hu.1), hu.2⟩
    have hu_pos : 0 < limitMMap D f lam γ v u :=
      heq_u.symm ▸ hf.ell_pos_on_Ioo hγ u hu_oo
    have hdM := limitMMap_hasDerivAt hD hf hreg hv hu_oo hu_pos
    rw [heq_u, sub_self, mul_zero, zero_div] at hdM
    have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans hu_oo.1, hu.2⟩
    have hdell : HasDerivAt (ell f lam γ) (γ⁻¹ * (-1 + lam / f u)) u :=
      ((hf.base.hasDerivWithinAt_ell lam γ (Ioo_subset_Ioc_self hu_01)).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hu_01.1 hu_01.2) Ioo_subset_Ioc_self)).congr_deriv
        (by ring)
    have hf_gt_lam : lam < f u := by
      rw [← hf.f_sM]
      exact hf.base.strictMonoOn ⟨hf.sM_mem_Ioo.1.le, hf.sM_mem_Ioo.2.le⟩
        ⟨hu_01.1.le, hu.2.le⟩ (hsu.1.trans hu.1)
    have hf_pos : 0 < f u := hf.base.pos u (Ioo_subset_Ioc_self hu_01)
    have hlam_div : lam / f u < 1 := (div_lt_one hf_pos).mpr hf_gt_lam
    have hell_neg : γ⁻¹ * (-1 + lam / f u) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hγ) (by linarith)
    refine ⟨-(γ⁻¹ * (-1 + lam / f u)), neg_pos.mpr hell_neg, ?_⟩
    simpa only [zero_sub] using hdM.fun_sub hdell
  have habove_all : ∀ s ∈ Ioo S_dag 1, ell f lam γ s < limitMMap D f lam γ v s := by
    intro s hs
    by_contra hle; push Not at hle
    obtain ⟨d, hd_pos, hder_d⟩ := hcrossing_pos_deriv S_dag ⟨hS_dag_gt, hS_dag_lt1⟩ hS_dag_eq
    have hdiff_s0 : limitMMap D f lam γ v S_dag - ell f lam γ S_dag = 0 := sub_eq_zero.mpr hS_dag_eq
    obtain ⟨s₁, ⟨hs₁_sl, ⟨hs₁_gt, hs₁_lts⟩⟩, _⟩ :=
      (((hasDerivAt_iff_tendsto_slope.mp hder_d).mono_left
        (nhdsWithin_mono S_dag fun _ (hu : _ ∈ Ioi S_dag) ↦ ne_of_gt hu)).eventually
        (Ioi_mem_nhds hd_pos) |>.and (Ioo_mem_nhdsGT hs.1) |>.and self_mem_nhdsWithin).exists
    rw [slope_def_field, hdiff_s0, sub_zero, lt_div_iff₀ (sub_pos.mpr hs₁_gt)] at hs₁_sl
    have hs₁_above : ell f lam γ s₁ < limitMMap D f lam γ v s₁ := by
      have hpos_p : 0 < limitMMap D f lam γ v s₁ - ell f lam γ s₁ := by
        nlinarith [sub_pos.mpr hs₁_gt]
      linarith
    let T : Set ℝ := {r ∈ Icc s₁ s | limitMMap D f lam γ v r ≤ ell f lam γ r}
    have hsub_s1s : Icc s₁ s ⊆ Icc (sMinusInf f lam) 1 := fun r hr ↦
      ⟨hS_dag_oo.1.le.trans (hs₁_gt.le.trans hr.1), hr.2.trans hs.2.le⟩
    have hsub_oc2 : Icc s₁ s ⊆ Ioc 0 1 := fun r hr ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hsub_s1s hr).1, (hsub_s1s hr).2⟩
    have hcont2 : ContinuousOn (fun r ↦ limitMMap D f lam γ v r - ell f lam γ r) (Icc s₁ s) :=
      ((limitMMap_continuousOn hD hf hreg hv).mono hsub_s1s).sub
        ((hf.base.continuousOn_ell lam γ).mono hsub_oc2)
    have hT_cl : IsClosed T := by
      convert hcont2.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
        using 1
      ext r; simp [T]
    let u := sInf T
    have hu_T : u ∈ T := hT_cl.csInf_mem ⟨s, ⟨hs₁_lts.le, le_rfl⟩, hle⟩ ⟨s₁, fun _ h ↦ h.1.1⟩
    have hu_gt : s₁ < u := lt_of_le_of_ne hu_T.1.1 fun h ↦ by linarith [h ▸ hu_T.2]
    have hpos_left : ∀ r ∈ Ico s₁ u, ell f lam γ r < limitMMap D f lam γ v r := fun r hr ↦ by
      by_contra hle_r; push Not at hle_r
      exact hr.2.not_ge (csInf_le ⟨s₁, fun _ q ↦ q.1.1⟩ ⟨⟨hr.1, hr.2.le.trans hu_T.1.2⟩, hle_r⟩)
    have hu_eq : limitMMap D f lam γ v u = ell f lam γ u := by
      refine le_antisymm hu_T.2 ?_
      have hle_nhds : 𝓝[<] u ≤ 𝓝[Icc s₁ s] u := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Iio u) (Ioi_mem_nhds hu_gt))
        fun r hr ↦ ⟨hr.2.le, hr.1.le.trans hu_T.1.2⟩)
      exact sub_nonneg.mp (ge_of_tendsto ((hcont2 u hu_T.1).tendsto.mono_left hle_nhds)
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iio u) (Ioi_mem_nhds hu_gt))
          fun r hr ↦ sub_nonneg.mpr (hpos_left r ⟨hr.2.le, hr.1⟩).le))
    obtain ⟨d_u, hd_u_pos, hder_u⟩ := hcrossing_pos_deriv u
      ⟨hS_dag_gt.trans (hs₁_gt.trans hu_gt), hu_T.1.2.trans_lt hs.2⟩ hu_eq
    have hdiff_u0 : limitMMap D f lam γ v u - ell f lam γ u = 0 := sub_eq_zero.mpr hu_eq
    obtain ⟨r_u, ⟨hr_sl, ⟨hr_gt, hr_lt⟩⟩, _⟩ :=
      (((hasDerivAt_iff_tendsto_slope.mp hder_u).mono_left
        (nhdsWithin_mono u fun _ (ht : _ ∈ Iio u) ↦ ne_of_lt ht)).eventually
        (Ioi_mem_nhds hd_u_pos) |>.and (Ioo_mem_nhdsLT hu_gt) |>.and self_mem_nhdsWithin).exists
    rw [slope_def_field, hdiff_u0, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hr_lt)] at hr_sl
    have hr_below : limitMMap D f lam γ v r_u < ell f lam γ r_u := by nlinarith [sub_neg.mpr hr_lt]
    exact (hpos_left r_u ⟨hr_gt.le, hr_lt⟩).not_gt hr_below
  exact ⟨S_dag, ⟨hS_dag_gt, hS_dag_lt1⟩, hS_dag_eq, hbelow_all, habove_all⟩

/-- Qualitative behaviour of the connecting orbit: `(connectingM, connectingS)` stays
in `phaseRect` for all `ξ ≥ connectingXiBot` (`< 0`), has strictly increasing `S` on
`[connectingXiBot, 0]` (and `HasDerivAt` `> 0` on `(connectingXiBot, 0)`), increases in `M` on
`phaseRect ∩ {S ≥ s_*}` until crossing `M = ℓ(S)` uniquely at `S_dag ∈ (s^*, 1)`, then decreases
in `M` up to `ξ = 0`, and satisfies `(M(ξ), S(ξ)) = (0, 1)` for all `ξ ≥ 0`. -/
theorem cor_orbit {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    connectingXiBot D f lam γ v < 0 ∧
    (∀ ξ : ℝ, connectingXiBot D f lam γ v ≤ (ξ : WithBot ℝ) →
      (connectingM D f lam γ v ξ, connectingS D f lam γ v ξ) ∈ phaseRect (sMinusInf f lam)) ∧
    (∃ S_dag ∈ Ioo (sUpperStar f lam γ) 1,
      limitMMap D f lam γ v S_dag = ell f lam γ S_dag ∧
      (∀ ξ : ℝ, connectingXiBot D f lam γ v < (ξ : WithBot ℝ) → ξ < 0 →
        (sLowerStar f lam γ ≤ connectingS D f lam γ v ξ ∧ connectingS D f lam γ v ξ < S_dag →
          0 < deriv (connectingM D f lam γ v) ξ ∧ 0 < deriv (connectingS D f lam γ v) ξ) ∧
        (S_dag < connectingS D f lam γ v ξ →
          deriv (connectingM D f lam γ v) ξ < 0 ∧ 0 < deriv (connectingS D f lam γ v) ξ))) ∧
    (∀ ξ ≥ (0 : ℝ), connectingM D f lam γ v ξ = 0 ∧ connectingS D f lam γ v ξ = 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨S_dag, hS_dag_oo, hS_dag_eq, hbelow, habove⟩ :=
    exists_unique_nullcline_crossing hD hf hreg hv
  refine ⟨connectingXiBot_lt_zero hD hf hreg hv,
    fun ξ hξ ↦ connectingOrbit_mem_phaseRect hD hf hreg hv hξ,
    ⟨S_dag, hS_dag_oo, hS_dag_eq, fun ξ hlo hhi ↦ ?_⟩,
    fun ξ hξ ↦ ⟨connectingM_of_nonneg hD hf hreg hv hξ, connectingS_of_nonneg D f lam γ v hξ⟩⟩
  obtain ⟨hS_der, hM_der⟩ := connectingOrbit_hasDerivAt hD hf hreg hv hlo hhi
  obtain ⟨hS_oo, _⟩ := connectingS_mem_Ioo_and_zeta hD hf hreg hv hlo hhi
  have hS_si : connectingS D f lam γ v ξ ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨(orbitExitS_mem_Ico hD hf hreg hv).1.trans_lt hS_oo.1, hS_oo.2⟩
  have hM_pos : 0 < connectingM D f lam γ v ξ :=
    limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hS_oo
  have hM_oo : connectingM D f lam γ v ξ ∈ Ioo 0 1 := ⟨hM_pos, limitMMap_mem_Ico.2⟩
  have hf_pos : 0 < f (connectingS D f lam γ v ξ) :=
    hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans hS_si.1, hS_si.2.le⟩
  have hS'_pos : 0 < deriv (connectingS D f lam γ v) ξ := by
    rw [hS_der.deriv]; exact mul_pos (mul_pos (div_pos hγ hv) hf_pos) hM_pos
  have hM'_eq : deriv (connectingM D f lam γ v) ξ =
      (v / D (connectingM D f lam γ v ξ)) *
        (ell f lam γ (connectingS D f lam γ v ξ) - connectingM D f lam γ v ξ) := by
    rw [hM_der.deriv, ell_apply]
    field_simp [hγ.ne', (hD.pos _ hM_oo).ne']
  refine ⟨fun ⟨hs_ge, hs_lt⟩ ↦ ⟨?_, hS'_pos⟩, fun hs_gt ↦ ⟨?_, hS'_pos⟩⟩
  · rw [hM'_eq]
    exact mul_pos (div_pos hv (hD.pos _ hM_oo)) (sub_pos.mpr (hbelow _ ⟨hs_ge, hs_lt⟩))
  · rw [hM'_eq]
    exact mul_neg_of_pos_of_neg (div_pos hv (hD.pos _ hM_oo))
      (sub_neg.mpr (habove _ ⟨hs_gt, hS_oo.2⟩))

end ConnectingOrbit

end Papers.arxiv_2202_07748
