module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09802.Semiflow
public import PaperLib.Dynamics.Semigroup.GlobalAttractor
public import PaperLib.Dynamics.Semigroup.LyapunovFunction

import PaperLib.Analysis.ODE.AutonomousFlow

/-!
# Dissipativity, Compact Absorbing Set, and Compact Global Attractor

Formalizes the quadratic dissipativity comparison bound, compact forward-invariant absorbing set,
ultimate dissipativity, asymptotic compactness, and unique compact global attractor
$\mathcal{A} = \omega(B_0) \subseteq \overline{C}_+$ of Section 2, Theorem 8 (`arXiv:2209.09802v6`).

## Main declarations

- `lvSol_bounded`: global uniform forward bound on Lotka–Volterra trajectories in
  `nonnegCone ι`.
- `exists_isCompact_isAbsorbingSet_lvSemiflow`, `lvSemiflow_isUltimatelyDissipative`,
  `lvSemiflow_isAsymptoticallyCompact`: compact absorbing set and dissipativity of
  `lvSemiflow`.
- `existsUnique_isCompactGlobalAttractor_lvSemiflow`, `lvGlobalAttractor`,
  `lvGlobalAttractor_isCompactGlobalAttractor`, `lvGlobalAttractor_eq_omegaLimit`: unique
  compact global attractor $\mathcal{A} = \omega(B_0)$.

## Source correspondence

- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`):
  Section 2, Theorem 8 and proof.
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 1. Weighted Dissipativity, Compact Absorbing Set, and Global Attractor -/

section GlobalAttractor

variable {ι : Type*} [Fintype ι]

private lemma lvSol_weightedSum_le_of_le [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {h : ι → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdiss : ∀ u ∈ nonnegCone ι,
      ∑ i : ι, h i * lvField A b u i ≤ c * weightedSum h u - d * weightedSum h u ^ 2)
    {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι) {B : ℝ} (hBc : c / d ≤ B)
    (hu₀B : weightedSum h u₀ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    weightedSum h (lvSol A b hA u₀ hu₀ t) ≤ B := by
  let y : ℝ → ℝ := fun s ↦ weightedSum h (lvSol A b hA u₀ hu₀ s)
  let y' : ℝ → ℝ := fun s ↦ ∑ i : ι, h i * lvField A b (lvSol A b hA u₀ hu₀ s) i
  have hy_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici s) s := fun s hs ↦ by
    have hcomp : HasDerivAt y (y' s) s := by
      simpa only [y, y', weightedSum_def, weightedSumCLM_apply, Function.comp_def] using
        (weightedSumCLM h).hasFDerivAt.comp_hasDerivAt s (lvSol_hasDerivAt hA hu₀ hs)
    exact hcomp.hasDerivWithinAt.mono (subset_univ _)
  have hy_cont : ContinuousOn y (Ici 0) :=
    (continuous_weightedSum h).comp_continuousOn fun s hs ↦
      (lvSol_hasDerivAt hA hu₀ hs).continuousAt.continuousWithinAt
  refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hy_cont hy_deriv (by simpa [y] using hu₀B)
    (fun s hs hgt ↦ ?_) t ht
  have hys_gt : c / d < y s := hBc.trans_lt hgt
  have hpos_y : 0 < y s := (div_pos hc hd).trans hys_gt
  have hcd : c - d * y s < 0 := by
    have hmul := mul_lt_mul_of_pos_left hys_gt hd
    rw [mul_div_cancel₀ c hd.ne'] at hmul
    linarith
  exact (hdiss _ (lvSol_mem_nonnegCone hA hu₀ hs)).trans
    (by rw [show c * y s - d * y s ^ 2 = y s * (c - d * y s) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos hpos_y.le hcd.le)

/-- Every forward Lotka–Volterra trajectory starting in `nonnegCone ι` remains bounded for
`t ≥ 0`. -/
lemma lvSol_bounded [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι) :
    ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖lvSol A b hA u₀ hu₀ t‖ ≤ R := by
  obtain ⟨h, c, d, hh, hc, hd, hdiss⟩ := exists_lv_dissipative_weights hA b
  let B : ℝ := max (weightedSum h u₀) (2 * c / d)
  have hBc : c / d ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hpos : 0 < c / d := div_pos hc hd
    calc c / d ≤ 2 * (c / d) := by linarith
      _ = 2 * c / d := by ring
  let K : Set (ι → ℝ) := {u ∈ nonnegCone ι | weightedSum h u ≤ B}
  have hK : IsCompact K := isCompact_nonnegCone_weightedSum_le hh B
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ι → ℝ)
  refine ⟨R, fun t ht ↦ ?_⟩
  have hmem : lvSol A b hA u₀ hu₀ t ∈ K :=
    ⟨lvSol_mem_nonnegCone hA hu₀ ht,
      lvSol_weightedSum_le_of_le hA hc hd hdiss hu₀ hBc (le_max_left _ _) ht⟩
  simpa only [mem_closedBall_zero_iff] using hR hmem

/-- Explicit compact absorbing set `B₀ = {u ∈ nonnegCone ι | weightedSum h u ≤ 2 * c / d + 1}` for
`lvSemiflow A b hA` when `A` is Volterra–Lyapunov stable (Section 2 Theorem, L249–264). -/
theorem exists_isCompact_isAbsorbingSet_lvSemiflow [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    ∃ B₀ : Set (nonnegCone ι),
      IsCompact B₀ ∧ Dynamics.Semigroup.IsAbsorbingSet (lvSemiflow A b hA) B₀ := by
  obtain ⟨h, c, d, hh, hc, hd, hdiss⟩ := exists_lv_dissipative_weights hA b
  let B_thr : ℝ := 2 * c / d
  let B₁ : ℝ := B_thr + 1
  let B₀ : Set (nonnegCone ι) := {u | weightedSum h u.1 ≤ B₁}
  have hB₀_img : (Subtype.val '' B₀) = {u ∈ nonnegCone ι | weightedSum h u ≤ B₁} := by
    ext u
    simp only [B₀, mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, hle⟩, fun ⟨hu, hle⟩ ↦ ⟨hu, hle⟩⟩
  have hB₀_comp : IsCompact B₀ :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (hB₀_img ▸ isCompact_nonnegCone_weightedSum_le hh B₁)
  refine ⟨B₀, hB₀_comp, ?_⟩
  rw [Dynamics.Semigroup.isAbsorbingSet_iff]
  intro D hD
  let z₀ : nonnegCone ι := ⟨0, fun _ ↦ le_rfl⟩
  obtain ⟨R₀, hR₀⟩ := hD.subset_closedBall z₀
  let R : ℝ := max R₀ 0
  let Wmax : ℝ := (∑ i : ι, h i) * R
  let rate : ℝ := 2 * c ^ 2 / d
  have hrate : 0 < rate := by positivity
  let t_B : ℝ := max 0 ((Wmax - B_thr) / rate) + 1
  have ht_B_pos : 0 < t_B := by positivity
  refine ⟨t_B, ht_B_pos.le, fun t ht ↦ ?_⟩
  rintro _ ⟨u, huD, rfl⟩
  have ht_nn : 0 ≤ t := ht_B_pos.le.trans ht
  change weightedSum h (lvSemiflow A b hA t u : ι → ℝ) ≤ B₁
  rw [coe_lvSemiflow_of_nonneg hA ht_nn u]
  let γ : ℝ → ι → ℝ := lvSol A b hA u.1 u.2
  let y : ℝ → ℝ := fun s ↦ weightedSum h (γ s)
  let y' : ℝ → ℝ := fun s ↦ ∑ i : ι, h i * lvField A b (γ s) i
  have hy_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt y (y' s) s := fun s hs ↦ by
    simpa only [y, y', weightedSum_def, weightedSumCLM_apply, Function.comp_def] using
      (weightedSumCLM h).hasFDerivAt.comp_hasDerivAt s (lvSol_hasDerivAt hA u.2 hs)
  have hy_cont : ContinuousOn y (Ici 0) := fun s hs ↦
    (hy_deriv s hs).continuousAt.continuousWithinAt
  have hcd_le : c / d ≤ B_thr := by
    have hpos : 0 < c / d := div_pos hc hd
    dsimp [B_thr]
    calc c / d ≤ 2 * (c / d) := by linarith
      _ = 2 * c / d := by ring
  have hrate_bound : ∀ s ≥ (0 : ℝ), B_thr < y s → y' s ≤ -rate := fun s hs hgt ↦ by
    have hdiss_s := hdiss (γ s) (lvSol_mem_nonnegCone hA u.2 hs)
    have hdiff : c * y s - d * y s ^ 2 + rate = -(d * y s + c) * (y s - B_thr) := by
      dsimp [B_thr, rate]; field_simp [hd.ne']; ring
    have hys_pos : 0 < y s := (div_pos (by positivity) hd).trans hgt
    have hneg : -(d * y s + c) * (y s - B_thr) < 0 :=
      mul_neg_of_neg_of_pos (by nlinarith) (sub_pos.mpr hgt)
    linarith
  by_cases hhit : ∃ t₁ ∈ Icc 0 t, y t₁ ≤ B_thr
  · obtain ⟨t₁, ht₁, hyt₁⟩ := hhit
    have ht_sub : 0 ≤ t - t₁ := sub_nonneg.mpr ht₁.2
    have hadd : γ t = lvSol A b hA (γ t₁) (lvSol_mem_nonnegCone hA u.2 ht₁.1) (t - t₁) := by
      have hsol := lvSol_add (b := b) hA u.2 ht_sub ht₁.1
      simpa only [sub_add_cancel] using hsol
    have hle_thr : y t ≤ B_thr := by
      change weightedSum h (γ t) ≤ B_thr
      rw [hadd]
      exact lvSol_weightedSum_le_of_le hA hc hd hdiss (lvSol_mem_nonnegCone hA u.2 ht₁.1)
        hcd_le hyt₁ ht_sub
    exact hle_thr.trans (by dsimp [B₁]; linarith)
  · exfalso
    push Not at hhit
    have ht_pos : 0 < t := ht_B_pos.trans_le ht
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y y' ht_pos
      (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1.le)
    have hξ_bound : y' ξ ≤ -rate := hrate_bound ξ hξ.1.le (hhit ξ (Ioo_subset_Icc_self hξ))
    have hy0_le : y 0 ≤ Wmax := by
      have hu_norm : ‖u.1‖ ≤ R := by
        have hdist : dist u z₀ ≤ R₀ := hR₀ huD
        rw [Subtype.dist_eq, dist_zero_right] at hdist
        exact hdist.trans (le_max_left R₀ 0)
      change ∑ i : ι, h i * lvSol A b hA u.1 u.2 0 i ≤ (∑ i : ι, h i) * R
      rw [lvSol_zero, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left ((abs_le.mp (norm_le_pi_norm u.1 i)).2.trans hu_norm)
        (hh i).le
    have hyt_le : y t ≤ Wmax - rate * t := by
      have heq : y t - y 0 = y' ξ * t := by
        rw [hslope, sub_zero, div_mul_cancel₀ _ ht_pos.ne']
      nlinarith
    have hyt_gt : B_thr < y t := hhit t ⟨ht_nn, le_rfl⟩
    have ht_lt : t < (Wmax - B_thr) / rate := (lt_div_iff₀ hrate).mpr (by linarith)
    have ht_ge : (Wmax - B_thr) / rate + 1 ≤ t := by
      have : (Wmax - B_thr) / rate + 1 ≤ t_B := by
        dsimp [t_B]; linarith [le_max_right 0 ((Wmax - B_thr) / rate)]
      exact this.trans ht
    linarith

/-- The Lotka–Volterra semiflow on `nonnegCone ι` is ultimately dissipative when `A` is
Volterra–Lyapunov stable. -/
theorem lvSemiflow_isUltimatelyDissipative [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    Dynamics.Semigroup.IsUltimatelyDissipative (lvSemiflow A b hA) := by
  obtain ⟨B₀, hB₀_comp, hB₀_abs⟩ := exists_isCompact_isAbsorbingSet_lvSemiflow hA b
  exact Dynamics.Semigroup.isUltimatelyDissipative_iff.mpr ⟨B₀, hB₀_comp.isBounded, hB₀_abs⟩

/-- The Lotka–Volterra semiflow on `nonnegCone ι` is asymptotically compact when `A` is
Volterra–Lyapunov stable. -/
theorem lvSemiflow_isAsymptoticallyCompact [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    Dynamics.Semigroup.IsAsymptoticallyCompact (lvSemiflow A b hA) := by
  obtain ⟨B₀, hB₀_comp, hB₀_abs⟩ := exists_isCompact_isAbsorbingSet_lvSemiflow hA b
  refine Dynamics.Semigroup.isAsymptoticallyCompact_iff.mpr ⟨B₀, hB₀_comp, fun D hD ↦ ?_⟩
  obtain ⟨t_D, _, hD_sub⟩ := Dynamics.Semigroup.isAbsorbingSet_iff.mp hB₀_abs D hD
  rw [Dynamics.Semigroup.uniformlyAttracts_iff]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t_D, fun t ht ↦ ?_⟩)
  exact (Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr
    ((hD_sub ht).trans subset_closure)).symm

/-- Existence and uniqueness of a compact global attractor for the Lotka–Volterra semiflow on
`nonnegCone ι` when `A` is Volterra–Lyapunov stable (Section 2 Theorem, L245–247). -/
theorem existsUnique_isCompactGlobalAttractor_lvSemiflow [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    ∃! 𝒜 : Set (nonnegCone ι),
      Dynamics.Semigroup.IsCompactGlobalAttractor (lvSemiflow A b hA) 𝒜 := by
  have htfae := Dynamics.Semigroup.tfae_exists_isCompactGlobalAttractor
    (isContinuousSemigroup_lvSemiflow hA) (lvSemiflow_isUltimatelyDissipative hA b)
  obtain ⟨𝒜, h𝒜⟩ := (htfae.out 2 1).mp (lvSemiflow_isAsymptoticallyCompact hA b)
  exact ⟨𝒜, h𝒜, fun 𝒜' h𝒜' ↦ h𝒜'.eq_of_isCompactGlobalAttractor h𝒜⟩

/-- The unique compact global attractor $\mathcal{A} \subseteq \overline{C}_+$ of the
Lotka–Volterra semiflow when `A` is Volterra–Lyapunov stable. -/
noncomputable def lvGlobalAttractor [DecidableEq ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) : Set (nonnegCone ι) :=
  (existsUnique_isCompactGlobalAttractor_lvSemiflow hA b).choose

/-- `lvGlobalAttractor A b hA` is a compact global attractor for `lvSemiflow A b hA`. -/
theorem lvGlobalAttractor_isCompactGlobalAttractor [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    Dynamics.Semigroup.IsCompactGlobalAttractor (lvSemiflow A b hA) (lvGlobalAttractor A b hA) :=
  (existsUnique_isCompactGlobalAttractor_lvSemiflow hA b).choose_spec.1

/-- `lvGlobalAttractor A b hA` coincides with the $\omega$-limit set of any bounded absorbing set
`B₀ ⊆ nonnegCone ι`. -/
theorem lvGlobalAttractor_eq_omegaLimit [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {B₀ : Set (nonnegCone ι)}
    (hB₀_bdd : Bornology.IsBounded B₀)
    (hB₀_abs : Dynamics.Semigroup.IsAbsorbingSet (lvSemiflow A b hA) B₀) :
    lvGlobalAttractor A b hA = omegaLimit atTop (lvSemiflow A b hA) B₀ :=
  (lvGlobalAttractor_isCompactGlobalAttractor hA b).eq_omegaLimit_of_isBounded_isAbsorbingSet
    (isContinuousSemigroup_lvSemiflow hA) hB₀_bdd hB₀_abs

end GlobalAttractor

end Papers.arxiv_2209_09802

end
