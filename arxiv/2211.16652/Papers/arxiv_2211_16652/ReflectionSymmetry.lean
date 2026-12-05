module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Gaspard Jankowiak, Peter
   Szmolyan, Marie-Therese Wolfram, "Canards in a bottleneck", arXiv:2211.16652,
   https://arxiv.org/abs/2211.16652v1, DOI: https://doi.org/10.1016/j.physd.2023.133768. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16652.SingularSolutions
public import Papers.arxiv_2211_16652.RiccatiBVP

/-!
# Spatial–Density Reflection Symmetry (`Case 1` ↔ `Case 3`)

Formalizes the involution `(j, ξ, ρ) ↦ (j, 1 - ξ, 1 - ρ)` relating low-density outer solutions
(`\mathcal{G}_1, \mathcal{G}_2`) and high-density outer solutions (`\mathcal{G}_7, \mathcal{G}_8`)
in Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram,
*Canards in a bottleneck* (`arXiv:2211.16652v1`, Section 2, `\label{thm:k}` and Remark 5).

## Main declarations

- `Papers.arxiv_2211_16652.isBottleneck_reflect`
- `Papers.arxiv_2211_16652.canardUpperBranch_reflect`
- `Papers.arxiv_2211_16652.canardLowerBranch_reflect`
- `Papers.arxiv_2211_16652.canardEntryRho_reflect`
- `Papers.arxiv_2211_16652.canardExitRho_reflect`
- `Papers.arxiv_2211_16652.betaEntryMap_reflect`
- `Papers.arxiv_2211_16652.paramRegion_reflect_G1_G2`
- `Papers.arxiv_2211_16652.singular_reflect_G1_G2`
- `Papers.arxiv_2211_16652.phaseReflect`
- `Papers.arxiv_2211_16652.isometry_phaseReflect`
- `Papers.arxiv_2211_16652.hausdorffDist_phaseReflect_bvp_singular`

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`), Section 2
  (`\label{thm:k}` Case 1 and Case 3, Remark 5).

## Formalization notes

- None.
-/

public section

open Set

namespace Papers.arxiv_2211_16652

/-- Spatial reflection `x \mapsto 1 - x` preserves `IsBottleneck`, sending `x^\ast` to
`1 - x^\ast`. -/
theorem isBottleneck_reflect {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    IsBottleneck (fun x ↦ k (1 - x)) (1 - xStar) := by
  let kRef : ℝ → ℝ := fun x ↦ k (1 - x)
  have hmap_cd : ContDiffOn ℝ 2 (fun x : ℝ ↦ 1 - x) (Icc 0 1) :=
    contDiffOn_const.sub contDiffOn_id
  have hk_ref_cd : ContDiffOn ℝ 2 kRef (Icc 0 1) :=
    hk.contDiffOn.comp hmap_cd fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hk_diff_xStar : DifferentiableAt ℝ k xStar :=
    (hk.contDiffOn.differentiableOn two_ne_zero xStar hk.mem_Icc).differentiableAt
      (Icc_mem_nhds hk.mem_Ioo.1 hk.mem_Ioo.2)
  have hd1_at : deriv kRef (1 - xStar) = 0 := by
    have hk_diff_1 : DifferentiableAt ℝ k (1 - (1 - xStar)) := by rwa [sub_sub_cancel]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 - xStar) := by
      simpa using (hasDerivAt_id (1 - xStar)).const_sub (1 : ℝ)
    have hcomp : HasDerivAt kRef (deriv k (1 - (1 - xStar)) * (-1)) (1 - xStar) :=
      hk_diff_1.hasDerivAt.comp (1 - xStar) h1
    rw [hcomp.deriv, sub_sub_cancel, hk.deriv_eq_zero, zero_mul]
  have hd1_eq : deriv kRef =ᶠ[nhds (1 - xStar)] fun x ↦ -deriv k (1 - x) := by
    have hnhds : Ioo (0 : ℝ) 1 ∈ nhds (1 - xStar) :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hk.mem_Ioo.2], by linarith [hk.mem_Ioo.1]⟩
    filter_upwards [hnhds] with x hx
    have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hk_dx : DifferentiableAt ℝ k (1 - x) :=
      (hk.contDiffOn.differentiableOn two_ne_zero (1 - x)
        (Ioo_subset_Icc_self hx')).differentiableAt (Icc_mem_nhds hx'.1 hx'.2)
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hcomp : HasDerivAt kRef (deriv k (1 - x) * (-1)) x := hk_dx.hasDerivAt.comp x h1
    rw [hcomp.deriv]; ring
  have hk_d_cd : ContDiffOn ℝ 1 (deriv k) (Ioo 0 1) :=
    (hk.contDiffOn.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo le_rfl
  have hk_d_diff : DifferentiableAt ℝ (deriv k) xStar :=
    (hk_d_cd.differentiableOn one_ne_zero xStar hk.mem_Ioo).differentiableAt
      (isOpen_Ioo.mem_nhds hk.mem_Ioo)
  have hd2_at : 0 < deriv (deriv kRef) (1 - xStar) := by
    rw [hd1_eq.deriv_eq]
    have hkd_1 : DifferentiableAt ℝ (deriv k) (1 - (1 - xStar)) := by rwa [sub_sub_cancel]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 - xStar) := by
      simpa using (hasDerivAt_id (1 - xStar)).const_sub (1 : ℝ)
    have hcomp : HasDerivAt (fun x : ℝ ↦ -deriv k (1 - x))
        (-(deriv (deriv k) (1 - (1 - xStar)) * (-1))) (1 - xStar) :=
      (hkd_1.hasDerivAt.comp (1 - xStar) h1).neg
    rw [hcomp.deriv, sub_sub_cancel]
    linarith [hk.deriv2_pos]
  refine ⟨hk_ref_cd, fun x hx ↦ hk.pos ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    ⟨by linarith [hk.mem_Ioo.2], by linarith [hk.mem_Ioo.1]⟩, fun x hx hne ↦ ?_, hd1_at, hd2_at⟩
  dsimp only [kRef]
  rw [sub_sub_cancel]
  exact hk.lt_of_ne ⟨by linarith [hx.2], by linarith [hx.1]⟩ fun hEq ↦ hne (by linarith)

theorem canardUpperBranch_reflect (k : ℝ → ℝ) (xStar ξ : ℝ) :
    canardUpperBranch (fun x ↦ k (1 - x)) (1 - xStar) ξ = canardUpperBranch k xStar (1 - ξ) := by
  simp [canardUpperBranch_def]

theorem canardLowerBranch_reflect (k : ℝ → ℝ) (xStar ξ : ℝ) :
    canardLowerBranch (fun x ↦ k (1 - x)) (1 - xStar) ξ = canardLowerBranch k xStar (1 - ξ) := by
  simp [canardLowerBranch_def]

theorem canardEntryRho_reflect (k : ℝ → ℝ) (xStar : ℝ) :
    canardEntryRho (fun x ↦ k (1 - x)) (1 - xStar) = 1 - canardExitRho k xStar := by
  rw [canardEntryRho_def, canardExitRho_def, one_sub_canardUpperBranch,
    canardLowerBranch_reflect, sub_zero]

theorem canardExitRho_reflect (k : ℝ → ℝ) (xStar : ℝ) :
    canardExitRho (fun x ↦ k (1 - x)) (1 - xStar) = 1 - canardEntryRho k xStar := by
  rw [canardEntryRho_def, canardExitRho_def, one_sub_canardLowerBranch,
    canardUpperBranch_reflect, sub_self]

/-- Special-orbit map duality `\rho_\ast^{k_{\mathrm{ref}}}(\alpha) = 1 - \rho^\ast_k(\alpha)`. -/
theorem betaEntryMap_reflect (k : ℝ → ℝ) (xStar α : ℝ) :
    betaEntryMap (fun x ↦ k (1 - x)) (1 - xStar) α = 1 - alphaExitMap k xStar α := by
  rw [betaEntryMap_def, canardExitRho_reflect, sub_sub_cancel, alphaExitMap_def]
  simp only [sub_zero, sub_self]
  split_ifs
  · rw [one_sub_lowerCritRoot]
  · rw [one_sub_upperCritRoot]

/-- Parameter-space reflection `(\alpha, \beta) \mapsto (\beta, \alpha)` maps `\mathcal{G}_1` into
`\mathcal{G}_7` and `\mathcal{G}_2` into `\mathcal{G}_8` for the reflected bottleneck. -/
theorem paramRegion_reflect_G1_G2 {k : ℝ → ℝ} {xStar α β : ℝ} :
    ((α, β) ∈ regionG1 k xStar → (β, α) ∈ regionG7 (fun x ↦ k (1 - x)) (1 - xStar)) ∧
      ((α, β) ∈ regionG2 k xStar → (β, α) ∈ regionG8 (fun x ↦ k (1 - x)) (1 - xStar)) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [mem_regionG1_iff] at hp
    rw [mem_regionG7_iff]
    obtain ⟨hα₀, hαc, hβ_lo, hβ_hi⟩ := hp
    rw [betaEntryMap_reflect k xStar α, canardExitRho_reflect, sub_sub_cancel]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [mem_regionG2_iff] at hp
    rw [mem_regionG8_iff]
    obtain ⟨hα₀, hαc, hβ_lo, hβ₁⟩ := hp
    rw [betaEntryMap_reflect k xStar α, canardExitRho_reflect, sub_sub_cancel]
    exact ⟨hβ_lo, hβ₁, hα₀, hαc⟩

/-- Singular solution correspondence under reflection `(\xi, \rho) \mapsto (1 - \xi, 1 - \rho)`
between `(\alpha, \beta) \in \mathcal{G}_1 \cup \mathcal{G}_2` and
`(\beta, \alpha) \in \mathcal{G}_7 \cup \mathcal{G}_8`. -/
theorem singular_reflect_G1_G2 {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG1 k xStar ∪ regionG2 k xStar) :
    let kRef : ℝ → ℝ := fun x ↦ k (1 - x)
    let xRef : ℝ := 1 - xStar
    singularFlux kRef xRef β α = singularFlux k xStar α β ∧
      singularEntryRho kRef xRef β α = 1 - singularExitRho k xStar α β ∧
      singularExitRho kRef xRef β α = 1 - singularEntryRho k xStar α β ∧
      ∀ ξ ∈ Icc 0 1,
        singularSlowProfile kRef xRef β α ξ = 1 - singularSlowProfile k xStar α β (1 - ξ) := by
  rcases hp with h1 | h2
  · rw [mem_regionG1_iff] at h1
    have hα₀ : 0 < α := h1.1
    have hαc : α < canardEntryRho k xStar := h1.2.1
    have hβ_lo : alphaExitMap k xStar α < β := h1.2.2.1
    have hcase1 : α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β := ⟨hαc, hβ_lo⟩
    have hβ_pos : 0 < β := by linarith [(alphaExitMap_bounds hk hα₀ hαc).1]
    have hαc_ref : α < 1 - canardExitRho (fun x ↦ k (1 - x)) (1 - xStar) := by
      rw [canardExitRho_reflect, sub_sub_cancel]; exact hαc
    have hnot_lhs_ref : ¬ (β < canardEntryRho (fun x ↦ k (1 - x)) (1 - xStar) ∧
        alphaExitMap (fun x ↦ k (1 - x)) (1 - xStar) β < α) := by
      rintro ⟨hβ_lt, hα_gt⟩
      have hβ_lt' : β < 1 - canardExitRho k xStar := by
        rw [canardEntryRho_reflect] at hβ_lt; exact hβ_lt
      have h1 : α < 1 - betaEntryMap k xStar β :=
        (alpha_lt_one_sub_betaEntryMap_iff hk hα₀ hαc hβ_pos hβ_lt').mpr hβ_lo
      have h2 : alphaExitMap (fun x ↦ k (1 - x)) (1 - xStar) β = 1 - betaEntryMap k xStar β := by
        have h3 := betaEntryMap_reflect (fun x ↦ k (1 - x)) (1 - xStar) β
        simp only [sub_sub_cancel] at h3
        linarith
      linarith
    have hJ_orig : singularFlux k xStar α β = k 0 * (α * (1 - α)) := by
      rw [singularFlux_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h)]
    have hJ_ref : singularFlux (fun x ↦ k (1 - x)) (1 - xStar) β α = k 0 * (α * (1 - α)) := by
      rw [singularFlux_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h)]
      simp only [sub_self]
    refine ⟨hJ_ref.trans hJ_orig.symm, ?_, ?_, fun ξ _ ↦ ?_⟩
    · rw [singularEntryRho_def, singularExitRho_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h)]
      simp only [sub_zero, sub_self]
    · rw [singularExitRho_def, singularEntryRho_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h)]
    · rw [singularSlowProfile_def, singularSlowProfile_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h),
        hJ_ref, hJ_orig, one_sub_lowerCritRoot]
  · rw [mem_regionG2_iff] at h2
    have hα₀ : 0 < α := h2.1
    have hαc : α < canardEntryRho k xStar := h2.2.1
    have hβ_pos : 0 < β := by
      linarith [(alphaExitMap_bounds hk hα₀ hαc).2, half_lt_canardExitRho hk, h2.2.2.1]
    have hβ_lo : alphaExitMap k xStar α < β := by
      linarith [(alphaExitMap_bounds hk hα₀ hαc).2, half_lt_canardExitRho hk, h2.2.2.1]
    have hcase1 : α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β := ⟨hαc, hβ_lo⟩
    have hαc_ref : α < 1 - canardExitRho (fun x ↦ k (1 - x)) (1 - xStar) := by
      rw [canardExitRho_reflect, sub_sub_cancel]; exact hαc
    have hnot_lhs_ref : ¬ (β < canardEntryRho (fun x ↦ k (1 - x)) (1 - xStar) ∧
        alphaExitMap (fun x ↦ k (1 - x)) (1 - xStar) β < α) := by
      rintro ⟨hβ_lt, hα_gt⟩
      have hβ_lt' : β < 1 - canardExitRho k xStar := by
        rw [canardEntryRho_reflect] at hβ_lt; exact hβ_lt
      have h1 : α < 1 - betaEntryMap k xStar β :=
        (alpha_lt_one_sub_betaEntryMap_iff hk hα₀ hαc hβ_pos hβ_lt').mpr hβ_lo
      have h2' : alphaExitMap (fun x ↦ k (1 - x)) (1 - xStar) β = 1 - betaEntryMap k xStar β := by
        have h3 := betaEntryMap_reflect (fun x ↦ k (1 - x)) (1 - xStar) β
        simp only [sub_sub_cancel] at h3
        linarith
      linarith
    have hJ_orig : singularFlux k xStar α β = k 0 * (α * (1 - α)) := by
      rw [singularFlux_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h)]
    have hJ_ref : singularFlux (fun x ↦ k (1 - x)) (1 - xStar) β α = k 0 * (α * (1 - α)) := by
      rw [singularFlux_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h)]
      simp only [sub_self]
    refine ⟨hJ_ref.trans hJ_orig.symm, ?_, ?_, fun ξ _ ↦ ?_⟩
    · rw [singularEntryRho_def, singularExitRho_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h)]
      simp only [sub_zero, sub_self]
    · rw [singularExitRho_def, singularEntryRho_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h)]
    · rw [singularSlowProfile_def, singularSlowProfile_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs_ref),
        ite_eq_left_iff.mpr (fun h ↦ absurd hαc_ref h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h),
        hJ_ref, hJ_orig, one_sub_lowerCritRoot]

/-- Phase-space spatial–density reflection `(j, \xi, \rho) \mapsto (j, 1 - \xi, 1 - \rho)`. -/
@[expose] def phaseReflect (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, 1 - p.2.1, 1 - p.2.2)

theorem phaseReflect_def (p : ℝ × ℝ × ℝ) : phaseReflect p = (p.1, 1 - p.2.1, 1 - p.2.2) := rfl

@[simp, grind =] theorem phaseReflect_fst (p : ℝ × ℝ × ℝ) : (phaseReflect p).1 = p.1 := rfl
@[simp, grind =] theorem phaseReflect_snd_fst (p : ℝ × ℝ × ℝ) :
    (phaseReflect p).2.1 = 1 - p.2.1 := rfl
@[simp, grind =] theorem phaseReflect_snd_snd (p : ℝ × ℝ × ℝ) :
    (phaseReflect p).2.2 = 1 - p.2.2 := rfl

/-- `phaseReflect` is a surjective isometry on `(ℝ × ℝ × ℝ)`. -/
theorem isometry_phaseReflect : Isometry phaseReflect := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  simp only [phaseReflect_def, Prod.dist_eq, Real.dist_eq]
  congr 1
  congr 1
  · have h : (1 - p.2.1) - (1 - q.2.1) = -(p.2.1 - q.2.1) := by ring
    rw [h, abs_neg]
  · have h : (1 - p.2.2) - (1 - q.2.2) = -(p.2.2 - q.2.2) := by ring
    rw [h, abs_neg]

/-- Hausdorff distance between the perturbed BVP trajectory and the singular orbit trace is
preserved under spatial–density reflection `(j, \xi, \rho) \mapsto (j, 1 - \xi, 1 - \rho)`. -/
theorem hausdorffDist_phaseReflect_bvp_singular {k : ℝ → ℝ} {xStar α β ε : ℝ}
    (hk : IsBottleneck k xStar) (hε : 0 < ε)
    (hp : (α, β) ∈ regionG1 k xStar ∪ regionG2 k xStar) :
    let kRef : ℝ → ℝ := fun x ↦ k (1 - x)
    let xRef : ℝ := 1 - xStar
    Metric.hausdorffDist
      { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1,
        p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
      (singularOrbitTrace k (singularFlux k xStar α β)
        (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
        (singularSlowProfile k xStar α β)) =
    Metric.hausdorffDist
      { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1,
        p = (riccatiBVPFlux kRef β α ε / kRef x, x, riccatiBVPSol kRef β α ε x) }
      (singularOrbitTrace kRef (singularFlux kRef xRef β α)
        (singularEntryRho kRef xRef β α) (singularExitRho kRef xRef β α)
        (singularSlowProfile kRef xRef β α)) := by
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hα₀ : 0 < α := by
    rcases hp with h1 | h2
    · rw [mem_regionG1_iff] at h1; exact h1.1
    · rw [mem_regionG2_iff] at h2; exact h2.1
  have hβ₀ : 0 < β := by
    rcases hp with h1 | h2
    · rw [mem_regionG1_iff] at h1
      linarith [(alphaExitMap_bounds hk hα₀ h1.2.1).1, h1.2.2.1]
    · rw [mem_regionG2_iff] at h2
      linarith [(alphaExitMap_bounds hk hα₀ h2.2.1).2, half_lt_canardExitRho hk, h2.2.2.1]
  obtain ⟨hJ_ref, hρ_ref⟩ := riccatiBVP_reflect_eq hk_cont (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε
  obtain ⟨hJ0, hρ₀_ref, hρ₁_ref, hslow_ref⟩ := singular_reflect_G1_G2 hk hp
  set A : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ x ∈ Icc 0 1, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
  set B : Set (ℝ × ℝ × ℝ) :=
    singularOrbitTrace k (singularFlux k xStar α β)
      (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
      (singularSlowProfile k xStar α β)
  have hA_im : phaseReflect '' A =
      { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1,
        p = (riccatiBVPFlux (fun x ↦ k (1 - x)) β α ε / k (1 - x), x,
          riccatiBVPSol (fun x ↦ k (1 - x)) β α ε x) } := by
    ext p
    simp only [mem_image, A, mem_ofPred_eq, phaseReflect_def]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      rw [hJ_ref, hρ_ref (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
      simp only [sub_sub_cancel]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(riccatiBVPFlux k α β ε / k (1 - x), 1 - x, riccatiBVPSol k α β ε (1 - x)),
        ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩, ?_⟩
      rw [hJ_ref, hρ_ref x hx]
      simp only [sub_sub_cancel]
  have hB_im : phaseReflect '' B =
      singularOrbitTrace (fun x ↦ k (1 - x))
        (singularFlux (fun x ↦ k (1 - x)) (1 - xStar) β α)
        (singularEntryRho (fun x ↦ k (1 - x)) (1 - xStar) β α)
        (singularExitRho (fun x ↦ k (1 - x)) (1 - xStar) β α)
        (singularSlowProfile (fun x ↦ k (1 - x)) (1 - xStar) β α) := by
    ext p
    simp only [B, singularOrbitTrace_def, mem_image, mem_union, mem_ofPred_eq, phaseReflect_def]
    constructor
    · rintro ⟨q, (⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩) | ⟨t, ht, rfl⟩, rfl⟩
      · refine Or.inr ⟨1 - s, ?_, ?_⟩
        · rw [hρ₁_ref, hslow_ref 1 (right_mem_Icc.mpr zero_le_one), sub_self]
          rw [mem_uIcc] at hs ⊢
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rw [hJ0]; simp only [sub_zero, sub_self]
      · refine Or.inl (Or.inr ⟨1 - ξ, ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, ?_⟩)
        rw [hJ0, hslow_ref (1 - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩]
        simp only [sub_sub_cancel]
      · refine Or.inl (Or.inl ⟨1 - t, ?_, ?_⟩)
        · rw [hρ₀_ref, hslow_ref 0 (left_mem_Icc.mpr zero_le_one), sub_zero]
          rw [mem_uIcc] at ht ⊢
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rw [hJ0]; simp only [sub_zero, sub_self]
    · rintro ((⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩) | ⟨t, ht, rfl⟩)
      · refine ⟨(singularFlux k xStar α β / k 1, 1, 1 - s),
          Or.inr ⟨1 - s, ?_, rfl⟩, ?_⟩
        · rw [hρ₀_ref, hslow_ref 0 (left_mem_Icc.mpr zero_le_one), sub_zero] at hs
          rw [mem_uIcc] at hs ⊢
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rw [hJ0, sub_sub_cancel]; simp only [sub_zero, sub_self]
      · refine ⟨(singularFlux k xStar α β / k (1 - ξ), 1 - ξ,
            singularSlowProfile k xStar α β (1 - ξ)),
          Or.inl (Or.inr ⟨1 - ξ, ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, rfl⟩), ?_⟩
        rw [hJ0, hslow_ref ξ hξ]; simp only [sub_sub_cancel]
      · refine ⟨(singularFlux k xStar α β / k 0, 0, 1 - t),
          Or.inl (Or.inl ⟨1 - t, ?_, rfl⟩), ?_⟩
        · rw [hρ₁_ref, hslow_ref 1 (right_mem_Icc.mpr zero_le_one), sub_self] at ht
          rw [mem_uIcc] at ht ⊢
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rw [hJ0, sub_sub_cancel]; simp only [sub_zero, sub_self]
  dsimp only
  rw [← hA_im, ← hB_im]
  exact (Metric.hausdorffDist_image isometry_phaseReflect).symm

end Papers.arxiv_2211_16652
