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

public import Papers.arxiv_2211_16652.BoundaryManifolds

/-!
# Singular Solutions (`Proposition 1`), Degenerate Continua (`Remark 8`), and Section 3 Flux

Formalizes the classification of singular orbits, bottleneck width
scaling, degenerate continua along bifurcation curves,
and the Section 3 (`Remark 9`) singular flux saturation formula of Annalisa Iuorio, Gaspard
Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram, *Canards in a bottleneck*
(`arXiv:2211.16652v1`).

## Main declarations

- **Singular profiles & `Proposition 1`**: `singularFlux`,
  `singularEntryRho`, `singularExitRho`, `singularSlowProfile`, `singularOrbitTrace`,
  `IsSingularOrbitOfType`, `prop_singsol_exists_unique`.
- **Neck scaling (`Remark 7`) & degenerate continua (`Remark 8`)**: `singularFlux_strictMono_neck`,
  `degenerate_curves_continuum_singular_solutions`.
- **Section 3 (`Remark 9`) singular flux formula**: `unitWidthSingularFlux`,
  `singularFlux_unit_endpoints`.

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`):
  - Section 2 (`\label{prop:singsol}`, `\eqref{eq:rho1_case1}`, `\eqref{eq:rho01_case2}`,
    `\eqref{eq:rho0_case3}`).
  - Section 3 (`\label{sec:numerics}`, Remark 9, lines 1306–1317).

## Formalization notes

- In `arXiv:2211.16652v1`, Section 2 `Remark 6` (`\label{rem:oldpap}`, line 971) writes
  `\mathcal{C}_0^r` twice (`\mathcal{C}_0^r` in the case of type 7, 8) instead of
  `\mathcal{C}_0^a` for types 7 and 8; and Section 3 (`Remark 9`, line 1316) writes
  `\mathrm{J}_k(\alpha, \beta) = \min\{\mathrm{J}_1(\alpha, \beta), \min_\xi k(\xi)\}`, omitting
  the factor `\frac{1}{4}` present in line 1313 (`\frac{1}{4} \min_\xi k(\xi)`), which is
  recorded in `singularFlux_unit_endpoints`.
-/

@[expose] public section

namespace Papers.arxiv_2211_16652

open Metric Real Set
open scoped Topology

/-! ## 1. Singular Orbits and Proposition 1 -/

/-- Exact singular conserved flux `J_0(\alpha, \beta)` across the 8 open parameter regions. -/
noncomputable def singularFlux (k : ℝ → ℝ) (xStar α β : ℝ) : ℝ :=
  if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then k 0 * (α * (1 - α))
  else if β < 1 - canardExitRho k xStar then k 1 * (β * (1 - β))
  else k xStar / 4

theorem singularFlux_def (k : ℝ → ℝ) (xStar α β : ℝ) :
    singularFlux k xStar α β =
      if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then k 0 * (α * (1 - α))
      else if β < 1 - canardExitRho k xStar then k 1 * (β * (1 - β))
      else k xStar / 4 := rfl

/-- Exact singular entrance density `\rho_0(\alpha, \beta)`
(`\eqref{eq:rho1_case1}`–`\eqref{eq:rho0_case3}`). -/
noncomputable def singularEntryRho (k : ℝ → ℝ) (xStar α β : ℝ) : ℝ :=
  if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then α
  else if β < 1 - canardExitRho k xStar then 1 - β * (1 - β) * k 1 / (α * k 0)
  else 1 - k xStar / (4 * α * k 0)

theorem singularEntryRho_def (k : ℝ → ℝ) (xStar α β : ℝ) :
    singularEntryRho k xStar α β =
      if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then α
      else if β < 1 - canardExitRho k xStar then 1 - β * (1 - β) * k 1 / (α * k 0)
      else 1 - k xStar / (4 * α * k 0) := rfl

/-- Exact singular exit density `\rho_1(\alpha, \beta)`
(`\eqref{eq:rho1_case1}`–`\eqref{eq:rho0_case3}`). -/
noncomputable def singularExitRho (k : ℝ → ℝ) (xStar α β : ℝ) : ℝ :=
  if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then α * (1 - α) * k 0 / (β * k 1)
  else if β < 1 - canardExitRho k xStar then 1 - β
  else k xStar / (4 * β * k 1)

theorem singularExitRho_def (k : ℝ → ℝ) (xStar α β : ℝ) :
    singularExitRho k xStar α β =
      if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then α * (1 - α) * k 0 / (β * k 1)
      else if β < 1 - canardExitRho k xStar then 1 - β
      else k xStar / (4 * β * k 1) := rfl

/-- Exact singular slow density curve `\rho_{\mathrm{slow}}(\xi)` on `[0, 1]` across all 8
regions. -/
noncomputable def singularSlowProfile (k : ℝ → ℝ) (xStar α β ξ : ℝ) : ℝ :=
  if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then
    lowerCritRoot (singularFlux k xStar α β / k ξ)
  else if β < 1 - canardExitRho k xStar then
    upperCritRoot (singularFlux k xStar α β / k ξ)
  else canardOrbit k xStar ξ

theorem singularSlowProfile_def (k : ℝ → ℝ) (xStar α β ξ : ℝ) :
    singularSlowProfile k xStar α β ξ =
      if α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β then
        lowerCritRoot (singularFlux k xStar α β / k ξ)
      else if β < 1 - canardExitRho k xStar then
        upperCritRoot (singularFlux k xStar α β / k ξ)
      else canardOrbit k xStar ξ := rfl

/-- Phase-space concatenation `\Gamma` of a singular orbit in `(j, \xi, \rho)`-space:
left boundary layer at `\xi = 0`, slow trajectory on `\mathcal{C}_0`, and right boundary layer
at `\xi = 1`. -/
def singularOrbitTrace (k : ℝ → ℝ) (J₀ ρ₀ ρ₁ : ℝ) (ρSlow : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
    { p | ∃ ξ ∈ Icc 0 1, p = (J₀ / k ξ, ξ, ρSlow ξ) } ∪
    { p | ∃ t ∈ uIcc (ρSlow 1) ρ₁, p = (J₀ / k 1, 1, t) }

theorem singularOrbitTrace_def (k : ℝ → ℝ) (J₀ ρ₀ ρ₁ : ℝ) (ρSlow : ℝ → ℝ) :
    singularOrbitTrace k J₀ ρ₀ ρ₁ ρSlow =
      { p | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
        { p | ∃ ξ ∈ Icc 0 1, p = (J₀ / k ξ, ξ, ρSlow ξ) } ∪
        { p | ∃ t ∈ uIcc (ρSlow 1) ρ₁, p = (J₀ / k 1, 1, t) } := rfl

/-- Predicate characterizing a singular orbit of type `i \in \{0, \dots, 7\}` (types 1–8) for
`\eqref{eq:reduced equation}`: entrance point `p_0 = (\alpha(1 - \rho_0), 0, \rho_0) \in
\mathcal{L}`, exit point `p_1 = (\beta \rho_1, 1, \rho_1) \in \mathcal{R}`, conserved flux
`J_0 = k(0)\alpha(1 - \rho_0) = k(1)\beta \rho_1 \in (0, k(x^\ast)/4]`, slow profile
`\rho_{\mathrm{slow}}` on `\mathcal{C}_0` with
`k(\xi)\rho_{\mathrm{slow}}(\xi)(1 - \rho_{\mathrm{slow}}(\xi)) = J_0`, and exact layer/canard
orientation for type `i`. -/
def IsSingularOrbitOfType (k : ℝ → ℝ) (xStar α β : ℝ) (i : Fin 8)
    (J₀ ρ₀ ρ₁ : ℝ) (ρSlow : ℝ → ℝ) : Prop :=
  ρ₀ ∈ Icc (leftBoundaryThreshold α) 1 ∧
    ρ₁ ∈ Icc 0 (rightBoundaryThreshold β) ∧
    0 < J₀ ∧ J₀ ≤ k xStar / 4 ∧
    k 0 * (α * (1 - ρ₀)) = J₀ ∧
    k 1 * (β * ρ₁) = J₀ ∧
    (∀ ξ ∈ Icc 0 1, k ξ * (ρSlow ξ * (1 - ρSlow ξ)) = J₀) ∧
    match i with
    | 0 => ρ₀ = ρSlow 0 ∧ (∀ ξ ∈ Icc 0 1, ρSlow ξ < 1 / 2) ∧ ρSlow 1 < ρ₁
    | 1 => ρ₀ = ρSlow 0 ∧ (∀ ξ ∈ Icc 0 1, ρSlow ξ < 1 / 2) ∧ ρ₁ < ρSlow 1
    | 2 => ρ₀ < ρSlow 0 ∧ J₀ = k xStar / 4 ∧ ρSlow = canardOrbit k xStar ∧ ρSlow 1 < ρ₁
    | 3 => ρ₀ < ρSlow 0 ∧ J₀ = k xStar / 4 ∧ ρSlow = canardOrbit k xStar ∧ ρ₁ < ρSlow 1
    | 4 => ρSlow 0 < ρ₀ ∧ J₀ = k xStar / 4 ∧ ρSlow = canardOrbit k xStar ∧ ρSlow 1 < ρ₁
    | 5 => ρSlow 0 < ρ₀ ∧ J₀ = k xStar / 4 ∧ ρSlow = canardOrbit k xStar ∧ ρ₁ < ρSlow 1
    | 6 => ρ₀ < ρSlow 0 ∧ (∀ ξ ∈ Icc 0 1, 1 / 2 < ρSlow ξ) ∧ ρ₁ = ρSlow 1
    | 7 => ρSlow 0 < ρ₀ ∧ (∀ ξ ∈ Icc 0 1, 1 / 2 < ρSlow ξ) ∧ ρ₁ = ρSlow 1

private lemma bottleneck_endpoint_setup {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    (0 : ℝ) ∈ Icc 0 1 ∧ (1 : ℝ) ∈ Icc 0 1 ∧ 0 < k 0 ∧ 0 < k 1 ∧
      canardEntryRho k xStar < 1 / 2 ∧ 1 / 2 < canardExitRho k xStar :=
  ⟨left_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr zero_le_one,
    hk.pos (left_mem_Icc.mpr zero_le_one), hk.pos (right_mem_Icc.mpr zero_le_one),
    canardEntryRho_lt_half hk, half_lt_canardExitRho hk⟩

private lemma eq_alpha_of_left_branch {k : ℝ → ℝ} {α J₀ ρ₀ : ℝ} {ρSlow : ℝ → ℝ}
    (hk0 : 0 < k 0) (hbc0 : k 0 * (α * (1 - ρ₀)) = J₀)
    (hslow0 : k 0 * (ρSlow 0 * (1 - ρSlow 0)) = J₀)
    (h0_eq : ρ₀ = ρSlow 0) (hlt0 : ρSlow 0 < 1 / 2) : ρ₀ = α := by
  have hq0 : ρ₀ * (1 - ρ₀) = J₀ / k 0 := by
    rw [← h0_eq] at hslow0; field_simp [hk0.ne'] at hslow0 ⊢; linarith
  have h1 : α * (1 - ρ₀) = ρ₀ * (1 - ρ₀) :=
    mul_left_cancel₀ hk0.ne' (by rw [hbc0]; field_simp [hk0.ne'] at hq0 ⊢; linarith)
  rcases mul_eq_zero.mp (show (α - ρ₀) * (1 - ρ₀) = 0 by linarith) with hdiff | h1m
  · linarith
  · exfalso; linarith [hlt0, h0_eq]

private lemma not_left_branch_of_gt_entry {k : ℝ → ℝ} {xStar α J₀ ρ₀ : ℝ} {ρSlow : ℝ → ℝ}
    (hk : IsBottleneck k xStar) (hα_gt : canardEntryRho k xStar < α)
    (hJ₀_le : J₀ ≤ k xStar / 4) (hbc0 : k 0 * (α * (1 - ρ₀)) = J₀)
    (hslow0 : k 0 * (ρSlow 0 * (1 - ρSlow 0)) = J₀)
    (h0_eq : ρ₀ = ρSlow 0) (hlt0 : ρSlow 0 < 1 / 2) : False := by
  have hk0 : 0 < k 0 := hk.pos (left_mem_Icc.mpr zero_le_one)
  have hρ₀_is_α : ρ₀ = α := eq_alpha_of_left_branch hk0 hbc0 hslow0 h0_eq hlt0
  have hα_half : α < 1 / 2 := hρ₀_is_α ▸ (h0_eq ▸ hlt0)
  have hq : canardEntryRho k xStar * (1 - canardEntryRho k xStar) < α * (1 - α) := by
    have hfac : α * (1 - α) - canardEntryRho k xStar * (1 - canardEntryRho k xStar) =
        (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) := by ring
    have hpos : 0 < (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) :=
      mul_pos (sub_pos.mpr hα_gt) (by linarith [canardEntryRho_lt_half hk])
    linarith
  have hJ_gt : k xStar / 4 < J₀ := by
    calc k xStar / 4 = k 0 * (k xStar / (4 * k 0)) := by field_simp [hk0.ne']
      _ = k 0 * (canardEntryRho k xStar * (1 - canardEntryRho k xStar)) := by
          rw [canardEntryRho_mul_one_sub hk]
      _ < k 0 * (α * (1 - α)) := mul_lt_mul_of_pos_left hq hk0
      _ = J₀ := by rw [← hbc0, hρ₀_is_α]
  linarith

private lemma not_right_branch_of_gt_exit {k : ℝ → ℝ} {xStar β J₀ ρ₁ : ℝ} {ρSlow : ℝ → ℝ}
    (hk : IsBottleneck k xStar) (hβ_gt : 1 - canardExitRho k xStar < β)
    (hJ₀_le : J₀ ≤ k xStar / 4) (hbc1 : k 1 * (β * ρ₁) = J₀)
    (hslow1 : k 1 * (ρSlow 1 * (1 - ρSlow 1)) = J₀)
    (h1_eq : ρ₁ = ρSlow 1) (hgt1 : 1 / 2 < ρSlow 1) : False := by
  have hk1 : 0 < k 1 := hk.pos (right_mem_Icc.mpr zero_le_one)
  have hq1 : ρ₁ * (1 - ρ₁) = J₀ / k 1 := by
    rw [← h1_eq] at hslow1; field_simp [hk1.ne'] at hslow1 ⊢; linarith
  have hρ₁_is : ρ₁ = 1 - β := by
    have h1 : β * ρ₁ = ρ₁ * (1 - ρ₁) :=
      mul_left_cancel₀ hk1.ne' (by rw [hbc1]; field_simp [hk1.ne'] at hq1 ⊢; linarith)
    rcases mul_eq_zero.mp (show ρ₁ * (β - (1 - ρ₁)) = 0 by linarith) with h0r | hdiff
    · exfalso; linarith [hgt1, h1_eq]
    · linarith
  have hβ_half : β < 1 / 2 := by linarith [hgt1, h1_eq, hρ₁_is]
  have hq : canardExitRho k xStar * (1 - canardExitRho k xStar) < β * (1 - β) := by
    have hfac : β * (1 - β) - canardExitRho k xStar * (1 - canardExitRho k xStar) =
        (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) := by ring
    have hpos : 0 < (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) :=
      mul_pos (sub_pos.mpr hβ_gt) (by linarith [half_lt_canardExitRho hk])
    linarith
  have hJ_gt : k xStar / 4 < J₀ := by
    calc k xStar / 4 = k 1 * (k xStar / (4 * k 1)) := by field_simp [hk1.ne']
      _ = k 1 * (canardExitRho k xStar * (1 - canardExitRho k xStar)) := by
          rw [canardExitRho_mul_one_sub hk]
      _ < k 1 * (β * (1 - β)) := mul_lt_mul_of_pos_left hq hk1
      _ = J₀ := by rw [← hbc1, hρ₁_is]
  linarith

private lemma prop_singsol_type2 {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG2 k xStar) :
    IsSingularOrbitOfType k xStar α β 1
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) ∧
    (∀ j : Fin 8, ∀ J₀ ρ₀ ρ₁ ρSlow,
      IsSingularOrbitOfType k xStar α β j J₀ ρ₀ ρ₁ ρSlow →
        j = 1 ∧ J₀ = singularFlux k xStar α β ∧
        ρ₀ = singularEntryRho k xStar α β ∧ ρ₁ = singularExitRho k xStar α β ∧
        EqOn ρSlow (singularSlowProfile k xStar α β) (Icc 0 1)) := by
  obtain ⟨h0_mem, h1_mem, hk0, hk1, hrc0_lt, hrc1_gt⟩ := bottleneck_endpoint_setup hk
  rw [mem_regionG2_iff] at hp
  obtain ⟨hα₀, hαc, hβ_lo, hβ₁⟩ := hp
  have hα₁ : α < 1 := by linarith
  have hα_half : α ≤ 1 / 2 := (hαc.trans hrc0_lt).le
  have hbnd := alphaExitMap_bounds hk hα₀ hαc
  have hβ_gt_half : 1 / 2 < β := by linarith [hbnd.2]
  have hβ₀ : 0 < β := by linarith
  have hcase1 : α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β :=
    ⟨hαc, by linarith [hbnd.2]⟩
  have hthr_α : leftBoundaryThreshold α = α := by
    rw [leftBoundaryThreshold_def]; split_ifs; rfl
  have hthr_β : rightBoundaryThreshold β = 1 / (4 * β) := by
    rw [rightBoundaryThreshold_def]; split_ifs with hle
    · exact absurd hβ_gt_half (not_lt.mpr hle)
    · rfl
  have hJ : singularFlux k xStar α β = k 0 * (α * (1 - α)) := by
    rw [singularFlux]; split_ifs; rfl
  have hρ₀_eq : singularEntryRho k xStar α β = α := by
    rw [singularEntryRho]; split_ifs; rfl
  have hρ₁_eq : singularExitRho k xStar α β = α * (1 - α) * k 0 / (β * k 1) := by
    rw [singularExitRho]; split_ifs; rfl
  have hslow_eq : singularSlowProfile k xStar α β =
      fun ξ ↦ lowerCritRoot ((k 0 * (α * (1 - α))) / k ξ) := by
    ext ξ; rw [singularSlowProfile]; split_ifs; rw [hJ]
  have houter := reducedflow_outer_continuation hk ⟨hα₀.le, hαc⟩
  have hJ_lt : k 0 * (α * (1 - α)) < k xStar / 4 := houter.1
  have hslow_1 : lowerCritRoot ((k 0 * (α * (1 - α))) / k 1) = alphaExitMap k xStar α := by
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
    congr 1; field_simp [hk1.ne']
  have hρ₁_lt : α * (1 - α) * k 0 / (β * k 1) < alphaExitMap k xStar α := by
    have hq_le : α * (1 - α) * (k 0 / k 1) ≤ 1 / 4 := by
      have h2 : k 0 * (α * (1 - α)) / k 1 ≤ 1 / 4 := by
        have := div_le_div_of_nonneg_right hJ_lt.le hk1.le
        have hk_le : k xStar / 4 / k 1 ≤ 1 / 4 := by
          rw [div_le_iff₀ hk1]; linarith [hk.le h1_mem]
        linarith
      linarith [show α * (1 - α) * (k 0 / k 1) = k 0 * (α * (1 - α)) / k 1 by ring]
    have hprod : alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
        α * (1 - α) * (k 0 / k 1) := by
      rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
      exact lowerCritRoot_mul_one_sub hq_le
    have hfac : alphaExitMap k xStar α - α * (1 - α) * k 0 / (β * k 1) =
        alphaExitMap k xStar α * (β - (1 - alphaExitMap k xStar α)) / β := by
      field_simp [hβ₀.ne', hk1.ne'] at hprod ⊢; linarith
    have hpos : 0 < alphaExitMap k xStar α * (β - (1 - alphaExitMap k xStar α)) / β :=
      div_pos (mul_pos hbnd.1 (sub_pos.mpr hβ_lo)) hβ₀
    linarith
  have hρ₁_mem : α * (1 - α) * k 0 / (β * k 1) ∈ Icc 0 (rightBoundaryThreshold β) := by
    refine ⟨by positivity, ?_⟩
    rw [hthr_β]
    have h2 : k 0 * (α * (1 - α)) ≤ 1 / 4 * k 1 := by linarith [hk.le h1_mem]
    calc α * (1 - α) * k 0 / (β * k 1)
      _ = (k 0 * (α * (1 - α))) / (β * k 1) := by ring
      _ ≤ (1 / 4 * k 1) / (β * k 1) := div_le_div_of_nonneg_right h2 (by positivity)
      _ = 1 / (4 * β) := by field_simp [hβ₀.ne', hk1.ne']
  refine ⟨?_, ?_⟩
  · dsimp only [IsSingularOrbitOfType]
    rw [hJ, hρ₀_eq, hρ₁_eq, hslow_eq, hthr_α]
    refine ⟨⟨le_rfl, hα₁.le⟩, hρ₁_mem, by positivity, hJ_lt.le, rfl,
      by field_simp [hβ₀.ne', hk1.ne'], fun ξ hξ ↦ ?_, houter.2.2.1.symm, fun ξ hξ ↦ ?_,
      by dsimp only; rw [hslow_1]; exact hρ₁_lt⟩
    · have hle4 : k 0 * (α * (1 - α)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      rw [lowerCritRoot_mul_one_sub hle4, mul_div_cancel₀ _ (hk.pos hξ).ne']
    · have hlt4 : k 0 * (α * (1 - α)) / k ξ < 1 / 4 := by
        rw [div_lt_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      exact lowerCritRoot_lt_half hlt4
  · intro j J₀ ρ₀ ρ₁ ρSlow horb
    obtain ⟨hρ₀_Icc, _, _, hJ₀_le, hbc0, hbc1, hslow_ode, htype⟩ := horb
    have hJ₀_lt_crit : J₀ < k xStar / 4 := by
      have hs_ge : α ≤ ρ₀ := hthr_α ▸ hρ₀_Icc.1
      have hq : α * (1 - ρ₀) ≤ α * (1 - α) := by nlinarith
      calc J₀ = k 0 * (α * (1 - ρ₀)) := hbc0.symm
        _ ≤ k 0 * (α * (1 - α)) := mul_le_mul_of_nonneg_left hq hk0.le
        _ < k xStar / 4 := hJ_lt
    fin_cases j <;> dsimp only at htype
    · obtain ⟨h0_eq, hlt_half, h1_gt⟩ := htype
      have hρ₀_is_α : ρ₀ = α :=
        eq_alpha_of_left_branch hk0 hbc0 (hslow_ode 0 h0_mem) h0_eq (hlt_half 0 h0_mem)
      have hJ₀_is : J₀ = k 0 * (α * (1 - α)) := by rw [← hbc0, hρ₀_is_α]
      have hρ₁_is : ρ₁ = α * (1 - α) * k 0 / (β * k 1) := by
        field_simp [hβ₀.ne', hk1.ne'] at hbc1 ⊢; linarith [hJ₀_is]
      have hq1 : ρSlow 1 * (1 - ρSlow 1) = k 0 * (α * (1 - α)) / k 1 := by
        have := hslow_ode 1 h1_mem; rw [hJ₀_is] at this; field_simp [hk1.ne'] at this ⊢; linarith
      have hle4 : k 0 * (α * (1 - α)) / k 1 ≤ 1 / 4 := by
        rw [div_le_iff₀ hk1]; linarith [hk.le h1_mem]
      have hS1 : ρSlow 1 = alphaExitMap k xStar α := by
        rcases (quad_eq_iff_critRoot hle4).mp hq1 with hlo | hhi
        · rw [hlo, hslow_1]
        · exfalso; linarith [hlt_half 1 h1_mem, half_le_upperCritRoot (k 0 * (α * (1 - α)) / k 1)]
      linarith
    · obtain ⟨h0_eq, hlt_half, _⟩ := htype
      have hρ₀_is_α : ρ₀ = α :=
        eq_alpha_of_left_branch hk0 hbc0 (hslow_ode 0 h0_mem) h0_eq (hlt_half 0 h0_mem)
      have hJ₀_is : J₀ = singularFlux k xStar α β := by rw [hJ, ← hbc0, hρ₀_is_α]
      have hρ₁_is : ρ₁ = singularExitRho k xStar α β := by
        rw [hρ₁_eq]; field_simp [hβ₀.ne', hk1.ne'] at hbc1 ⊢; linarith [hbc0, hρ₀_is_α]
      refine ⟨rfl, hJ₀_is, hρ₀_is_α.trans hρ₀_eq.symm, hρ₁_is, fun ξ hξ ↦ ?_⟩
      rw [hslow_eq]; dsimp
      have hqξ : ρSlow ξ * (1 - ρSlow ξ) = k 0 * (α * (1 - α)) / k ξ := by
        have := hslow_ode ξ hξ; rw [hJ₀_is, hJ] at this
        field_simp [(hk.pos hξ).ne'] at this ⊢; linarith
      have hle4 : k 0 * (α * (1 - α)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      rcases (quad_eq_iff_critRoot hle4).mp hqξ with hlo | hhi
      · exact hlo
      · exfalso; linarith [hlt_half ξ hξ, half_le_upperCritRoot (k 0 * (α * (1 - α)) / k ξ)]
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exfalso; exact not_right_branch_of_gt_exit hk (by linarith [hbnd.2])
        hJ₀_le hbc1 (hslow_ode 1 h1_mem) htype.2.2 (htype.2.1 1 h1_mem)
    · exfalso; exact not_right_branch_of_gt_exit hk (by linarith [hbnd.2])
        hJ₀_le hbc1 (hslow_ode 1 h1_mem) htype.2.2 (htype.2.1 1 h1_mem)

private lemma prop_singsol_canard_case {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (i : Fin 8) (hi2 : 2 ≤ i.val) (hi5 : i.val ≤ 5) (hp : (α, β) ∈ paramRegion k xStar i) :
    IsSingularOrbitOfType k xStar α β i
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) ∧
    (∀ j : Fin 8, ∀ J₀ ρ₀ ρ₁ ρSlow,
      IsSingularOrbitOfType k xStar α β j J₀ ρ₀ ρ₁ ρSlow →
        j = i ∧ J₀ = singularFlux k xStar α β ∧
        ρ₀ = singularEntryRho k xStar α β ∧ ρ₁ = singularExitRho k xStar α β ∧
        EqOn ρSlow (singularSlowProfile k xStar α β) (Icc 0 1)) := by
  obtain ⟨h0_mem, h1_mem, hk0, hk1, hrc0_lt, hrc1_gt⟩ := bottleneck_endpoint_setup hk
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hrc0_pos : 0 < canardEntryRho k xStar := canardEntryRho_pos hk
  have hrc1_lt : canardExitRho k xStar < 1 := canardExitRho_lt_one hk
  have ⟨hα_mem, hβ_mem⟩ := paramRegion_subset_unitSquare hk i hp
  have hα₀ : 0 < α := hα_mem.1
  have hβ₀ : 0 < β := hβ_mem.1
  have hα_gt : canardEntryRho k xStar < α := by
    have hval : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases hval with h2 | h3 | h4 | h5
    · have hi : i = 2 := Fin.ext h2
      rw [hi, paramRegion_two, mem_regionG3_iff] at hp; exact hp.1
    · have hi : i = 3 := Fin.ext h3
      rw [hi, paramRegion_three, mem_regionG4_iff] at hp; exact hp.1
    · have hi : i = 4 := Fin.ext h4
      rw [hi, paramRegion_four, mem_regionG5_iff] at hp; linarith [hp.1]
    · have hi : i = 5 := Fin.ext h5
      rw [hi, paramRegion_five, mem_regionG6_iff] at hp; linarith [hp.1]
  have hβ_gt : 1 - canardExitRho k xStar < β := by
    have hval : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases hval with h2 | h3 | h4 | h5
    · have hi : i = 2 := Fin.ext h2
      rw [hi, paramRegion_two, mem_regionG3_iff] at hp; exact hp.2.2.1
    · have hi : i = 3 := Fin.ext h3
      rw [hi, paramRegion_three, mem_regionG4_iff] at hp; linarith [hp.2.2.1]
    · have hi : i = 4 := Fin.ext h4
      rw [hi, paramRegion_four, mem_regionG5_iff] at hp; exact hp.2.2.1
    · have hi : i = 5 := Fin.ext h5
      rw [hi, paramRegion_five, mem_regionG6_iff] at hp; linarith [hp.2.2.1]
  have hJ : singularFlux k xStar α β = k xStar / 4 := by
    rw [singularFlux]; split_ifs with h1' h2'
    · exact absurd h1'.1 (not_lt.mpr hα_gt.le)
    · exact absurd h2' (not_lt.mpr hβ_gt.le)
    · rfl
  have hρ₀_eq : singularEntryRho k xStar α β = 1 - k xStar / (4 * α * k 0) := by
    rw [singularEntryRho]; split_ifs with h1' h2'
    · exact absurd h1'.1 (not_lt.mpr hα_gt.le)
    · exact absurd h2' (not_lt.mpr hβ_gt.le)
    · rfl
  have hρ₁_eq : singularExitRho k xStar α β = k xStar / (4 * β * k 1) := by
    rw [singularExitRho]; split_ifs with h1' h2'
    · exact absurd h1'.1 (not_lt.mpr hα_gt.le)
    · exact absurd h2' (not_lt.mpr hβ_gt.le)
    · rfl
  have hslow_eq : singularSlowProfile k xStar α β = canardOrbit k xStar := by
    ext ξ; rw [singularSlowProfile]; split_ifs with h1' h2'
    · exact absurd h1'.1 (not_lt.mpr hα_gt.le)
    · exact absurd h2' (not_lt.mpr hβ_gt.le)
    · rfl
  have hρ₀_mem : 1 - k xStar / (4 * α * k 0) ∈ Icc (leftBoundaryThreshold α) 1 := by
    refine ⟨?_, by linarith [div_pos hkx (show 0 < 4 * α * k 0 by positivity)]⟩
    rw [leftBoundaryThreshold_def]
    split_ifs with hle
    · have hq : canardEntryRho k xStar * (1 - canardEntryRho k xStar) ≤ α * (1 - α) := by
        have hfac : α * (1 - α) - canardEntryRho k xStar * (1 - canardEntryRho k xStar) =
            (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) := by ring
        have hnn : 0 ≤ (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) :=
          mul_nonneg (sub_nonneg.mpr hα_gt.le) (by linarith)
        linarith
      have h1 : k xStar / (4 * k 0) ≤ α * (1 - α) := canardEntryRho_mul_one_sub hk ▸ hq
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,
        div_le_iff₀ (show 0 < 4 * α * k 0 by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * k 0 by positivity)
      have h3 : 4 * k 0 * (k xStar / (4 * k 0)) = k xStar := by field_simp [hk0.ne']
      linarith
    · have heq : k xStar / (4 * α * k 0) = (k xStar / k 0) / (4 * α) := by ring
      rw [heq]
      linarith [div_le_div_of_nonneg_right ((div_le_one hk0).mpr hk.lt_zero.le)
        (show 0 ≤ 4 * α by positivity)]
  have hρ₁_mem : k xStar / (4 * β * k 1) ∈ Icc 0 (rightBoundaryThreshold β) := by
    refine ⟨by positivity, ?_⟩
    rw [rightBoundaryThreshold_def]
    split_ifs with hle
    · have hq : canardExitRho k xStar * (1 - canardExitRho k xStar) ≤ β * (1 - β) := by
        have hfac : β * (1 - β) - canardExitRho k xStar * (1 - canardExitRho k xStar) =
            (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) := by ring
        have hnn : 0 ≤ (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) :=
          mul_nonneg (sub_nonneg.mpr hβ_gt.le) (by linarith)
        linarith
      have h1 : k xStar / (4 * k 1) ≤ β * (1 - β) := canardExitRho_mul_one_sub hk ▸ hq
      rw [div_le_iff₀ (show 0 < 4 * β * k 1 by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * k 1 by positivity)
      have h3 : 4 * k 1 * (k xStar / (4 * k 1)) = k xStar := by field_simp [hk1.ne']
      linarith
    · have heq : k xStar / (4 * β * k 1) = (k xStar / k 1) / (4 * β) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right ((div_le_one hk1).mpr hk.lt_one.le)
        (show 0 ≤ 4 * β by positivity)
  have hSc_end := canardOrbit_endpoints hk
  have hα_ord : (α < 1 - canardEntryRho k xStar →
      1 - k xStar / (4 * α * k 0) < canardOrbit k xStar 0) ∧
      (1 - canardEntryRho k xStar < α →
      canardOrbit k xStar 0 < 1 - k xStar / (4 * α * k 0)) := by
    rw [hSc_end.1]
    have hprod : (1 - canardEntryRho k xStar) * canardEntryRho k xStar = k xStar / (4 * k 0) := by
      linarith [canardEntryRho_mul_one_sub hk]
    have hid : (1 - canardEntryRho k xStar) - (1 - k xStar / (4 * α * k 0)) =
        canardEntryRho k xStar * ((1 - canardEntryRho k xStar) - α) / α := by
      field_simp [hα₀.ne', hk0.ne'] at hprod ⊢
      linear_combination -hprod
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hpos : 0 < canardEntryRho k xStar * ((1 - canardEntryRho k xStar) - α) / α :=
        div_pos (mul_pos hrc0_pos (sub_pos.mpr hlt)) hα₀
      linarith
    · have hneg : canardEntryRho k xStar * ((1 - canardEntryRho k xStar) - α) / α < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hrc0_pos (sub_neg.mpr hgt)) hα₀
      linarith
  have hβ_ord : (β < canardExitRho k xStar →
      canardOrbit k xStar 1 < k xStar / (4 * β * k 1)) ∧
      (canardExitRho k xStar < β →
      k xStar / (4 * β * k 1) < canardOrbit k xStar 1) := by
    rw [hSc_end.2.1]
    have hprod : (1 - canardExitRho k xStar) * canardExitRho k xStar = k xStar / (4 * k 1) := by
      linarith [canardExitRho_mul_one_sub hk]
    have hid : k xStar / (4 * β * k 1) - (1 - canardExitRho k xStar) =
        (1 - canardExitRho k xStar) * (canardExitRho k xStar - β) / β := by
      field_simp [hβ₀.ne', hk1.ne'] at hprod ⊢; ring_nf at hprod ⊢; nlinarith
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hpos : 0 < (1 - canardExitRho k xStar) * (canardExitRho k xStar - β) / β :=
        div_pos (mul_pos (by linarith) (sub_pos.mpr hlt)) hβ₀
      linarith
    · have hneg : (1 - canardExitRho k xStar) * (canardExitRho k xStar - β) / β < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hgt)) hβ₀
      linarith
  have hex : IsSingularOrbitOfType k xStar α β i
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) := by
    rw [hJ, hρ₀_eq, hρ₁_eq, hslow_eq]
    refine ⟨hρ₀_mem, hρ₁_mem, by positivity, le_rfl,
      by field_simp [hα₀.ne', hk0.ne']; ring,
      by field_simp [hβ₀.ne', hk1.ne'],
      fun ξ hξ ↦ canardOrbit_hamiltonian hk hξ, ?_⟩
    have hval : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases hval with h2 | h3 | h4 | h5
    · have hi : i = 2 := Fin.ext h2
      rw [hi, paramRegion_two, mem_regionG3_iff] at hp
      rw [hi]; exact ⟨hα_ord.1 hp.2.1, rfl, rfl, hβ_ord.1 hp.2.2.2⟩
    · have hi : i = 3 := Fin.ext h3
      rw [hi, paramRegion_three, mem_regionG4_iff] at hp
      rw [hi]; exact ⟨hα_ord.1 hp.2.1, rfl, rfl, hβ_ord.2 hp.2.2.1⟩
    · have hi : i = 4 := Fin.ext h4
      rw [hi, paramRegion_four, mem_regionG5_iff] at hp
      rw [hi]; exact ⟨hα_ord.2 hp.1, rfl, rfl, hβ_ord.1 hp.2.2.2⟩
    · have hi : i = 5 := Fin.ext h5
      rw [hi, paramRegion_five, mem_regionG6_iff] at hp
      rw [hi]; exact ⟨hα_ord.2 hp.1, rfl, rfl, hβ_ord.2 hp.2.2.1⟩
  refine ⟨hex, ?_⟩
  intro j J₀ ρ₀ ρ₁ ρSlow horb
  obtain ⟨_, _, _, hJ₀_le, hbc0, hbc1, hslow_ode, htype⟩ := horb
  have hcanard_uniq : J₀ = k xStar / 4 →
      J₀ = singularFlux k xStar α β ∧ ρ₀ = singularEntryRho k xStar α β ∧
        ρ₁ = singularExitRho k xStar α β := by
    intro hJ0
    refine ⟨hJ0.trans hJ.symm, ?_, ?_⟩
    · rw [hρ₀_eq]; field_simp [hα₀.ne', hk0.ne'] at hbc0 ⊢; linarith [hJ0]
    · rw [hρ₁_eq]; field_simp [hβ₀.ne', hk1.ne'] at hbc1 ⊢; linarith [hJ0]
  fin_cases j <;> dsimp only at htype
  · exfalso; exact not_left_branch_of_gt_entry hk hα_gt hJ₀_le hbc0
      (hslow_ode 0 h0_mem) htype.1 (htype.2.1 0 h0_mem)
  · exfalso; exact not_left_branch_of_gt_entry hk hα_gt hJ₀_le hbc0
      (hslow_ode 0 h0_mem) htype.1 (htype.2.1 0 h0_mem)
  · obtain ⟨h0_lt, hJ0, hS_eq, h1_lt⟩ := htype
    obtain ⟨hJ_is, hρ₀_is, hρ₁_is⟩ := hcanard_uniq hJ0
    have hρ₀_lt' : 1 - k xStar / (4 * α * k 0) < canardOrbit k xStar 0 := by
      rw [← hρ₀_eq, ← hρ₀_is, ← hS_eq]; exact h0_lt
    have hρ₁_gt' : canardOrbit k xStar 1 < k xStar / (4 * β * k 1) := by
      rw [← hρ₁_eq, ← hρ₁_is, ← hS_eq]; exact h1_lt
    have hi_eq : i = 2 := by
      have hval : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases hval with h2 | h3 | h4 | h5
      · exact Fin.ext h2
      · have hi : i = 3 := Fin.ext h3
        rw [hi, paramRegion_three, mem_regionG4_iff] at hp; linarith [hβ_ord.2 hp.2.2.1]
      · have hi : i = 4 := Fin.ext h4
        rw [hi, paramRegion_four, mem_regionG5_iff] at hp; linarith [hα_ord.2 hp.1]
      · have hi : i = 5 := Fin.ext h5
        rw [hi, paramRegion_five, mem_regionG6_iff] at hp; linarith [hα_ord.2 hp.1]
    exact ⟨hi_eq.symm, hJ_is, hρ₀_is, hρ₁_is, fun ξ _ ↦ by rw [hslow_eq, hS_eq]⟩
  · obtain ⟨h0_lt, hJ0, hS_eq, h1_gt⟩ := htype
    obtain ⟨hJ_is, hρ₀_is, hρ₁_is⟩ := hcanard_uniq hJ0
    have hρ₀_lt' : 1 - k xStar / (4 * α * k 0) < canardOrbit k xStar 0 := by
      rw [← hρ₀_eq, ← hρ₀_is, ← hS_eq]; exact h0_lt
    have hρ₁_lt' : k xStar / (4 * β * k 1) < canardOrbit k xStar 1 := by
      rw [← hρ₁_eq, ← hρ₁_is, ← hS_eq]; exact h1_gt
    have hi_eq : i = 3 := by
      have hval : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases hval with h2 | h3 | h4 | h5
      · have hi : i = 2 := Fin.ext h2
        rw [hi, paramRegion_two, mem_regionG3_iff] at hp; linarith [hβ_ord.1 hp.2.2.2]
      · exact Fin.ext h3
      · have hi : i = 4 := Fin.ext h4
        rw [hi, paramRegion_four, mem_regionG5_iff] at hp; linarith [hα_ord.2 hp.1]
      · have hi : i = 5 := Fin.ext h5
        rw [hi, paramRegion_five, mem_regionG6_iff] at hp; linarith [hα_ord.2 hp.1]
    exact ⟨hi_eq.symm, hJ_is, hρ₀_is, hρ₁_is, fun ξ _ ↦ by rw [hslow_eq, hS_eq]⟩
  · obtain ⟨h0_gt, hJ0, hS_eq, h1_lt⟩ := htype
    obtain ⟨hJ_is, hρ₀_is, hρ₁_is⟩ := hcanard_uniq hJ0
    have hρ₀_gt' : canardOrbit k xStar 0 < 1 - k xStar / (4 * α * k 0) := by
      rw [← hρ₀_eq, ← hρ₀_is, ← hS_eq]; exact h0_gt
    have hρ₁_gt' : canardOrbit k xStar 1 < k xStar / (4 * β * k 1) := by
      rw [← hρ₁_eq, ← hρ₁_is, ← hS_eq]; exact h1_lt
    have hi_eq : i = 4 := by
      have hval : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases hval with h2 | h3 | h4 | h5
      · have hi : i = 2 := Fin.ext h2
        rw [hi, paramRegion_two, mem_regionG3_iff] at hp; linarith [hα_ord.1 hp.2.1]
      · have hi : i = 3 := Fin.ext h3
        rw [hi, paramRegion_three, mem_regionG4_iff] at hp; linarith [hα_ord.1 hp.2.1]
      · exact Fin.ext h4
      · have hi : i = 5 := Fin.ext h5
        rw [hi, paramRegion_five, mem_regionG6_iff] at hp; linarith [hβ_ord.2 hp.2.2.1]
    exact ⟨hi_eq.symm, hJ_is, hρ₀_is, hρ₁_is, fun ξ _ ↦ by rw [hslow_eq, hS_eq]⟩
  · obtain ⟨h0_gt, hJ0, hS_eq, h1_gt⟩ := htype
    obtain ⟨hJ_is, hρ₀_is, hρ₁_is⟩ := hcanard_uniq hJ0
    have hρ₀_gt' : canardOrbit k xStar 0 < 1 - k xStar / (4 * α * k 0) := by
      rw [← hρ₀_eq, ← hρ₀_is, ← hS_eq]; exact h0_gt
    have hρ₁_lt' : k xStar / (4 * β * k 1) < canardOrbit k xStar 1 := by
      rw [← hρ₁_eq, ← hρ₁_is, ← hS_eq]; exact h1_gt
    have hi_eq : i = 5 := by
      have hval : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases hval with h2 | h3 | h4 | h5
      · have hi : i = 2 := Fin.ext h2
        rw [hi, paramRegion_two, mem_regionG3_iff] at hp; linarith [hα_ord.1 hp.2.1]
      · have hi : i = 3 := Fin.ext h3
        rw [hi, paramRegion_three, mem_regionG4_iff] at hp; linarith [hα_ord.1 hp.2.1]
      · have hi : i = 4 := Fin.ext h4
        rw [hi, paramRegion_four, mem_regionG5_iff] at hp; linarith [hβ_ord.1 hp.2.2.2]
      · exact Fin.ext h5
    exact ⟨hi_eq.symm, hJ_is, hρ₀_is, hρ₁_is, fun ξ _ ↦ by rw [hslow_eq, hS_eq]⟩
  · exfalso; exact not_right_branch_of_gt_exit hk hβ_gt hJ₀_le hbc1
      (hslow_ode 1 h1_mem) htype.2.2 (htype.2.1 1 h1_mem)
  · exfalso; exact not_right_branch_of_gt_exit hk hβ_gt hJ₀_le hbc1
      (hslow_ode 1 h1_mem) htype.2.2 (htype.2.1 1 h1_mem)

private lemma prop_singsol_upper_case {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (i : Fin 8) (hi6 : 6 ≤ i.val) (hp : (α, β) ∈ paramRegion k xStar i) :
    IsSingularOrbitOfType k xStar α β i
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) ∧
    (∀ j : Fin 8, ∀ J₀ ρ₀ ρ₁ ρSlow,
      IsSingularOrbitOfType k xStar α β j J₀ ρ₀ ρ₁ ρSlow →
        j = i ∧ J₀ = singularFlux k xStar α β ∧
        ρ₀ = singularEntryRho k xStar α β ∧ ρ₁ = singularExitRho k xStar α β ∧
        EqOn ρSlow (singularSlowProfile k xStar α β) (Icc 0 1)) := by
  obtain ⟨h0_mem, h1_mem, hk0, hk1, hrc0_lt, hrc1_gt⟩ := bottleneck_endpoint_setup hk
  have ⟨hα_mem, hβ_mem⟩ := paramRegion_subset_unitSquare hk i hp
  have hα₀ : 0 < α := hα_mem.1
  have hβ₀ : 0 < β := hβ_mem.1
  have hβ₁ : β < 1 := hβ_mem.2
  have hβc : β < 1 - canardExitRho k xStar := by
    have hval : i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega
    rcases hval with h6 | h7
    · have hi : i = 6 := Fin.ext h6
      rw [hi, paramRegion_six, mem_regionG7_iff] at hp; exact hp.2.2.2
    · have hi : i = 7 := Fin.ext h7
      rw [hi, paramRegion_seven, mem_regionG8_iff] at hp; exact hp.2.2.2
  have hbnd := betaEntryMap_bounds hk hβ₀ hβc
  have hα_lo : 1 - betaEntryMap k xStar β < α := by
    have hval : i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega
    rcases hval with h6 | h7
    · have hi : i = 6 := Fin.ext h6
      rw [hi, paramRegion_six, mem_regionG7_iff] at hp; exact hp.1
    · have hi : i = 7 := Fin.ext h7
      rw [hi, paramRegion_seven, mem_regionG8_iff] at hp; linarith [hp.1, hbnd.1]
  have hβ_half : β ≤ 1 / 2 := by linarith
  have hnot1 : ¬ (α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β) := by
    rintro ⟨hαc, hβ_gt⟩
    exact lt_asymm hα_lo ((alpha_lt_one_sub_betaEntryMap_iff hk hα₀ hαc hβ₀ hβc).mpr hβ_gt)
  have hthr_β : rightBoundaryThreshold β = 1 - β := by
    rw [rightBoundaryThreshold_def]; split_ifs; rfl
  have hJ : singularFlux k xStar α β = k 1 * (β * (1 - β)) := by
    rw [singularFlux]; split_ifs; rfl
  have hρ₀_eq : singularEntryRho k xStar α β = 1 - β * (1 - β) * k 1 / (α * k 0) := by
    rw [singularEntryRho]; split_ifs; rfl
  have hρ₁_eq : singularExitRho k xStar α β = 1 - β := by
    rw [singularExitRho]; split_ifs; rfl
  have hslow_eq : singularSlowProfile k xStar α β =
      fun ξ ↦ upperCritRoot ((k 1 * (β * (1 - β))) / k ξ) := by
    ext ξ; rw [singularSlowProfile]; split_ifs; rw [hJ]
  have hJ_lt : k 1 * (β * (1 - β)) < k xStar / 4 := by
    have hq : β * (1 - β) < canardExitRho k xStar * (1 - canardExitRho k xStar) := by
      have hfac : canardExitRho k xStar * (1 - canardExitRho k xStar) - β * (1 - β) =
          ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) := by ring
      have hpos : 0 < ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) :=
        mul_pos (sub_pos.mpr hβc) (by linarith)
      linarith
    calc k 1 * (β * (1 - β))
      _ < k 1 * (canardExitRho k xStar * (1 - canardExitRho k xStar)) :=
          mul_lt_mul_of_pos_left hq hk1
      _ = k 1 * (k xStar / (4 * k 1)) := by rw [canardExitRho_mul_one_sub hk]
      _ = k xStar / 4 := by field_simp [hk1.ne']
  have hslow_0 : upperCritRoot ((k 1 * (β * (1 - β))) / k 0) = betaEntryMap k xStar β := by
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
    congr 1; field_simp [hk0.ne']
  have hq_le0 : β * (1 - β) * (k 1 / k 0) ≤ 1 / 4 := by
    have h2 : k 1 * (β * (1 - β)) / k 0 ≤ 1 / 4 := by
      have := div_le_div_of_nonneg_right hJ_lt.le hk0.le
      have hk_le : k xStar / 4 / k 0 ≤ 1 / 4 := by rw [div_le_iff₀ hk0]; linarith [hk.le h0_mem]
      linarith
    linarith [show β * (1 - β) * (k 1 / k 0) = k 1 * (β * (1 - β)) / k 0 by ring]
  have hprod0 : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) =
      β * (1 - β) * (k 1 / k 0) := by
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
    exact upperCritRoot_mul_one_sub hq_le0
  have hρ₀_mem : 1 - β * (1 - β) * k 1 / (α * k 0) ∈ Icc (leftBoundaryThreshold α) 1 := by
    have hpos_div : 0 < β * (1 - β) * k 1 / (α * k 0) :=
      div_pos (mul_pos (mul_pos hβ₀ (sub_pos.mpr hβ₁)) hk1) (mul_pos hα₀ hk0)
    refine ⟨?_, by linarith⟩
    rw [leftBoundaryThreshold_def]
    split_ifs with hle
    · have hid : (1 - β * (1 - β) * k 1 / (α * k 0)) - α =
          (α - (1 - betaEntryMap k xStar β)) * (betaEntryMap k xStar β - α) / α := by
        field_simp [hα₀.ne', hk0.ne'] at hprod0 ⊢; linarith
      have hnn : 0 ≤ (α - (1 - betaEntryMap k xStar β)) * (betaEntryMap k xStar β - α) / α :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hα_lo.le) (by linarith [hbnd.1])) hα₀.le
      linarith
    · have hnum : β * (1 - β) * k 1 ≤ 1 / 4 * k 0 := by
        have h1 := mul_le_mul_of_nonneg_right hq_le0 hk0.le
        have h2 : β * (1 - β) * (k 1 / k 0) * k 0 = β * (1 - β) * k 1 := by field_simp [hk0.ne']
        linarith
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,
        div_le_iff₀ (mul_pos hα₀ hk0)]
      have h1_sub : (1 - 1 / (4 * α)) * (α * k 0) = (α - 1 / 4) * k 0 := by
        field_simp [hα₀.ne']
      nlinarith [hk0]
  have hα_ord : (α < betaEntryMap k xStar β →
      1 - β * (1 - β) * k 1 / (α * k 0) < betaEntryMap k xStar β) ∧
      (betaEntryMap k xStar β < α →
      betaEntryMap k xStar β < 1 - β * (1 - β) * k 1 / (α * k 0)) := by
    have hid : betaEntryMap k xStar β - (1 - β * (1 - β) * k 1 / (α * k 0)) =
        (1 - betaEntryMap k xStar β) * (betaEntryMap k xStar β - α) / α := by
      field_simp [hα₀.ne', hk0.ne'] at hprod0 ⊢; linarith
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hpos : 0 < (1 - betaEntryMap k xStar β) * (betaEntryMap k xStar β - α) / α :=
        div_pos (mul_pos (by linarith [hbnd.2]) (sub_pos.mpr hlt)) hα₀
      linarith
    · have hneg : (1 - betaEntryMap k xStar β) * (betaEntryMap k xStar β - α) / α < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hbnd.2]) (sub_neg.mpr hgt)) hα₀
      linarith
  have hex : IsSingularOrbitOfType k xStar α β i
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) := by
    rw [hJ, hρ₀_eq, hρ₁_eq, hslow_eq]
    refine ⟨hρ₀_mem, ⟨by linarith, hthr_β ▸ le_rfl⟩, by positivity, hJ_lt.le,
      by field_simp [hα₀.ne', hk0.ne']; ring, rfl, fun ξ hξ ↦ ?_, ?_⟩
    · have hle4 : k 1 * (β * (1 - β)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      rw [upperCritRoot_mul_one_sub hle4, mul_div_cancel₀ _ (hk.pos hξ).ne']
    · have hlt4 : ∀ ξ ∈ Icc (0 : ℝ) 1, 1 / 2 < upperCritRoot (k 1 * (β * (1 - β)) / k ξ) := by
        intro ξ hξ
        have hlt4' : k 1 * (β * (1 - β)) / k ξ < 1 / 4 := by
          rw [div_lt_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
        exact half_lt_upperCritRoot hlt4'
      have hslow_1 : upperCritRoot (k 1 * (β * (1 - β)) / k 1) = 1 - β := by
        rw [mul_div_cancel_left₀ _ hk1.ne', upperCritRoot_def]
        have hsq : Real.sqrt (1 - 4 * (β * (1 - β))) = 1 - 2 * β := by
          have hid : 1 - 4 * (β * (1 - β)) = (1 - 2 * β) ^ 2 := by ring
          rw [hid, Real.sqrt_sq (by linarith [hβ_half])]
        linarith
      have hval : i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega
      rcases hval with h6 | h7
      · have hi6' : i = 6 := Fin.ext h6
        have hp' := hp
        rw [hi6', paramRegion_six, mem_regionG7_iff] at hp'
        rw [hi6']
        exact ⟨by dsimp only; rw [hslow_0]; exact hα_ord.1 hp'.2.1, hlt4, hslow_1.symm⟩
      · have hi7 : i = 7 := Fin.ext h7
        have hp' := hp
        rw [hi7, paramRegion_seven, mem_regionG8_iff] at hp'
        rw [hi7]
        exact ⟨by dsimp only; rw [hslow_0]; exact hα_ord.2 hp'.1, hlt4, hslow_1.symm⟩
  have hnot_left : ∀ {J₀ ρ₀ ρ₁ : ℝ} {ρSlow : ℝ → ℝ},
      ρ₁ ∈ Icc 0 (rightBoundaryThreshold β) →
      J₀ < k xStar / 4 →
      k 0 * (α * (1 - ρ₀)) = J₀ →
      k 1 * (β * ρ₁) = J₀ →
      k 0 * (ρSlow 0 * (1 - ρSlow 0)) = J₀ →
      ρ₀ = ρSlow 0 →
      ρSlow 0 < 1 / 2 →
      False := by
    intro J₀ ρ₀ ρ₁ ρSlow hρ₁_Icc hJ₀_lt_crit hbc0 hbc1 hslow0 h0_eq hlt0
    have hρ₀_is_α : ρ₀ = α := eq_alpha_of_left_branch hk0 hbc0 hslow0 h0_eq hlt0
    have hJ₀_is : J₀ = k 0 * (α * (1 - α)) := by rw [← hbc0, hρ₀_is_α]
    have hα_lt_rc0 : α < canardEntryRho k xStar := by
      by_contra hge; push Not at hge
      have hq : canardEntryRho k xStar * (1 - canardEntryRho k xStar) ≤ α * (1 - α) := by
        have hfac : α * (1 - α) - canardEntryRho k xStar * (1 - canardEntryRho k xStar) =
            (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) := by ring
        have hnn : 0 ≤ (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) :=
          mul_nonneg (sub_nonneg.mpr hge) (by linarith [hρ₀_is_α ▸ (h0_eq ▸ hlt0)])
        linarith
      have hJ_ge : k xStar / 4 ≤ J₀ := by
        calc k xStar / 4 = k 0 * (k xStar / (4 * k 0)) := by field_simp [hk0.ne']
          _ = k 0 * (canardEntryRho k xStar * (1 - canardEntryRho k xStar)) := by
              rw [canardEntryRho_mul_one_sub hk]
          _ ≤ k 0 * (α * (1 - α)) := mul_le_mul_of_nonneg_left hq hk0.le
          _ = J₀ := hJ₀_is.symm
      linarith
    have hβ_lt_αmap : β < alphaExitMap k xStar α := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hprod_α : alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
            α * (1 - α) * (k 0 / k 1) := by
          rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hα_lt_rc0.le h)]
          apply lowerCritRoot_mul_one_sub
          have h2 : k 0 * (α * (1 - α)) / k 1 ≤ 1 / 4 := by
            rw [div_le_iff₀ hk1]; linarith [hk.le h1_mem, hJ₀_is]
          linarith [show α * (1 - α) * (k 0 / k 1) = k 0 * (α * (1 - α)) / k 1 by ring]
        have hJ_eq : J₀ = k 1 * (β * (1 - β)) := by
          rw [hJ₀_is, ← heq]
          have h1 := congrArg (k 1 * ·) hprod_α
          have h2 : k 1 * (α * (1 - α) * (k 0 / k 1)) = k 0 * (α * (1 - α)) := by
            field_simp [hk1.ne']
          linarith
        have hα_is : α = 1 - betaEntryMap k xStar β := by
          have hq_β : β * (1 - β) * (k 1 / k 0) = α * (1 - α) := by
            field_simp [hk0.ne', hk1.ne'] at hJ_eq ⊢; linarith
          rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
          have hlo : 1 - upperCritRoot (β * (1 - β) * (k 1 / k 0)) =
              lowerCritRoot (β * (1 - β) * (k 1 / k 0)) := one_sub_upperCritRoot _
          rw [hlo, hq_β]
          have hle4 : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
          rcases (quad_eq_iff_critRoot hle4).mp rfl with hlo' | hhi'
          · exact hlo'
          · exfalso; linarith [half_le_upperCritRoot (α * (1 - α)), hα_lt_rc0, hrc0_lt]
        linarith
      · exact lt_asymm hα_lo ((alpha_lt_one_sub_betaEntryMap_iff hk hα₀ hα_lt_rc0 hβ₀ hβc).mpr hgt)
    have hq_β : β * (1 - β) < alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) := by
      have h1 := (alphaExitMap_bounds hk hα₀ hα_lt_rc0).2
      have hfac : β * (1 - β) - alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
          (β - alphaExitMap k xStar α) * (1 - (β + alphaExitMap k xStar α)) := by ring
      have hneg : (β - alphaExitMap k xStar α) * (1 - (β + alphaExitMap k xStar α)) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hβ_lt_αmap) (by linarith [h1, hrc1_gt, hβ_lt_αmap])
      exact sub_lt_zero.mp (hfac.symm ▸ hneg)
    have ha_prod : alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
        α * (1 - α) * (k 0 / k 1) := by
      rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hα_lt_rc0.le h)]
      apply lowerCritRoot_mul_one_sub
      have h2 : k 0 * (α * (1 - α)) / k 1 ≤ 1 / 4 := by
        rw [div_le_iff₀ hk1]; linarith [hk.le h1_mem, hJ₀_is]
      linarith [show α * (1 - α) * (k 0 / k 1) = k 0 * (α * (1 - α)) / k 1 by ring]
    have hJ_gt : k 1 * (β * (1 - β)) < J₀ := by
      rw [hJ₀_is]
      have h1 := mul_lt_mul_of_pos_left hq_β hk1
      rw [ha_prod] at h1
      have h2 : k 1 * (α * (1 - α) * (k 0 / k 1)) = k 0 * (α * (1 - α)) := by
        field_simp [hk1.ne']
      linarith
    have hJ_le : J₀ ≤ k 1 * (β * (1 - β)) := by
      have ht_le : ρ₁ ≤ 1 - β := hthr_β ▸ hρ₁_Icc.2
      calc J₀ = k 1 * (β * ρ₁) := hbc1.symm
        _ ≤ k 1 * (β * (1 - β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_le hβ₀.le) hk1.le
    exact not_lt.mpr hJ_le hJ_gt
  refine ⟨hex, ?_⟩
  intro j J₀ ρ₀ ρ₁ ρSlow horb
  obtain ⟨_, hρ₁_Icc, _, hJ₀_le, hbc0, hbc1, hslow_ode, htype⟩ := horb
  have hJ₀_lt_crit : J₀ < k xStar / 4 := by
    have ht_le : ρ₁ ≤ 1 - β := hthr_β ▸ hρ₁_Icc.2
    calc J₀ = k 1 * (β * ρ₁) := hbc1.symm
      _ ≤ k 1 * (β * (1 - β)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ht_le hβ₀.le) hk1.le
      _ < k xStar / 4 := hJ_lt
  fin_cases j <;> dsimp only at htype
  · exfalso; exact hnot_left hρ₁_Icc hJ₀_lt_crit hbc0 hbc1 (hslow_ode 0 h0_mem)
      htype.1 (htype.2.1 0 h0_mem)
  · exfalso; exact hnot_left hρ₁_Icc hJ₀_lt_crit hbc0 hbc1 (hslow_ode 0 h0_mem)
      htype.1 (htype.2.1 0 h0_mem)
  · exfalso; exact hJ₀_lt_crit.ne htype.2.1
  · exfalso; exact hJ₀_lt_crit.ne htype.2.1
  · exfalso; exact hJ₀_lt_crit.ne htype.2.1
  · exfalso; exact hJ₀_lt_crit.ne htype.2.1
  · obtain ⟨h0_lt, hgt_half, h1_eq⟩ := htype
    have hq1 : ρ₁ * (1 - ρ₁) = J₀ / k 1 := by
      have := hslow_ode 1 h1_mem; rw [← h1_eq] at this; field_simp [hk1.ne'] at this ⊢; linarith
    have hρ₁_is : ρ₁ = 1 - β := by
      have h1 : β * ρ₁ = ρ₁ * (1 - ρ₁) :=
        mul_left_cancel₀ hk1.ne' (by rw [hbc1]; field_simp [hk1.ne'] at hq1 ⊢; linarith)
      rcases mul_eq_zero.mp (show ρ₁ * (β - (1 - ρ₁)) = 0 by linarith) with h0r | hdiff
      · exfalso; linarith [hgt_half 1 h1_mem, h1_eq]
      · linarith
    have hJ₀_is : J₀ = singularFlux k xStar α β := by rw [hJ, ← hbc1, hρ₁_is]
    have hρ₀_is : ρ₀ = singularEntryRho k xStar α β := by
      rw [hρ₀_eq]; field_simp [hα₀.ne', hk0.ne'] at hbc0 ⊢; linarith [hbc1, hρ₁_is]
    have hslow_is : EqOn ρSlow (singularSlowProfile k xStar α β) (Icc 0 1) := by
      intro ξ hξ
      rw [hslow_eq]; dsimp
      have hqξ : ρSlow ξ * (1 - ρSlow ξ) = k 1 * (β * (1 - β)) / k ξ := by
        have := hslow_ode ξ hξ; rw [hJ₀_is, hJ] at this
        field_simp [(hk.pos hξ).ne'] at this ⊢; linarith
      have hle4 : k 1 * (β * (1 - β)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      rcases (quad_eq_iff_critRoot hle4).mp hqξ with hlo | hhi
      · exfalso; linarith [hgt_half ξ hξ, lowerCritRoot_le_half (k 1 * (β * (1 - β)) / k ξ)]
      · exact hhi
    have h0_lt' : 1 - β * (1 - β) * k 1 / (α * k 0) < betaEntryMap k xStar β := by
      have h0s : ρSlow 0 = singularSlowProfile k xStar α β 0 := hslow_is h0_mem
      rw [h0s, hslow_eq] at h0_lt; dsimp only at h0_lt; rw [hslow_0] at h0_lt
      rw [← hρ₀_eq, ← hρ₀_is]; exact h0_lt
    have hi_eq : i = 6 := by
      have hval : i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega
      rcases hval with h6 | h7
      · exact Fin.ext h6
      · have hi7 : i = 7 := Fin.ext h7
        rw [hi7, paramRegion_seven, mem_regionG8_iff] at hp
        exact absurd h0_lt' (lt_asymm (hα_ord.2 hp.1))
    exact ⟨hi_eq.symm, hJ₀_is, hρ₀_is, hρ₁_is.trans hρ₁_eq.symm, hslow_is⟩
  · obtain ⟨h0_gt, hgt_half, h1_eq⟩ := htype
    have hq1 : ρ₁ * (1 - ρ₁) = J₀ / k 1 := by
      have := hslow_ode 1 h1_mem; rw [← h1_eq] at this; field_simp [hk1.ne'] at this ⊢; linarith
    have hρ₁_is : ρ₁ = 1 - β := by
      have h1 : β * ρ₁ = ρ₁ * (1 - ρ₁) :=
        mul_left_cancel₀ hk1.ne' (by rw [hbc1]; field_simp [hk1.ne'] at hq1 ⊢; linarith)
      rcases mul_eq_zero.mp (show ρ₁ * (β - (1 - ρ₁)) = 0 by linarith) with h0r | hdiff
      · exfalso; linarith [hgt_half 1 h1_mem, h1_eq]
      · linarith
    have hJ₀_is : J₀ = singularFlux k xStar α β := by rw [hJ, ← hbc1, hρ₁_is]
    have hρ₀_is : ρ₀ = singularEntryRho k xStar α β := by
      rw [hρ₀_eq]; field_simp [hα₀.ne', hk0.ne'] at hbc0 ⊢; linarith [hbc1, hρ₁_is]
    have hslow_is : EqOn ρSlow (singularSlowProfile k xStar α β) (Icc 0 1) := by
      intro ξ hξ
      rw [hslow_eq]; dsimp
      have hqξ : ρSlow ξ * (1 - ρSlow ξ) = k 1 * (β * (1 - β)) / k ξ := by
        have := hslow_ode ξ hξ; rw [hJ₀_is, hJ] at this
        field_simp [(hk.pos hξ).ne'] at this ⊢; linarith
      have hle4 : k 1 * (β * (1 - β)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      rcases (quad_eq_iff_critRoot hle4).mp hqξ with hlo | hhi
      · exfalso; linarith [hgt_half ξ hξ, lowerCritRoot_le_half (k 1 * (β * (1 - β)) / k ξ)]
      · exact hhi
    have h0_gt' : betaEntryMap k xStar β < 1 - β * (1 - β) * k 1 / (α * k 0) := by
      have h0s : ρSlow 0 = singularSlowProfile k xStar α β 0 := hslow_is h0_mem
      rw [h0s, hslow_eq] at h0_gt; dsimp only at h0_gt; rw [hslow_0] at h0_gt
      rw [← hρ₀_eq, ← hρ₀_is]; exact h0_gt
    have hi_eq : i = 7 := by
      have hval : i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega
      rcases hval with h6 | h7
      · have hi6' : i = 6 := Fin.ext h6
        rw [hi6', paramRegion_six, mem_regionG7_iff] at hp
        exact absurd h0_gt' (lt_asymm (hα_ord.1 hp.2.1))
      · exact Fin.ext h7
    exact ⟨hi_eq.symm, hJ₀_is, hρ₀_is, hρ₁_is.trans hρ₁_eq.symm, hslow_is⟩

private lemma prop_singsol_type1 {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG1 k xStar) :
    IsSingularOrbitOfType k xStar α β 0
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) ∧
    (∀ j : Fin 8, ∀ J₀ ρ₀ ρ₁ ρSlow,
      IsSingularOrbitOfType k xStar α β j J₀ ρ₀ ρ₁ ρSlow →
        j = 0 ∧ J₀ = singularFlux k xStar α β ∧
        ρ₀ = singularEntryRho k xStar α β ∧ ρ₁ = singularExitRho k xStar α β ∧
        EqOn ρSlow (singularSlowProfile k xStar α β) (Icc 0 1)) := by
  obtain ⟨h0_mem, h1_mem, hk0, hk1, hrc0_lt, hrc1_gt⟩ := bottleneck_endpoint_setup hk
  rw [mem_regionG1_iff] at hp
  obtain ⟨hα₀, hαc, hβ_lo, hβ_hi⟩ := hp
  have hα₁ : α < 1 := by linarith
  have hβ₀ : 0 < β := by linarith [(alphaExitMap_bounds hk hα₀ hαc).1]
  have hcase1 : α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β := ⟨hαc, hβ_lo⟩
  have hα_half : α ≤ 1 / 2 := (hαc.trans hrc0_lt).le
  have hthr_α : leftBoundaryThreshold α = α := by
    rw [leftBoundaryThreshold_def]; split_ifs; rfl
  have hJ : singularFlux k xStar α β = k 0 * (α * (1 - α)) := by
    rw [singularFlux]; split_ifs; rfl
  have hρ₀_eq : singularEntryRho k xStar α β = α := by
    rw [singularEntryRho]; split_ifs; rfl
  have hρ₁_eq : singularExitRho k xStar α β = α * (1 - α) * k 0 / (β * k 1) := by
    rw [singularExitRho]; split_ifs; rfl
  have hslow_eq : singularSlowProfile k xStar α β =
      fun ξ ↦ lowerCritRoot ((k 0 * (α * (1 - α))) / k ξ) := by
    ext ξ; rw [singularSlowProfile]; split_ifs; rw [hJ]
  have houter := reducedflow_outer_continuation hk ⟨hα₀.le, hαc⟩
  have hJ_lt : k 0 * (α * (1 - α)) < k xStar / 4 := houter.1
  have hslow_1 : lowerCritRoot ((k 0 * (α * (1 - α))) / k 1) = alphaExitMap k xStar α := by
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
    congr 1; field_simp [hk1.ne']
  have hq_le : α * (1 - α) * (k 0 / k 1) ≤ 1 / 4 := by
    have h2 : k 0 * (α * (1 - α)) / k 1 ≤ 1 / 4 := by
      have := div_le_div_of_nonneg_right hJ_lt.le hk1.le
      have hk_le : k xStar / 4 / k 1 ≤ 1 / 4 := by
        rw [div_le_iff₀ hk1]; linarith [hk.le h1_mem]
      linarith
    linarith [show α * (1 - α) * (k 0 / k 1) = k 0 * (α * (1 - α)) / k 1 by ring]
  have hprod_lo : alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
      α * (1 - α) * (k 0 / k 1) := by
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
    exact lowerCritRoot_mul_one_sub hq_le
  have hρ₁_lt : α * (1 - α) * k 0 / (β * k 1) < 1 - alphaExitMap k xStar α := by
    have h1 : 1 - alphaExitMap k xStar α = upperCritRoot (α * (1 - α) * (k 0 / k 1)) := by
      rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
      exact one_sub_lowerCritRoot _
    have hprod := upperCritRoot_mul_one_sub hq_le
    have hfac : (1 - alphaExitMap k xStar α) - α * (1 - α) * k 0 / (β * k 1) =
        (1 - alphaExitMap k xStar α) * (β - alphaExitMap k xStar α) / β := by
      rw [h1]
      have hsub_eq : 1 - upperCritRoot (α * (1 - α) * (k 0 / k 1)) =
          alphaExitMap k xStar α := by rw [← h1, sub_sub_cancel]
      have hquad : upperCritRoot (α * (1 - α) * (k 0 / k 1)) * alphaExitMap k xStar α =
          α * (1 - α) * (k 0 / k 1) := by rw [← hsub_eq]; exact hprod
      field_simp [hβ₀.ne', hk1.ne'] at hquad ⊢; linarith
    have hb_pos : 0 < 1 - alphaExitMap k xStar α := by
      linarith [(alphaExitMap_bounds hk hα₀ hαc).2, hrc1_gt]
    have hpos : 0 < (1 - alphaExitMap k xStar α) - α * (1 - α) * k 0 / (β * k 1) := by
      rw [hfac]; exact div_pos (mul_pos hb_pos (sub_pos.mpr hβ_lo)) hβ₀
    linarith
  have hρ₁_gt : alphaExitMap k xStar α < α * (1 - α) * k 0 / (β * k 1) := by
    have hfac : α * (1 - α) * k 0 / (β * k 1) - alphaExitMap k xStar α =
        alphaExitMap k xStar α * ((1 - alphaExitMap k xStar α) - β) / β := by
      field_simp [hβ₀.ne', hk1.ne'] at hprod_lo ⊢; linarith
    have ha_pos : 0 < alphaExitMap k xStar α := (alphaExitMap_bounds hk hα₀ hαc).1
    have hpos : 0 < α * (1 - α) * k 0 / (β * k 1) - alphaExitMap k xStar α := by
      rw [hfac]; exact div_pos (mul_pos ha_pos (sub_pos.mpr hβ_hi)) hβ₀
    linarith
  have hρ₁_mem : α * (1 - α) * k 0 / (β * k 1) ∈ Icc 0 (rightBoundaryThreshold β) := by
    refine ⟨by positivity, ?_⟩
    rw [rightBoundaryThreshold_def]
    split_ifs with hle
    · have hq_lt : alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) < β * (1 - β) := by
        have ha_pos := (alphaExitMap_bounds hk hα₀ hαc).1
        have hfac : β * (1 - β) - alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
            (β - alphaExitMap k xStar α) * (1 - (β + alphaExitMap k xStar α)) := by ring
        have hpos : 0 < (β - alphaExitMap k xStar α) * (1 - (β + alphaExitMap k xStar α)) :=
          mul_pos (sub_pos.mpr hβ_lo) (by linarith)
        linarith
      rw [div_le_iff₀ (mul_pos hβ₀ hk1)]
      have hm := mul_lt_mul_of_pos_left hq_lt hk1
      rw [hprod_lo] at hm
      have hid : k 1 * (α * (1 - α) * (k 0 / k 1)) = α * (1 - α) * k 0 := by
        field_simp [hk1.ne']
      have hid2 : (1 - β) * (β * k 1) = k 1 * (β * (1 - β)) := by ring
      linarith
    · have hnum : α * (1 - α) * k 0 ≤ 1 / 4 * k 1 := by linarith [hk.le h1_mem]
      rw [div_le_iff₀ (mul_pos hβ₀ hk1), one_div,
        le_inv_mul_iff₀ (show 0 < 4 * β by positivity)]
      nlinarith [hk1]
  refine ⟨?_, ?_⟩
  · dsimp only [IsSingularOrbitOfType]
    rw [hJ, hρ₀_eq, hρ₁_eq, hslow_eq, hthr_α]
    refine ⟨⟨le_rfl, hα₁.le⟩, hρ₁_mem, by positivity, hJ_lt.le, rfl,
      by field_simp [hβ₀.ne', hk1.ne'], fun ξ hξ ↦ ?_, houter.2.2.1.symm, fun ξ hξ ↦ ?_,
      by dsimp only; rw [hslow_1]; exact hρ₁_gt⟩
    · have hle4 : k 0 * (α * (1 - α)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      rw [lowerCritRoot_mul_one_sub hle4, mul_div_cancel₀ _ (hk.pos hξ).ne']
    · have hlt4 : k 0 * (α * (1 - α)) / k ξ < 1 / 4 := by
        rw [div_lt_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      exact lowerCritRoot_lt_half hlt4
  · intro j J₀ ρ₀ ρ₁ ρSlow horb
    obtain ⟨hρ₀_Icc, _, _, _, hbc0, hbc1, hslow_ode, htype⟩ := horb
    have hJ₀_lt_crit : J₀ < k xStar / 4 := by
      have hs_ge : α ≤ ρ₀ := hthr_α ▸ hρ₀_Icc.1
      have hq : α * (1 - ρ₀) ≤ α * (1 - α) := by nlinarith
      calc J₀ = k 0 * (α * (1 - ρ₀)) := hbc0.symm
        _ ≤ k 0 * (α * (1 - α)) := mul_le_mul_of_nonneg_left hq hk0.le
        _ < k xStar / 4 := hJ_lt
    have hnot_upper : (∀ ξ ∈ Icc 0 1, 1 / 2 < ρSlow ξ) → ρ₁ = ρSlow 1 → False := by
      intro hgt_half h1_eq
      have hq1 : ρ₁ * (1 - ρ₁) = J₀ / k 1 := by
        have := hslow_ode 1 h1_mem; rw [← h1_eq] at this; field_simp [hk1.ne'] at this ⊢; linarith
      have hρ₁_is : ρ₁ = 1 - β := by
        have h1 : β * ρ₁ = ρ₁ * (1 - ρ₁) :=
          mul_left_cancel₀ hk1.ne' (by rw [hbc1]; field_simp [hk1.ne'] at hq1 ⊢; linarith)
        rcases mul_eq_zero.mp (show ρ₁ * (β - (1 - ρ₁)) = 0 by linarith) with h0r | hdiff
        · exfalso; linarith [hgt_half 1 h1_mem, h1_eq]
        · linarith
      have hJ₀_is : J₀ = k 1 * (β * (1 - β)) := by rw [← hbc1, hρ₁_is]
      have hβ_lt_half : β < 1 / 2 := by linarith [hgt_half 1 h1_mem, h1_eq, hρ₁_is]
      have hq_β : alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) < β * (1 - β) := by
        have hfac : β * (1 - β) - alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
            (β - alphaExitMap k xStar α) * (1 - (β + alphaExitMap k xStar α)) := by ring
        have ha_pos := (alphaExitMap_bounds hk hα₀ hαc).1
        have hpos : 0 < (β - alphaExitMap k xStar α) * (1 - (β + alphaExitMap k xStar α)) :=
          mul_pos (sub_pos.mpr hβ_lo) (by linarith)
        linarith
      have hJ_gt_α : k 0 * (α * (1 - α)) < J₀ := by
        rw [hJ₀_is]
        have h1 := mul_lt_mul_of_pos_left hq_β hk1
        rw [hprod_lo] at h1
        have h2 : k 1 * (α * (1 - α) * (k 0 / k 1)) = k 0 * (α * (1 - α)) := by
          field_simp [hk1.ne']
        linarith
      have hJ_le_α : J₀ ≤ k 0 * (α * (1 - α)) := by
        have hs_ge : α ≤ ρ₀ := hthr_α ▸ hρ₀_Icc.1
        have hq : α * (1 - ρ₀) ≤ α * (1 - α) := by nlinarith
        rw [← hbc0]; exact mul_le_mul_of_nonneg_left hq hk0.le
      linarith
    fin_cases j <;> dsimp only at htype
    · obtain ⟨h0_eq, hlt_half, _⟩ := htype
      have hρ₀_is_α : ρ₀ = α :=
        eq_alpha_of_left_branch hk0 hbc0 (hslow_ode 0 h0_mem) h0_eq (hlt_half 0 h0_mem)
      have hJ₀_is : J₀ = singularFlux k xStar α β := by rw [hJ, ← hbc0, hρ₀_is_α]
      have hρ₁_is : ρ₁ = singularExitRho k xStar α β := by
        rw [hρ₁_eq]; field_simp [hβ₀.ne', hk1.ne'] at hbc1 ⊢; linarith [hbc0, hρ₀_is_α]
      refine ⟨rfl, hJ₀_is, hρ₀_is_α.trans hρ₀_eq.symm, hρ₁_is, fun ξ hξ ↦ ?_⟩
      rw [hslow_eq]; dsimp
      have hqξ : ρSlow ξ * (1 - ρSlow ξ) = k 0 * (α * (1 - α)) / k ξ := by
        have := hslow_ode ξ hξ; rw [hJ₀_is, hJ] at this
        field_simp [(hk.pos hξ).ne'] at this ⊢; linarith
      have hle4 : k 0 * (α * (1 - α)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [hk.le hξ]
      rcases (quad_eq_iff_critRoot hle4).mp hqξ with hlo | hhi
      · exact hlo
      · exfalso; linarith [hlt_half ξ hξ, half_le_upperCritRoot (k 0 * (α * (1 - α)) / k ξ)]
    · obtain ⟨h0_eq, hlt_half, h1_gt⟩ := htype
      have hρ₀_is_α : ρ₀ = α :=
        eq_alpha_of_left_branch hk0 hbc0 (hslow_ode 0 h0_mem) h0_eq (hlt_half 0 h0_mem)
      have hJ₀_is : J₀ = k 0 * (α * (1 - α)) := by rw [← hbc0, hρ₀_is_α]
      have hρ₁_is : ρ₁ = α * (1 - α) * k 0 / (β * k 1) := by
        field_simp [hβ₀.ne', hk1.ne'] at hbc1 ⊢; linarith [hJ₀_is]
      have hq1 : ρSlow 1 * (1 - ρSlow 1) = k 0 * (α * (1 - α)) / k 1 := by
        have := hslow_ode 1 h1_mem; rw [hJ₀_is] at this; field_simp [hk1.ne'] at this ⊢; linarith
      have hle4 : k 0 * (α * (1 - α)) / k 1 ≤ 1 / 4 := by
        rw [div_le_iff₀ hk1]; linarith [hk.le h1_mem]
      have hS1 : ρSlow 1 = alphaExitMap k xStar α := by
        rcases (quad_eq_iff_critRoot hle4).mp hq1 with hlo | hhi
        · rw [hlo, hslow_1]
        · exfalso; linarith [hlt_half 1 h1_mem, half_le_upperCritRoot (k 0 * (α * (1 - α)) / k 1)]
      linarith
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exfalso; exact hJ₀_lt_crit.ne htype.2.1
    · exact absurd htype.2.2 (fun h1_eq ↦ hnot_upper htype.2.1 h1_eq)
    · exact absurd htype.2.2 (fun h1_eq ↦ hnot_upper htype.2.1 h1_eq)

/-- **Proposition 1**: For each `i \in \{0, \dots, 7\}` (types 1–8) and
every `(\alpha, \beta) \in \mathcal{G}_{i+1}`, there exists a unique singular solution of type `i`
given by `(singularFlux, singularEntryRho, singularExitRho, singularSlowProfile)`, and no singular
solution of any other type `j \ne i` exists. -/
theorem prop_singsol_exists_unique {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (i : Fin 8) (hp : (α, β) ∈ paramRegion k xStar i) :
    IsSingularOrbitOfType k xStar α β i
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) ∧
    (∀ j : Fin 8, ∀ J₀ ρ₀ ρ₁ ρSlow,
      IsSingularOrbitOfType k xStar α β j J₀ ρ₀ ρ₁ ρSlow →
        j = i ∧ J₀ = singularFlux k xStar α β ∧
        ρ₀ = singularEntryRho k xStar α β ∧ ρ₁ = singularExitRho k xStar α β ∧
        EqOn ρSlow (singularSlowProfile k xStar α β) (Icc 0 1)) := by
  fin_cases i
  · exact prop_singsol_type1 hk hp
  · exact prop_singsol_type2 hk hp
  · exact prop_singsol_canard_case hk 2 (by norm_num) (by norm_num) hp
  · exact prop_singsol_canard_case hk 3 (by norm_num) (by norm_num) hp
  · exact prop_singsol_canard_case hk 4 (by norm_num) (by norm_num) hp
  · exact prop_singsol_canard_case hk 5 (by norm_num) (by norm_num) hp
  · exact prop_singsol_upper_case hk 6 (by norm_num) hp
  · exact prop_singsol_upper_case hk 7 (by norm_num) hp

/-! ## 2. Neck Scaling (`Remark 7`), Degenerate Continua (`Remark 8`), and Section 3 Flux -/

/-- **Remark 7**: For two bottlenecks `k_1, k_2` with identical endpoint
widths `k_1(0) = k_2(0)`, `k_1(1) = k_2(1)` and a narrower neck `k_1(x_1^\ast) < k_2(x_2^\ast)`,
the critical entry threshold `\rho_c^0` decreases while the critical exit threshold `\rho_c^1`
increases, so the central canard rectangle `\mathcal{G}_3(k_2) \subseteq \mathcal{G}_3(k_1)`
strictly expands while the critical singular flux `k(x^\ast)/4` decreases linearly. -/
theorem singularFlux_strictMono_neck {k₁ k₂ : ℝ → ℝ} {xStar₁ xStar₂ : ℝ}
    (hk₁ : IsBottleneck k₁ xStar₁) (hk₂ : IsBottleneck k₂ xStar₂)
    (heq0 : k₁ 0 = k₂ 0) (heq1 : k₁ 1 = k₂ 1) (hneck : k₁ xStar₁ < k₂ xStar₂) :
    0 < canardEntryRho k₁ xStar₁ ∧ canardExitRho k₁ xStar₁ < 1 ∧
      canardEntryRho k₁ xStar₁ < canardEntryRho k₂ xStar₂ ∧
      canardExitRho k₂ xStar₂ < canardExitRho k₁ xStar₁ ∧
      regionG3 k₂ xStar₂ ⊆ regionG3 k₁ xStar₁ ∧
      ∀ α β, (α, β) ∈ regionG3 k₂ xStar₂ →
        0 < singularFlux k₁ xStar₁ α β ∧
        singularFlux k₁ xStar₁ α β < singularFlux k₂ xStar₂ α β := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk0 : 0 < k₂ 0 := hk₂.pos h0_mem
  have hk1 : 0 < k₂ 1 := hk₂.pos h1_mem
  have hrc0_lt : canardEntryRho k₁ xStar₁ < canardEntryRho k₂ xStar₂ := by
    rw [canardEntryRho_def, canardEntryRho_def, canardLowerBranch_def, canardLowerBranch_def,
      heq0]
    have hrt : Real.sqrt (1 - k₂ xStar₂ / k₂ 0) < Real.sqrt (1 - k₁ xStar₁ / k₂ 0) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one hk0).mpr (hk₂.le h0_mem)))
        (sub_lt_sub_left (div_lt_div_of_pos_right hneck hk0) 1)
    exact div_lt_div_of_pos_right (sub_lt_sub_left hrt 1) zero_lt_two
  have hrc1_lt : canardExitRho k₂ xStar₂ < canardExitRho k₁ xStar₁ := by
    rw [canardExitRho_def, canardExitRho_def, canardUpperBranch_def, canardUpperBranch_def,
      heq1]
    have hrt : Real.sqrt (1 - k₂ xStar₂ / k₂ 1) < Real.sqrt (1 - k₁ xStar₁ / k₂ 1) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one hk1).mpr (hk₂.le h1_mem)))
        (sub_lt_sub_left (div_lt_div_of_pos_right hneck hk1) 1)
    exact div_lt_div_of_pos_right (add_lt_add_right hrt 1) zero_lt_two
  have hsub : regionG3 k₂ xStar₂ ⊆ regionG3 k₁ xStar₁ := fun ⟨α, β⟩ hp ↦ by
    rw [mem_regionG3_iff] at hp ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨canardEntryRho_pos hk₁, canardExitRho_lt_one hk₁, hrc0_lt, hrc1_lt, hsub,
    fun α β hp ↦ ?_⟩
  have hp1 := hsub hp
  rw [mem_regionG3_iff] at hp hp1
  have hJ1 : singularFlux k₁ xStar₁ α β = k₁ xStar₁ / 4 := by
    rw [singularFlux]; split_ifs with h1 h2
    · exact absurd h1.1 (not_lt.mpr hp1.1.le)
    · exact absurd h2 (not_lt.mpr hp1.2.2.1.le)
    · rfl
  have hJ2 : singularFlux k₂ xStar₂ α β = k₂ xStar₂ / 4 := by
    rw [singularFlux]; split_ifs with h1 h2
    · exact absurd h1.1 (not_lt.mpr hp.1.le)
    · exact absurd h2 (not_lt.mpr hp.2.2.1.le)
    · rfl
  have hk1_neck_pos : 0 < k₁ xStar₁ := hk₁.pos hk₁.mem_Icc
  exact ⟨by linarith, by linarith⟩

/-- **Remark 8**: Continua of singular solutions along the three degenerate
bifurcation curves:
1. On `\gamma_{17}` (`0 < \alpha < \rho_c^0`, `\beta = \rho^\ast(\alpha)`), for every jump point
   `\xi_J \in [0, 1]` jumping from the lower branch to the upper branch at `\xi_J` produces a
   Hamiltonian-conserving singular profile connecting `\rho_0 = \alpha` to `\rho_1 = 1 - \beta`.
2. On `\gamma_{13} \cup \gamma_{24}` (`\alpha = \rho_c^0`, `1 - \rho_c^1 \le \beta < 1`), for
   every `\xi_J \in [0, x^\ast]` jumping from `\rho_c^-` to `S_c` at `\xi_J` connects
   `\rho_0 = \alpha` to `\rho_1 = k(x^\ast)/(4\beta k(1))` with flux `k(x^\ast)/4`.
3. On `\gamma_{37} \cup \gamma_{58}` (`\rho_c^0 \le \alpha < 1`, `\beta = 1 - \rho_c^1`), for
   every `\xi_J \in [x^\ast, 1]` jumping from `S_c` to `\rho_c^+` at `\xi_J` connects
   `\rho_0 = 1 - k(x^\ast)/(4\alpha k(0))` to `\rho_1 = 1 - \beta` with flux `k(x^\ast)/4`. -/
theorem degenerate_curves_continuum_singular_solutions {k : ℝ → ℝ} {xStar α β : ℝ}
    (hk : IsBottleneck k xStar) :
    (0 < α → α < canardEntryRho k xStar → β = alphaExitMap k xStar α →
      ∀ ξJ ∈ Icc (0 : ℝ) 1,
        let J₀ := k 0 * (α * (1 - α))
        let ρJ := fun ξ ↦ if ξ ≤ ξJ then lowerCritRoot (J₀ / k ξ) else upperCritRoot (J₀ / k ξ)
        k 0 * (α * (1 - α)) = J₀ ∧ k 1 * (β * (1 - β)) = J₀ ∧
          (∀ ξ ∈ Icc 0 1, k ξ * (ρJ ξ * (1 - ρJ ξ)) = J₀) ∧
          (ξJ = 1 → ρJ 0 = α) ∧ (ξJ = 0 → ρJ 1 = 1 - β)) ∧
    (α = canardEntryRho k xStar → 1 - canardExitRho k xStar ≤ β → β < 1 →
      ∀ ξJ ∈ Icc (0 : ℝ) xStar,
        let J₀ := k xStar / 4
        let ρ₁ := k xStar / (4 * β * k 1)
        let ρJ := fun ξ ↦ if ξ ≤ ξJ then canardLowerBranch k xStar ξ else canardOrbit k xStar ξ
        k 0 * (α * (1 - α)) = J₀ ∧ k 1 * (β * ρ₁) = J₀ ∧
          (∀ ξ ∈ Icc 0 1, k ξ * (ρJ ξ * (1 - ρJ ξ)) = J₀) ∧
          canardLowerBranch k xStar 0 = α ∧ canardOrbit k xStar 1 = 1 - canardExitRho k xStar) ∧
    (canardEntryRho k xStar ≤ α → α < 1 → β = 1 - canardExitRho k xStar →
      ∀ ξJ ∈ Icc xStar (1 : ℝ),
        let J₀ := k xStar / 4
        let ρ₀ := 1 - k xStar / (4 * α * k 0)
        let ρJ := fun ξ ↦ if ξ ≤ ξJ then canardOrbit k xStar ξ else canardUpperBranch k xStar ξ
        k 0 * (α * (1 - ρ₀)) = J₀ ∧ k 1 * (β * (1 - β)) = J₀ ∧
          (∀ ξ ∈ Icc 0 1, k ξ * (ρJ ξ * (1 - ρJ ξ)) = J₀) ∧
          canardOrbit k xStar 0 = 1 - canardEntryRho k xStar ∧
          canardUpperBranch k xStar 1 = 1 - β) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk0 : 0 < k 0 := hk.pos h0_mem
  have hk1 : 0 < k 1 := hk.pos h1_mem
  refine ⟨?_, ?_, ?_⟩
  · intro hα₀ hαc hβ_eq ξJ _
    have houter := reducedflow_outer_continuation hk ⟨hα₀.le, hαc⟩
    have hβ_is : β = lowerCritRoot ((k 0 * (α * (1 - α))) / k 1) := by
      rw [hβ_eq, alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
      congr 1; field_simp [hk1.ne']
    have hle4_1 : k 0 * (α * (1 - α)) / k 1 ≤ 1 / 4 := by
      rw [div_le_iff₀ hk1]; linarith [houter.1, hk.le h1_mem]
    have hβ_flux : k 1 * (β * (1 - β)) = k 0 * (α * (1 - α)) := by
      rw [hβ_is, lowerCritRoot_mul_one_sub hle4_1]; field_simp [hk1.ne']
    refine ⟨rfl, hβ_flux, fun ξ hξ ↦ ?_, fun h1eq ↦ ?_, fun h0eq ↦ ?_⟩
    · have hle4 : k 0 * (α * (1 - α)) / k ξ ≤ 1 / 4 := by
        rw [div_le_iff₀ (hk.pos hξ)]; linarith [houter.1, hk.le hξ]
      dsimp; split_ifs
      · rw [lowerCritRoot_mul_one_sub hle4, mul_div_cancel₀ _ (hk.pos hξ).ne']
      · rw [upperCritRoot_mul_one_sub hle4, mul_div_cancel₀ _ (hk.pos hξ).ne']
    · dsimp; split_ifs with hle
      · exact houter.2.2.1
      · linarith
    · dsimp; split_ifs with hle
      · linarith
      · rw [← one_sub_lowerCritRoot, ← hβ_is]
  · intro hα_eq _ _ ξJ _
    have hβ₀ : 0 < β := by linarith [canardExitRho_lt_one hk]
    have hα_flux : k 0 * (α * (1 - α)) = k xStar / 4 := by
      rw [hα_eq, canardEntryRho_mul_one_sub hk]; field_simp [hk0.ne']
    refine ⟨hα_flux, by field_simp [hβ₀.ne', hk1.ne'], fun ξ hξ ↦ ?_,
      by rw [hα_eq, canardEntryRho_def], (canardOrbit_endpoints hk).2.1⟩
    dsimp; split_ifs
    · exact canardLowerBranch_flux_eq hk hξ
    · exact canardOrbit_hamiltonian hk hξ
  · intro _ _ hβ_eq ξJ _
    have hα₀ : 0 < α := by linarith [canardEntryRho_pos hk]
    have hβ_flux : k 1 * (β * (1 - β)) = k xStar / 4 := by
      rw [hβ_eq]
      calc k 1 * ((1 - canardExitRho k xStar) * (1 - (1 - canardExitRho k xStar)))
        _ = k 1 * (canardExitRho k xStar * (1 - canardExitRho k xStar)) := by ring
        _ = k 1 * (k xStar / (4 * k 1)) := by rw [canardExitRho_mul_one_sub hk]
        _ = k xStar / 4 := by field_simp [hk1.ne']
    have hup1 : canardUpperBranch k xStar 1 =
        1 - (1 - canardExitRho k xStar) := by
      rw [canardExitRho_def, canardUpperBranch_def]; ring
    refine ⟨by field_simp [hα₀.ne', hk0.ne']; ring, hβ_flux, fun ξ hξ ↦ ?_,
      (canardOrbit_endpoints hk).1, by rw [hβ_eq]; exact hup1⟩
    dsimp; split_ifs
    · exact canardOrbit_hamiltonian hk hξ
    · exact canardUpperBranch_flux_eq hk hξ

/-- Singular conserved flux `\mathrm{J}_1(\alpha, \beta)` for a uniform unit-width channel
`k(\xi) \equiv 1` (Section 3, Remark 9, line 1316). -/
noncomputable def unitWidthSingularFlux (α β : ℝ) : ℝ :=
  if α ≤ 1 / 2 ∧ α ≤ β then α * (1 - α)
  else if β ≤ 1 / 2 ∧ β ≤ α then β * (1 - β)
  else 1 / 4

theorem unitWidthSingularFlux_def (α β : ℝ) :
    unitWidthSingularFlux α β =
      if α ≤ 1 / 2 ∧ α ≤ β then α * (1 - α)
      else if β ≤ 1 / 2 ∧ β ≤ α then β * (1 - β)
      else 1 / 4 := rfl

/-- **Section 3 (`Remark 9`, lines 1306–1317)**: For any bottleneck `k` with
unit endpoint widths `k(0) = k(1) = 1` and all `(\alpha, \beta)`, the singular conserved flux
satisfies both the three-branch piecewise formula `\mathrm{J}_k(\alpha, \beta)` and the
bottleneck saturation identity
`\mathrm{J}_k(\alpha, \beta) = \min\{\mathrm{J}_1(\alpha, \beta), \frac{1}{4}\min_\xi k(\xi)\}`
(correcting the missing `1/4` factor in line 1316 of `arXiv:2211.16652v1`). -/
theorem singularFlux_unit_endpoints {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hk0 : k 0 = 1) (hk1 : k 1 = 1) :
    singularFlux k xStar α β =
      (if α ≤ canardEntryRho k xStar ∧ α ≤ β then α * (1 - α)
       else if β ≤ 1 - canardExitRho k xStar ∧ β ≤ α then β * (1 - β)
       else k xStar / 4) ∧
    singularFlux k xStar α β = min (unitWidthSingularFlux α β) (k xStar / 4) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hrc0_flux : canardEntryRho k xStar * (1 - canardEntryRho k xStar) = k xStar / 4 := by
    have h0f := canardEntryRho_mul_one_sub hk; rw [hk0] at h0f; linarith
  have hrc1_flux : canardExitRho k xStar * (1 - canardExitRho k xStar) = k xStar / 4 := by
    have h1f := canardExitRho_mul_one_sub hk; rw [hk1] at h1f; linarith
  have hαmap : ∀ a, a < canardEntryRho k xStar → alphaExitMap k xStar a = a := by
    intro a ha
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd ha.le h)]
    rw [hk0, hk1, div_one, mul_one, lowerCritRoot_def]
    have hsq : Real.sqrt (1 - 4 * (a * (1 - a))) = 1 - 2 * a := by
      have hid : 1 - 4 * (a * (1 - a)) = (1 - 2 * a) ^ 2 := by ring
      rw [hid, Real.sqrt_sq (by linarith [ha.trans hrc0_lt])]
    linarith
  have hsymm : 1 - canardExitRho k xStar = canardEntryRho k xStar := by
    rw [canardExitRho_def, canardEntryRho_def, one_sub_canardUpperBranch,
      canardLowerBranch_def, canardLowerBranch_def, hk0, hk1]
  have hbranch : singularFlux k xStar α β =
      (if α ≤ canardEntryRho k xStar ∧ α ≤ β then α * (1 - α)
       else if β ≤ 1 - canardExitRho k xStar ∧ β ≤ α then β * (1 - β)
       else k xStar / 4) := by
    rw [singularFlux, hk0, hk1, one_mul, one_mul]
    by_cases hA : α ≤ canardEntryRho k xStar ∧ α ≤ β
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
      rcases eq_or_lt_of_le hA.1 with rfl | hα_lt
      · have hnot1 : ¬ (canardEntryRho k xStar < canardEntryRho k xStar ∧
            alphaExitMap k xStar (canardEntryRho k xStar) < β) := fun h ↦ h.1.false
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
        have hnot2 : ¬ β < 1 - canardExitRho k xStar := by linarith [hsymm, hA.2]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), hrc0_flux]
      · rcases eq_or_lt_of_le hA.2 with rfl | hβ_gt
        · have hnot1 : ¬ (α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < α) := by
            rintro ⟨_, hlt⟩; rw [hαmap α hα_lt] at hlt; exact lt_irrefl _ hlt
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
          have hβ_lt : α < 1 - canardExitRho k xStar := by linarith [hsymm, hα_lt]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hβ_lt h)
        · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα_lt, by rw [hαmap α hα_lt]; exact hβ_gt⟩ h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
      have hnot_lhs : ¬ (α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β) := by
        rintro ⟨hα_lt, hβ_gt⟩
        rw [hαmap α hα_lt] at hβ_gt
        exact hA ⟨hα_lt.le, hβ_gt.le⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs)]
      by_cases hB : β ≤ 1 - canardExitRho k xStar ∧ β ≤ α
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hB h)]
        rcases eq_or_lt_of_le hB.1 with heq | hβ_lt
        · have hnot2 : ¬ β < 1 - canardExitRho k xStar := by linarith
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), heq,
            show (1 - canardExitRho k xStar) * (1 - (1 - canardExitRho k xStar)) =
              canardExitRho k xStar * (1 - canardExitRho k xStar) by ring, hrc1_flux]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hβ_lt h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB)]
        have hnot_β : ¬ β < 1 - canardExitRho k xStar := by
          intro hβ_lt
          have hα_lt_β : α < β := by
            by_contra hle; push Not at hle; exact hB ⟨hβ_lt.le, hle⟩
          exact hA ⟨by linarith [hsymm, hβ_lt, hα_lt_β], hα_lt_β.le⟩
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_β
  refine ⟨hbranch, ?_⟩
  rw [hbranch, unitWidthSingularFlux]
  by_cases hA : α ≤ canardEntryRho k xStar ∧ α ≤ β
  · have hA1 : α ≤ 1 / 2 ∧ α ≤ β := ⟨hA.1.trans hrc0_lt.le, hA.2⟩
    conv_lhs => rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
    conv_rhs => arg 1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA1 h)]
    rw [min_eq_left]
    have hfac : canardEntryRho k xStar * (1 - canardEntryRho k xStar) - α * (1 - α) =
        (canardEntryRho k xStar - α) * (1 - (canardEntryRho k xStar + α)) := by ring
    have hnn : 0 ≤ (canardEntryRho k xStar - α) * (1 - (canardEntryRho k xStar + α)) :=
      mul_nonneg (sub_nonneg.mpr hA.1) (by linarith)
    linarith
  · conv_lhs => rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
    by_cases hB : β ≤ 1 - canardExitRho k xStar ∧ β ≤ α
    · have hB1 : ¬ (α ≤ 1 / 2 ∧ α ≤ β) := by
        rintro ⟨_, hαβ⟩
        exact hA ⟨by linarith [hsymm, hB.1, hαβ], hαβ⟩
      have hB2 : β ≤ 1 / 2 ∧ β ≤ α := ⟨by linarith [hB.1, hrc1_gt], hB.2⟩
      conv_lhs => rw [ite_eq_left_iff.mpr (fun h ↦ absurd hB h)]
      conv_rhs =>
        arg 1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB1), ite_eq_left_iff.mpr (fun h ↦ absurd hB2 h)]
      rw [min_eq_left]
      have hfac : canardExitRho k xStar * (1 - canardExitRho k xStar) - β * (1 - β) =
          ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) := by ring
      have hnn : 0 ≤ ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) :=
        mul_nonneg (sub_nonneg.mpr hB.1) (by linarith)
      linarith
    · conv_lhs => rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB)]
      symm; rw [min_eq_right]
      by_cases hU1 : α ≤ 1 / 2 ∧ α ≤ β
      · conv_rhs => rw [ite_eq_left_iff.mpr (fun h ↦ absurd hU1 h)]
        have hα_gt : canardEntryRho k xStar < α := by
          by_contra hle; push Not at hle; exact hA ⟨hle, hU1.2⟩
        have hfac : α * (1 - α) - canardEntryRho k xStar * (1 - canardEntryRho k xStar) =
            (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) := by ring
        have hnn : 0 ≤ (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) :=
          mul_nonneg (sub_nonneg.mpr hα_gt.le) (by linarith [hU1.1])
        linarith
      · conv_rhs => rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hU1)]
        by_cases hU2 : β ≤ 1 / 2 ∧ β ≤ α
        · conv_rhs => rw [ite_eq_left_iff.mpr (fun h ↦ absurd hU2 h)]
          have hβ_gt : 1 - canardExitRho k xStar < β := by
            by_contra hle; push Not at hle; exact hB ⟨hle, hU2.2⟩
          have hfac : β * (1 - β) - canardExitRho k xStar * (1 - canardExitRho k xStar) =
              (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) := by ring
          have hnn : 0 ≤ (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) :=
            mul_nonneg (sub_nonneg.mpr hβ_gt.le) (by linarith [hU2.1])
          linarith
        · conv_rhs => rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hU2)]
          linarith [hk.le h0_mem, hk0]

/-- **Counterexample to the missing `1/4` factor in Section 3 `Remark 9` (`main.tex:1316`)**:
for `k = unitEndBottleneck (3/4)` (`k(0) = k(1) = 1`, `min_\xi k(\xi) = 3/4`) and
`(\alpha, \beta) = (1/2, 1/2)`, `singularFlux` equals `3/16`, whereas omitting the `1/4` factor
gives `min (unitWidthSingularFlux (1/2) (1/2)) (k (1/2)) = 1/4`. -/
theorem singularFlux_unit_endpoints_missing_quarter_counterexample :
    IsBottleneck (unitEndBottleneck (3 / 4)) (1 / 2) ∧
      unitEndBottleneck (3 / 4) 0 = 1 ∧ unitEndBottleneck (3 / 4) 1 = 1 ∧
      singularFlux (unitEndBottleneck (3 / 4)) (1 / 2) (1 / 2) (1 / 2) ≠
        min (unitWidthSingularFlux (1 / 2) (1 / 2)) (unitEndBottleneck (3 / 4) (1 / 2)) := by
  have hk := isBottleneck_unitEndBottleneck (wM := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨hk, unitEndBottleneck_zero _, unitEndBottleneck_one _, ?_⟩
  have hflux := (singularFlux_unit_endpoints (α := 1 / 2) (β := 1 / 2) hk
    (unitEndBottleneck_zero _) (unitEndBottleneck_one _)).2
  rw [hflux, unitEndBottleneck_half, unitWidthSingularFlux_def]
  norm_num

end Papers.arxiv_2211_16652
