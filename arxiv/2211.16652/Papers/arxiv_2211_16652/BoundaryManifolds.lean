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

public import Papers.arxiv_2211_16652.CanardOrbits

/-!
# Boundary Manifolds, Special-Orbit Maps, and Parameter Partition

Formalizes the geometric boundary shooting manifolds, special-orbit endpoint maps
`\rho^\ast(\alpha)` and `\rho_\ast(\beta)`, 11 bifurcation curves `\gamma_{ij}`, and 8 open
parameter regions `\mathcal{G}_1, \dots, \mathcal{G}_8` of Section 2 of Annalisa Iuorio, Gaspard
Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram, *Canards in a bottleneck*
(`arXiv:2211.16652v1`).

## Main declarations

- **Boundary lines, layer projections, and evolved bottleneck sets
  (`\eqref{eq:LR}`–`\eqref{eq:r_12}`)**: `leftBoundaryThreshold`, `rightBoundaryThreshold`,
  `leftBoundaryLine`, `rightBoundaryLine`, `leftEquilibriumPoint`, `rightEquilibriumPoint`,
  `leftLayerProjection`, `rightLayerProjection`, `leftAtBottleneck`, `rightAtBottleneck`,
  `leftEquilAtBottleneck`, `rightEquilAtBottleneck`,
  `foldedSaddle_mem_leftAtBottleneck_iff`, `foldedSaddle_mem_rightAtBottleneck_iff`.
- **Special-orbit endpoint maps (`\eqref{eq:sp_rho}`), 11 boundary curves (`\eqref{eq:g_bound}`),
  and 8 open regions (`\eqref{eq:regions}`)**: `alphaExitMap`, `betaEntryMap`,
  `alpha_eq_one_sub_betaEntryMap_iff`, `alpha_lt_one_sub_betaEntryMap_iff`,
  `boundaryCurve12`..`boundaryCurve78`, `regionG1`..`regionG8`, `paramRegion`,
  `paramRegion_subset_unitSquare`, `paramRegion_pairwise_disjoint`.

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`), Section 2
  (`\eqref{eq:LR}`–`\eqref{eq:r_12}`, `\eqref{eq:sp_rho}`, `\eqref{eq:g_bound}`,
  `\eqref{eq:regions}`).

## Formalization notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2211_16652

open Metric Real Set
open scoped Topology

/-! ## 1. Admissible Boundary Lines, Layer Projections, and Evolved Bottleneck Sets -/

/-- Left admissible boundary density threshold `\rho_\alpha` (`\eqref{eq:rho_alpha}`). -/
noncomputable def leftBoundaryThreshold (α : ℝ) : ℝ :=
  if α ≤ 1 / 2 then α else 1 - 1 / (4 * α)

theorem leftBoundaryThreshold_def (α : ℝ) :
    leftBoundaryThreshold α = if α ≤ 1 / 2 then α else 1 - 1 / (4 * α) := rfl

/-- Right admissible boundary density threshold `\rho_\beta` (`\eqref{eq:rho_beta}`). -/
noncomputable def rightBoundaryThreshold (β : ℝ) : ℝ :=
  if β ≤ 1 / 2 then 1 - β else 1 / (4 * β)

theorem rightBoundaryThreshold_def (β : ℝ) :
    rightBoundaryThreshold β = if β ≤ 1 / 2 then 1 - β else 1 / (4 * β) := rfl

/-- Admissible left boundary segment `\mathcal{L}` at `\xi = 0` (`\eqref{eq:LR}`). -/
def leftBoundaryLine (α : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ s ∈ Icc (leftBoundaryThreshold α) 1, p = (α * (1 - s), 0, s) }

/-- Admissible right boundary segment `\mathcal{R}` at `\xi = 1` (`\eqref{eq:LR}`). -/
def rightBoundaryLine (β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ t ∈ Icc 0 (rightBoundaryThreshold β), p = (β * t, 1, t) }

/-- Intersection point `l = (\alpha(1 - \alpha), 0, \alpha)` of `\mathcal{L}` with `\mathcal{C}_0`
(`\eqref{eq:p_l}`). -/
def leftEquilibriumPoint (α : ℝ) : ℝ × ℝ × ℝ := (α * (1 - α), 0, α)

/-- Intersection point `r = (\beta(1 - \beta), 1, 1 - \beta)` of `\mathcal{R}` with `\mathcal{C}_0`
(`\eqref{eq:p_r}`). -/
def rightEquilibriumPoint (β : ℝ) : ℝ × ℝ × ℝ := (β * (1 - β), 1, 1 - β)

/-- Layer-evolved entrance curve `\mathcal{L}^+ \subset \mathcal{C}_0^a \cup F` at `\xi = 0`
(`\eqref{eq:L+}`). -/
noncomputable def leftLayerProjection (α : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ s ∈ Icc (leftBoundaryThreshold α) 1, p = (α * (1 - s), 0, upperCritRoot (α * (1 - s))) }

/-- Backward layer-evolved exit curve `\mathcal{R}^- \subset \mathcal{C}_0^r \cup F` at `\xi = 1`
(`\eqref{eq:R-}`). -/
noncomputable def rightLayerProjection (β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ t ∈ Icc 0 (rightBoundaryThreshold β), p = (β * t, 1, lowerCritRoot (β * t)) }

/-- Forward reduced evolution `\mathcal{L}_{\xi^\ast}^+` at `\xi = x^\ast`
(`\eqref{eq:L+_rast}`). -/
noncomputable def leftAtBottleneck (k : ℝ → ℝ) (xStar α : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ s ∈ Icc (leftBoundaryThreshold α) 1,
    k 0 * (α * (1 - s)) ≤ k xStar / 4 ∧
      p = (k 0 * (α * (1 - s)) / k xStar, xStar, upperCritRoot (k 0 * (α * (1 - s)) / k xStar)) }

/-- Backward reduced evolution `\mathcal{R}_{\xi^\ast}^-` at `\xi = x^\ast`
(`\eqref{eq:R-_rast}`). -/
noncomputable def rightAtBottleneck (k : ℝ → ℝ) (xStar β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ t ∈ Icc 0 (rightBoundaryThreshold β),
    k 1 * (β * t) ≤ k xStar / 4 ∧
      p = (k 1 * (β * t) / k xStar, xStar, lowerCritRoot (k 1 * (β * t) / k xStar)) }

/-- Forward reduced evolution `l_{\xi^\ast}` of `l` for `\alpha < 1/2` (`\eqref{eq:l_12}`). -/
noncomputable def leftEquilAtBottleneck (k : ℝ → ℝ) (xStar α : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | α < 1 / 2 ∧ k 0 * (α * (1 - α)) ≤ k xStar / 4 ∧
    p = (k 0 * (α * (1 - α)) / k xStar, xStar, lowerCritRoot (k 0 * (α * (1 - α)) / k xStar)) }

/-- Backward reduced evolution `r_{\xi^\ast}` of `r` for `\beta < 1/2` (`\eqref{eq:r_12}`). -/
noncomputable def rightEquilAtBottleneck (k : ℝ → ℝ) (xStar β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p | β < 1 / 2 ∧ k 1 * (β * (1 - β)) ≤ k xStar / 4 ∧
    p = (k 1 * (β * (1 - β)) / k xStar, xStar, upperCritRoot (k 1 * (β * (1 - β)) / k xStar)) }

/-- For `\alpha \in (0, 1)`, `\rho_\alpha \in (0, 1)` and `4\alpha(1 - s) \le 1` on
`[\rho_\alpha, 1]`. -/
theorem leftBoundaryThreshold_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < leftBoundaryThreshold α ∧ leftBoundaryThreshold α < 1 ∧
      ∀ s ∈ Icc (leftBoundaryThreshold α) 1, 4 * (α * (1 - s)) ≤ 1 := by
  rw [leftBoundaryThreshold_def]
  split_ifs with hle
  · refine ⟨hα₀, hα₁, fun s hs ↦ ?_⟩
    have hq : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    nlinarith [hs.1]
  · push Not at hle
    have h4α : 0 < 4 * α := by positivity
    refine ⟨?_, ?_, fun s hs ↦ ?_⟩
    · rw [sub_pos, div_lt_one h4α]; linarith
    · linarith [div_pos one_pos h4α]
    · have h1 : 1 - s ≤ 1 / (4 * α) := by linarith [hs.1]
      have h2 := mul_le_mul_of_nonneg_left h1 hα₀.le
      have h3 : α * (1 / (4 * α)) = 1 / 4 := by field_simp [hα₀.ne']
      linarith

/-- For `\beta \in (0, 1)`, `\rho_\beta \in (0, 1)` and `4\beta t \le 1` on `[0, \rho_\beta]`. -/
theorem rightBoundaryThreshold_bounds {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < rightBoundaryThreshold β ∧ rightBoundaryThreshold β < 1 ∧
      ∀ t ∈ Icc 0 (rightBoundaryThreshold β), 4 * (β * t) ≤ 1 := by
  rw [rightBoundaryThreshold_def]
  split_ifs with hle
  · refine ⟨by linarith, by linarith, fun t ht ↦ ?_⟩
    have hq : β * (1 - β) ≤ 1 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
    nlinarith [ht.2]
  · push Not at hle
    have h4β : 0 < 4 * β := by positivity
    refine ⟨div_pos one_pos h4β, ?_, fun t ht ↦ ?_⟩
    · rw [div_lt_one h4β]; linarith
    · have h2 := mul_le_mul_of_nonneg_left ht.2 hβ₀.le
      have h3 : β * (1 / (4 * β)) = 1 / 4 := by field_simp [hβ₀.ne']
      linarith

/-- Characterization of when the folded saddle `p^\ast` belongs to `\mathcal{L}_{\xi^\ast}^+`
(equivalently `\alpha \ge \rho_c^0`) and when `l_{\xi^\ast}` is nonempty (`\alpha \le \rho_c^0`). -/
theorem foldedSaddle_mem_leftAtBottleneck_iff {k : ℝ → ℝ} {xStar α : ℝ}
    (hk : IsBottleneck k xStar) (hα₀ : 0 < α) :
    foldedSaddlePoint xStar ∈ leftAtBottleneck k xStar α ↔ canardEntryRho k xStar ≤ α := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hk0 : 0 < k 0 := hk.pos h0
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc0_flux := canardEntryRho_mul_one_sub hk
  constructor
  · rintro ⟨s, hs, _, heq⟩
    have hfst : 1 / 4 = k 0 * (α * (1 - s)) / k xStar := (Prod.ext_iff.mp heq).1
    have hflux : k 0 * (α * (1 - s)) = k xStar / 4 := by
      field_simp [hkx.ne'] at hfst; linarith
    by_contra hlt; push Not at hlt
    have hα_le : α ≤ 1 / 2 := (hlt.trans hrc0_lt).le
    have hs_ge : α ≤ s := by
      have ht := hs.1
      rw [leftBoundaryThreshold_def] at ht
      split_ifs at ht
      exact ht
    have hq1 : α * (1 - s) ≤ α * (1 - α) := by nlinarith
    have hq2 : α * (1 - α) < canardEntryRho k xStar * (1 - canardEntryRho k xStar) := by
      have hfac : canardEntryRho k xStar * (1 - canardEntryRho k xStar) - α * (1 - α) =
          (canardEntryRho k xStar - α) * (1 - (canardEntryRho k xStar + α)) := by ring
      have hpos : 0 < (canardEntryRho k xStar - α) * (1 - (canardEntryRho k xStar + α)) :=
        mul_pos (sub_pos.mpr hlt) (by linarith)
      linarith
    have hlt_flux : k 0 * (α * (1 - s)) < k xStar / 4 := by
      calc k 0 * (α * (1 - s)) ≤ k 0 * (α * (1 - α)) := mul_le_mul_of_nonneg_left hq1 hk0.le
        _ < k 0 * (canardEntryRho k xStar * (1 - canardEntryRho k xStar)) :=
            mul_lt_mul_of_pos_left hq2 hk0
        _ = k 0 * (k xStar / (4 * k 0)) := by rw [hrc0_flux]
        _ = k xStar / 4 := by field_simp [hk0.ne']
    linarith
  · intro hge
    set s : ℝ := 1 - k xStar / (4 * α * k 0)
    have hflux : k 0 * (α * (1 - s)) = k xStar / 4 := by
      dsimp [s]; field_simp [hα₀.ne', hk0.ne']; ring
    have hs_le1 : s ≤ 1 := by
      dsimp [s]; linarith [div_pos hkx (show 0 < 4 * α * k 0 by positivity)]
    have hs_ge_thr : leftBoundaryThreshold α ≤ s := by
      rw [leftBoundaryThreshold_def]
      split_ifs with hle
      · have hq : canardEntryRho k xStar * (1 - canardEntryRho k xStar) ≤ α * (1 - α) := by
          have hfac : α * (1 - α) - canardEntryRho k xStar * (1 - canardEntryRho k xStar) =
              (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) := by ring
          have hnn : 0 ≤ (α - canardEntryRho k xStar) * (1 - (α + canardEntryRho k xStar)) :=
            mul_nonneg (sub_nonneg.mpr hge) (by linarith)
          linarith
        have h1 : k xStar / (4 * k 0) ≤ α * (1 - α) := hrc0_flux ▸ hq
        have h2 : k xStar / (4 * α * k 0) ≤ 1 - α := by
          rw [div_le_iff₀ (show 0 < 4 * α * k 0 by positivity)]
          have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * k 0 by positivity)
          have h4 : 4 * k 0 * (k xStar / (4 * k 0)) = k xStar := by field_simp [hk0.ne']
          linarith
        dsimp [s]; linarith
      · push Not at hle
        dsimp [s]
        have hdiv : k xStar / (4 * α * k 0) ≤ 1 / (4 * α) := by
          have heq : k xStar / (4 * α * k 0) = (k xStar / k 0) / (4 * α) := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right ((div_le_one hk0).mpr hk.lt_zero.le) (by positivity)
        linarith
    refine ⟨s, ⟨hs_ge_thr, hs_le1⟩, by linarith, ?_⟩
    have hj : k 0 * (α * (1 - s)) / k xStar = 1 / 4 := by
      rw [hflux]; field_simp [hkx.ne']
    ext
    · simp [foldedSaddlePoint_fst, hj]
    · simp [foldedSaddlePoint_snd_fst]
    · simp [foldedSaddlePoint_snd_snd, hj, upperCritRoot_def]

theorem foldedSaddle_mem_rightAtBottleneck_iff {k : ℝ → ℝ} {xStar β : ℝ}
    (hk : IsBottleneck k xStar) (hβ₀ : 0 < β) :
    foldedSaddlePoint xStar ∈ rightAtBottleneck k xStar β ↔ 1 - canardExitRho k xStar ≤ β := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk1 : 0 < k 1 := hk.pos h1
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hrc1_flux := canardExitRho_mul_one_sub hk
  constructor
  · rintro ⟨t, ht, _, heq⟩
    have hfst : 1 / 4 = k 1 * (β * t) / k xStar := (Prod.ext_iff.mp heq).1
    have hflux : k 1 * (β * t) = k xStar / 4 := by
      field_simp [hkx.ne'] at hfst; linarith
    by_contra hlt; push Not at hlt
    have hβ_le : β ≤ 1 / 2 := by linarith
    have ht_le : t ≤ 1 - β := by
      have htb := ht.2
      rw [rightBoundaryThreshold_def] at htb
      split_ifs at htb
      exact htb
    have hq1 : β * t ≤ β * (1 - β) := mul_le_mul_of_nonneg_left ht_le hβ₀.le
    have hq2 : β * (1 - β) < canardExitRho k xStar * (1 - canardExitRho k xStar) := by
      have hfac : canardExitRho k xStar * (1 - canardExitRho k xStar) - β * (1 - β) =
          ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) := by ring
      have hpos : 0 < ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) :=
        mul_pos (sub_pos.mpr hlt) (by linarith)
      linarith
    have hlt_flux : k 1 * (β * t) < k xStar / 4 := by
      calc k 1 * (β * t) ≤ k 1 * (β * (1 - β)) := mul_le_mul_of_nonneg_left hq1 hk1.le
        _ < k 1 * (canardExitRho k xStar * (1 - canardExitRho k xStar)) :=
            mul_lt_mul_of_pos_left hq2 hk1
        _ = k 1 * (k xStar / (4 * k 1)) := by rw [hrc1_flux]
        _ = k xStar / 4 := by field_simp [hk1.ne']
    linarith
  · intro hge
    set t : ℝ := k xStar / (4 * β * k 1)
    have hflux : k 1 * (β * t) = k xStar / 4 := by
      dsimp [t]; field_simp [hβ₀.ne', hk1.ne']
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have ht_le_thr : t ≤ rightBoundaryThreshold β := by
      rw [rightBoundaryThreshold_def]
      split_ifs with hle
      · have hq : canardExitRho k xStar * (1 - canardExitRho k xStar) ≤ β * (1 - β) := by
          have hfac : β * (1 - β) - canardExitRho k xStar * (1 - canardExitRho k xStar) =
              (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) := by ring
          have hnn : 0 ≤ (β - (1 - canardExitRho k xStar)) * (canardExitRho k xStar - β) :=
            mul_nonneg (sub_nonneg.mpr hge) (by linarith)
          linarith
        have h1 : k xStar / (4 * k 1) ≤ β * (1 - β) := hrc1_flux ▸ hq
        dsimp [t]
        rw [div_le_iff₀ (show 0 < 4 * β * k 1 by positivity)]
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * k 1 by positivity)
        have h3 : 4 * k 1 * (k xStar / (4 * k 1)) = k xStar := by field_simp [hk1.ne']
        linarith
      · push Not at hle
        dsimp [t]
        have heq : k xStar / (4 * β * k 1) = (k xStar / k 1) / (4 * β) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right ((div_le_one hk1).mpr hk.lt_one.le) (by positivity)
    refine ⟨t, ⟨ht_nn, ht_le_thr⟩, by linarith, ?_⟩
    have hj : k 1 * (β * t) / k xStar = 1 / 4 := by
      rw [hflux]; field_simp [hkx.ne']
    ext
    · simp [foldedSaddlePoint_fst, hj]
    · simp [foldedSaddlePoint_snd_fst]
    · simp [foldedSaddlePoint_snd_snd, hj, lowerCritRoot_def]

/-! ## 2. Special-Orbit Endpoint Maps `\rho^\ast(\alpha)`, `\rho_\ast(\beta)` and 8 Regions -/

/-- Special-orbit exit map `\rho^\ast(\alpha)` (`\eqref{eq:sp_rho}`). -/
noncomputable def alphaExitMap (k : ℝ → ℝ) (xStar α : ℝ) : ℝ :=
  if α ≤ canardEntryRho k xStar then lowerCritRoot (α * (1 - α) * (k 0 / k 1))
  else upperCritRoot (α * (1 - α) * (k 0 / k 1))

theorem alphaExitMap_def (k : ℝ → ℝ) (xStar α : ℝ) :
    alphaExitMap k xStar α =
      if α ≤ canardEntryRho k xStar then lowerCritRoot (α * (1 - α) * (k 0 / k 1))
      else upperCritRoot (α * (1 - α) * (k 0 / k 1)) := rfl

/-- Special-orbit entrance map `\rho_\ast(\beta)` (`\eqref{eq:sp_rho}`). -/
noncomputable def betaEntryMap (k : ℝ → ℝ) (xStar β : ℝ) : ℝ :=
  if β ≤ 1 - canardExitRho k xStar then upperCritRoot (β * (1 - β) * (k 1 / k 0))
  else lowerCritRoot (β * (1 - β) * (k 1 / k 0))

theorem betaEntryMap_def (k : ℝ → ℝ) (xStar β : ℝ) :
    betaEntryMap k xStar β =
      if β ≤ 1 - canardExitRho k xStar then upperCritRoot (β * (1 - β) * (k 1 / k 0))
      else lowerCritRoot (β * (1 - β) * (k 1 / k 0)) := rfl

private lemma bottleneck_endpoint_data {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    0 < k 0 ∧ 0 < k 1 ∧ canardEntryRho k xStar < 1 / 2 ∧ 1 / 2 < canardExitRho k xStar :=
  ⟨hk.pos (left_mem_Icc.mpr zero_le_one), hk.pos (right_mem_Icc.mpr zero_le_one),
    canardEntryRho_lt_half hk, half_lt_canardExitRho hk⟩

/-- Bounds `0 < \rho^\ast(\alpha) < 1 - \rho_c^1 < 1/2` for `0 < \alpha < \rho_c^0`. -/
theorem alphaExitMap_bounds {k : ℝ → ℝ} {xStar α : ℝ} (hk : IsBottleneck k xStar)
    (hα₀ : 0 < α) (hαc : α < canardEntryRho k xStar) :
    0 < alphaExitMap k xStar α ∧ alphaExitMap k xStar α < 1 - canardExitRho k xStar := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨hk0, hk1, hrc0_lt, _⟩ := bottleneck_endpoint_data hk
  have hα₁ : α < 1 := by linarith
  have hq_pos : 0 < α * (1 - α) * (k 0 / k 1) :=
    mul_pos (mul_pos hα₀ (sub_pos.mpr hα₁)) (div_pos hk0 hk1)
  have hq_lt : 4 * (α * (1 - α) * (k 0 / k 1)) < k xStar / k 1 := by
    have hq_α : α * (1 - α) < canardEntryRho k xStar * (1 - canardEntryRho k xStar) := by
      have hfac : canardEntryRho k xStar * (1 - canardEntryRho k xStar) - α * (1 - α) =
          (canardEntryRho k xStar - α) * (1 - (canardEntryRho k xStar + α)) := by ring
      have hpos : 0 < (canardEntryRho k xStar - α) * (1 - (canardEntryRho k xStar + α)) :=
        mul_pos (sub_pos.mpr hαc) (by linarith)
      linarith
    have hrc0_flux := canardEntryRho_mul_one_sub hk
    calc 4 * (α * (1 - α) * (k 0 / k 1))
      _ < 4 * (canardEntryRho k xStar * (1 - canardEntryRho k xStar) * (k 0 / k 1)) := by
          gcongr
      _ = 4 * ((k xStar / (4 * k 0)) * (k 0 / k 1)) := by rw [hrc0_flux]
      _ = k xStar / k 1 := by field_simp [hk0.ne', hk1.ne']
  rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
  rw [lowerCritRoot_def]
  refine ⟨?_, ?_⟩
  · have hrt_lt : Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    linarith
  · rw [canardExitRho_def, canardUpperBranch_def]
    have hrt_gt : Real.sqrt (1 - k xStar / k 1) <
        Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one hk1).mpr (hk.le h1))) (by linarith)
    linarith

/-- Bounds `1/2 < 1 - \rho_c^0 < \rho_\ast(\beta) < 1` for `0 < \beta < 1 - \rho_c^1`. -/
theorem betaEntryMap_bounds {k : ℝ → ℝ} {xStar β : ℝ} (hk : IsBottleneck k xStar)
    (hβ₀ : 0 < β) (hβc : β < 1 - canardExitRho k xStar) :
    1 - canardEntryRho k xStar < betaEntryMap k xStar β ∧ betaEntryMap k xStar β < 1 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨hk0, hk1, _, hrc1_gt⟩ := bottleneck_endpoint_data hk
  have hβ₁ : β < 1 := by linarith
  have hq_pos : 0 < β * (1 - β) * (k 1 / k 0) :=
    mul_pos (mul_pos hβ₀ (sub_pos.mpr hβ₁)) (div_pos hk1 hk0)
  have hq_lt : 4 * (β * (1 - β) * (k 1 / k 0)) < k xStar / k 0 := by
    have hq_β : β * (1 - β) < canardExitRho k xStar * (1 - canardExitRho k xStar) := by
      have hfac : canardExitRho k xStar * (1 - canardExitRho k xStar) - β * (1 - β) =
          ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) := by ring
      have hpos : 0 < ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) :=
        mul_pos (sub_pos.mpr hβc) (by linarith)
      linarith
    have hrc1_flux := canardExitRho_mul_one_sub hk
    calc 4 * (β * (1 - β) * (k 1 / k 0))
      _ < 4 * (canardExitRho k xStar * (1 - canardExitRho k xStar) * (k 1 / k 0)) := by gcongr
      _ = 4 * ((k xStar / (4 * k 1)) * (k 1 / k 0)) := by rw [hrc1_flux]
      _ = k xStar / k 0 := by field_simp [hk0.ne', hk1.ne']
  rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
  rw [upperCritRoot_def]
  refine ⟨?_, ?_⟩
  · rw [canardEntryRho_def, canardLowerBranch_def]
    have hrt_gt : Real.sqrt (1 - k xStar / k 0) <
        Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one hk0).mpr (hk.le h0))) (by linarith)
    linarith
  · have hrt_lt : Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    linarith

/-- Equivalence `\alpha = 1 - \rho_\ast(\beta) \iff \beta = \rho^\ast(\alpha)` (`line 828`) for
`0 < \alpha < \rho_c^0` and `0 < \beta < 1 - \rho_c^1`. -/
theorem alpha_eq_one_sub_betaEntryMap_iff {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hα₀ : 0 < α) (hαc : α < canardEntryRho k xStar)
    (hβ₀ : 0 < β) (hβc : β < 1 - canardExitRho k xStar) :
    α = 1 - betaEntryMap k xStar β ↔ β = alphaExitMap k xStar α := by
  obtain ⟨hk0, hk1, hrc0_lt, hrc1_gt⟩ := bottleneck_endpoint_data hk
  have hα_half : α < 1 / 2 := hαc.trans hrc0_lt
  have hβ_half : β < 1 / 2 := by linarith
  have hq_α_lt : α * (1 - α) * (k 0 / k 1) ≤ 1 / 4 := by
    have h1 := (alphaExitMap_bounds hk hα₀ hαc).2
    by_contra hgt; push Not at hgt
    have hrt0 : Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)] at h1
    rw [lowerCritRoot_def, hrt0] at h1; linarith
  have hq_β_lt : β * (1 - β) * (k 1 / k 0) ≤ 1 / 4 := by
    have h1 := (betaEntryMap_bounds hk hβ₀ hβc).1
    by_contra hgt; push Not at hgt
    have hrt0 : Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)] at h1
    rw [upperCritRoot_def, hrt0] at h1; linarith
  constructor
  · intro hEq
    have h1 : betaEntryMap k xStar β = 1 - α := by linarith
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)] at h1
    have hquad : (1 - α) * (1 - (1 - α)) = β * (1 - β) * (k 1 / k 0) :=
      h1 ▸ upperCritRoot_mul_one_sub hq_β_lt
    have hquad' : β * (1 - β) = α * (1 - α) * (k 0 / k 1) := by
      field_simp [hk0.ne', hk1.ne'] at hquad ⊢; linarith
    rcases (quad_eq_iff_critRoot hq_α_lt).mp hquad' with hlo | hhi
    · rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]; exact hlo
    · exfalso; linarith [half_le_upperCritRoot (α * (1 - α) * (k 0 / k 1)), hβ_half]
  · intro hEq
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)] at hEq
    have hquad : β * (1 - β) = α * (1 - α) * (k 0 / k 1) :=
      hEq ▸ lowerCritRoot_mul_one_sub hq_α_lt
    have hquad' : (1 - α) * (1 - (1 - α)) = β * (1 - β) * (k 1 / k 0) := by
      field_simp [hk0.ne', hk1.ne'] at hquad ⊢; linarith
    rcases (quad_eq_iff_critRoot hq_β_lt).mp hquad' with hlo | hhi
    · exfalso; linarith [lowerCritRoot_le_half (β * (1 - β) * (k 1 / k 0)), hα_half]
    · rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]; linarith

/-- Ordering equivalence `\alpha < 1 - \rho_\ast(\beta) \iff \beta < \rho^\ast(\alpha)` on
`(0, \rho_c^0) \times (0, 1 - \rho_c^1)`. -/
theorem alpha_lt_one_sub_betaEntryMap_iff {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hα₀ : 0 < α) (hαc : α < canardEntryRho k xStar)
    (hβ₀ : 0 < β) (hβc : β < 1 - canardExitRho k xStar) :
    α < 1 - betaEntryMap k xStar β ↔ alphaExitMap k xStar α < β := by
  obtain ⟨hk0, hk1, hrc0_lt, hrc1_gt⟩ := bottleneck_endpoint_data hk
  have hα_half : α < 1 / 2 := hαc.trans hrc0_lt
  have hβ_half : β < 1 / 2 := by linarith
  have hq_α_lt : α * (1 - α) * (k 0 / k 1) < 1 / 4 := by
    have hlt := (alphaExitMap_bounds hk hα₀ hαc).2
    have h1_lt : 1 - canardExitRho k xStar < 1 / 2 := by linarith
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)] at hlt
    have hlo : lowerCritRoot (α * (1 - α) * (k 0 / k 1)) < 1 / 2 := by linarith
    rw [lowerCritRoot_def] at hlo
    have hrt_pos : 0 < Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) := by linarith
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - 4 * (α * (1 - α) * (k 0 / k 1)) by
      by_contra hnp; push Not at hnp
      rw [Real.sqrt_eq_zero_of_nonpos hnp.le] at hrt_pos; linarith)
    nlinarith [sq_pos_of_pos hrt_pos]
  have hq_β_lt : β * (1 - β) * (k 1 / k 0) < 1 / 4 := by
    have hgt := (betaEntryMap_bounds hk hβ₀ hβc).1
    have h1_gt : 1 / 2 < 1 - canardEntryRho k xStar := by linarith
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)] at hgt
    have hhi : 1 / 2 < upperCritRoot (β * (1 - β) * (k 1 / k 0)) := by linarith
    rw [upperCritRoot_def] at hhi
    have hrt_pos : 0 < Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) := by linarith
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - 4 * (β * (1 - β) * (k 1 / k 0)) by
      by_contra hnp; push Not at hnp
      rw [Real.sqrt_eq_zero_of_nonpos hnp.le] at hrt_pos; linarith)
    nlinarith [sq_pos_of_pos hrt_pos]
  rw [alphaExitMap_def, betaEntryMap_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
  rw [lowerCritRoot_def, upperCritRoot_def]
  have hrt_α_pos : 0 < Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) :=
    Real.sqrt_pos.mpr (by linarith)
  have hrt_β_pos : 0 < Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsq_α : Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) ^ 2 =
      1 - 4 * (α * (1 - α) * (k 0 / k 1)) := Real.sq_sqrt (by linarith)
  have hsq_β : Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) ^ 2 =
      1 - 4 * (β * (1 - β) * (k 1 / k 0)) := Real.sq_sqrt (by linarith)
  constructor
  · intro hlt
    have h1 : Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) < 1 - 2 * α := by linarith
    have h2 : (Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0)))) ^ 2 < (1 - 2 * α) ^ 2 :=
      pow_lt_pow_left₀ h1 hrt_β_pos.le two_ne_zero
    rw [hsq_β] at h2
    have hflux_lt : α * (1 - α) * (k 0 / k 1) < β * (1 - β) := by
      have h3 : α * (1 - α) < β * (1 - β) * (k 1 / k 0) := by linarith
      have h4 := mul_lt_mul_of_pos_right h3 (div_pos hk0 hk1)
      have h5 : β * (1 - β) * (k 1 / k 0) * (k 0 / k 1) = β * (1 - β) := by
        field_simp [hk0.ne', hk1.ne']
      linarith
    have hsq_lt : (1 - 2 * β) ^ 2 < (Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1)))) ^ 2 := by
      rw [hsq_α]; linarith
    have h3 : 1 - 2 * β < Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) := by
      nlinarith [hrt_α_pos]
    rw [div_lt_iff₀ zero_lt_two]
    linarith [show β * 2 = 2 * β by ring]
  · intro hlt
    rw [div_lt_iff₀ zero_lt_two] at hlt
    have h1 : 1 - 2 * β < Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) := by
      linarith [show β * 2 = 2 * β by ring]
    have h2 : (1 - 2 * β) ^ 2 < (Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1)))) ^ 2 :=
      pow_lt_pow_left₀ h1 (by linarith) two_ne_zero
    rw [hsq_α] at h2
    have hflux_lt : α * (1 - α) < β * (1 - β) * (k 1 / k 0) := by
      have h3 : α * (1 - α) * (k 0 / k 1) < β * (1 - β) := by
        linarith [show (1 - 2 * β) ^ 2 = 1 - 4 * (β * (1 - β)) by ring]
      have h4 := mul_lt_mul_of_pos_right h3 (div_pos hk1 hk0)
      have h5 : α * (1 - α) * (k 0 / k 1) * (k 1 / k 0) = α * (1 - α) := by
        field_simp [hk0.ne', hk1.ne']
      linarith
    have hsq_lt : (Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0)))) ^ 2 < (1 - 2 * α) ^ 2 := by
      rw [hsq_β]; linarith [show (1 - 2 * α) ^ 2 = 1 - 4 * (α * (1 - α)) by ring]
    have h3 : Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) < 1 - 2 * α := by
      nlinarith [hrt_β_pos]
    have h4 : (1 + Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0)))) / 2 < 1 - α := by
      rw [div_lt_iff₀ zero_lt_two]
      linarith [show (1 - α) * 2 = 2 - 2 * α by ring]
    linarith

/-! ## 3. The 11 Bifurcation Curves `\gamma_{ij}` and 8 Parameter Regions `\mathcal{G}_k` -/

/-- Bifurcation curve `\gamma_{12}` separating `\mathcal{G}_1` and `\mathcal{G}_2`. -/
def boundaryCurve12 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 ≤ canardEntryRho k xStar ∧ p.2 = 1 - alphaExitMap k xStar p.1 }

/-- Bifurcation curve `\gamma_{13}` separating `\mathcal{G}_1` and `\mathcal{G}_3`. -/
def boundaryCurve13 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = canardEntryRho k xStar ∧
    1 - canardExitRho k xStar ≤ p.2 ∧ p.2 ≤ canardExitRho k xStar }

/-- Bifurcation curve `\gamma_{17}` separating `\mathcal{G}_1` and `\mathcal{G}_7`. -/
def boundaryCurve17 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = 1 - betaEntryMap k xStar p.2 ∧ 0 < p.2 ∧ p.2 ≤ 1 - canardExitRho k xStar }

/-- Bifurcation curve `\gamma_{24}` separating `\mathcal{G}_2` and `\mathcal{G}_4`. -/
def boundaryCurve24 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = canardEntryRho k xStar ∧ canardExitRho k xStar ≤ p.2 ∧ p.2 < 1 }

/-- Bifurcation curve `\gamma_{34}` separating `\mathcal{G}_3` and `\mathcal{G}_4`. -/
def boundaryCurve34 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | canardEntryRho k xStar ≤ p.1 ∧
    p.1 ≤ 1 - canardEntryRho k xStar ∧ p.2 = canardExitRho k xStar }

/-- Bifurcation curve `\gamma_{35}` separating `\mathcal{G}_3` and `\mathcal{G}_5`. -/
def boundaryCurve35 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = 1 - canardEntryRho k xStar ∧
    1 - canardExitRho k xStar ≤ p.2 ∧ p.2 ≤ canardExitRho k xStar }

/-- Bifurcation curve `\gamma_{37}` separating `\mathcal{G}_3` and `\mathcal{G}_7`. -/
def boundaryCurve37 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | canardEntryRho k xStar ≤ p.1 ∧
    p.1 ≤ 1 - canardEntryRho k xStar ∧ p.2 = 1 - canardExitRho k xStar }

/-- Bifurcation curve `\gamma_{46}` separating `\mathcal{G}_4` and `\mathcal{G}_6`. -/
def boundaryCurve46 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = 1 - canardEntryRho k xStar ∧ canardExitRho k xStar ≤ p.2 ∧ p.2 < 1 }

/-- Bifurcation curve `\gamma_{56}` separating `\mathcal{G}_5` and `\mathcal{G}_6`. -/
def boundaryCurve56 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 1 - canardEntryRho k xStar ≤ p.1 ∧ p.1 < 1 ∧ p.2 = canardExitRho k xStar }

/-- Bifurcation curve `\gamma_{58}` separating `\mathcal{G}_5` and `\mathcal{G}_8`. -/
def boundaryCurve58 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 1 - canardEntryRho k xStar ≤ p.1 ∧ p.1 < 1 ∧ p.2 = 1 - canardExitRho k xStar }

/-- Bifurcation curve `\gamma_{78}` separating `\mathcal{G}_7` and `\mathcal{G}_8`. -/
def boundaryCurve78 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = betaEntryMap k xStar p.2 ∧ 0 < p.2 ∧ p.2 ≤ 1 - canardExitRho k xStar }

/-- Closed junction endpoints of `\gamma_{12}`, `\gamma_{17}`, and `\gamma_{78}` at
`(\rho_c^0, \rho_c^1)`, `(\rho_c^0, 1 - \rho_c^1)`, and `(1 - \rho_c^0, 1 - \rho_c^1)`. -/
theorem boundaryCurve_closed_endpoints {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    (canardEntryRho k xStar, canardExitRho k xStar) ∈ boundaryCurve12 k xStar ∧
      (canardEntryRho k xStar, 1 - canardExitRho k xStar) ∈ boundaryCurve17 k xStar ∧
      (1 - canardEntryRho k xStar, 1 - canardExitRho k xStar) ∈ boundaryCurve78 k xStar := by
  have hk0 : 0 < k 0 := hk.pos (left_mem_Icc.mpr zero_le_one)
  have hk1 : 0 < k 1 := hk.pos (right_mem_Icc.mpr zero_le_one)
  have hrc0_pos : 0 < canardEntryRho k xStar := canardEntryRho_pos hk
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hrc1_lt : canardExitRho k xStar < 1 := canardExitRho_lt_one hk
  have hα_exit : alphaExitMap k xStar (canardEntryRho k xStar) = 1 - canardExitRho k xStar := by
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      canardEntryRho_mul_one_sub hk,
      show k xStar / (4 * k 0) * (k 0 / k 1) = (k xStar / (4 * k 1)) by field_simp [hk0.ne'],
      lowerCritRoot_def, canardExitRho_def, canardUpperBranch_def]
    have h4 : 4 * (k xStar / (4 * k 1)) = k xStar / k 1 := by ring
    rw [h4]; ring
  have hβ_entry : betaEntryMap k xStar (1 - canardExitRho k xStar) =
      1 - canardEntryRho k xStar := by
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      show (1 - canardExitRho k xStar) *
        (1 - (1 - canardExitRho k xStar)) = canardExitRho k xStar * (1 - canardExitRho k xStar)
        by ring, canardExitRho_mul_one_sub hk,
      show k xStar / (4 * k 1) * (k 1 / k 0) = k xStar / (4 * k 0) by field_simp [hk1.ne'],
      upperCritRoot_def, canardEntryRho_def, canardLowerBranch_def]
    have h4 : 4 * (k xStar / (4 * k 0)) = k xStar / k 0 := by ring
    rw [h4]; ring
  refine ⟨⟨hrc0_pos, le_rfl, by rw [hα_exit, sub_sub_cancel]⟩,
    ⟨by rw [hβ_entry, sub_sub_cancel], sub_pos.mpr hrc1_lt, le_rfl⟩,
    ⟨hβ_entry.symm, sub_pos.mpr hrc1_lt, le_rfl⟩⟩

/-- Open parameter region `\mathcal{G}_1` (`\eqref{eq:regions}`). -/
def regionG1 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < canardEntryRho k xStar ∧
    alphaExitMap k xStar p.1 < p.2 ∧ p.2 < 1 - alphaExitMap k xStar p.1 }

/-- Open parameter region `\mathcal{G}_2` (`\eqref{eq:regions}`). -/
def regionG2 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < canardEntryRho k xStar ∧ 1 - alphaExitMap k xStar p.1 < p.2 ∧ p.2 < 1 }

/-- Open parameter region `\mathcal{G}_3` (`\eqref{eq:regions}`). -/
def regionG3 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | canardEntryRho k xStar < p.1 ∧ p.1 < 1 - canardEntryRho k xStar ∧
    1 - canardExitRho k xStar < p.2 ∧ p.2 < canardExitRho k xStar }

/-- Open parameter region `\mathcal{G}_4` (`\eqref{eq:regions}`). -/
def regionG4 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | canardEntryRho k xStar < p.1 ∧ p.1 < 1 - canardEntryRho k xStar ∧
    canardExitRho k xStar < p.2 ∧ p.2 < 1 }

/-- Open parameter region `\mathcal{G}_5` (`\eqref{eq:regions}`). -/
def regionG5 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 1 - canardEntryRho k xStar < p.1 ∧ p.1 < 1 ∧
    1 - canardExitRho k xStar < p.2 ∧ p.2 < canardExitRho k xStar }

/-- Open parameter region `\mathcal{G}_6` (`\eqref{eq:regions}`). -/
def regionG6 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 1 - canardEntryRho k xStar < p.1 ∧ p.1 < 1 ∧ canardExitRho k xStar < p.2 ∧ p.2 < 1 }

/-- Open parameter region `\mathcal{G}_7` (`\eqref{eq:regions}`). -/
def regionG7 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | 1 - betaEntryMap k xStar p.2 < p.1 ∧ p.1 < betaEntryMap k xStar p.2 ∧
    0 < p.2 ∧ p.2 < 1 - canardExitRho k xStar }

/-- Open parameter region `\mathcal{G}_8` (`\eqref{eq:regions}`). -/
def regionG8 (k : ℝ → ℝ) (xStar : ℝ) : Set (ℝ × ℝ) :=
  { p | betaEntryMap k xStar p.2 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 - canardExitRho k xStar }

/-- Indexed family of the 8 parameter regions `\mathcal{G}_1, \dots, \mathcal{G}_8`
(`i : Fin 8`). -/
def paramRegion (k : ℝ → ℝ) (xStar : ℝ) (i : Fin 8) : Set (ℝ × ℝ) :=
  match i with
  | 0 => regionG1 k xStar
  | 1 => regionG2 k xStar
  | 2 => regionG3 k xStar
  | 3 => regionG4 k xStar
  | 4 => regionG5 k xStar
  | 5 => regionG6 k xStar
  | 6 => regionG7 k xStar
  | 7 => regionG8 k xStar

theorem regionG1_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG1 k xStar = { p : ℝ × ℝ | 0 < p.1 ∧ p.1 < canardEntryRho k xStar ∧
      alphaExitMap k xStar p.1 < p.2 ∧ p.2 < 1 - alphaExitMap k xStar p.1 } := rfl
theorem regionG2_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG2 k xStar = { p : ℝ × ℝ | 0 < p.1 ∧ p.1 < canardEntryRho k xStar ∧
      1 - alphaExitMap k xStar p.1 < p.2 ∧ p.2 < 1 } := rfl
theorem regionG3_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG3 k xStar = { p : ℝ × ℝ | canardEntryRho k xStar < p.1 ∧
      p.1 < 1 - canardEntryRho k xStar ∧
      1 - canardExitRho k xStar < p.2 ∧ p.2 < canardExitRho k xStar } := rfl
theorem regionG4_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG4 k xStar = { p : ℝ × ℝ | canardEntryRho k xStar < p.1 ∧
      p.1 < 1 - canardEntryRho k xStar ∧ canardExitRho k xStar < p.2 ∧ p.2 < 1 } := rfl
theorem regionG5_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG5 k xStar = { p : ℝ × ℝ | 1 - canardEntryRho k xStar < p.1 ∧ p.1 < 1 ∧
      1 - canardExitRho k xStar < p.2 ∧ p.2 < canardExitRho k xStar } := rfl
theorem regionG6_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG6 k xStar = { p : ℝ × ℝ | 1 - canardEntryRho k xStar < p.1 ∧ p.1 < 1 ∧
      canardExitRho k xStar < p.2 ∧ p.2 < 1 } := rfl
theorem regionG7_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG7 k xStar = { p : ℝ × ℝ | 1 - betaEntryMap k xStar p.2 < p.1 ∧
      p.1 < betaEntryMap k xStar p.2 ∧ 0 < p.2 ∧ p.2 < 1 - canardExitRho k xStar } := rfl
theorem regionG8_def (k : ℝ → ℝ) (xStar : ℝ) :
    regionG8 k xStar = { p : ℝ × ℝ | betaEntryMap k xStar p.2 < p.1 ∧ p.1 < 1 ∧
      0 < p.2 ∧ p.2 < 1 - canardExitRho k xStar } := rfl

@[simp, grind =] theorem mem_regionG1_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG1 k xStar ↔ 0 < α ∧ α < canardEntryRho k xStar ∧
      alphaExitMap k xStar α < β ∧ β < 1 - alphaExitMap k xStar α := Iff.rfl
@[simp, grind =] theorem mem_regionG2_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG2 k xStar ↔ 0 < α ∧ α < canardEntryRho k xStar ∧
      1 - alphaExitMap k xStar α < β ∧ β < 1 := Iff.rfl
@[simp, grind =] theorem mem_regionG3_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG3 k xStar ↔ canardEntryRho k xStar < α ∧ α < 1 - canardEntryRho k xStar ∧
      1 - canardExitRho k xStar < β ∧ β < canardExitRho k xStar := Iff.rfl
@[simp, grind =] theorem mem_regionG4_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG4 k xStar ↔ canardEntryRho k xStar < α ∧ α < 1 - canardEntryRho k xStar ∧
      canardExitRho k xStar < β ∧ β < 1 := Iff.rfl
@[simp, grind =] theorem mem_regionG5_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG5 k xStar ↔ 1 - canardEntryRho k xStar < α ∧ α < 1 ∧
      1 - canardExitRho k xStar < β ∧ β < canardExitRho k xStar := Iff.rfl
@[simp, grind =] theorem mem_regionG6_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG6 k xStar ↔ 1 - canardEntryRho k xStar < α ∧ α < 1 ∧
      canardExitRho k xStar < β ∧ β < 1 := Iff.rfl
@[simp, grind =] theorem mem_regionG7_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG7 k xStar ↔ 1 - betaEntryMap k xStar β < α ∧
      α < betaEntryMap k xStar β ∧ 0 < β ∧ β < 1 - canardExitRho k xStar := Iff.rfl
@[simp, grind =] theorem mem_regionG8_iff {k : ℝ → ℝ} {xStar α β : ℝ} :
    (α, β) ∈ regionG8 k xStar ↔ betaEntryMap k xStar β < α ∧ α < 1 ∧
      0 < β ∧ β < 1 - canardExitRho k xStar := Iff.rfl

@[simp, grind =] theorem paramRegion_zero (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 0 = regionG1 k xStar := rfl
@[simp, grind =] theorem paramRegion_one (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 1 = regionG2 k xStar := rfl
@[simp, grind =] theorem paramRegion_two (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 2 = regionG3 k xStar := rfl
@[simp, grind =] theorem paramRegion_three (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 3 = regionG4 k xStar := rfl
@[simp, grind =] theorem paramRegion_four (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 4 = regionG5 k xStar := rfl
@[simp, grind =] theorem paramRegion_five (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 5 = regionG6 k xStar := rfl
@[simp, grind =] theorem paramRegion_six (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 6 = regionG7 k xStar := rfl
@[simp, grind =] theorem paramRegion_seven (k : ℝ → ℝ) (xStar : ℝ) :
    paramRegion k xStar 7 = regionG8 k xStar := rfl

/-- Every parameter region `\mathcal{G}_i` (`i = 1, \dots, 8`) lies inside `(0, 1)^2`. -/
theorem paramRegion_subset_unitSquare {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar)
    (i : Fin 8) : paramRegion k xStar i ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := by
  have hrc0_pos : 0 < canardEntryRho k xStar := canardEntryRho_pos hk
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hrc1_lt : canardExitRho k xStar < 1 := canardExitRho_lt_one hk
  fin_cases i <;> intro ⟨α, β⟩ hp <;>
    dsimp only [paramRegion, regionG1, regionG2, regionG3, regionG4,
      regionG5, regionG6, regionG7, regionG8] at hp
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have hb := alphaExitMap_bounds hk h1 h2
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith [hb.1], by linarith [hb.1]⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have hb := alphaExitMap_bounds hk h1 h2
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith [hb.2], h4⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h4⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨⟨by linarith, h2⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have hb := betaEntryMap_bounds hk h3 h4
    exact ⟨⟨by linarith [hb.2], by linarith [hb.2]⟩, ⟨h3, by linarith⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    have hb := betaEntryMap_bounds hk h3 h4
    exact ⟨⟨by linarith [hb.1], h2⟩, ⟨h3, by linarith⟩⟩

private lemma not_mem_G1_and_G7 {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hα₀ : 0 < α) (hαc : α < canardEntryRho k xStar)
    (hβ_lo : alphaExitMap k xStar α < β) (hβ_hi : β < 1 - alphaExitMap k xStar α)
    (hα_lo : 1 - betaEntryMap k xStar β < α) (hα_hi : α < betaEntryMap k xStar β)
    (hβ₀ : 0 < β) (hβc : β < 1 - canardExitRho k xStar) : False := by
  have hk0 : 0 < k 0 := hk.pos (left_mem_Icc.mpr zero_le_one)
  have hk1 : 0 < k 1 := hk.pos (right_mem_Icc.mpr zero_le_one)
  have hq_α : α * (1 - α) * (k 0 / k 1) ≤ 1 / 4 := by
    have hlt := (alphaExitMap_bounds hk hα₀ hαc).2
    have h1_lt : 1 - canardExitRho k xStar < 1 / 2 := by linarith [half_lt_canardExitRho hk]
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)] at hlt
    have hlo : lowerCritRoot (α * (1 - α) * (k 0 / k 1)) < 1 / 2 := by linarith
    rw [lowerCritRoot_def] at hlo
    have hrt_pos : 0 < Real.sqrt (1 - 4 * (α * (1 - α) * (k 0 / k 1))) := by linarith
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - 4 * (α * (1 - α) * (k 0 / k 1)) by
      by_contra hnp; push Not at hnp
      rw [Real.sqrt_eq_zero_of_nonpos hnp.le] at hrt_pos; linarith)
    nlinarith [sq_pos_of_pos hrt_pos]
  have hq_β : β * (1 - β) * (k 1 / k 0) ≤ 1 / 4 := by
    have hgt := (betaEntryMap_bounds hk hβ₀ hβc).1
    have h1_gt : 1 / 2 < 1 - canardEntryRho k xStar := by linarith [canardEntryRho_lt_half hk]
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)] at hgt
    have hhi : 1 / 2 < upperCritRoot (β * (1 - β) * (k 1 / k 0)) := by linarith
    rw [upperCritRoot_def] at hhi
    have hrt_pos : 0 < Real.sqrt (1 - 4 * (β * (1 - β) * (k 1 / k 0))) := by linarith
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - 4 * (β * (1 - β) * (k 1 / k 0)) by
      by_contra hnp; push Not at hnp
      rw [Real.sqrt_eq_zero_of_nonpos hnp.le] at hrt_pos; linarith)
    nlinarith [sq_pos_of_pos hrt_pos]
  have hflux_α : alphaExitMap k xStar α * (1 - alphaExitMap k xStar α) =
      α * (1 - α) * (k 0 / k 1) := by
    rw [alphaExitMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hαc.le h)]
    exact lowerCritRoot_mul_one_sub hq_α
  have hflux_β : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) =
      β * (1 - β) * (k 1 / k 0) := by
    rw [betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
    exact upperCritRoot_mul_one_sub hq_β
  have hJ1 : α * (1 - α) * k 0 < β * (1 - β) * k 1 := by
    have hpos : 0 < (β - alphaExitMap k xStar α) * ((1 - alphaExitMap k xStar α) - β) :=
      mul_pos (sub_pos.mpr hβ_lo) (sub_pos.mpr hβ_hi)
    have hq : α * (1 - α) * (k 0 / k 1) < β * (1 - β) := by nlinarith
    have hm := mul_lt_mul_of_pos_right hq hk1
    have hid : α * (1 - α) * (k 0 / k 1) * k 1 = α * (1 - α) * k 0 := by field_simp [hk1.ne']
    linarith
  have hJ2 : β * (1 - β) * k 1 < α * (1 - α) * k 0 := by
    have hpos : 0 < (α - (1 - betaEntryMap k xStar β)) * (betaEntryMap k xStar β - α) :=
      mul_pos (sub_pos.mpr hα_lo) (sub_pos.mpr hα_hi)
    have hq : β * (1 - β) * (k 1 / k 0) < α * (1 - α) := by nlinarith
    have hm := mul_lt_mul_of_pos_right hq hk0
    have hid : β * (1 - β) * (k 1 / k 0) * k 0 = β * (1 - β) * k 1 := by field_simp [hk0.ne']
    linarith
  linarith

/-- Mutual disjointness of the 8 open parameter regions `\mathcal{G}_1, \dots, \mathcal{G}_8`. -/
theorem paramRegion_pairwise_disjoint {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar)
    {i j : Fin 8} (hij : i ≠ j) :
    Disjoint (paramRegion k xStar i) (paramRegion k xStar j) := by
  rw [Set.disjoint_left]
  intro ⟨α, β⟩ hi hj
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  fin_cases i <;> fin_cases j <;>
    dsimp only [paramRegion, regionG1, regionG2, regionG3, regionG4,
      regionG5, regionG6, regionG7, regionG8] at hi hj <;>
    try exact absurd rfl hij
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := hi
    obtain ⟨g1, g2, g3, g4⟩ := hj
    dsimp only at h1 h2 h3 h4 g1 g2 g3 g4
    first
    | linarith
    | (have ha := (alphaExitMap_bounds (α := α) hk h1 h2).2; linarith)
    | (have ha := (alphaExitMap_bounds (α := α) hk g1 g2).2; linarith)
    | (have hb := (betaEntryMap_bounds (β := β) hk h3 h4).1; linarith)
    | (have hb := (betaEntryMap_bounds (β := β) hk g3 g4).1; linarith)
    | exact not_mem_G1_and_G7 (α := α) (β := β) hk h1 h2 h3 h4 g1 g2 g3 g4
    | exact not_mem_G1_and_G7 (α := α) (β := β) hk g1 g2 g3 g4 h1 h2 h3 h4

end Papers.arxiv_2211_16652
