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

public import Papers.arxiv_2211_16652.ReflectionSymmetry
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2211_16652.RiccatiBlowUp

/-!
# Quadratic Bottleneck Bounds and Conserved Flux Convergence in Canard Regimes (`Case 2`)

Establishes two-sided quadratic coercivity `c_k (x - x^\ast)^2 \le k(x) - k(x^\ast) \le
C_k (x - x^\ast)^2` around the nondegenerate bottleneck minimum `x^\ast` and proves
`O(\varepsilon)` convergence of the conserved flux `J_\varepsilon` to the critical folded-saddle
value `k(x^\ast)/4` throughout the four canard parameter regions `\mathcal{G}_3, \dots,
\mathcal{G}_6` of Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram,
*Canards in a bottleneck* (`arXiv:2211.16652v1`, Section 2, `\label{thm:k}` Case 2).

## Main declarations

- `Papers.arxiv_2211_16652.isBottleneck_quadratic_bounds`
- `Papers.arxiv_2211_16652.riccati_left_supercritical_crossing`
- `Papers.arxiv_2211_16652.case2_flux_bound`

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`), Section 2
  (`\label{thm:k}`, Case 2).

## Formalization notes

- None.
-/

public section

open Filter Metric Real Set
open scoped Topology

namespace Papers.arxiv_2211_16652

/-- **Two-sided quadratic coercivity of a nondegenerate bottleneck**: under `IsBottleneck k xStar`,
there exist `\delta_k > 0` and `0 < c_k \le C_k` such that `[x^\ast - \delta_k, x^\ast + \delta_k]
\subseteq (0, 1)`, `c_k (x - x^\ast)^2 \le k(x) - k(x^\ast) \le C_k (x - x^\ast)^2` on
`[x^\ast - \delta_k, x^\ast + \delta_k]`, and `c_k (x - x^\ast)^2 \le k(x) - k(x^\ast)` across
all of `[0, 1]`. -/
theorem isBottleneck_quadratic_bounds {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    ∃ δ_k > 0, ∃ c_k > 0, ∃ C_k > 0,
      Icc (xStar - δ_k) (xStar + δ_k) ⊆ Ioo 0 1 ∧
      (∀ x ∈ Icc (xStar - δ_k) (xStar + δ_k),
        c_k * (x - xStar) ^ 2 ≤ k x - k xStar ∧ k x - k xStar ≤ C_k * (x - xStar) ^ 2) ∧
      (∀ x ∈ Icc 0 1, c_k * (x - xStar) ^ 2 ≤ k x - k xStar) := by
  let d₂ : ℝ := deriv (deriv k) xStar
  have hd₂ : 0 < d₂ := hk.deriv2_pos
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 xStar := isOpen_Ioo.mem_nhds hk.mem_Ioo
  have hk_succ := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ)) isOpen_Ioo).mp
    (hk.contDiffOn.mono Ioo_subset_Icc_self)
  have hdk_within : HasDerivWithinAt (deriv k) d₂ (Ioo 0 1) xStar := by
    have h1 := (hk_succ.2.2.differentiableOn one_ne_zero xStar hk.mem_Ioo).hasDerivWithinAt
    rwa [derivWithin_of_mem_nhds hnhds] at h1
  have hdk_deriv : HasDerivAt (deriv k) d₂ xStar := hdk_within.hasDerivAt hnhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hdk_deriv) (d₂ / 2) (half_pos hd₂)
  let δ_k : ℝ := min (δ₁ / 2) (min (xStar / 2) ((1 - xStar) / 2))
  have hδk_pos : 0 < δ_k :=
    lt_min (half_pos hδ₁_pos) (lt_min (half_pos hk.mem_Ioo.1) (half_pos (sub_pos.mpr hk.mem_Ioo.2)))
  have hsub_Ioo : Icc (xStar - δ_k) (xStar + δ_k) ⊆ Ioo 0 1 := fun x hx ↦ by
    have hle1 : δ_k ≤ xStar / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : δ_k ≤ (1 - xStar) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hx.1, hk.mem_Ioo.1], by linarith [hx.2, hk.mem_Ioo.2]⟩
  have hlocal : ∀ x ∈ Icc (xStar - δ_k) (xStar + δ_k),
      (d₂ / 4) * (x - xStar) ^ 2 ≤ k x - k xStar ∧
        k x - k xStar ≤ (3 * d₂ / 4) * (x - xStar) ^ 2 := by
    intro x hx
    rcases eq_or_ne x xStar with rfl | hne
    · simp
    have hdiff_on : ∀ t ∈ uIcc xStar x, DifferentiableAt ℝ k t := fun t ht ↦ by
      have ht_mem : t ∈ Icc (xStar - δ_k) (xStar + δ_k) := by
        rw [Set.uIcc, Set.mem_Icc] at ht
        rcases le_total xStar x with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at ht
          exact ⟨by linarith [ht.1, hδk_pos], ht.2.trans hx.2⟩
        · rw [min_eq_right hle, max_eq_left hle] at ht
          exact ⟨hx.1.trans ht.1, by linarith [ht.2, hδk_pos]⟩
      exact (hk_succ.1 t (hsub_Ioo ht_mem)).differentiableAt (isOpen_Ioo.mem_nhds (hsub_Ioo ht_mem))
    let g₁ : ℝ → ℝ := fun t ↦ k t - k xStar
    let g₂ : ℝ → ℝ := fun t ↦ (t - xStar) ^ 2
    have hg₁_d : ∀ t ∈ uIcc xStar x, HasDerivAt g₁ (deriv k t) t := fun t ht ↦
      (hdiff_on t ht).hasDerivAt.sub_const (k xStar)
    have hg₂_d : ∀ t ∈ uIcc xStar x, HasDerivAt g₂ (2 * (t - xStar)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - xStar) 1 t := (hasDerivAt_id t).sub_const xStar
      exact (hlin.pow 2).congr_deriv (by ring)
    have hcauchy : ∃ ξ ∈ uIoo xStar x,
        (g₂ x - g₂ xStar) * deriv k ξ = (g₁ x - g₁ xStar) * (2 * (ξ - xStar)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g₁ (deriv k) hlt
          (fun t ht ↦
            (hg₁_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₁_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
          g₂ (fun t ↦ 2 * (t - xStar))
          (fun t ht ↦
            (hg₂_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₂_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
        refine ⟨ξ, by rw [uIoo_of_gt hlt]; exact hξ, ?_⟩
        linarith
      · obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g₁ (deriv k) hgt
          (fun t ht ↦ (hg₁_d t (Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₁_d t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
          g₂ (fun t ↦ 2 * (t - xStar))
          (fun t ht ↦ (hg₂_d t (Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₂_d t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
        refine ⟨ξ, by rw [uIoo_of_lt hgt]; exact hξ, heq⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hcauchy
    have hξ_ne : ξ ≠ xStar := by intro hEq; subst hEq; simp at hξ_mem
    have hξ_dist : dist ξ xStar < δ₁ := by
      rw [Real.dist_eq]
      rw [Set.uIoo, Set.mem_Ioo] at hξ_mem
      rcases le_total xStar x with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hξ_mem
        rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]
        have h1 : δ_k ≤ δ₁ / 2 := min_le_left _ _
        linarith [hx.2]
      · rw [min_eq_right hle, max_eq_left hle] at hξ_mem
        rw [abs_of_neg (sub_neg.mpr hξ_mem.2)]
        have h1 : δ_k ≤ δ₁ / 2 := min_le_left _ _
        linarith [hx.1]
    have hξ_bd := hδ₁ hξ_ne hξ_dist
    rw [slope_def_field, hk.deriv_eq_zero, sub_zero, Real.dist_eq] at hξ_bd
    have hslope_bds := abs_lt.mp hξ_bd
    have hξ_sub_ne : ξ - xStar ≠ 0 := sub_ne_zero.mpr hξ_ne
    have hratio_eq : k x - k xStar = (deriv k ξ / (ξ - xStar)) * ((x - xStar) ^ 2 / 2) := by
      have hg1 : g₁ x - g₁ xStar = k x - k xStar := by dsimp [g₁]; ring
      have hg2 : g₂ x - g₂ xStar = (x - xStar) ^ 2 := by dsimp [g₂]; ring
      rw [hg1, hg2] at hξ_eq
      field_simp [hξ_sub_ne] at hξ_eq ⊢
      linarith
    have hsq_nn : 0 ≤ (x - xStar) ^ 2 / 2 := by positivity
    rw [hratio_eq]
    refine ⟨?_, ?_⟩
    · calc (d₂ / 4) * (x - xStar) ^ 2
        _ = (d₂ / 2) * ((x - xStar) ^ 2 / 2) := by ring
        _ ≤ (deriv k ξ / (ξ - xStar)) * ((x - xStar) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by linarith [hslope_bds.1]) hsq_nn
    · calc (deriv k ξ / (ξ - xStar)) * ((x - xStar) ^ 2 / 2)
        _ ≤ (3 * d₂ / 2) * ((x - xStar) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by linarith [hslope_bds.2]) hsq_nn
        _ = (3 * d₂ / 4) * (x - xStar) ^ 2 := by ring
  let S_out : Set ℝ := Icc (0 : ℝ) (xStar - δ_k) ∪ Icc (xStar + δ_k) 1
  have hS_comp : IsCompact S_out := isCompact_Icc.union isCompact_Icc
  have hS_sub : S_out ⊆ Icc 0 1 := by
    have h0_lt : 0 < xStar - δ_k := (hsub_Ioo ⟨le_rfl, by linarith⟩).1
    have h1_lt : xStar + δ_k < 1 := (hsub_Ioo ⟨by linarith, le_rfl⟩).2
    exact union_subset (Icc_subset_Icc_right (by linarith [h1_lt]))
      (Icc_subset_Icc_left (by linarith [h0_lt]))
  have hS_ne : S_out.Nonempty := ⟨0, Or.inl ⟨le_rfl, (hsub_Ioo ⟨le_rfl, by linarith⟩).1.le⟩⟩
  have hdiff_cont : ContinuousOn (fun x ↦ k x - k xStar) S_out :=
    (hk.contDiffOn.continuousOn.sub continuousOn_const).mono hS_sub
  obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := hS_comp.exists_isMinOn hS_ne hdiff_cont
  have hx_min_ne : x_min ≠ xStar := by
    rintro rfl
    rcases hx_min_mem with ⟨_, hle1⟩ | ⟨hle2, _⟩ <;> linarith
  let m_out : ℝ := k x_min - k xStar
  have hm_pos : 0 < m_out := sub_pos.mpr (hk.lt_of_ne (hS_sub hx_min_mem) hx_min_ne)
  let c_k : ℝ := min (d₂ / 4) m_out
  let C_k : ℝ := 3 * d₂ / 4
  refine ⟨δ_k, hδk_pos, c_k, lt_min (by positivity) hm_pos, C_k, by positivity,
    hsub_Ioo, fun x hx ↦ ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hlocal x hx).1, (hlocal x hx).2⟩, fun x hx ↦ ?_⟩
  by_cases hwin : x ∈ Icc (xStar - δ_k) (xStar + δ_k)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hlocal x hwin).1
  · have hx_out : x ∈ S_out := by
      rw [mem_Icc, not_and_or] at hwin
      rcases hwin with h1 | h2
      · exact Or.inl ⟨hx.1, by linarith⟩
      · exact Or.inr ⟨by linarith, hx.2⟩
    have hsq_le1 : (x - xStar) ^ 2 ≤ 1 := by
      have habs : |x - xStar| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hk.mem_Ioo.2],
        by linarith [hx.2, hk.mem_Ioo.1]⟩
      nlinarith [sq_abs (x - xStar), abs_nonneg (x - xStar)]
    calc c_k * (x - xStar) ^ 2
      _ ≤ m_out * 1 := mul_le_mul (min_le_right _ _) hsq_le1 (sq_nonneg _) hm_pos.le
      _ = m_out := mul_one _
      _ ≤ k x - k xStar := hx_min_le hx_out

private lemma riccati_linear_ramp_entry {k : ℝ → ℝ} {ε J m₀ η_L s_jump : ℝ} {ρ : ℝ → ℝ}
    (hε_pos : 0 < ε) (hm₀_pos : 0 < m₀) (hm₀_lt : m₀ < 1 / 2)
    (hηL_pos : 0 < η_L) (hs_pos : 0 < s_jump)
    (hs_eta : s_jump ≤ 3 * η_L ^ 2 / 4) (hs_m : s_jump ≤ m₀ * (1 - m₀))
    (hsub : Icc 0 (2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) * ε) ⊆ Icc 0 1)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ t ∈ Icc 0 (2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) * ε),
      ε * derivWithin ρ (Icc 0 1) t = ρ t * (1 - ρ t) - J / k t)
    (hJk_0 : ∀ t ∈ Icc 0 (2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) * ε),
      J / k t ≤ m₀ * (1 - m₀) - 3 * s_jump / 4)
    (hJk_bL : ∀ t ∈ Icc 0 (2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) * ε),
      J / k t ≤ 1 / 4 - η_L ^ 2)
    (hinit : m₀ ≤ ρ 0) :
    1 / 2 + η_L / 2 ≤ ρ (2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) * ε) := by
  set t₁ : ℝ := 2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) * ε
  have ht₁_pos : 0 < t₁ := by
    have : 0 < 1 / 2 + η_L / 2 - m₀ := by linarith only [hm₀_lt, hηL_pos]
    positivity
  by_contra hlt_t₁
  push Not at hlt_t₁
  let gap : ℝ := min ((1 / 2 + η_L / 2 - ρ t₁) / 2) (s_jump / 8)
  have hgap_pos : 0 < gap := lt_min (half_pos (sub_pos.mpr hlt_t₁)) (by positivity)
  have hgap_le_s : gap ≤ s_jump / 8 := min_le_right _ _
  let u : ℝ → ℝ := fun t ↦ m₀ - gap + (s_jump / (2 * ε)) * t
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 t₁) :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffOn
  have hu_slope_t₁ : (s_jump / (2 * ε)) * t₁ = 1 / 2 + η_L / 2 - m₀ := by
    dsimp [t₁]; field_simp [hε_pos.ne', hs_pos.ne']
  have hu_t₁_gt : ρ t₁ < u t₁ := by
    have hgap_half : gap ≤ (1 / 2 + η_L / 2 - ρ t₁) / 2 := min_le_left _ _
    dsimp [u]; rw [hu_slope_t₁]; linarith only [hlt_t₁, hgap_half]
  have hcomp := riccati_ge_of_strict_subsolution hsub hε_pos hρ_cd hρ_ode hu_cd
    (by dsimp [u]; linarith only [hinit, hgap_pos]) (fun t ht ↦ ?_) t₁ ⟨ht₁_pos.le, le_rfl⟩
  · linarith only [hcomp, hu_t₁_gt]
  · have hu_d : HasDerivWithinAt u (s_jump / (2 * ε)) (Icc 0 t₁) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ (s_jump / (2 * ε)) * s)
          ((s_jump / (2 * ε)) * 1) (Icc 0 t₁) t :=
        (hasDerivWithinAt_id t (Icc 0 t₁)).const_mul _
      simpa [u] using h1.const_add (m₀ - gap)
    rw [hu_d.derivWithin ((uniqueDiffOn_Icc ht₁_pos).uniqueDiffWithinAt ht)]
    have heps_mul : ε * (s_jump / (2 * ε)) = s_jump / 2 := by field_simp [hε_pos.ne']
    rw [heps_mul]
    have hu_ge : m₀ - gap ≤ u t := by
      have hnn : 0 ≤ (s_jump / (2 * ε)) * t := mul_nonneg (by positivity) ht.1
      dsimp [u]; linarith only [hnn]
    have hu_le : u t ≤ 1 / 2 + η_L / 2 := by
      have hle : (s_jump / (2 * ε)) * t ≤ (s_jump / (2 * ε)) * t₁ :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      dsimp [u]; linarith only [hle, hu_slope_t₁, hgap_pos]
    have hquad_lo : u t * (1 - u t) ≥
        min ((m₀ - gap) * (1 - (m₀ - gap))) ((1 / 2 + η_L / 2) * (1 - (1 / 2 + η_L / 2))) := by
      have hfac1 : u t * (1 - u t) - (m₀ - gap) * (1 - (m₀ - gap)) =
          (u t - (m₀ - gap)) * (1 - (u t + (m₀ - gap))) := by ring
      have hfac2 : u t * (1 - u t) - (1 / 2 + η_L / 2) * (1 - (1 / 2 + η_L / 2)) =
          ((1 / 2 + η_L / 2) - u t) * ((u t + (1 / 2 + η_L / 2)) - 1) := by ring
      rcases le_total (u t) (1 / 2) with hhalf | hhalf
      · refine (min_le_left _ _).trans ?_
        have hnn : 0 ≤ (u t - (m₀ - gap)) * (1 - (u t + (m₀ - gap))) :=
          mul_nonneg (by linarith only [hu_ge]) (by linarith only [hhalf, hm₀_lt, hgap_pos])
        linarith only [hfac1, hnn]
      · refine (min_le_right _ _).trans ?_
        have hnn : 0 ≤ ((1 / 2 + η_L / 2) - u t) * ((u t + (1 / 2 + η_L / 2)) - 1) :=
          mul_nonneg (by linarith only [hu_le]) (by linarith only [hhalf, hηL_pos])
        linarith only [hfac2, hnn]
    have hJk0_t := hJk_0 t ht
    have hJkb_t := hJk_bL t ht
    have hb1 : s_jump / 2 < (m₀ - gap) * (1 - (m₀ - gap)) - J / k t := by
      have hfac : (m₀ - gap) * (1 - (m₀ - gap)) =
          m₀ * (1 - m₀) - gap * (1 - 2 * m₀ + gap) := by ring
      have hgap_le_2m : gap ≤ 2 * m₀ := by nlinarith only [hm₀_pos, hm₀_lt, hs_m, hgap_le_s]
      have hterm_le : gap * (1 - 2 * m₀ + gap) ≤ gap * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hgap_le_2m]) hgap_pos.le
      linarith only [hfac, hterm_le, hgap_le_s, hJk0_t, hs_pos]
    have hb2 : s_jump / 2 < (1 / 2 + η_L / 2) * (1 - (1 / 2 + η_L / 2)) - J / k t := by
      have hfac : (1 / 2 + η_L / 2) * (1 - (1 / 2 + η_L / 2)) = 1 / 4 - η_L ^ 2 / 4 := by ring
      linarith only [hfac, hs_eta, hJkb_t, hs_pos]
    rcases le_total ((m₀ - gap) * (1 - (m₀ - gap)))
        ((1 / 2 + η_L / 2) * (1 - (1 / 2 + η_L / 2))) with hmin | hmin
    · rw [min_eq_left hmin] at hquad_lo; linarith only [hquad_lo, hb1]
    · rw [min_eq_right hmin] at hquad_lo; linarith only [hquad_lo, hb2]

/-- **Left-branch supercritical crossing**: if `canardEntryRho k xStar < \rho_0 \le \rho(0)` and a
`C^1([0, 1])` solution of `\varepsilon \rho'(x) = \rho(x)(1 - \rho(x)) - J / k(x)` satisfies
`J / k(x) \le 1/4 - \eta^2` (`\eta > 0`) throughout `[0, x^\ast]`, then `\rho(x^\ast) > 1/2`
for all `0 < \varepsilon < \varepsilon_{\mathrm{cross}}` (with `\varepsilon_{\mathrm{cross}}`
independent of `\eta`). -/
theorem riccati_left_supercritical_crossing {k : ℝ → ℝ} {xStar ρ₀ : ℝ}
    (hk : IsBottleneck k xStar) (hρ₀_gt : canardEntryRho k xStar < ρ₀) :
    ∃ ε_cross > 0, ∀ {ε η J : ℝ} {ρ : ℝ → ℝ},
      ε ∈ Ioo 0 ε_cross → 0 < η →
      ContDiffOn ℝ 1 ρ (Icc 0 1) →
      (∀ x ∈ Icc 0 xStar, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) →
      (∀ x ∈ Icc 0 xStar, J / k x ≤ 1 / 4 - η ^ 2) →
      ρ₀ ≤ ρ 0 →
      1 / 2 < ρ xStar := by
  obtain ⟨_, _, c_k, hc_pos, _, _, _, _, hquad_glob⟩ := isBottleneck_quadratic_bounds hk
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hk0 : 0 < k 0 := hk.pos h0_mem
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  let m₀ : ℝ := min ((ρ₀ + canardEntryRho k xStar) / 2) ((1 / 2 + canardEntryRho k xStar) / 2)
  have hm₀_gt : canardEntryRho k xStar < m₀ := lt_min (by linarith) (by linarith)
  have hm₀_pos : 0 < m₀ := (canardEntryRho_pos hk).trans hm₀_gt
  have hm₀_lt_half : m₀ < 1 / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hm₀_lt_ρ₀ : m₀ < ρ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hm₀_flux : k xStar / (4 * k 0) < m₀ * (1 - m₀) := by
    have hfac : m₀ * (1 - m₀) - canardEntryRho k xStar * (1 - canardEntryRho k xStar) =
        (m₀ - canardEntryRho k xStar) * (1 - (m₀ + canardEntryRho k xStar)) := by ring
    have hpos : 0 < (m₀ - canardEntryRho k xStar) * (1 - (m₀ + canardEntryRho k xStar)) :=
      mul_pos (sub_pos.mpr hm₀_gt) (by linarith [canardEntryRho_pos hk])
    linarith [canardEntryRho_mul_one_sub hk]
  let b_L : ℝ := xStar / 2
  have hbL_pos : 0 < b_L := half_pos hk.mem_Ioo.1
  have hbL_lt : b_L < xStar := half_lt_self hk.mem_Ioo.1
  have hk_bL : ∀ x ∈ Icc 0 b_L, k xStar + c_k * b_L ^ 2 ≤ k x := fun x hx ↦ by
    have hx01 : x ∈ Icc 0 1 := ⟨hx.1, hx.2.trans (hbL_lt.le.trans hk.mem_Ioo.2.le)⟩
    have hsq : b_L ^ 2 ≤ (x - xStar) ^ 2 := by
      have hb := hx.2
      have h1 : b_L ≤ xStar - x := by dsimp [b_L] at hb ⊢; linarith
      nlinarith
    linarith [hquad_glob x hx01, mul_le_mul_of_nonneg_left hsq hc_pos.le]
  let η_L : ℝ := Real.sqrt (c_k * b_L ^ 2 / (4 * (k xStar + c_k * b_L ^ 2)))
  have hηL_pos : 0 < η_L := Real.sqrt_pos.mpr (by positivity)
  have hηL_sq : η_L ^ 2 = c_k * b_L ^ 2 / (4 * (k xStar + c_k * b_L ^ 2)) :=
    Real.sq_sqrt (by positivity)
  let s_jump : ℝ := min ((m₀ * (1 - m₀) - k xStar / (4 * k 0)) / 2) (3 * η_L ^ 2 / 4)
  have hs_pos : 0 < s_jump := lt_min (by linarith) (by positivity)
  let C_ent : ℝ := 2 * ((1 / 2 + η_L / 2 - m₀) / s_jump + 1)
  have hCent_pos : 0 < C_ent := by
    have : 0 < 1 / 2 + η_L / 2 - m₀ := by linarith
    positivity
  let τ_k : ℝ := min (k 0 / 2) (k 0 ^ 2 * s_jump / (8 * (k xStar / 4 + 1)))
  have hτk_pos : 0 < τ_k := lt_min (half_pos hk0) (by positivity)
  obtain ⟨δ_k0, hδk0_pos, hδk0⟩ := Metric.continuousWithinAt_iff.mp
    (hk.contDiffOn.continuousOn 0 h0_mem) τ_k hτk_pos
  let b₀ : ℝ := min b_L (δ_k0 / 2)
  have hb₀_pos : 0 < b₀ := lt_min hbL_pos (half_pos hδk0_pos)
  have hb₀_le_bL : b₀ ≤ b_L := min_le_left _ _
  let ε_cross : ℝ := b₀ / C_ent
  refine ⟨ε_cross, div_pos hb₀_pos hCent_pos, fun {ε η J ρ} hε hη hρ_cd hρ_ode hJk_sub hinit ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let t₁ : ℝ := 2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) * ε
  have ht₁_pos : 0 < t₁ := by
    have : 0 < 1 / 2 + η_L / 2 - m₀ := by linarith
    positivity
  have ht₁_lt_b₀ : t₁ < b₀ := by
    have ht₁_lt_Cent : t₁ < C_ent * ε := by
      have hlt : 2 * ((1 / 2 + η_L / 2 - m₀) / s_jump) < C_ent := by dsimp [C_ent]; linarith
      exact mul_lt_mul_of_pos_right hlt hε_pos
    have h1 : C_ent * ε < C_ent * ε_cross := mul_lt_mul_of_pos_left hε.2 hCent_pos
    have h2 : C_ent * ε_cross = b₀ := by dsimp [ε_cross]; field_simp [hCent_pos.ne']
    linarith
  have ht₁_lt_bL : t₁ < b_L := ht₁_lt_b₀.trans_le hb₀_le_bL
  have hJ_lt_quarter : J < k xStar / 4 := by
    have h1 := hJk_sub xStar ⟨hk.mem_Ioo.1.le, le_rfl⟩
    rw [div_le_iff₀ hkx] at h1
    nlinarith [sq_pos_of_pos hη]
  have hJk_bL : ∀ x ∈ Icc 0 b_L, J / k x ≤ 1 / 4 - η_L ^ 2 := fun x hx ↦ by
    have hkx_ge := hk_bL x hx
    have hkx_pos : 0 < k x := hk.pos ⟨hx.1, hx.2.trans (hbL_lt.le.trans hk.mem_Ioo.2.le)⟩
    have hdiv : J / k x ≤ (k xStar / 4) / (k xStar + c_k * b_L ^ 2) :=
      (div_le_div_of_nonneg_right hJ_lt_quarter.le hkx_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hkx_ge)
    have hid : (k xStar / 4) / (k xStar + c_k * b_L ^ 2) = 1 / 4 - η_L ^ 2 := by
      rw [hηL_sq]; field_simp [(by positivity : 0 < k xStar + c_k * b_L ^ 2).ne']; ring
    linarith
  have hJk_0 : J / k 0 ≤ m₀ * (1 - m₀) - s_jump := by
    have h1 : J / k 0 ≤ (k xStar / 4) / k 0 := div_le_div_of_nonneg_right hJ_lt_quarter.le hk0.le
    have h2 : (k xStar / 4) / k 0 = k xStar / (4 * k 0) := by ring
    have h3 : s_jump ≤ (m₀ * (1 - m₀) - k xStar / (4 * k 0)) / 2 := min_le_left _ _
    linarith
  have hsub_t₁ : Icc 0 t₁ ⊆ Icc 0 1 :=
    Icc_subset_Icc_right (ht₁_lt_bL.le.trans (hbL_lt.le.trans hk.mem_Ioo.2.le))
  have hJk_upper0 : ∀ t ∈ Icc 0 t₁, J / k t ≤ m₀ * (1 - m₀) - 3 * s_jump / 4 := fun t ht ↦ by
    have ht01 : t ∈ Icc 0 1 := hsub_t₁ ht
    have hdist_t : dist t 0 < δ_k0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have h1 : b₀ ≤ δ_k0 / 2 := min_le_right _ _
      linarith only [ht.2, ht₁_lt_b₀, h1, hδk0_pos]
    have hkt_close : |k t - k 0| < τ_k := by
      simpa only [Real.dist_eq] using hδk0 ht01 hdist_t
    have hkt_ge : k 0 / 2 ≤ k t := by
      have h1 : τ_k ≤ k 0 / 2 := min_le_left _ _
      linarith only [(abs_lt.mp hkt_close).1, h1]
    have hkt_pos : 0 < k t := (half_pos hk0).trans_le hkt_ge
    rcases le_or_gt J 0 with hJ_le | hJ_pos
    · have hdiv_le0 : J / k t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hJ_le hkt_pos.le
      have hs_le : s_jump ≤ (m₀ * (1 - m₀) - k xStar / (4 * k 0)) / 2 := min_le_left _ _
      have hkx0_pos : 0 < k xStar / (4 * k 0) := by positivity
      linarith only [hdiv_le0, hs_le, hkx0_pos, hs_pos]
    · rcases le_total (k 0) (k t) with hkt_ge0 | hkt_lt0
      · have hdiv_le : J / k t ≤ J / k 0 := div_le_div_of_nonneg_left hJ_pos.le hk0 hkt_ge0
        linarith only [hdiv_le, hJk_0, hs_pos]
      · have hdiff_eq : J / k t - J / k 0 = J * (k 0 - k t) / (k t * k 0) := by
          field_simp [hkt_pos.ne', hk0.ne']
        have hkt_diff_le : k 0 - k t ≤ τ_k := by linarith only [(abs_lt.mp hkt_close).1]
        have hτ_le : τ_k ≤ k 0 ^ 2 * s_jump / (8 * (k xStar / 4 + 1)) := min_le_right _ _
        have hnum_le : J * (k 0 - k t) ≤ (k xStar / 4 + 1) * τ_k :=
          mul_le_mul (by linarith only [hJ_lt_quarter]) hkt_diff_le (sub_nonneg.mpr hkt_lt0)
            (by positivity)
        have hnum_le2 : (k xStar / 4 + 1) * τ_k ≤ (k 0 ^ 2 / 2) * (s_jump / 4) := by
          have h1 : (k xStar / 4 + 1) * (k 0 ^ 2 * s_jump / (8 * (k xStar / 4 + 1))) =
              (k 0 ^ 2 / 2) * (s_jump / 4) := by
            field_simp [(by positivity : 0 < k xStar / 4 + 1).ne']; ring
          have h2 := mul_le_mul_of_nonneg_left hτ_le (by positivity : 0 ≤ k xStar / 4 + 1)
          linarith only [h1, h2]
        have hden_ge : k 0 ^ 2 / 2 ≤ k t * k 0 := by nlinarith only [hk0, hkt_ge]
        have hfrac_le : J * (k 0 - k t) / (k t * k 0) ≤ s_jump / 4 := by
          rw [div_le_iff₀ (mul_pos hkt_pos hk0)]
          nlinarith only [hnum_le, hnum_le2, hden_ge, hs_pos]
        linarith only [hdiff_eq, hfrac_le, hJk_0, hs_pos]
  have hs_le_m : s_jump ≤ m₀ * (1 - m₀) := by
    have hs_le : s_jump ≤ (m₀ * (1 - m₀) - k xStar / (4 * k 0)) / 2 := min_le_left _ _
    have hkx0_pos : 0 < k xStar / (4 * k 0) := by positivity
    linarith only [hs_le, hkx0_pos, hs_pos]
  have hramp : 1 / 2 + η_L / 2 ≤ ρ t₁ :=
    riccati_linear_ramp_entry hε_pos hm₀_pos hm₀_lt_half hηL_pos hs_pos (min_le_right _ _)
      hs_le_m hsub_t₁ hρ_cd (fun t ht ↦ hρ_ode t ⟨ht.1, ht.2.trans (ht₁_lt_bL.le.trans hbL_lt.le)⟩)
      hJk_upper0 (fun t ht ↦ hJk_bL t ⟨ht.1, ht.2.trans ht₁_lt_bL.le⟩) (hm₀_lt_ρ₀.le.trans hinit)
  let η_min : ℝ := min (η_L / 2) (η / 2)
  have hηmin_pos : 0 < η_min := lt_min (half_pos hηL_pos) (half_pos hη)
  have hsub_x : Icc t₁ xStar ⊆ Icc 0 1 := Icc_subset_Icc ht₁_pos.le hk.mem_Ioo.2.le
  have hode_x : ∀ x ∈ Icc t₁ xStar, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x :=
    fun x hx ↦ hρ_ode x ⟨ht₁_pos.le.trans hx.1, hx.2⟩
  have hcomp_x := riccati_ge_of_strict_subsolution (u := fun _ ↦ 1 / 2 + η_min)
    hsub_x hε_pos hρ_cd hode_x contDiffOn_const
    (by linarith only [min_le_left (η_L / 2) (η / 2), hramp])
    (fun x hx ↦ by
      rw [(hasDerivWithinAt_const x (Icc t₁ xStar) (1 / 2 + η_min)).derivWithin
        ((uniqueDiffOn_Icc (ht₁_lt_bL.trans hbL_lt)).uniqueDiffWithinAt hx), mul_zero]
      have hJk := hJk_sub x ⟨ht₁_pos.le.trans hx.1, hx.2⟩
      have hη_lt : η_min < η := (min_le_right _ _).trans_lt (half_lt_self hη)
      have hfac : (1 / 2 + η_min) * (1 - (1 / 2 + η_min)) = 1 / 4 - η_min ^ 2 := by ring
      nlinarith only [hJk, hη_lt, hfac, hηmin_pos])
    xStar ⟨(ht₁_lt_bL.trans hbL_lt).le, le_rfl⟩
  linarith only [hcomp_x, hηmin_pos]

private lemma case2_flux_upper_bound {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hα₀ : 0 < α) (hβ₀ : 0 < β) :
    ∃ C_up > 0, ∃ ε_up > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε_up →
      riccatiBVPFlux k α β ε ≤ k xStar / 4 + C_up * ε := by
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  obtain ⟨δ_k, hδk_pos, _, _, C_k, hCk_pos, hsub_Ioo, hquad_loc, _⟩ :=
    isBottleneck_quadratic_bounds hk
  let C_up : ℝ := k xStar * Real.pi ^ 2 + C_k * (1 / 4 + Real.pi ^ 2) + 1
  have hCup_pos : 0 < C_up := by positivity
  let ε_up : ℝ := min 1 (δ_k ^ 2)
  refine ⟨C_up, hCup_pos, ε_up, lt_min zero_lt_one (sq_pos_of_pos hδk_pos), fun {ε} hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have hε_lt_δ : ε < δ_k ^ 2 := hε.2.trans_le (min_le_right _ _)
  have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε_pos
  let r : ℝ := Real.sqrt ε
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hε_pos
  have hr_sq : r ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hr_lt_δ : r < δ_k := by
    have h1 : Real.sqrt ε < Real.sqrt (δ_k ^ 2) := Real.sqrt_lt_sqrt hε_pos.le hε_lt_δ
    rwa [Real.sqrt_sq hδk_pos.le] at h1
  have hsub_r : Icc (xStar - r) (xStar + r) ⊆ Icc 0 1 := fun x hx ↦
    Ioo_subset_Icc_self (hsub_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨x, hx_mem, hJ_lt⟩ :=
    hbvp.exists_flux_lt_of_window hε_pos hr_pos hsub_r (fun x hx ↦ hk.pos (hsub_r hx))
  have hx_δ : x ∈ Icc (xStar - δ_k) (xStar + δ_k) :=
    ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
  have hkx_le : k x ≤ k xStar + C_k * ε := by
    have hsq_le : (x - xStar) ^ 2 ≤ ε := by
      have habs : |x - xStar| ≤ r := abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
      nlinarith [sq_abs (x - xStar), abs_nonneg (x - xStar), hr_sq]
    linarith [(hquad_loc x hx_δ).2, mul_le_mul_of_nonneg_left hsq_le hCk_pos.le]
  have hpi_eq : (Real.pi * ε / r) ^ 2 = Real.pi ^ 2 * ε := by
    rw [div_pow, mul_pow, hr_sq]
    field_simp [hε_pos.ne']
  have h1 : k x * (1 / 4 + Real.pi ^ 2 * ε) ≤ (k xStar + C_k * ε) * (1 / 4 + Real.pi ^ 2 * ε) :=
    mul_le_mul_of_nonneg_right hkx_le (by positivity)
  have h2 : (k xStar + C_k * ε) * (1 / 4 + Real.pi ^ 2 * ε) =
      k xStar / 4 + (k xStar * Real.pi ^ 2 + C_k * (1 / 4 + Real.pi ^ 2 * ε)) * ε := by ring
  have h3 : Real.pi ^ 2 * ε ≤ Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi, hε_lt1]
  have h4 : (k xStar * Real.pi ^ 2 + C_k * (1 / 4 + Real.pi ^ 2 * ε)) * ε ≤ C_up * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
    dsimp [C_up]
    nlinarith [hCk_pos]
  rw [hpi_eq] at hJ_lt
  linarith

private lemma case2_flux_lower_bound {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hα_lo : canardEntryRho k xStar < α) (hβ_lo : 1 - canardExitRho k xStar < β) :
    ∃ ε_lo > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε_lo →
      k xStar / 4 - ε ≤ riccatiBVPFlux k α β ε := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hk0 : 0 < k 0 := hk.pos h0_mem
  have hk1 : 0 < k 1 := hk.pos h1_mem
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hα₀ : 0 < α := (canardEntryRho_pos hk).trans hα_lo
  have hβ₀ : 0 < β := (sub_pos.mpr (canardExitRho_lt_one hk)).trans hβ_lo
  let ρ₀_L : ℝ := 1 - k xStar / (4 * α * k 0)
  have hρ₀L_gt : canardEntryRho k xStar < ρ₀_L := by
    have hprod0 : canardEntryRho k xStar * (1 - canardEntryRho k xStar) = k xStar / (4 * k 0) :=
      canardEntryRho_mul_one_sub hk
    have hid : ρ₀_L - canardEntryRho k xStar =
        (1 - canardEntryRho k xStar) * (α - canardEntryRho k xStar) / α := by
      dsimp [ρ₀_L]; field_simp [hα₀.ne', hk0.ne'] at hprod0 ⊢; linarith
    have hpos : 0 < (1 - canardEntryRho k xStar) * (α - canardEntryRho k xStar) / α :=
      div_pos (mul_pos (by linarith [canardEntryRho_lt_half hk]) (sub_pos.mpr hα_lo)) hα₀
    linarith
  let ρ₀_R : ℝ := 1 - k xStar / (4 * β * k 1)
  have hρ₀R_gt : canardEntryRho (fun x ↦ k (1 - x)) (1 - xStar) < ρ₀_R := by
    rw [canardEntryRho_reflect]
    have hprod1 : canardExitRho k xStar * (1 - canardExitRho k xStar) = k xStar / (4 * k 1) :=
      canardExitRho_mul_one_sub hk
    have hid : ρ₀_R - (1 - canardExitRho k xStar) =
        canardExitRho k xStar * (β - (1 - canardExitRho k xStar)) / β := by
      dsimp [ρ₀_R]; field_simp [hβ₀.ne', hk1.ne'] at hprod1 ⊢; linarith
    have hpos : 0 < canardExitRho k xStar * (β - (1 - canardExitRho k xStar)) / β :=
      div_pos (mul_pos (by linarith [half_lt_canardExitRho hk]) (sub_pos.mpr hβ_lo)) hβ₀
    linarith
  obtain ⟨ε_L, hεL_pos, hcross_L⟩ := riccati_left_supercritical_crossing hk hρ₀L_gt
  obtain ⟨ε_R, hεR_pos, hcross_R⟩ :=
    riccati_left_supercritical_crossing (isBottleneck_reflect hk) hρ₀R_gt
  refine ⟨min (k xStar / 8) (min ε_L ε_R), lt_min (by positivity) (lt_min hεL_pos hεR_pos),
    fun {ε} hε ↦ ?_⟩
  by_contra hlt_lo
  push Not at hlt_lo
  have hε_pos : 0 < ε := hε.1
  have hε_lt_k : ε < k xStar / 8 := hε.2.trans_le (min_le_left _ _)
  have hε_lt_L : ε < ε_L := (hε.2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hε_lt_R : ε < ε_R := (hε.2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε_pos
  set J_ε : ℝ := riccatiBVPFlux k α β ε
  set ρ_ε : ℝ → ℝ := riccatiBVPSol k α β ε
  let η_ε : ℝ := Real.sqrt (ε / k xStar)
  have hηε_pos : 0 < η_ε := Real.sqrt_pos.mpr (div_pos hε_pos hkx)
  have hηε_sq : η_ε ^ 2 = ε / k xStar := Real.sq_sqrt (div_nonneg hε_pos.le hkx.le)
  have hJk_sub : ∀ x ∈ Icc 0 1, J_ε / k x ≤ 1 / 4 - η_ε ^ 2 := fun x hx ↦ by
    have hkx_ge : k xStar ≤ k x := hk.le hx
    calc J_ε / k x ≤ (k xStar / 4 - ε) / k x :=
          div_le_div_of_nonneg_right hlt_lo.le (hkx.trans_le hkx_ge).le
      _ ≤ (k xStar / 4 - ε) / k xStar :=
          div_le_div_of_nonneg_left (by linarith) hkx hkx_ge
      _ = 1 / 4 - η_ε ^ 2 := by rw [hηε_sq]; field_simp [hkx.ne']
  have hρ0_ge : ρ₀_L ≤ ρ_ε 0 := by
    have hbc0 : ρ_ε 0 = 1 - J_ε / (α * k 0) := by
      have h := hbvp.left_bc; field_simp [hα₀.ne', hk0.ne'] at h ⊢; linarith
    rw [hbc0]; dsimp [ρ₀_L]
    have hdiv : J_ε / (α * k 0) ≤ k xStar / (4 * α * k 0) := by
      calc J_ε / (α * k 0) ≤ (k xStar / 4) / (α * k 0) :=
            div_le_div_of_nonneg_right (by linarith) (mul_pos hα₀ hk0).le
        _ = k xStar / (4 * α * k 0) := by ring
    linarith
  have hhalf_lt : 1 / 2 < ρ_ε xStar :=
    hcross_L ⟨hε_pos, hε_lt_L⟩ hηε_pos hbvp.contDiffOn
      (fun x hx ↦ hbvp.ode_eq ⟨hx.1, hx.2.trans hk.mem_Ioo.2.le⟩)
      (fun x hx ↦ hJk_sub x ⟨hx.1, hx.2.trans hk.mem_Ioo.2.le⟩) hρ0_ge
  let kRef : ℝ → ℝ := fun x ↦ k (1 - x)
  have hkRef_cont : ContinuousOn kRef (Icc 0 1) :=
    hk_cont.comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hkRef_pos : ∀ x ∈ Icc 0 1, 0 < kRef x :=
    fun x hx ↦ hk.pos ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hJ_ref, hρ_ref⟩ := riccatiBVP_reflect_eq hk_cont (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε_pos
  have hbvp_ref := isRiccatiBVPSol_riccatiBVPSol hkRef_cont hkRef_pos hβ₀ hα₀ hε_pos
  have hρR0_ge : ρ₀_R ≤ riccatiBVPSol kRef β α ε 0 := by
    rw [hρ_ref 0 h0_mem, sub_zero]
    change ρ₀_R ≤ 1 - ρ_ε 1
    have hbc1 : ρ_ε 1 = J_ε / (β * k 1) := by
      have h := hbvp.right_bc; field_simp [hβ₀.ne', hk1.ne'] at h ⊢; linarith
    rw [hbc1]; dsimp [ρ₀_R]
    have hdiv : J_ε / (β * k 1) ≤ k xStar / (4 * β * k 1) := by
      calc J_ε / (β * k 1) ≤ (k xStar / 4) / (β * k 1) :=
            div_le_div_of_nonneg_right (by linarith) (mul_pos hβ₀ hk1).le
        _ = k xStar / (4 * β * k 1) := by ring
    linarith
  have hxRef_mem : 1 - xStar ∈ Icc 0 1 := ⟨by linarith [hk.mem_Ioo.2], by linarith [hk.mem_Ioo.1]⟩
  have hhalf_lt_ref : 1 / 2 < riccatiBVPSol kRef β α ε (1 - xStar) :=
    hcross_R ⟨hε_pos, hε_lt_R⟩ hηε_pos hbvp_ref.contDiffOn
      (fun x hx ↦ hbvp_ref.ode_eq ⟨hx.1, hx.2.trans hxRef_mem.2⟩)
      (fun x hx ↦ by
        dsimp [kRef]; rw [hJ_ref]
        exact hJk_sub (1 - x) ⟨by linarith [hx.2, hxRef_mem.2], by linarith [hx.1]⟩)
      hρR0_ge
  rw [hρ_ref (1 - xStar) hxRef_mem, sub_sub_cancel] at hhalf_lt_ref
  linarith

/-- **Case 2 (`\mathcal{G}_3, \mathcal{G}_4, \mathcal{G}_5, \mathcal{G}_6`) `O(\varepsilon)`
conserved flux bound**: for `(\alpha, \beta) \in \mathcal{G}_3 \cup \mathcal{G}_4 \cup
\mathcal{G}_5 \cup \mathcal{G}_6`, `|J_\varepsilon - k(x^\ast)/4| \le C_J \varepsilon` for
sufficiently small `\varepsilon > 0`. -/
theorem case2_flux_bound {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG3 k xStar ∪ regionG4 k xStar ∪ regionG5 k xStar ∪ regionG6 k xStar) :
    ∃ C_J > 0, ∃ ε₀ > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      |riccatiBVPFlux k α β ε - singularFlux k xStar α β| ≤ C_J * ε := by
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hα_bds : canardEntryRho k xStar < α ∧ α < 1 := by
    rcases hp with ((h3 | h4) | h5) | h6
    · rw [mem_regionG3_iff] at h3; exact ⟨h3.1, by linarith [h3.2.1, canardEntryRho_pos hk]⟩
    · rw [mem_regionG4_iff] at h4; exact ⟨h4.1, by linarith [h4.2.1, canardEntryRho_pos hk]⟩
    · rw [mem_regionG5_iff] at h5; exact ⟨by linarith [h5.1], h5.2.1⟩
    · rw [mem_regionG6_iff] at h6; exact ⟨by linarith [h6.1], h6.2.1⟩
  have hβ_bds : 1 - canardExitRho k xStar < β ∧ β < 1 := by
    rcases hp with ((h3 | h4) | h5) | h6
    · rw [mem_regionG3_iff] at h3; exact ⟨h3.2.2.1, h3.2.2.2.trans (canardExitRho_lt_one hk)⟩
    · rw [mem_regionG4_iff] at h4; exact ⟨by linarith [h4.2.2.1], h4.2.2.2⟩
    · rw [mem_regionG5_iff] at h5; exact ⟨h5.2.2.1, h5.2.2.2.trans (canardExitRho_lt_one hk)⟩
    · rw [mem_regionG6_iff] at h6; exact ⟨by linarith [h6.2.2.1], h6.2.2.2⟩
  have hα₀ : 0 < α := (canardEntryRho_pos hk).trans hα_bds.1
  have hβ₀ : 0 < β := (sub_pos.mpr (canardExitRho_lt_one hk)).trans hβ_bds.1
  have hJ₀_eq : singularFlux k xStar α β = k xStar / 4 := by
    rw [singularFlux_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr hα_bds.1.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hβ_bds.1.le))]
  obtain ⟨C_up, hCup_pos, ε_up, hεup_pos, hup⟩ := case2_flux_upper_bound hk hα₀ hβ₀
  obtain ⟨ε_lo, hεlo_pos, hlo⟩ := case2_flux_lower_bound hk hα_bds.1 hβ_bds.1
  let C_J : ℝ := max C_up 1
  refine ⟨C_J, lt_of_lt_of_le zero_lt_one (le_max_right _ _), min ε_up ε_lo,
    lt_min hεup_pos hεlo_pos, fun {ε} hε ↦ ?_⟩
  rw [hJ₀_eq]
  have h1 : riccatiBVPFlux k α β ε ≤ k xStar / 4 + C_J * ε := by
    have h := hup ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hc : C_up * ε ≤ C_J * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le
    linarith
  have h2 : k xStar / 4 - C_J * ε ≤ riccatiBVPFlux k α β ε := by
    have h := hlo ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
    have hc : 1 * ε ≤ C_J * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2211_16652
