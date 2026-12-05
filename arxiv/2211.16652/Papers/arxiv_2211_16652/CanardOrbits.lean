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

public import Papers.arxiv_2211_16652.ReducedFlow

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Singular Canard Orbits `S_c`, `\tilde{S}_c` and Global `C^1` Smoothness

Formalizes `Lemma 1` items 7–8 (`\label{lem:reducedflow}`, `\eqref{eq:canorb}`, `\eqref{eq:Scflow}`,
`\eqref{eq:sp_rhof}`) of Section 2 of Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and
Marie-Therese Wolfram, *Canards in a bottleneck* (`arXiv:2211.16652v1`).

## Main declarations

- **Canard and faux-canard graphs (`\eqref{eq:canorb}`, `\eqref{eq:Scflow}`)**: `canardOrbit`,
  `fauxCanardOrbit`, `canardOrbit_at_xStar`, `fauxCanardOrbit_at_xStar`,
  `canardOrbit_hamiltonian`.
- **Endpoint values & transposed exit-interval counterexample (`Lemma 1` item 8)**:
  `canardOrbit_endpoints`, `fauxCanardOrbit_endpoints`,
  `lemma1_item8_exit_interval_counterexample`.
- **Global `C^1([0, 1])` passage through the folded saddle (`Lemma 1` item 7)**:
  `canardOrbit_continuousOn`, `canardOrbit_hasDerivAt_xStar`, `canardOrbit_contDiffOn`,
  `canardOrbit_reduced_ode`, `canardOrbit_reduced_ode_on_subinterval`,
  `fauxCanardOrbit_continuousOn`, `fauxCanardOrbit_hasDerivAt_xStar`, `fauxCanardOrbit_contDiffOn`,
  `fauxCanardOrbit_reduced_ode`, `fauxCanardOrbit_reduced_ode_on_subinterval`.

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`), Section 2
  (`\label{lem:reducedflow}`, items 7–8; `\eqref{eq:canorb}`, `\eqref{eq:Scflow}`,
  `\eqref{eq:sp_rhof}`).

## Formalization notes

- In `arXiv:2211.16652v1`, Section 2 `\label{lem:reducedflow}` item 8 (`main.tex:517–518`)
  transposes the interval annotations for `\rho_c^1` and `1 - \rho_c^1` at `\xi = 1`
  (`canardOrbit_endpoints`, `fauxCanardOrbit_endpoints`, and counterexample
  `lemma1_item8_exit_interval_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16652

open Filter Metric Real Set
open scoped Topology

/-- Singular canard graph `S_c`: equals `\rho_c^+(\xi)` for `\xi \le x^\ast` and `\rho_c^-(\xi)`
for `\xi > x^\ast`. -/
noncomputable def canardOrbit (k : ℝ → ℝ) (xStar ξ : ℝ) : ℝ :=
  if ξ ≤ xStar then canardUpperBranch k xStar ξ else canardLowerBranch k xStar ξ

theorem canardOrbit_def (k : ℝ → ℝ) (xStar ξ : ℝ) :
    canardOrbit k xStar ξ =
      if ξ ≤ xStar then canardUpperBranch k xStar ξ else canardLowerBranch k xStar ξ := rfl

/-- Singular faux-canard graph `\tilde{S}_c = 1 - S_c`. -/
noncomputable def fauxCanardOrbit (k : ℝ → ℝ) (xStar ξ : ℝ) : ℝ :=
  1 - canardOrbit k xStar ξ

theorem fauxCanardOrbit_def (k : ℝ → ℝ) (xStar ξ : ℝ) :
    fauxCanardOrbit k xStar ξ = 1 - canardOrbit k xStar ξ := rfl

@[grind =] theorem canardOrbit_at_xStar {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    canardOrbit k xStar xStar = 1 / 2 := by
  simp [canardOrbit_def, (canardBranches_at_xStar hk).1]

@[grind =] theorem fauxCanardOrbit_at_xStar {k : ℝ → ℝ} {xStar : ℝ}
    (hk : IsBottleneck k xStar) : fauxCanardOrbit k xStar xStar = 1 / 2 := by
  rw [fauxCanardOrbit_def, canardOrbit_at_xStar hk]; norm_num

/-- **Lemma 1 (8)**: Exact endpoint values of `S_c` and `\tilde{S}_c` at `\xi = 0, 1` and
strict ordering relative to `1/2`. -/
theorem canardOrbit_endpoints {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    canardOrbit k xStar 0 = 1 - canardEntryRho k xStar ∧
      canardOrbit k xStar 1 = 1 - canardExitRho k xStar ∧
      canardOrbit k xStar 0 ∈ Ioo (1 / 2) 1 ∧
      canardOrbit k xStar 1 ∈ Ioo 0 (1 / 2) := by
  have h0 : canardOrbit k xStar 0 = 1 - canardEntryRho k xStar := by
    rw [canardOrbit_def]
    split_ifs with hle
    · rw [canardEntryRho_def, one_sub_canardLowerBranch]
    · exact absurd hk.mem_Ioo.1.le hle
  have h1 : canardOrbit k xStar 1 = 1 - canardExitRho k xStar := by
    rw [canardOrbit_def]
    split_ifs with hle
    · exact absurd hle (not_le.mpr hk.mem_Ioo.2)
    · rw [canardExitRho_def, one_sub_canardUpperBranch]
  exact ⟨h0, h1, ⟨by linarith [canardEntryRho_lt_half hk], by linarith [canardEntryRho_pos hk]⟩,
    ⟨by linarith [canardExitRho_lt_one hk], by linarith [half_lt_canardExitRho hk]⟩⟩

theorem fauxCanardOrbit_endpoints {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    fauxCanardOrbit k xStar 0 = canardEntryRho k xStar ∧
      fauxCanardOrbit k xStar 1 = canardExitRho k xStar ∧
      fauxCanardOrbit k xStar 0 ∈ Ioo 0 (1 / 2) ∧
      fauxCanardOrbit k xStar 1 ∈ Ioo (1 / 2) 1 := by
  obtain ⟨h0, h1, _, _⟩ := canardOrbit_endpoints hk
  rw [fauxCanardOrbit_def, fauxCanardOrbit_def, h0, h1, sub_sub_cancel, sub_sub_cancel]
  exact ⟨rfl, rfl, ⟨canardEntryRho_pos hk, canardEntryRho_lt_half hk⟩,
    ⟨half_lt_canardExitRho hk, canardExitRho_lt_one hk⟩⟩

/-- Counterexample to the transposed `\xi = 1` interval annotations in `Lemma 1` item 8
(`main.tex:517–518`): `\rho_c^1` never lies in `(0, 1/2)` and `1 - \rho_c^1` never lies in
`(1/2, 1)`. -/
theorem lemma1_item8_exit_interval_counterexample {k : ℝ → ℝ} {xStar : ℝ}
    (hk : IsBottleneck k xStar) :
    ¬ (canardExitRho k xStar ∈ Ioo 0 (1 / 2)) ∧
      ¬ (1 - canardExitRho k xStar ∈ Ioo (1 / 2) 1) := by
  have hgt := half_lt_canardExitRho hk
  exact ⟨fun h ↦ absurd h.2 (not_lt.mpr hgt.le), fun h ↦ absurd h.1 (not_lt.mpr (by linarith))⟩

/-- Conservation of `H(\xi, S_c(\xi)) = k(x^\ast)/4` along `S_c`. -/
theorem canardOrbit_hamiltonian {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar)
    {ξ : ℝ} (hξ : ξ ∈ Icc 0 1) :
    reducedHamiltonian k (ξ, canardOrbit k xStar ξ) = k xStar / 4 := by
  rw [reducedHamiltonian_apply, canardOrbit_def]
  split_ifs
  · exact canardUpperBranch_flux_eq hk hξ
  · exact canardLowerBranch_flux_eq hk hξ

/-- Continuity of `canardOrbit k xStar` on `[0, 1]`. -/
theorem canardOrbit_continuousOn {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    ContinuousOn (canardOrbit k xStar) (Icc 0 1) := by
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hrad : ContinuousOn (fun ξ ↦ Real.sqrt (1 - k xStar / k ξ)) (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.div hk_cont fun x hx ↦ (hk.pos hx).ne'))
  have hup : ContinuousOn (canardUpperBranch k xStar) (Icc 0 1) :=
    (continuousOn_const.add hrad).div_const 2
  have hlo : ContinuousOn (canardLowerBranch k xStar) (Icc 0 1) :=
    (continuousOn_const.sub hrad).div_const 2
  have hsplit : Icc (0 : ℝ) 1 = Icc 0 xStar ∪ Icc xStar 1 :=
    (Icc_union_Icc_eq_Icc hk.mem_Ioo.1.le hk.mem_Ioo.2.le).symm
  rw [hsplit]
  have hs_cl : IsClosed (Icc (0 : ℝ) xStar) := isClosed_Icc
  have ht_cl : IsClosed (Icc xStar (1 : ℝ)) := isClosed_Icc
  have hup1 : ContinuousOn (canardOrbit k xStar) (Icc 0 xStar) :=
    (hup.mono (Icc_subset_Icc_right hk.mem_Ioo.2.le)).congr fun ξ hξ ↦ by
      rw [canardOrbit_def]; split_ifs with hle
      · rfl
      · exact absurd hξ.2 hle
  have hlo1 : ContinuousOn (canardOrbit k xStar) (Icc xStar 1) :=
    (hlo.mono (Icc_subset_Icc_left hk.mem_Ioo.1.le)).congr fun ξ hξ ↦ by
      rcases eq_or_lt_of_le hξ.1 with rfl | hgt
      · rw [canardOrbit_at_xStar hk, (canardBranches_at_xStar hk).2]
      · rw [canardOrbit_def]; split_ifs with hle
        · exact absurd hle (not_le.mpr hgt)
        · rfl
  exact hup1.union_of_isClosed hlo1 hs_cl ht_cl

private theorem canardOrbit_quadRatio_tendsto {k : ℝ → ℝ} {xStar : ℝ}
    (hk : IsBottleneck k xStar) :
    let c := deriv (bottleneckLogDeriv k) xStar / 2
    (∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ k x) ∧
      HasDerivAt (deriv k) (deriv (deriv k) xStar) xStar ∧
      Tendsto (fun x : ℝ ↦ (k x - k xStar) / (x - xStar) ^ 2 / k x) (𝓝[≠] xStar) (𝓝 c) := by
  set c : ℝ := deriv (bottleneckLogDeriv k) xStar / 2
  have hk_pos : 0 < k xStar := hk.pos hk.mem_Icc
  have hc_eq : c = deriv (deriv k) xStar / (2 * k xStar) := by
    dsimp [c]; rw [hk.deriv_bottleneckLogDeriv_eq]; ring
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 xStar := isOpen_Ioo.mem_nhds hk.mem_Ioo
  have hk_succ := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ)) isOpen_Ioo).mp
    (hk.contDiffOn.mono Ioo_subset_Icc_self)
  have hk_diff : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ k x := by
    filter_upwards [hnhds] with x hx using
      (hk_succ.1 x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hdk_within : HasDerivWithinAt (deriv k) (deriv (deriv k) xStar) (Ioo 0 1) xStar := by
    have h1 := (hk_succ.2.2.differentiableOn one_ne_zero xStar hk.mem_Ioo).hasDerivWithinAt
    rwa [derivWithin_of_mem_nhds hnhds] at h1
  have hdk_deriv : HasDerivAt (deriv k) (deriv (deriv k) xStar) xStar :=
    hdk_within.hasDerivAt hnhds
  have hquad_tend : Tendsto (fun x : ℝ ↦ (k x - k xStar) / (x - xStar) ^ 2)
      (𝓝[≠] xStar) (𝓝 (deriv (deriv k) xStar / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hdk_lim := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp hdk_deriv) (2 * ε) (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hdk_lim
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (hk_diff.and hnhds)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {x} hx_ne hx_dist ↦ ?_⟩
    have hx_sub : x - xStar ≠ 0 := sub_ne_zero.mpr hx_ne
    have hdiff_on : ∀ t ∈ uIcc xStar x, DifferentiableAt ℝ k t := by
      intro t ht
      have htd : dist t xStar < δ₂ := by
        rw [Real.dist_eq] at hx_dist ⊢
        rw [Set.uIcc, Set.mem_Icc] at ht
        have h1 : |t - xStar| ≤ |x - xStar| := by
          rcases le_total xStar x with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at ht
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
          · rw [min_eq_right hle, max_eq_left hle] at ht
            rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
        exact h1.trans_lt (hx_dist.trans_le (min_le_right _ _))
      exact (hδ₂ htd).1
    let g₁ : ℝ → ℝ := fun t ↦ k t - k xStar - (deriv (deriv k) xStar / 2) * (t - xStar) ^ 2
    let g₂ : ℝ → ℝ := fun t ↦ (t - xStar) ^ 2
    have hg₁_d : ∀ t ∈ uIcc xStar x,
        HasDerivAt g₁ (deriv k t - deriv (deriv k) xStar * (t - xStar)) t := fun t ht ↦ by
      have hd1 : HasDerivAt (fun s ↦ k s - k xStar) (deriv k t) t :=
        (hdiff_on t ht).hasDerivAt.sub_const (k xStar)
      have hd2 : HasDerivAt (fun s ↦ (deriv (deriv k) xStar / 2) * (s - xStar) ^ 2)
          (deriv (deriv k) xStar * (t - xStar)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s - xStar) 1 t := (hasDerivAt_id t).sub_const xStar
        exact ((hlin.pow 2).const_mul (deriv (deriv k) xStar / 2)).congr_deriv (by ring)
      exact hd1.sub hd2
    have hg₂_d : ∀ t ∈ uIcc xStar x, HasDerivAt g₂ (2 * (t - xStar)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - xStar) 1 t := (hasDerivAt_id t).sub_const xStar
      exact (hlin.pow 2).congr_deriv (by ring)
    have hcauchy : ∃ ξ ∈ uIoo xStar x,
        (g₂ x - g₂ xStar) * (deriv k ξ - deriv (deriv k) xStar * (ξ - xStar)) =
          (g₁ x - g₁ xStar) * (2 * (ξ - xStar)) := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g₁
          (fun t ↦ deriv k t - deriv (deriv k) xStar * (t - xStar)) hlt
          (fun t ht ↦
            (hg₁_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₁_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
          g₂ (fun t ↦ 2 * (t - xStar))
          (fun t ht ↦
            (hg₂_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₂_d t (uIcc_comm xStar x ▸ Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
        refine ⟨ξ, by rw [uIoo_of_gt hlt]; exact hξ, ?_⟩
        linarith
      · obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g₁
          (fun t ↦ deriv k t - deriv (deriv k) xStar * (t - xStar)) hgt
          (fun t ht ↦ (hg₁_d t (Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₁_d t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
          g₂ (fun t ↦ 2 * (t - xStar))
          (fun t ht ↦ (hg₂_d t (Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg₂_d t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
        refine ⟨ξ, by rw [uIoo_of_lt hgt]; exact hξ, heq⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hcauchy
    have hξ_ne : ξ ≠ xStar := by
      intro hEq; subst hEq; simp at hξ_mem
    have hξ_dist : dist ξ xStar < δ₁ := by
      rw [Real.dist_eq] at hx_dist ⊢
      rw [Set.uIoo, Set.mem_Ioo] at hξ_mem
      have h1 : |ξ - xStar| ≤ |x - xStar| := by
        rcases le_total xStar x with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hξ_mem
          rw [abs_of_nonneg (sub_nonneg.mpr hξ_mem.1.le),
            abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
        · rw [min_eq_right hle, max_eq_left hle] at hξ_mem
          rw [abs_of_nonpos (sub_nonpos.mpr hξ_mem.2.le),
            abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      exact h1.trans_lt (hx_dist.trans_le (min_le_left _ _))
    have hξ_bd := hδ₁ hξ_ne hξ_dist
    rw [slope_def_field, hk.deriv_eq_zero, sub_zero, Real.dist_eq] at hξ_bd
    have hg₁_xStar : g₁ xStar = 0 := by simp [g₁]
    have hg₂_xStar : g₂ xStar = 0 := by simp [g₂]
    have hg₂_x_ne : g₂ x ≠ 0 := pow_ne_zero 2 hx_sub
    have hratio : g₁ x / g₂ x =
        (deriv k ξ - deriv (deriv k) xStar * (ξ - xStar)) / (2 * (ξ - xStar)) := by
      have h1 := congrArg (· / ((2 * (ξ - xStar)) * g₂ x)) hξ_eq
      have h2 : 2 * (ξ - xStar) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hξ_ne)
      field_simp [h2, hg₂_x_ne] at h1 ⊢
      linarith [hg₁_xStar, hg₂_xStar]
    have hratio2 : (deriv k ξ - deriv (deriv k) xStar * (ξ - xStar)) / (2 * (ξ - xStar)) =
        (deriv k ξ / (ξ - xStar) - deriv (deriv k) xStar) / 2 := by
      have h2 : ξ - xStar ≠ 0 := sub_ne_zero.mpr hξ_ne
      field_simp [h2]
    have hg₁_div : g₁ x / g₂ x = (k x - k xStar) / (x - xStar) ^ 2 - deriv (deriv k) xStar / 2 := by
      dsimp [g₁, g₂]; field_simp [hx_sub]
    rw [Real.dist_eq, ← hg₁_div, hratio, hratio2, abs_div, abs_of_pos (two_pos (α := ℝ))]
    linarith
  have hk_lim : Tendsto k (𝓝[≠] xStar) (𝓝 (k xStar)) :=
    (hk_diff.self_of_nhds.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine ⟨hk_diff, hdk_deriv, ?_⟩
  have hdiv := hquad_tend.div hk_lim hk_pos.ne'
  convert hdiv using 2
  rw [hc_eq]; ring

/-- **Lemma 1 (7)**: Differentiability of `S_c` at the folded saddle `(x^\ast, 1/2)`
with exact slope `-\frac{1}{2}\sqrt{g'(x^\ast)/2}`. -/
theorem canardOrbit_hasDerivAt_xStar {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    HasDerivAt (canardOrbit k xStar) (-Real.sqrt (deriv (bottleneckLogDeriv k) xStar / 2) / 2)
      xStar := by
  set c : ℝ := deriv (bottleneckLogDeriv k) xStar / 2
  obtain ⟨hk_diff, _, hlim_pos⟩ := canardOrbit_quadRatio_tendsto hk
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 xStar := isOpen_Ioo.mem_nhds hk.mem_Ioo
  rw [hasDerivAt_iff_tendsto_slope]
  have hsqrt_lim : Tendsto (fun x : ℝ ↦ -Real.sqrt ((k x - k xStar) / (x - xStar) ^ 2 / k x) / 2)
      (𝓝[≠] xStar) (𝓝 (-Real.sqrt c / 2)) :=
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hlim_pos).neg).div_const 2
  refine hsqrt_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (hk_diff.and hnhds))] with x hx_ne ⟨_, hx_Ioo⟩
  have hkx_pos : 0 < k x := hk.pos (Ioo_subset_Icc_self hx_Ioo)
  have hsub_ne : x - xStar ≠ 0 := sub_ne_zero.mpr hx_ne
  have hrad_id : 1 - k xStar / k x =
      ((k x - k xStar) / (x - xStar) ^ 2 / k x) * (x - xStar) ^ 2 := by
    field_simp [hkx_pos.ne', hsub_ne]
  have hq_nonneg : 0 ≤ (k x - k xStar) / (x - xStar) ^ 2 / k x :=
    div_nonneg (div_nonneg (sub_nonneg.mpr (hk.le (Ioo_subset_Icc_self hx_Ioo)))
      (sq_nonneg _)) hkx_pos.le
  rw [slope_def_field, canardOrbit_at_xStar hk]
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · rw [canardOrbit_def]; split_ifs with hle
    · rw [canardUpperBranch_def, hrad_id,
        Real.sqrt_mul hq_nonneg, Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr hlt)]
      field_simp [hsub_ne]; ring
    · exact absurd hlt.le hle
  · rw [canardOrbit_def]; split_ifs with hle
    · exact absurd hle (not_le.mpr hgt)
    · rw [canardLowerBranch_def, hrad_id, Real.sqrt_mul hq_nonneg, Real.sqrt_sq_eq_abs,
        abs_of_pos (sub_pos.mpr hgt)]
      field_simp [hsub_ne]; ring

/-- **Lemma 1 (7)**: Global `C^1([0, 1])` regularity of `canardOrbit` across the folded saddle
`(x^\ast, 1/2)`. -/
theorem canardOrbit_contDiffOn {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    ContDiffOn ℝ 1 (canardOrbit k xStar) (Icc 0 1) := by
  have hk1 : ContDiffOn ℝ 1 k (Icc 0 1) := hk.contDiffOn.of_le (by norm_num)
  have hcd_up : ∀ b : ℝ, 0 < b → b < xStar →
      ContDiffOn ℝ 1 (canardUpperBranch k xStar) (Icc 0 b) := fun b _ hbx ↦ by
    have hsub : Icc 0 b ⊆ Icc 0 1 := Icc_subset_Icc_right (hbx.le.trans hk.mem_Ioo.2.le)
    have hpos : ∀ x ∈ Icc 0 b, 0 < 1 - k xStar / k x := fun x hx ↦
      sub_pos.mpr ((div_lt_one (hk.pos (hsub hx))).mpr
        (hk.lt_of_ne (hsub hx) (ne_of_lt (hx.2.trans_lt hbx))))
    have hsqrt : ContDiffOn ℝ 1 (fun x ↦ Real.sqrt (1 - k xStar / k x)) (Icc 0 b) :=
      (contDiffOn_const.sub (contDiffOn_const.div (hk1.mono hsub)
        fun x hx ↦ (hk.pos (hsub hx)).ne')).sqrt fun x hx ↦ (hpos x hx).ne'
    exact (contDiffOn_const.add hsqrt).div_const 2
  have hcd_lo : ∀ a : ℝ, xStar < a → a < 1 →
      ContDiffOn ℝ 1 (canardLowerBranch k xStar) (Icc a 1) := fun a hxa _ ↦ by
    have hsub : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (hk.mem_Ioo.1.le.trans hxa.le)
    have hpos : ∀ x ∈ Icc a 1, 0 < 1 - k xStar / k x := fun x hx ↦
      sub_pos.mpr ((div_lt_one (hk.pos (hsub hx))).mpr
        (hk.lt_of_ne (hsub hx) (ne_of_gt (hxa.trans_le hx.1))))
    have hsqrt : ContDiffOn ℝ 1 (fun x ↦ Real.sqrt (1 - k xStar / k x)) (Icc a 1) :=
      (contDiffOn_const.sub (contDiffOn_const.div (hk1.mono hsub)
        fun x hx ↦ (hk.pos (hsub hx)).ne')).sqrt fun x hx ↦ (hpos x hx).ne'
    exact (contDiffOn_const.sub hsqrt).div_const 2
  have hdiff : DifferentiableOn ℝ (canardOrbit k xStar) (Icc 0 1) := fun x hx ↦ by
    rcases lt_trichotomy x xStar with hlt | heq | hgt
    · let b := (x + xStar) / 2
      have hxb : x < b := by dsimp [b]; linarith
      have hbx : b < xStar := by dsimp [b]; linarith
      have hb0 : 0 < b := by dsimp [b]; linarith [hx.1]
      have hmem : Ico 0 b ∈ 𝓝[Icc 0 1] x := by
        rw [show Ico (0 : ℝ) b = Icc 0 1 ∩ Iio b by
          ext y; exact ⟨fun h ↦ ⟨⟨h.1, h.2.le.trans (hbx.le.trans hk.mem_Ioo.2.le)⟩, h.2⟩,
            fun h ↦ ⟨h.1.1, h.2⟩⟩]
        exact inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hxb)
      have hd_up := ((hcd_up b hb0 hbx).differentiableOn one_ne_zero x
        ⟨hx.1, hxb.le⟩).mono Ico_subset_Icc_self
      have hd_orb : DifferentiableWithinAt ℝ (canardOrbit k xStar) (Ico 0 b) x :=
        hd_up.congr (fun y hy ↦ by
          rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith [hy.2]))
          (by rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith))
      exact hd_orb.mono_of_mem_nhdsWithin hmem
    · rw [heq]
      exact (canardOrbit_hasDerivAt_xStar hk).differentiableAt.differentiableWithinAt
    · let a := (xStar + x) / 2
      have hax : a < x := by dsimp [a]; linarith
      have hxa : xStar < a := by dsimp [a]; linarith
      have ha1 : a < 1 := by dsimp [a]; linarith [hx.2]
      have hmem : Ioc a 1 ∈ 𝓝[Icc 0 1] x := by
        rw [show Ioc a (1 : ℝ) = Icc 0 1 ∩ Ioi a by
          ext y; exact ⟨fun h ↦ ⟨⟨(hk.mem_Ioo.1.le.trans hxa.le).trans h.1.le, h.2⟩, h.1⟩,
            fun h ↦ ⟨h.2, h.1.2⟩⟩]
        exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hax)
      have hd_lo := ((hcd_lo a hxa ha1).differentiableOn one_ne_zero x
        ⟨hax.le, hx.2⟩).mono Ioc_subset_Icc_self
      have hd_orb : DifferentiableWithinAt ℝ (canardOrbit k xStar) (Ioc a 1) x :=
        hd_lo.congr (fun y hy ↦ by
          rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith [hy.1]))
          (by rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith))
      exact hd_orb.mono_of_mem_nhdsWithin hmem
  have hderiv_cont : ContinuousOn (derivWithin (canardOrbit k xStar) (Icc 0 1)) (Icc 0 1) := by
    intro x hx
    rcases lt_trichotomy x xStar with hlt | heq | hgt
    · let b := (x + xStar) / 2
      have hxb : x < b := by dsimp [b]; linarith
      have hbx : b < xStar := by dsimp [b]; linarith
      have hb0 : 0 < b := by dsimp [b]; linarith [hx.1]
      have hb1 : b ≤ 1 := hbx.le.trans hk.mem_Ioo.2.le
      have hIco_mem : Ico 0 b ∈ 𝓝[Icc 0 1] x := by
        rw [show Ico (0 : ℝ) b = Icc 0 1 ∩ Iio b by
          ext y; exact ⟨fun h ↦ ⟨⟨h.1, h.2.le.trans hb1⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩]
        exact inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hxb)
      have heq_on : EqOn (derivWithin (canardOrbit k xStar) (Icc 0 1))
          (derivWithin (canardUpperBranch k xStar) (Icc 0 b)) (Ico 0 b) := fun y hy ↦ by
        have hy_0b : y ∈ Icc 0 b := Ico_subset_Icc_self hy
        have hy_01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le.trans hb1⟩
        have hy_mem : Ico 0 b ∈ 𝓝[Icc 0 1] y := by
          rw [show Ico (0 : ℝ) b = Icc 0 1 ∩ Iio b by
            ext z; exact ⟨fun h ↦ ⟨⟨h.1, h.2.le.trans hb1⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩]
          exact inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hy.2)
        have hhd_up : HasDerivWithinAt (canardUpperBranch k xStar)
            (derivWithin (canardUpperBranch k xStar) (Icc 0 b) y) (Ico 0 b) y :=
          ((hcd_up b hb0 hbx).differentiableOn one_ne_zero y hy_0b).hasDerivWithinAt.mono
            Ico_subset_Icc_self
        have hhd_orb : HasDerivWithinAt (canardOrbit k xStar)
            (derivWithin (canardUpperBranch k xStar) (Icc 0 b) y) (Ico 0 b) y :=
          hhd_up.congr (fun z hz ↦ by
            rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith [hz.2]))
            (by rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith [hy.2]))
        have hhd_f : HasDerivWithinAt (canardOrbit k xStar)
            (derivWithin (canardUpperBranch k xStar) (Icc 0 b) y) (Icc 0 1) y :=
          hhd_orb.mono_of_mem_nhdsWithin hy_mem
        exact hhd_f.derivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt hy_01)
      have hcont_up : ContinuousWithinAt (derivWithin (canardUpperBranch k xStar) (Icc 0 b))
          (Icc 0 b) x :=
        ((contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) (uniqueDiffOn_Icc hb0)).mp
          (hcd_up b hb0 hbx)).2.2.continuousOn x ⟨hx.1, hxb.le⟩
      exact ((hcont_up.mono Ico_subset_Icc_self).congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin heq_on) (heq_on ⟨hx.1, hxb⟩)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIco_mem))
    · rw [heq]
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 xStar := isOpen_Ioo.mem_nhds hk.mem_Ioo
      set c := deriv (bottleneckLogDeriv k) xStar / 2
      have hc_pos : 0 < c := half_pos hk.deriv_bottleneckLogDeriv_pos
      have hk_pos : 0 < k xStar := hk.pos hk.mem_Icc
      have hc_eq : c = deriv (deriv k) xStar / (2 * k xStar) := by
        dsimp [c]; rw [hk.deriv_bottleneckLogDeriv_eq]; ring
      obtain ⟨hk_diff, hdk_deriv, hlim_pos⟩ := canardOrbit_quadRatio_tendsto hk
      have hdk_slope : Tendsto (fun y : ℝ ↦ deriv k y / (y - xStar)) (𝓝[≠] xStar)
          (𝓝 (deriv (deriv k) xStar)) := by
        have hs := hasDerivAt_iff_tendsto_slope.mp hdk_deriv
        refine hs.congr fun y ↦ ?_
        rw [slope_def_field, hk.deriv_eq_zero, sub_zero]
      have hk_lim : Tendsto k (𝓝[≠] xStar) (𝓝 (k xStar)) :=
        (hk_diff.self_of_nhds.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      let q : ℝ → ℝ := fun y ↦ (k y - k xStar) / (y - xStar) ^ 2 / k y
      have hlim_rhs : Tendsto
          (fun y : ℝ ↦ -(k xStar / (4 * k y ^ 2 * Real.sqrt (q y))) * (deriv k y / (y - xStar)))
          (𝓝[≠] xStar) (𝓝 (-Real.sqrt c / 2)) := by
        have hden : Tendsto (fun y : ℝ ↦ 4 * k y ^ 2 * Real.sqrt (q y))
            (𝓝[≠] xStar) (𝓝 (4 * k xStar ^ 2 * Real.sqrt c)) :=
          ((tendsto_const_nhds.mul (hk_lim.pow 2)).mul
            (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_pos))
        have hden_ne : 4 * k xStar ^ 2 * Real.sqrt c ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk_pos.ne'))
            (Real.sqrt_pos.mpr hc_pos).ne'
        have hprod : Tendsto (fun y : ℝ ↦
            -(k xStar / (4 * k y ^ 2 * Real.sqrt (q y))) * (deriv k y / (y - xStar)))
            (𝓝[≠] xStar)
            (𝓝 (-(k xStar / (4 * k xStar ^ 2 * Real.sqrt c)) * deriv (deriv k) xStar)) :=
          (((tendsto_const_nhds (x := k xStar)).div hden hden_ne).neg).mul hdk_slope
        have hlim_eq :
            -(k xStar / (4 * k xStar ^ 2 * Real.sqrt c)) * deriv (deriv k) xStar =
              -Real.sqrt c / 2 := by
          have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
          have h2c : deriv (deriv k) xStar = 2 * k xStar * c := by
            rw [hc_eq]; field_simp [hk_pos.ne']
          rw [h2c]
          have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
          field_simp [hk_pos.ne', hsc_ne]
          nlinarith [hsq]
        rwa [← hlim_eq]
      have hderiv_tend : Tendsto (deriv (canardOrbit k xStar)) (𝓝[≠] xStar)
          (𝓝 (deriv (canardOrbit k xStar) xStar)) := by
        rw [(canardOrbit_hasDerivAt_xStar hk).deriv]
        refine hlim_rhs.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          (nhdsWithin_le_nhds (hk_diff.and hIoo))] with y hy_ne ⟨hy_kdiff, hy_Ioo⟩
        have hky_pos : 0 < k y := hk.pos (Ioo_subset_Icc_self hy_Ioo)
        have hsub_ne : y - xStar ≠ 0 := sub_ne_zero.mpr hy_ne
        have hrad_pos : 0 < 1 - k xStar / k y :=
          sub_pos.mpr ((div_lt_one hky_pos).mpr (hk.lt_of_ne (Ioo_subset_Icc_self hy_Ioo) hy_ne))
        have hinner_d : HasDerivAt (fun t ↦ 1 - k xStar / k t)
            (k xStar * deriv k y / k y ^ 2) y := by
          have hinv := (hy_kdiff.hasDerivAt).inv hky_pos.ne'
          have hdiv := (hasDerivAt_const y (1 : ℝ)).sub (hinv.const_mul (k xStar))
          refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
            simp [div_eq_mul_inv])).congr_deriv ?_
          field_simp [hky_pos.ne']; ring
        have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt (1 - k xStar / k t))
            (k xStar * deriv k y / (2 * k y ^ 2 * Real.sqrt (1 - k xStar / k y))) y := by
          refine (hinner_d.sqrt hrad_pos.ne').congr_deriv ?_
          field_simp [hky_pos.ne', (Real.sqrt_pos.mpr hrad_pos).ne']
        have hrad_id : 1 - k xStar / k y = q y * (y - xStar) ^ 2 := by
          dsimp [q]; field_simp [hky_pos.ne', hsub_ne]
        have hq_nonneg : 0 ≤ q y :=
          div_nonneg (div_nonneg (sub_nonneg.mpr (hk.le (Ioo_subset_Icc_self hy_Ioo)))
            (sq_nonneg _)) hky_pos.le
        have hsqrt_eq : Real.sqrt (1 - k xStar / k y) = Real.sqrt (q y) * |y - xStar| := by
          rw [hrad_id, Real.sqrt_mul hq_nonneg, Real.sqrt_sq_eq_abs]
        have hq_pos : 0 < Real.sqrt (q y) := Real.sqrt_pos.mpr
          (div_pos (div_pos (sub_pos.mpr (hk.lt_of_ne (Ioo_subset_Icc_self hy_Ioo) hy_ne))
            (sq_pos_of_ne_zero hsub_ne)) hky_pos)
        rcases lt_or_gt_of_ne hy_ne with hlt | hgt
        · have hup_d : HasDerivAt (canardUpperBranch k xStar)
              (k xStar * deriv k y / (4 * k y ^ 2 * Real.sqrt (1 - k xStar / k y))) y := by
            have h1 := ((hasDerivAt_const y (1 : ℝ)).add hsqrt_d).div_const 2
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
              simp [canardUpperBranch_def])).congr_deriv ?_
            ring
          have hf_d : HasDerivAt (canardOrbit k xStar)
              (k xStar * deriv k y / (4 * k y ^ 2 * Real.sqrt (1 - k xStar / k y))) y :=
            hup_d.congr_of_eventuallyEq (by
              filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
              rw [canardOrbit_def]; split_ifs <;>
                first | rfl | (exfalso; linarith [mem_Iio.mp ht]))
          rw [hf_d.deriv, hsqrt_eq, abs_of_neg (sub_neg.mpr hlt)]
          field_simp [hky_pos.ne', hsub_ne, hq_pos.ne']
        · have hlo_d : HasDerivAt (canardLowerBranch k xStar)
              (-k xStar * deriv k y / (4 * k y ^ 2 * Real.sqrt (1 - k xStar / k y))) y := by
            have h1 := ((hasDerivAt_const y (1 : ℝ)).sub hsqrt_d).div_const 2
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
              simp [canardLowerBranch_def])).congr_deriv ?_
            ring
          have hf_d : HasDerivAt (canardOrbit k xStar)
              (-k xStar * deriv k y / (4 * k y ^ 2 * Real.sqrt (1 - k xStar / k y))) y :=
            hlo_d.congr_of_eventuallyEq (by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
              rw [canardOrbit_def]; split_ifs <;>
                first | rfl | (exfalso; linarith [mem_Ioi.mp ht]))
          rw [hf_d.deriv, hsqrt_eq, abs_of_pos (sub_pos.mpr hgt)]
          field_simp [hky_pos.ne', hsub_ne, hq_pos.ne']
      have hcont_at : ContinuousAt (deriv (canardOrbit k xStar)) xStar :=
        continuousWithinAt_compl_self.mp hderiv_tend
      have heq_nhds : derivWithin (canardOrbit k xStar) (Icc 0 1) =ᶠ[𝓝 xStar]
          deriv (canardOrbit k xStar) := by
        filter_upwards [hIoo] with y hy
        exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      exact hcont_at.continuousWithinAt.congr_of_eventuallyEq
        (heq_nhds.filter_mono nhdsWithin_le_nhds)
        (derivWithin_of_mem_nhds (Icc_mem_nhds hk.mem_Ioo.1 hk.mem_Ioo.2))
    · let a := (xStar + x) / 2
      have hax : a < x := by dsimp [a]; linarith
      have hxa : xStar < a := by dsimp [a]; linarith
      have ha1 : a < 1 := by dsimp [a]; linarith [hx.2]
      have ha0 : 0 ≤ a := hk.mem_Ioo.1.le.trans hxa.le
      have hIoc_mem : Ioc a 1 ∈ 𝓝[Icc 0 1] x := by
        rw [show Ioc a (1 : ℝ) = Icc 0 1 ∩ Ioi a by
          ext y; exact ⟨fun h ↦ ⟨⟨ha0.trans h.1.le, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
        exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hax)
      have heq_on : EqOn (derivWithin (canardOrbit k xStar) (Icc 0 1))
          (derivWithin (canardLowerBranch k xStar) (Icc a 1)) (Ioc a 1) := fun y hy ↦ by
        have hy_a1 : y ∈ Icc a 1 := Ioc_subset_Icc_self hy
        have hy_01 : y ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hy.1.le, hy.2⟩
        have hy_mem : Ioc a 1 ∈ 𝓝[Icc 0 1] y := by
          rw [show Ioc a (1 : ℝ) = Icc 0 1 ∩ Ioi a by
            ext z; exact ⟨fun h ↦ ⟨⟨ha0.trans h.1.le, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
          exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hy.1)
        have hhd_lo : HasDerivWithinAt (canardLowerBranch k xStar)
            (derivWithin (canardLowerBranch k xStar) (Icc a 1) y) (Ioc a 1) y :=
          ((hcd_lo a hxa ha1).differentiableOn one_ne_zero y hy_a1).hasDerivWithinAt.mono
            Ioc_subset_Icc_self
        have hhd_orb : HasDerivWithinAt (canardOrbit k xStar)
            (derivWithin (canardLowerBranch k xStar) (Icc a 1) y) (Ioc a 1) y :=
          hhd_lo.congr (fun z hz ↦ by
            rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith [hz.1]))
            (by rw [canardOrbit_def]; split_ifs <;> first | rfl | (exfalso; linarith [hy.1]))
        have hhd_f : HasDerivWithinAt (canardOrbit k xStar)
            (derivWithin (canardLowerBranch k xStar) (Icc a 1) y) (Icc 0 1) y :=
          hhd_orb.mono_of_mem_nhdsWithin hy_mem
        exact hhd_f.derivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt hy_01)
      have hcont_lo : ContinuousWithinAt (derivWithin (canardLowerBranch k xStar) (Icc a 1))
          (Icc a 1) x :=
        ((contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) (uniqueDiffOn_Icc ha1)).mp
          (hcd_lo a hxa ha1)).2.2.continuousOn x ⟨hax.le, hx.2⟩
      exact ((hcont_lo.mono Ioc_subset_Icc_self).congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin heq_on) (heq_on ⟨hax, hx.2⟩)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIoc_mem))
  exact (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) (uniqueDiffOn_Icc zero_lt_one)).mpr
    ⟨hdiff, fun h ↦ absurd h (by simp), contDiffOn_zero.mpr hderiv_cont⟩

/-- **Lemma 1 (7)**: `canardOrbit` solves the reduced ODE globally on `[0, 1]`, passing smoothly
(`C^1`) through the folded saddle `(x^\ast, 1/2)`. -/
theorem canardOrbit_reduced_ode {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    IsReducedODESol k 0 1 (canardOrbit k xStar) :=
  isReducedODESol_of_const_hamiltonian (J₀ := k xStar / 4) zero_lt_one Subset.rfl
    (hk.contDiffOn.of_le (by norm_num)) (fun x hx ↦ hk.pos hx) (canardOrbit_contDiffOn hk)
    (fun x hx ↦ canardOrbit_hamiltonian hk hx)

/-- **Lemma 1 (7)**: `canardOrbit` solves the reduced ODE on any subinterval `[a, b] \subseteq
[0, 1]` (`a < b`). -/
theorem canardOrbit_reduced_ode_on_subinterval {k : ℝ → ℝ} {xStar a b : ℝ}
    (hk : IsBottleneck k xStar) (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) :
    IsReducedODESol k a b (canardOrbit k xStar) :=
  isReducedODESol_of_const_hamiltonian (J₀ := k xStar / 4) hab hsub
    (hk.contDiffOn.of_le (by norm_num)) (fun x hx ↦ hk.pos hx)
    ((canardOrbit_contDiffOn hk).mono hsub) (fun x hx ↦ canardOrbit_hamiltonian hk (hsub hx))

/-- Continuity of `fauxCanardOrbit k xStar` on `[0, 1]`. -/
theorem fauxCanardOrbit_continuousOn {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    ContinuousOn (fauxCanardOrbit k xStar) (Icc 0 1) :=
  continuousOn_const.sub (canardOrbit_continuousOn hk)

/-- **Lemma 1 (7)**: Differentiability of `\tilde{S}_c` at the folded saddle `(x^\ast, 1/2)`
with exact slope `+\frac{1}{2}\sqrt{g'(x^\ast)/2}`. -/
theorem fauxCanardOrbit_hasDerivAt_xStar {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    HasDerivAt (fauxCanardOrbit k xStar) (Real.sqrt (deriv (bottleneckLogDeriv k) xStar / 2) / 2)
      xStar := by
  have hfn : fauxCanardOrbit k xStar = (fun _ ↦ (1 : ℝ)) - canardOrbit k xStar := by
    ext x; simp [fauxCanardOrbit_def]
  rw [hfn]
  exact ((hasDerivAt_const xStar (1 : ℝ)).sub (canardOrbit_hasDerivAt_xStar hk)).congr_deriv
    (by ring)

/-- **Lemma 1 (7)**: Global `C^1([0, 1])` regularity of `fauxCanardOrbit` across the folded
saddle `(x^\ast, 1/2)`. -/
theorem fauxCanardOrbit_contDiffOn {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    ContDiffOn ℝ 1 (fauxCanardOrbit k xStar) (Icc 0 1) :=
  contDiffOn_const.sub (canardOrbit_contDiffOn hk)

/-- **Lemma 1 (7)**: `fauxCanardOrbit` solves the reduced ODE globally on `[0, 1]`. -/
theorem fauxCanardOrbit_reduced_ode {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    IsReducedODESol k 0 1 (fauxCanardOrbit k xStar) :=
  (isReducedODESol_reflect zero_lt_one).mpr (canardOrbit_reduced_ode hk)

/-- **Lemma 1 (7)**: `fauxCanardOrbit` solves the reduced ODE on any subinterval `[a, b] \subseteq
[0, 1]` (`a < b`). -/
theorem fauxCanardOrbit_reduced_ode_on_subinterval {k : ℝ → ℝ} {xStar a b : ℝ}
    (hk : IsBottleneck k xStar) (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) :
    IsReducedODESol k a b (fauxCanardOrbit k xStar) :=
  (isReducedODESol_reflect hab).mpr (canardOrbit_reduced_ode_on_subinterval hk hab hsub)

end Papers.arxiv_2211_16652
