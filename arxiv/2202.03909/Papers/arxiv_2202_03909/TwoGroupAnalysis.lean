module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   vaccination at high reproductive numbers: sharp transitions and counter-intuitive
   allocations", arXiv:2202.03909 (v1), https://arxiv.org/abs/2202.03909, DOI:
   https://doi.org/10.1098/rspb.2022.1525. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03909.TwoGroupSetup

import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate

/-!
# Two-Group Vaccination Phase Transition and Boundary Optimality

This module builds on `Papers.«arxiv-2202.03909».TwoGroupSetup` to establish the transition
thresholds $r^*$ and $R_0^*$, the single-group crossing (Lemma 5), the implicit differentiation
and constancy properties of $\zeta(v_1) = Z(v_1, v - v_1)$ (Lemma 6), the sharp two-group
optimal vaccination transition theorem (Theorem 2), and the concrete benchmark verification from
Section 3, Section 5.5, and Appendix B of Nir Gavish and Guy Katriel, *"Optimal vaccination at
high reproductive numbers: sharp transitions and counter-intuitive allocations"*
(`arXiv:2202.03909v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2202.03909».twoGroupRStar`, `Papers.«arxiv-2202.03909».twoGroupR0Star`:
  transition threshold parameters $r^*$ and $R_0^*$.
- `Papers.«arxiv-2202.03909».twoGroup_at_rStar`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_ad_lt`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_ad_gt`: evaluation at $r^*$ and crossing of the
  single-group final sizes $Z_1(r)$ and $Z_2(r)$.
- `Papers.«arxiv-2202.03909».twoGroupZeta`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_mixed_eq`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_mixed_gt_zero_of_lt_rStar`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_mixed_gt_v_of_rStar_lt`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_mixed_deriv_ne_zero`: one-parameter allocation final
  size $\zeta(v_1) = Z(v_1, v - v_1)$, constancy at $r = r^*$, boundary comparisons, and implicit
  differentiation formula on $(0, v)$.
- `Papers.«arxiv-2202.03909».twoGroup_main_lt_R0Star`,
  `Papers.«arxiv-2202.03909».twoGroup_main_lt_R0Star_strict`,
  `Papers.«arxiv-2202.03909».twoGroup_main_gt_R0Star`: sharp optimal vaccination phase
  transition at $R_0^*$.
- `Papers.«arxiv-2202.03909».twoGroupExample_nonvacuous`: concrete benchmark parameter
  verification from Section 5.5.

## Source correspondence

- `\label{ad}`, `\label{drs}`, `\label{ny}`: `twoGroupRStar`, `twoGroupZ1_lt_kappa_div_of_lt_rStar`,
  `twoGroupZ1_gt_kappa_div_of_rStar_lt`, `twoGroup_lemma_ad_lt`, `twoGroup_lemma_ad_gt`
- `\label{mixed}`, `\label{fz1}`, `\label{cr}`: `twoGroupZeta`,
  `twoGroup_lemma_mixed_eq`, `twoGroup_lemma_mixed_gt_zero_of_lt_rStar`,
  `twoGroup_lemma_mixed_gt_v_of_rStar_lt`, `twoGroup_lemma_mixed_deriv_ne_zero`
- `\label{thm:main}`, `\label{main}`, `\label{eq:R0*}`, `\label{op}`, `\label{SIop}`:
  `twoGroupR0Star`, `twoGroup_main_lt_R0Star`, `twoGroup_main_lt_R0Star_strict`,
  `twoGroup_main_gt_R0Star`
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2202_03909

/-! ### Section 4: Transition threshold `r*` and Lemma 5 -/

/-- The transition threshold `r*` in the two-group model:
`r* = κ / (1 - (N₁ - v) * α - N₂ * α^σ - v * α^ε)`. -/
noncomputable def twoGroupRStar (N₁ N₂ σ ε v : ℝ) : ℝ :=
  twoGroupKappa σ ε /
    (1 - (N₁ - v) * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
      v * (twoGroupAlpha σ ε) ^ ε)

theorem twoGroupRStar_def (N₁ N₂ σ ε v : ℝ) :
    twoGroupRStar N₁ N₂ σ ε v =
      twoGroupKappa σ ε /
        (1 - (N₁ - v) * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
          v * (twoGroupAlpha σ ε) ^ ε) := by
  rfl

/-- Algebraic equivalence between the denominator of `r*` and the denominator of `R₀*` using
`g(α) = 0`. -/
theorem twoGroupRStar_denom_eq (N₁ N₂ σ ε v : ℝ) :
    1 - (N₁ - v) * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
        v * (twoGroupAlpha σ ε) ^ ε =
      1 - N₁ * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
        v * ((twoGroupAlpha σ ε) ^ ε - twoGroupAlpha σ ε) := by
  ring

private theorem twoGroupRStar_denom_mem_Ioo {N₁ N₂ σ ε v : ℝ}
    (_hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁) (hσ : 1 < σ) (hε₀ : 0 < ε) (_hε₁ : ε < 1) :
    1 - (N₁ - v) * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
      v * (twoGroupAlpha σ ε) ^ ε ∈ Ioo (0 : ℝ) 1 := by
  have hα := twoGroupAlpha_mem_Ioo hσ hε₀ _hε₁
  have ha1 : (twoGroupAlpha σ ε) ^ σ < 1 := Real.rpow_lt_one hα.1.le hα.2 (by linarith)
  have ha2 : (twoGroupAlpha σ ε) ^ ε < 1 := Real.rpow_lt_one hα.1.le hα.2 hε₀
  have hp1 : 0 < (twoGroupAlpha σ ε) ^ σ := Real.rpow_pos_of_pos hα.1 _
  have hp2 : 0 < (twoGroupAlpha σ ε) ^ ε := Real.rpow_pos_of_pos hα.1 _
  have hsub : 0 ≤ N₁ - v := sub_nonneg.mpr hv₁
  have hm1 : 0 ≤ (N₁ - v) * twoGroupAlpha σ ε := mul_nonneg hsub hα.1.le
  have hm2 : 0 < N₂ * (twoGroupAlpha σ ε) ^ σ := mul_pos hN₂ hp1
  have hm3 : 0 ≤ v * (twoGroupAlpha σ ε) ^ ε := mul_nonneg hv₀ hp2.le
  have hsum_pos : 0 < (N₁ - v) * twoGroupAlpha σ ε + N₂ * (twoGroupAlpha σ ε) ^ σ +
      v * (twoGroupAlpha σ ε) ^ ε := by linarith
  have hsum_lt : (N₁ - v) * twoGroupAlpha σ ε + N₂ * (twoGroupAlpha σ ε) ^ σ +
      v * (twoGroupAlpha σ ε) ^ ε < 1 := by
    have h1 : (N₁ - v) * twoGroupAlpha σ ε ≤ (N₁ - v) * 1 :=
      mul_le_mul_of_nonneg_left hα.2.le hsub
    have h2 : N₂ * (twoGroupAlpha σ ε) ^ σ < N₂ * 1 := mul_lt_mul_of_pos_left ha1 hN₂
    have h3 : v * (twoGroupAlpha σ ε) ^ ε ≤ v * 1 := mul_le_mul_of_nonneg_left ha2.le hv₀
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For valid parameters, `twoGroupRStar N₁ N₂ σ ε v > 0`. -/
theorem twoGroupRStar_pos {N₁ N₂ σ ε v : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁) (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 < twoGroupRStar N₁ N₂ σ ε v := by
  rw [twoGroupRStar_def]
  exact div_pos (twoGroupKappa_pos hσ hε₀ hε₁)
    (twoGroupRStar_denom_mem_Ioo hN₁ hN₂ hN hv₀ hv₁ hσ hε₀ hε₁).1

/-- At `r = r*`, `Z₁(r*) = κ / r*` and `Z₂(r*) = κ / r*`, with `r* > r₁` and `r* > r₂`. -/
theorem twoGroup_at_rStar {N₁ N₂ σ ε v : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    twoGroupR1 N₁ N₂ σ ε v < twoGroupRStar N₁ N₂ σ ε v ∧
      twoGroupR2 N₁ N₂ σ ε v < twoGroupRStar N₁ N₂ σ ε v ∧
      twoGroupZ1 N₁ N₂ σ ε v (twoGroupRStar N₁ N₂ σ ε v) =
        twoGroupKappa σ ε / twoGroupRStar N₁ N₂ σ ε v ∧
      twoGroupZ2 N₁ N₂ σ ε v (twoGroupRStar N₁ N₂ σ ε v) =
        twoGroupKappa σ ε / twoGroupRStar N₁ N₂ σ ε v := by
  set rstar := twoGroupRStar N₁ N₂ σ ε v
  set Zstar := twoGroupKappa σ ε / rstar
  have hden := twoGroupRStar_denom_mem_Ioo hN₁ hN₂ hN hv₀ hv₁ hσ hε₀ hε₁
  have hrstar_pos : 0 < rstar := twoGroupRStar_pos hN₁ hN₂ hN hv₀ hv₁ hσ hε₀ hε₁
  have hZstar_eq : Zstar = 1 - (N₁ - v) * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
      v * (twoGroupAlpha σ ε) ^ ε := by
    have hκ := (twoGroupKappa_pos hσ hε₀ hε₁).ne'
    change twoGroupKappa σ ε / twoGroupRStar N₁ N₂ σ ε v = _
    rw [twoGroupRStar_def, div_div_cancel₀ hκ]
  have hZstar_mem : Zstar ∈ Ioo (0 : ℝ) 1 := hZstar_eq ▸ hden
  have hprod : rstar * Zstar = twoGroupKappa σ ε := mul_div_cancel₀ _ hrstar_pos.ne'
  have hf1_eq : twoGroupFSEMap N₁ N₂ σ ε rstar v 0 Zstar = Zstar := by
    rw [twoGroupFSEMap_v_zero, twoGroupF1_def]
    have e1 : Real.exp (-rstar * Zstar) = twoGroupAlpha σ ε := by
      rw [neg_mul, hprod, exp_neg_twoGroupKappa hσ hε₀ hε₁]
    have e2 : Real.exp (-σ * rstar * Zstar) = (twoGroupAlpha σ ε) ^ σ := by
      rw [show -σ * rstar * Zstar = -σ * (rstar * Zstar) by ring, hprod,
        exp_neg_mul_twoGroupKappa hσ hε₀ hε₁]
    have e3 : Real.exp (-ε * rstar * Zstar) = (twoGroupAlpha σ ε) ^ ε := by
      rw [show -ε * rstar * Zstar = -ε * (rstar * Zstar) by ring, hprod,
        exp_neg_mul_twoGroupKappa hσ hε₀ hε₁]
    rw [e1, e2, e3, ← hZstar_eq]
  have hf2_eq : twoGroupFSEMap N₁ N₂ σ ε rstar 0 v Zstar = Zstar := by
    rw [twoGroupFSEMap_zero_v]
    have hdiff : twoGroupF1 N₁ N₂ σ ε v rstar Zstar - twoGroupF2 N₁ N₂ σ ε v rstar Zstar = 0 := by
      rw [twoGroupF1_sub_twoGroupF2]
      have e1 : Real.exp (-rstar * Zstar) = twoGroupAlpha σ ε := by
        rw [neg_mul, hprod, exp_neg_twoGroupKappa hσ hε₀ hε₁]
      rw [e1, twoGroupAuxG_twoGroupAlpha hσ hε₀ hε₁, mul_zero]
    rw [twoGroupFSEMap_v_zero] at hf1_eq
    linarith
  have hu1 := twoGroupFinalSize_unique hN hv₀ hv₁ le_rfl hN₂.le hσ hε₀ hrstar_pos
    hZstar_mem.1 hf1_eq
  have hu2 := twoGroupFinalSize_unique hN le_rfl hN₁.le hv₀ hv₂ hσ hε₀ hrstar_pos
    hZstar_mem.1 hf2_eq
  exact ⟨by simpa [twoGroupRCrit_v_zero] using hu1.1, by simpa [twoGroupRCrit_zero_v] using hu2.1,
    by simpa [twoGroupZ1_def] using hu1.2.symm,
    by simpa [twoGroupZ2_def] using hu2.2.symm⟩

private theorem twoGroupFSEMap_strictMono_r {N₁ N₂ σ ε r₁ r₂ v₁ v₂ Z : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : r₁ < r₂) (hZ : 0 < Z) :
    twoGroupFSEMap N₁ N₂ σ ε r₁ v₁ v₂ Z < twoGroupFSEMap N₁ N₂ σ ε r₂ v₁ v₂ Z := by
  rw [twoGroupFSEMap_def, twoGroupFSEMap_def]
  have ha₁ : 0 ≤ N₁ - v₁ := sub_nonneg.mpr hv₁N
  have ha₂ : 0 ≤ N₂ - v₂ := sub_nonneg.mpr hv₂N
  have hσ₀ : 0 < σ := by linarith
  have e1 : Real.exp (-r₂ * Z) < Real.exp (-r₁ * Z) := Real.exp_lt_exp.mpr (by nlinarith)
  have e2 : Real.exp (-σ * r₂ * Z) < Real.exp (-σ * r₁ * Z) := by
    apply Real.exp_lt_exp.mpr
    have : σ * r₁ * Z < σ * r₂ * Z := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr hσ₀) hZ
    linarith
  have e3 : Real.exp (-ε * r₂ * Z) < Real.exp (-ε * r₁ * Z) := by
    apply Real.exp_lt_exp.mpr
    have : ε * r₁ * Z < ε * r₂ * Z := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr hε) hZ
    linarith
  have e4 : Real.exp (-σ * ε * r₂ * Z) < Real.exp (-σ * ε * r₁ * Z) := by
    apply Real.exp_lt_exp.mpr
    have hσε : 0 < σ * ε := mul_pos hσ₀ hε
    have : σ * ε * r₁ * Z < σ * ε * r₂ * Z :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr hσε) hZ
    linarith
  have le1 : (N₁ - v₁) * Real.exp (-r₂ * Z) ≤ (N₁ - v₁) * Real.exp (-r₁ * Z) :=
    mul_le_mul_of_nonneg_left e1.le ha₁
  have le2 : (N₂ - v₂) * Real.exp (-σ * r₂ * Z) ≤ (N₂ - v₂) * Real.exp (-σ * r₁ * Z) :=
    mul_le_mul_of_nonneg_left e2.le ha₂
  have le3 : v₁ * Real.exp (-ε * r₂ * Z) ≤ v₁ * Real.exp (-ε * r₁ * Z) :=
    mul_le_mul_of_nonneg_left e3.le hv₁0
  have le4 : v₂ * Real.exp (-σ * ε * r₂ * Z) ≤ v₂ * Real.exp (-σ * ε * r₁ * Z) :=
    mul_le_mul_of_nonneg_left e4.le hv₂0
  rcases lt_or_eq_of_le ha₁ with ha₁' | ha₁'
  · have lt1 : (N₁ - v₁) * Real.exp (-r₂ * Z) < (N₁ - v₁) * Real.exp (-r₁ * Z) :=
      mul_lt_mul_of_pos_left e1 ha₁'
    linarith
  · rcases lt_or_eq_of_le ha₂ with ha₂' | ha₂'
    · have lt2 : (N₂ - v₂) * Real.exp (-σ * r₂ * Z) < (N₂ - v₂) * Real.exp (-σ * r₁ * Z) :=
        mul_lt_mul_of_pos_left e2 ha₂'
      linarith
    · rcases lt_or_eq_of_le hv₁0 with hv₁' | hv₁'
      · have lt3 : v₁ * Real.exp (-ε * r₂ * Z) < v₁ * Real.exp (-ε * r₁ * Z) :=
          mul_lt_mul_of_pos_left e3 hv₁'
        linarith
      · have hv₂' : 0 < v₂ := by linarith
        have lt4 : v₂ * Real.exp (-σ * ε * r₂ * Z) < v₂ * Real.exp (-σ * ε * r₁ * Z) :=
          mul_lt_mul_of_pos_left e4 hv₂'
        linarith

/-- `Z₁(r)` is strictly increasing in `r` on `(r₁, ∞)`. -/
theorem twoGroupZ1_strictMono {N₁ N₂ σ ε v rₐ r_b : ℝ}
    (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁)
    (hσ : 1 < σ) (hε : 0 < ε)
    (hr₁ : twoGroupR1 N₁ N₂ σ ε v < rₐ) (hab : rₐ < r_b) :
    twoGroupZ1 N₁ N₂ σ ε v rₐ < twoGroupZ1 N₁ N₂ σ ε v r_b := by
  have hrₐ' : twoGroupRCrit N₁ N₂ σ ε v 0 < rₐ := by simpa using hr₁
  have hr_b' : twoGroupRCrit N₁ N₂ σ ε v 0 < r_b := lt_trans hrₐ' hab
  obtain ⟨hmem_a, hfix_a⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN hv₀ hv₁ le_rfl hN₂.le hσ hε hrₐ'
  have hlt := twoGroupFSEMap_strictMono_r hN hv₀ hv₁ le_rfl hN₂.le hσ hε hab hmem_a.1
  rw [hfix_a] at hlt
  exact (twoGroupFinalSize_lt_iff hN hv₀ hv₁ le_rfl hN₂.le hσ hε hr_b' hmem_a.1).1.mpr hlt

/-- For `r₁ < r < r*`, `Z₁(r) < κ / r`. -/
theorem twoGroupZ1_lt_kappa_div_of_lt_rStar {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hr₁ : twoGroupR1 N₁ N₂ σ ε v < r) (hr : r < twoGroupRStar N₁ N₂ σ ε v) :
    twoGroupZ1 N₁ N₂ σ ε v r < twoGroupKappa σ ε / r := by
  have hr₁_pos : 0 < twoGroupR1 N₁ N₂ σ ε v := by
    rw [twoGroupR1_def]
    have : 0 ≤ N₁ - v := sub_nonneg.mpr hv₁
    positivity
  have hr_pos : 0 < r := lt_trans hr₁_pos hr₁
  have hZ1_lt := twoGroupZ1_strictMono hN₂ hN hv₀ hv₁ hσ hε₀ hr₁ hr
  have hat := (twoGroup_at_rStar hN₁ hN₂ hN hv₀ hv₁ hv₂ hσ hε₀ hε₁).2.2.1
  have hZ1_nonneg : 0 ≤ twoGroupZ1 N₁ N₂ σ ε v r := twoGroupFinalSize_nonneg _ _ _ _ _ _ _
  have hprod : r * twoGroupZ1 N₁ N₂ σ ε v r <
      twoGroupRStar N₁ N₂ σ ε v * twoGroupZ1 N₁ N₂ σ ε v (twoGroupRStar N₁ N₂ σ ε v) :=
    mul_lt_mul'' hr hZ1_lt hr_pos.le hZ1_nonneg
  rw [hat, mul_div_cancel₀ _ (twoGroupRStar_pos hN₁ hN₂ hN hv₀ hv₁ hσ hε₀ hε₁).ne'] at hprod
  exact (lt_div_iff₀ hr_pos).mpr (by linarith)

/-- For `r > r*`, `κ / r < Z₁(r)`. -/
theorem twoGroupZ1_gt_kappa_div_of_rStar_lt {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hr : twoGroupRStar N₁ N₂ σ ε v < r) :
    twoGroupKappa σ ε / r < twoGroupZ1 N₁ N₂ σ ε v r := by
  have hrstar_pos := twoGroupRStar_pos hN₁ hN₂ hN hv₀ hv₁ hσ hε₀ hε₁
  have hr_pos : 0 < r := lt_trans hrstar_pos hr
  have hr₁_star := (twoGroup_at_rStar hN₁ hN₂ hN hv₀ hv₁ hv₂ hσ hε₀ hε₁).1
  have hat := (twoGroup_at_rStar hN₁ hN₂ hN hv₀ hv₁ hv₂ hσ hε₀ hε₁).2.2.1
  have hZ1_lt := twoGroupZ1_strictMono hN₂ hN hv₀ hv₁ hσ hε₀ hr₁_star hr
  have hZstar_nonneg : 0 ≤ twoGroupZ1 N₁ N₂ σ ε v (twoGroupRStar N₁ N₂ σ ε v) :=
    twoGroupFinalSize_nonneg _ _ _ _ _ _ _
  have hprod : twoGroupRStar N₁ N₂ σ ε v * twoGroupZ1 N₁ N₂ σ ε v (twoGroupRStar N₁ N₂ σ ε v) <
      r * twoGroupZ1 N₁ N₂ σ ε v r :=
    mul_lt_mul'' hr hZ1_lt hrstar_pos.le hZstar_nonneg
  rw [hat, mul_div_cancel₀ _ hrstar_pos.ne'] at hprod
  exact (div_lt_iff₀ hr_pos).mpr (by linarith)

/-- When `r₂ < r < r*`, allocating all vaccine to group 2 gives a strictly smaller final size
than allocating all vaccine to group 1: `Z₂(r) < Z₁(r)`. -/
theorem twoGroup_lemma_ad_lt {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 < v) (hv₁ : v ≤ N₁) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hr₂ : twoGroupR2 N₁ N₂ σ ε v < r) (hr : r < twoGroupRStar N₁ N₂ σ ε v) :
    twoGroupZ2 N₁ N₂ σ ε v r < twoGroupZ1 N₁ N₂ σ ε v r := by
  have hr₁₂ := twoGroup_lemma_bp_iv hN₁ hN₂ hv₀ hv₂ hσ hε₀ hε₁
  have hr₁ : twoGroupR1 N₁ N₂ σ ε v < r := lt_trans hr₁₂ hr₂
  have hr₁' : twoGroupRCrit N₁ N₂ σ ε v 0 < r := by simpa using hr₁
  obtain ⟨hmem1, hfix1⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN hv₀.le hv₁ le_rfl hN₂.le hσ hε₀ hr₁'
  rw [twoGroupFSEMap_v_zero] at hfix1
  have hr_pos : 0 < r := by
    have hr2_pos : 0 < twoGroupR2 N₁ N₂ σ ε v := by
      rw [twoGroupR2_def]
      have : 0 ≤ N₂ - v := sub_nonneg.mpr hv₂
      positivity
    exact hr2_pos.trans hr₂
  have hZ1_lt_κ := twoGroupZ1_lt_kappa_div_of_lt_rStar hN₁ hN₂ hN hv₀.le hv₁ hv₂ hσ hε₀ hε₁ hr₁ hr
  have hc2 : twoGroupF2 N₁ N₂ σ ε v r (twoGroupZ1 N₁ N₂ σ ε v r) <
      twoGroupF1 N₁ N₂ σ ε v r (twoGroupZ1 N₁ N₂ σ ε v r) :=
    twoGroup_lemma_c2_lt hσ hε₀ hε₁ hv₀ hr_pos hmem1.1 hZ1_lt_κ
  have hfix1' : twoGroupF1 N₁ N₂ σ ε v r (twoGroupZ1 N₁ N₂ σ ε v r) = twoGroupZ1 N₁ N₂ σ ε v r :=
    hfix1
  rw [hfix1'] at hc2
  exact (twoGroup_lemma_bp_iii_f2 hN₁ hN hv₀.le hv₂ hσ hε₀ hr₂ hmem1.1).2.mpr hc2

/-- When `r > r*`, allocating all vaccine to group 1 gives a strictly smaller final size than
allocating all vaccine to group 2: `Z₁(r) < Z₂(r)`. -/
theorem twoGroup_lemma_ad_gt {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 < v) (hv₁ : v ≤ N₁) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hr : twoGroupRStar N₁ N₂ σ ε v < r) :
    twoGroupZ1 N₁ N₂ σ ε v r < twoGroupZ2 N₁ N₂ σ ε v r := by
  have hat := twoGroup_at_rStar hN₁ hN₂ hN hv₀.le hv₁ hv₂ hσ hε₀ hε₁
  have hr₁ : twoGroupR1 N₁ N₂ σ ε v < r := lt_trans hat.1 hr
  have hr₂ : twoGroupR2 N₁ N₂ σ ε v < r := lt_trans hat.2.1 hr
  have hr₁' : twoGroupRCrit N₁ N₂ σ ε v 0 < r := by simpa using hr₁
  obtain ⟨hmem1, hfix1⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN hv₀.le hv₁ le_rfl hN₂.le hσ hε₀ hr₁'
  rw [twoGroupFSEMap_v_zero] at hfix1
  have hrstar_pos := twoGroupRStar_pos hN₁ hN₂ hN hv₀.le hv₁ hσ hε₀ hε₁
  have hr_pos : 0 < r := lt_trans hrstar_pos hr
  have hZ1_gt_κ := twoGroupZ1_gt_kappa_div_of_rStar_lt hN₁ hN₂ hN hv₀.le hv₁ hv₂ hσ hε₀ hε₁ hr
  have hc2 : twoGroupF1 N₁ N₂ σ ε v r (twoGroupZ1 N₁ N₂ σ ε v r) <
      twoGroupF2 N₁ N₂ σ ε v r (twoGroupZ1 N₁ N₂ σ ε v r) :=
    twoGroup_lemma_c2_gt hσ hε₀ hε₁ hv₀ hr_pos hZ1_gt_κ
  have hfix1' : twoGroupF1 N₁ N₂ σ ε v r (twoGroupZ1 N₁ N₂ σ ε v r) = twoGroupZ1 N₁ N₂ σ ε v r :=
    hfix1
  rw [hfix1'] at hc2
  exact (twoGroup_lemma_bp_iii_f2 hN₁ hN hv₀.le hv₂ hσ hε₀ hr₂ hmem1.1).1.mpr hc2

/-! ### Section 5: Boundary optimality of `ζ(v₁) = Z(v₁, v - v₁)` and Theorem 2 -/

/-- One-parameter epidemic final size `ζ(v₁) = Z(v₁, v - v₁)` as a function of the fraction
`v₁ ∈ [0, v]` allocated to group 1. -/
noncomputable def twoGroupZeta (N₁ N₂ σ ε v r v₁ : ℝ) : ℝ :=
  twoGroupFinalSize N₁ N₂ σ ε r v₁ (v - v₁)

theorem twoGroupZeta_def (N₁ N₂ σ ε v r v₁ : ℝ) :
    twoGroupZeta N₁ N₂ σ ε v r v₁ = twoGroupFinalSize N₁ N₂ σ ε r v₁ (v - v₁) := by
  rfl

@[simp]
theorem twoGroupZeta_zero (N₁ N₂ σ ε v r : ℝ) :
    twoGroupZeta N₁ N₂ σ ε v r 0 = twoGroupZ2 N₁ N₂ σ ε v r := by
  simp [twoGroupZeta_def, twoGroupZ2_def]

@[simp]
theorem twoGroupZeta_v (N₁ N₂ σ ε v r : ℝ) :
    twoGroupZeta N₁ N₂ σ ε v r v = twoGroupZ1 N₁ N₂ σ ε v r := by
  simp [twoGroupZeta_def, twoGroupZ1_def]

/-- Algebraic decomposition of `twoGroupFSEMap N₁ N₂ σ ε r v₁ (v - v₁) Z` as a convex
combination of `f₂(Z)` and `f₁(Z)`, or equivalently `f₂(Z) + v₁ * g(e^{-r Z})`. -/
theorem twoGroupFSEMap_v₁_sub_eq_F2_add (N₁ N₂ σ ε v r v₁ Z : ℝ) :
    twoGroupFSEMap N₁ N₂ σ ε r v₁ (v - v₁) Z =
      twoGroupF2 N₁ N₂ σ ε v r Z + v₁ * twoGroupAuxG σ ε (Real.exp (-r * Z)) := by
  rw [twoGroupFSEMap_def, twoGroupF2_def, twoGroupAuxG_def]
  have hpos : 0 < Real.exp (-r * Z) := Real.exp_pos _
  have h1 : (Real.exp (-r * Z)) ^ σ = Real.exp (-σ * r * Z) := by
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    ring_nf
  have h2 : (Real.exp (-r * Z)) ^ ε = Real.exp (-ε * r * Z) := by
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    ring_nf
  have h3 : (Real.exp (-r * Z)) ^ (σ * ε) = Real.exp (-σ * ε * r * Z) := by
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    ring_nf
  rw [h1, h2, h3]
  ring

/-- Algebraic decomposition `F(v₁, v - v₁, Z) = f₁(Z) - (v - v₁) * g(e^{-r Z})`. -/
theorem twoGroupFSEMap_v₁_sub_eq_F1_sub (N₁ N₂ σ ε v r v₁ Z : ℝ) :
    twoGroupFSEMap N₁ N₂ σ ε r v₁ (v - v₁) Z =
      twoGroupF1 N₁ N₂ σ ε v r Z - (v - v₁) * twoGroupAuxG σ ε (Real.exp (-r * Z)) := by
  rw [twoGroupFSEMap_v₁_sub_eq_F2_add]
  have hdiff := twoGroupF1_sub_twoGroupF2 N₁ N₂ σ ε v r Z
  linarith

/-- Monotonicity of the threshold `r_crit(v₁, v - v₁)`: for `v₁ ∈ [0, v]`, `r_crit(v₁, v - v₁) ≤ r₂`
(and strictly so when `v₁ > 0`), and `r₁ ≤ r_crit(v₁, v - v₁)`. -/
theorem twoGroupRCrit_le_twoGroupR2 {N₁ N₂ σ ε v v₁ : ℝ}
    (_hN₁ : 0 < N₁) (_hN : N₁ + N₂ = 1)
    (hv₁0 : 0 ≤ v₁) (_hv₁v : v₁ ≤ v) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (_hε₀ : 0 < ε) (hε₁ : ε < 1) :
    twoGroupRCrit N₁ N₂ σ ε v₁ (v - v₁) ≤ twoGroupR2 N₁ N₂ σ ε v := by
  rw [twoGroupRCrit_def, twoGroupR2_def]
  have hd₂ : 0 < N₁ + σ * (N₂ - v) + σ * ε * v := by
    have hN₂v : 0 ≤ N₂ - v := sub_nonneg.mpr hv₂
    have hσ₀ : 0 < σ := by linarith
    have h2 : 0 ≤ σ * (N₂ - v) := mul_nonneg hσ₀.le hN₂v
    have h3 : 0 ≤ σ * ε * v := by
      have : 0 ≤ v := le_trans hv₁0 _hv₁v
      exact mul_nonneg (mul_nonneg hσ₀.le _hε₀.le) this
    linarith
  have hdiff : ((N₁ - v₁) + σ * (N₂ - (v - v₁)) + ε * v₁ + σ * ε * (v - v₁)) -
      (N₁ + σ * (N₂ - v) + σ * ε * v) = v₁ * (σ - 1) * (1 - ε) := by ring
  have hle : N₁ + σ * (N₂ - v) + σ * ε * v ≤
      (N₁ - v₁) + σ * (N₂ - (v - v₁)) + ε * v₁ + σ * ε * (v - v₁) := by
    rw [← sub_nonneg, hdiff]
    have hσ' : 0 ≤ σ - 1 := sub_nonneg.mpr hσ.le
    have hε' : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁.le
    exact mul_nonneg (mul_nonneg hv₁0 hσ') hε'
  exact inv_anti₀ hd₂ hle

/-- At `r = r*`, `ζ(v₁) = κ / r*` is constant across all `v₁ ∈ [0, v]`. -/
theorem twoGroup_lemma_mixed_eq {N₁ N₂ σ ε v v₁ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hv₁0 : 0 ≤ v₁) (hv₁v : v₁ ≤ v) :
    twoGroupZeta N₁ N₂ σ ε v (twoGroupRStar N₁ N₂ σ ε v) v₁ =
      twoGroupKappa σ ε / twoGroupRStar N₁ N₂ σ ε v := by
  set rstar := twoGroupRStar N₁ N₂ σ ε v
  set Zstar := twoGroupKappa σ ε / rstar
  have hrstar_pos := twoGroupRStar_pos hN₁ hN₂ hN hv₀ hv₁ hσ hε₀ hε₁
  have hZstar_pos : 0 < Zstar := div_pos (twoGroupKappa_pos hσ hε₀ hε₁) hrstar_pos
  have hat := twoGroup_at_rStar hN₁ hN₂ hN hv₀ hv₁ hv₂ hσ hε₀ hε₁
  have hr₂ : twoGroupR2 N₁ N₂ σ ε v < rstar := hat.2.1
  have hf2_fix : twoGroupF2 N₁ N₂ σ ε v rstar Zstar = Zstar := by
    have hspec := twoGroupFinalSize_spec_of_rCrit_lt hN le_rfl hN₁.le hv₀ hv₂ hσ hε₀
      (by simpa using hr₂)
    have hZ2_eq : twoGroupZ2 N₁ N₂ σ ε v rstar = Zstar := hat.2.2.2
    rw [twoGroupZ2_def] at hZ2_eq
    rw [hZ2_eq, twoGroupFSEMap_zero_v] at hspec
    exact hspec.2
  have hZstar_fix : twoGroupFSEMap N₁ N₂ σ ε rstar v₁ (v - v₁) Zstar = Zstar := by
    rw [twoGroupFSEMap_v₁_sub_eq_F2_add]
    have hprod : rstar * Zstar = twoGroupKappa σ ε := mul_div_cancel₀ _ hrstar_pos.ne'
    have he : Real.exp (-rstar * Zstar) = twoGroupAlpha σ ε := by
      rw [neg_mul, hprod, exp_neg_twoGroupKappa hσ hε₀ hε₁]
    rw [he, twoGroupAuxG_twoGroupAlpha hσ hε₀ hε₁, mul_zero, add_zero, hf2_fix]
  have hu := twoGroupFinalSize_unique hN hv₁0 (hv₁v.trans hv₁) (sub_nonneg.mpr hv₁v)
    (by linarith) hσ hε₀ hrstar_pos hZstar_pos hZstar_fix
  rw [twoGroupZeta_def]
  exact hu.2.symm

/-- Direct strict comparison for mixed allocations: when `r₂ < r < r*` and `v₁ ∈ (0, v]`,
`ζ(0) < ζ(v₁)`. -/
theorem twoGroup_lemma_mixed_gt_zero_of_lt_rStar {N₁ N₂ σ ε v r v₁ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₁N : v ≤ N₁) (hv₂N : v ≤ N₂) (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hr₂ : twoGroupR2 N₁ N₂ σ ε v < r) (hr : r < twoGroupRStar N₁ N₂ σ ε v)
    (hv₁0 : 0 < v₁) (hv₁v : v₁ ≤ v) :
    twoGroupZeta N₁ N₂ σ ε v r 0 < twoGroupZeta N₁ N₂ σ ε v r v₁ := by
  have hv₀ : 0 < v := lt_of_lt_of_le hv₁0 hv₁v
  have hr₂' : twoGroupRCrit N₁ N₂ σ ε 0 v < r := by simpa using hr₂
  obtain ⟨hmem2, hfix2⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN le_rfl hN₁.le hv₀.le hv₂N hσ hε₀ hr₂'
  rw [twoGroupFSEMap_zero_v] at hfix2
  have had := twoGroup_lemma_ad_lt hN₁ hN₂ hN hv₀ hv₁N hv₂N hσ hε₀ hε₁ hr₂ hr
  have hZ2_lt_Z1 : twoGroupZ2 N₁ N₂ σ ε v r < twoGroupZ1 N₁ N₂ σ ε v r := had
  have hr₁₂ := twoGroup_lemma_bp_iv hN₁ hN₂ hv₀ hv₂N hσ hε₀ hε₁
  have hr₁ : twoGroupR1 N₁ N₂ σ ε v < r := lt_trans hr₁₂ hr₂
  have hZ1_lt_κ := twoGroupZ1_lt_kappa_div_of_lt_rStar hN₁ hN₂ hN hv₀.le hv₁N hv₂N hσ hε₀ hε₁
    hr₁ hr
  have hZ2_lt_κ : twoGroupZ2 N₁ N₂ σ ε v r < twoGroupKappa σ ε / r :=
    lt_trans hZ2_lt_Z1 hZ1_lt_κ
  have hr₂_pos : 0 < twoGroupR2 N₁ N₂ σ ε v := by
    rw [twoGroupR2_def]
    have : 0 ≤ N₂ - v := sub_nonneg.mpr hv₂N
    positivity
  have hr_pos : 0 < r := lt_trans hr₂_pos hr₂
  have hZ2_pos : 0 < twoGroupZ2 N₁ N₂ σ ε v r := hmem2.1
  have hrZ2 : r * twoGroupZ2 N₁ N₂ σ ε v r < twoGroupKappa σ ε := by
    rwa [lt_div_iff₀ hr_pos, mul_comm] at hZ2_lt_κ
  have hg_pos : 0 < twoGroupAuxG σ ε (Real.exp (-r * twoGroupZ2 N₁ N₂ σ ε v r)) := by
    have hexp_gt : twoGroupAlpha σ ε < Real.exp (-r * twoGroupZ2 N₁ N₂ σ ε v r) := by
      rw [← exp_neg_twoGroupKappa hσ hε₀ hε₁]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hexp_lt : Real.exp (-r * twoGroupZ2 N₁ N₂ σ ε v r) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith)
    exact twoGroupAuxG_pos_of_alpha_lt hσ hε₀ hε₁ hexp_gt hexp_lt
  have hF_gt : twoGroupZ2 N₁ N₂ σ ε v r <
      twoGroupFSEMap N₁ N₂ σ ε r v₁ (v - v₁) (twoGroupZ2 N₁ N₂ σ ε v r) := by
    rw [twoGroupFSEMap_v₁_sub_eq_F2_add, twoGroupZ2_def, hfix2, lt_add_iff_pos_right]
    exact mul_pos hv₁0 hg_pos
  have hcrit_lt : twoGroupRCrit N₁ N₂ σ ε v₁ (v - v₁) < r :=
    lt_of_le_of_lt (twoGroupRCrit_le_twoGroupR2 hN₁ hN hv₁0.le hv₁v hv₂N hσ hε₀ hε₁) hr₂
  rw [twoGroupZeta_zero, twoGroupZeta_def]
  exact (twoGroupFinalSize_lt_iff hN hv₁0.le (hv₁v.trans hv₁N) (sub_nonneg.mpr hv₁v)
    (by linarith) hσ hε₀ hcrit_lt hZ2_pos).1.mpr hF_gt

/-- Direct strict comparison for mixed allocations: when `r > r*` and `v₁ ∈ [0, v)`,
`ζ(v) < ζ(v₁)`. -/
theorem twoGroup_lemma_mixed_gt_v_of_rStar_lt {N₁ N₂ σ ε v r v₁ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₁N : v ≤ N₁) (hv₂N : v ≤ N₂) (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hr : twoGroupRStar N₁ N₂ σ ε v < r) (hv₁0 : 0 ≤ v₁) (hv₁v : v₁ < v) :
    twoGroupZeta N₁ N₂ σ ε v r v < twoGroupZeta N₁ N₂ σ ε v r v₁ := by
  have hv₀ : 0 < v := lt_of_le_of_lt hv₁0 hv₁v
  have hat := twoGroup_at_rStar hN₁ hN₂ hN hv₀.le hv₁N hv₂N hσ hε₀ hε₁
  have hr₁ : twoGroupR1 N₁ N₂ σ ε v < r := lt_trans hat.1 hr
  have hr₂ : twoGroupR2 N₁ N₂ σ ε v < r := lt_trans hat.2.1 hr
  have hr₁' : twoGroupRCrit N₁ N₂ σ ε v 0 < r := by simpa using hr₁
  obtain ⟨hmem1, hfix1⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN hv₀.le hv₁N le_rfl hN₂.le hσ hε₀ hr₁'
  rw [twoGroupFSEMap_v_zero] at hfix1
  have hrstar_pos := twoGroupRStar_pos hN₁ hN₂ hN hv₀.le hv₁N hσ hε₀ hε₁
  have hr_pos : 0 < r := lt_trans hrstar_pos hr
  have hZ1_gt_κ := twoGroupZ1_gt_kappa_div_of_rStar_lt hN₁ hN₂ hN hv₀.le hv₁N hv₂N hσ hε₀ hε₁ hr
  have hZ1_pos : 0 < twoGroupZ1 N₁ N₂ σ ε v r := hmem1.1
  have hrZ1 : twoGroupKappa σ ε < r * twoGroupZ1 N₁ N₂ σ ε v r := by
    rwa [div_lt_iff₀ hr_pos, mul_comm] at hZ1_gt_κ
  have hg_neg : twoGroupAuxG σ ε (Real.exp (-r * twoGroupZ1 N₁ N₂ σ ε v r)) < 0 := by
    have hexp_lt : Real.exp (-r * twoGroupZ1 N₁ N₂ σ ε v r) < twoGroupAlpha σ ε := by
      rw [← exp_neg_twoGroupKappa hσ hε₀ hε₁]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact twoGroupAuxG_neg_of_lt_alpha hσ hε₀ hε₁ (Real.exp_pos _) hexp_lt
  have hF_gt : twoGroupZ1 N₁ N₂ σ ε v r <
      twoGroupFSEMap N₁ N₂ σ ε r v₁ (v - v₁) (twoGroupZ1 N₁ N₂ σ ε v r) := by
    rw [twoGroupFSEMap_v₁_sub_eq_F1_sub, twoGroupZ1_def, hfix1, lt_sub_iff_add_lt]
    have hneg : (v - v₁) * twoGroupAuxG σ ε (Real.exp (-r * twoGroupZ1 N₁ N₂ σ ε v r)) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hv₁v) hg_neg
    rw [twoGroupZ1_def] at hneg
    linarith
  have hcrit_lt : twoGroupRCrit N₁ N₂ σ ε v₁ (v - v₁) < r :=
    lt_of_le_of_lt (twoGroupRCrit_le_twoGroupR2 hN₁ hN hv₁0 hv₁v.le hv₂N hσ hε₀ hε₁) hr₂
  rw [twoGroupZeta_v, twoGroupZeta_def]
  exact (twoGroupFinalSize_lt_iff hN hv₁0 (hv₁v.le.trans hv₁N) (sub_nonneg.mpr hv₁v.le)
    (by linarith) hσ hε₀ hcrit_lt hZ1_pos).1.mpr hF_gt

/-- Implicit differentiation and strict nonvanishing derivative of `ζ(v₁) = Z(v₁, v - v₁)` on
`(0, v)` when `r > r₂` and `r ≠ r*`: `(1 - ∂F/∂Z) * deriv ζ v₁ = g(e^{-r ζ(v₁)}) ≠ 0`. -/
theorem twoGroup_lemma_mixed_deriv_ne_zero {N₁ N₂ σ ε v r v₁ : ℝ}
    (hN₁ : 0 < N₁) (_hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₁N : v ≤ N₁) (hv₂N : v ≤ N₂) (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hr₂ : twoGroupR2 N₁ N₂ σ ε v < r) (hrne : r ≠ twoGroupRStar N₁ N₂ σ ε v)
    (hv₁0 : 0 < v₁) (hv₁v : v₁ < v) :
    HasDerivAt (twoGroupZeta N₁ N₂ σ ε v r)
      (twoGroupAuxG σ ε (Real.exp (-r * twoGroupZeta N₁ N₂ σ ε v r v₁)) /
        (1 - twoGroupFSEDeriv N₁ N₂ σ ε r v₁ (v - v₁)
          (twoGroupZeta N₁ N₂ σ ε v r v₁))) v₁ ∧
      deriv (twoGroupZeta N₁ N₂ σ ε v r) v₁ ≠ 0 := by
  have hv₀ : 0 < v := lt_trans hv₁0 hv₁v
  have hr_pos : 0 < r := by
    have : 0 < twoGroupR2 N₁ N₂ σ ε v := by
      rw [twoGroupR2_def]
      have : 0 ≤ N₂ - v := sub_nonneg.mpr hv₂N
      positivity
    exact this.trans hr₂
  have hcrit_lt : twoGroupRCrit N₁ N₂ σ ε v₁ (v - v₁) < r :=
    lt_of_le_of_lt (twoGroupRCrit_le_twoGroupR2 hN₁ hN hv₁0.le hv₁v.le hv₂N hσ hε₀ hε₁) hr₂
  obtain ⟨hmem_ζ, hfix_ζ⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN hv₁0.le (hv₁v.le.trans hv₁N) (sub_nonneg.mpr hv₁v.le)
      (by linarith) hσ hε₀ hcrit_lt
  have hsign := twoGroupFSEMap_sign_of_fixed_point hN hv₁0.le (hv₁v.le.trans hv₁N)
    (sub_nonneg.mpr hv₁v.le) (by linarith) hσ hε₀ hr_pos hmem_ζ.1 hfix_ζ
  have hdenom_pos : 0 < 1 - twoGroupFSEDeriv N₁ N₂ σ ε r v₁ (v - v₁)
      (twoGroupZeta N₁ N₂ σ ε v r v₁) := sub_pos.mpr hsign.1
  let ζ := twoGroupZeta N₁ N₂ σ ε v r
  let z₀ : ℝ := ζ v₁
  let Φ : ℝ → ℝ → ℝ := fun u z => twoGroupFSEMap N₁ N₂ σ ε r u (v - u) z - z
  let c₁ : ℝ → ℝ → ℝ := fun _ z => twoGroupAuxG σ ε (Real.exp (-r * z))
  let c₂ : ℝ → ℝ → ℝ := fun u z => twoGroupFSEDeriv N₁ N₂ σ ε r u (v - u) z - 1
  let Φ₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u z => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (c₁ u z)
  let Φ₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u z => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (c₂ u z)
  let p₀ : ℝ × ℝ := (v₁, z₀)
  have hΦ₁ : ∀ᶠ p in 𝓝 p₀, HasFDerivAt (fun u => Φ u p.2) (Φ₁ p.1 p.2) p.1 := by
    refine Eventually.of_forall fun p => ?_
    rw [hasFDerivAt_iff_hasDerivAt]
    have hlin : HasDerivAt (fun u => twoGroupF2 N₁ N₂ σ ε v r p.2 +
        u * twoGroupAuxG σ ε (Real.exp (-r * p.2)) - p.2)
        (c₁ p.1 p.2) p.1 := by
      have hd := (((hasDerivAt_id p.1).mul_const
        (twoGroupAuxG σ ε (Real.exp (-r * p.2)))).const_add
        (twoGroupF2 N₁ N₂ σ ε v r p.2)).sub_const p.2
      simpa [c₁] using hd
    have hres : HasDerivAt (fun u => Φ u p.2) (c₁ p.1 p.2) p.1 := by
      refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      change twoGroupFSEMap N₁ N₂ σ ε r u (v - u) p.2 - p.2 = _
      rw [twoGroupFSEMap_v₁_sub_eq_F2_add]
    simpa [Φ₁] using hres
  have hΦ₂ : ∀ᶠ p in 𝓝 p₀, HasFDerivAt (fun z => Φ p.1 z) (Φ₂ p.1 p.2) p.2 := by
    refine Eventually.of_forall fun p => ?_
    rw [hasFDerivAt_iff_hasDerivAt]
    have hres := (hasDerivAt_twoGroupFSEMap N₁ N₂ σ ε r p.1 (v - p.1) p.2).sub (hasDerivAt_id p.2)
    refine hres.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl) |>.congr_deriv ?_
    simp [Φ₂, c₂]
  have hc₁ : Continuous (fun p : ℝ × ℝ => c₁ p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ => twoGroupAuxG σ ε (Real.exp (-r * p.2)))
    have hexp : Continuous (fun p : ℝ × ℝ => Real.exp (-r * p.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    simp_rw [twoGroupAuxG_def]
    exact ((hexp.sub (hexp.rpow_const fun _ => Or.inr (by linarith))).sub
      (hexp.rpow_const fun _ => Or.inr hε₀.le)).add
      (hexp.rpow_const fun _ => Or.inr (by positivity))
  have hc₂ : Continuous (fun p : ℝ × ℝ => c₂ p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ => twoGroupFSEDeriv N₁ N₂ σ ε r p.1 (v - p.1) p.2 - 1)
    simp only [twoGroupFSEDeriv_def]
    fun_prop
  have hcΦ₁ : ContinuousAt (↿Φ₁) p₀ :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hc₁).continuousAt
  have hcΦ₂ : ContinuousAt (↿Φ₂) p₀ :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hc₂).continuousAt
  have hc₂_ne : c₂ p₀.1 p₀.2 ≠ 0 := by
    change twoGroupFSEDeriv N₁ N₂ σ ε r v₁ (v - v₁) z₀ - 1 ≠ 0
    linarith [hdenom_pos]
  have hinv₂ : (Φ₂ p₀.1 p₀.2).IsInvertible := by
    let invL : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x => c₂ p₀.1 p₀.2 * x
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun a x => by simp [smul_eq_mul]; ring
        invFun := fun x => (c₂ p₀.1 p₀.2)⁻¹ * x
        left_inv := fun x => by simp [← mul_assoc, inv_mul_cancel₀ hc₂_ne]
        right_inv := fun x => by simp [← mul_assoc, mul_inv_cancel₀ hc₂_ne]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    refine ⟨invL, ?_⟩
    ext
    simp [invL, Φ₂, smul_eq_mul]
  let ψ := implicitFunctionOfBivariate hΦ₁ hΦ₂ hcΦ₁ hcΦ₂ hinv₂
  have hψ_tend := tendsto_implicitFunctionOfBivariate hΦ₁ hΦ₂ hcΦ₁ hcΦ₂ hinv₂
  have hψ_eq := eventually_apply_implicitFunctionOfBivariate hΦ₁ hΦ₂ hcΦ₁ hcΦ₂ hinv₂
  have hψ_deriv := hasStrictFDerivAt_implicitFunctionOfBivariate hΦ₁ hΦ₂ hcΦ₁ hcΦ₂ hinv₂
  have hΦ_p₀ : Φ p₀.1 p₀.2 = 0 := by
    change twoGroupFSEMap N₁ N₂ σ ε r v₁ (v - v₁) (twoGroupZeta N₁ N₂ σ ε v r v₁) -
      twoGroupZeta N₁ N₂ σ ε v r v₁ = 0
    rw [twoGroupZeta_def]
    exact sub_eq_zero.mpr hfix_ζ
  have hψ_mem : ∀ᶠ u in 𝓝 v₁, ψ u ∈ Ioo (0 : ℝ) 1 ∧ 0 < u ∧ u < v := by
    have hmem_z : ∀ᶠ u in 𝓝 v₁, ψ u ∈ Ioo (0 : ℝ) 1 :=
      hψ_tend (Ioo_mem_nhds hmem_ζ.1 hmem_ζ.2)
    have hmem_u : ∀ᶠ u in 𝓝 v₁, 0 < u ∧ u < v := Ioo_mem_nhds hv₁0 hv₁v
    exact hmem_z.and hmem_u
  have hζ_ev : ψ =ᶠ[𝓝 v₁] ζ := by
    filter_upwards [hψ_eq, hψ_mem] with u hu ⟨hz_mem, hu0, huv⟩
    have hfix_u : twoGroupFSEMap N₁ N₂ σ ε r u (v - u) (ψ u) = ψ u := by
      have : Φ u (ψ u) = Φ p₀.1 p₀.2 := hu
      rw [hΦ_p₀] at this
      exact sub_eq_zero.mp this
    have hu_uniq := twoGroupFinalSize_unique hN hu0.le (huv.le.trans hv₁N)
      (sub_nonneg.mpr huv.le) (by linarith) hσ hε₀ hr_pos hz_mem.1 hfix_u
    simpa [ζ, twoGroupZeta_def] using hu_uniq.2
  have hderiv_ψ : HasDerivAt ψ
      (c₁ v₁ z₀ / (1 - twoGroupFSEDeriv N₁ N₂ σ ε r v₁ (v - v₁) z₀)) v₁ := by
    have hd := hψ_deriv.hasStrictDerivAt.hasDerivAt
    obtain ⟨invL, hinvL⟩ := hinv₂
    have hinv_apply : (Φ₂ p₀.1 p₀.2).inverse (Φ₁ p₀.1 p₀.2 1) =
        (c₂ p₀.1 p₀.2)⁻¹ * c₁ p₀.1 p₀.2 := by
      have hcomp : (Φ₂ p₀.1 p₀.2) ((Φ₂ p₀.1 p₀.2).inverse (Φ₁ p₀.1 p₀.2 1)) = Φ₁ p₀.1 p₀.2 1 := by
        rw [← hinvL]
        simp
      have hact : c₂ p₀.1 p₀.2 * ((Φ₂ p₀.1 p₀.2).inverse (Φ₁ p₀.1 p₀.2 1)) = c₁ p₀.1 p₀.2 := by
        simpa [Φ₂, Φ₁, smul_eq_mul, mul_comm] using hcomp
      calc (Φ₂ p₀.1 p₀.2).inverse (Φ₁ p₀.1 p₀.2 1)
          = (c₂ p₀.1 p₀.2)⁻¹ * (c₂ p₀.1 p₀.2 * ((Φ₂ p₀.1 p₀.2).inverse (Φ₁ p₀.1 p₀.2 1))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc₂_ne, one_mul]
        _ = (c₂ p₀.1 p₀.2)⁻¹ * c₁ p₀.1 p₀.2 := by rw [hact]
    refine hd.congr_deriv ?_
    change -((Φ₂ p₀.1 p₀.2).inverse (Φ₁ p₀.1 p₀.2 1)) = _
    rw [hinv_apply]
    have hneg : -(c₂ v₁ z₀) = 1 - twoGroupFSEDeriv N₁ N₂ σ ε r v₁ (v - v₁) z₀ := by
      dsimp [c₂]
      ring
    calc -((c₂ p₀.1 p₀.2)⁻¹ * c₁ p₀.1 p₀.2)
        = (-(c₂ v₁ z₀))⁻¹ * c₁ v₁ z₀ := by
            rw [← neg_mul, ← inv_neg]
      _ = c₁ v₁ z₀ / (1 - twoGroupFSEDeriv N₁ N₂ σ ε r v₁ (v - v₁) z₀) := by
            rw [hneg, div_eq_mul_inv, mul_comm]
  have hderiv_ζ : HasDerivAt ζ
      (twoGroupAuxG σ ε (Real.exp (-r * z₀)) /
        (1 - twoGroupFSEDeriv N₁ N₂ σ ε r v₁ (v - v₁) z₀)) v₁ :=
    hderiv_ψ.congr_of_eventuallyEq hζ_ev.symm
  refine ⟨hderiv_ζ, ?_⟩
  rw [hderiv_ζ.deriv]
  have hz₀_pos : 0 < z₀ := hmem_ζ.1
  have hg_ne : twoGroupAuxG σ ε (Real.exp (-r * z₀)) ≠ 0 := by
    intro hg0
    have hexp_mem : Real.exp (-r * z₀) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨Real.exp_pos _, ?_⟩
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith [hr_pos, hz₀_pos])
    have hα_eq := twoGroupAlpha_unique hσ hε₀ hε₁ hexp_mem hg0
    have hr_prod : r * z₀ = twoGroupKappa σ ε := by
      have hlog := congrArg Real.log hα_eq
      rw [Real.log_exp] at hlog
      rw [twoGroupKappa_eq_neg_log]
      linarith
    have hf1_eq : twoGroupF1 N₁ N₂ σ ε v r z₀ = z₀ := by
      have hsub := twoGroupFSEMap_v₁_sub_eq_F1_sub N₁ N₂ σ ε v r v₁ z₀
      have hfix' : twoGroupFSEMap N₁ N₂ σ ε r v₁ (v - v₁) z₀ = z₀ := hfix_ζ
      rw [hfix', hg0, mul_zero, sub_zero] at hsub
      exact hsub.symm
    have hZstar_den : z₀ = 1 - (N₁ - v) * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
        v * (twoGroupAlpha σ ε) ^ ε := by
      have e1 : Real.exp (-r * z₀) = twoGroupAlpha σ ε := hα_eq
      have e2 : Real.exp (-σ * r * z₀) = (twoGroupAlpha σ ε) ^ σ := by
        rw [show -σ * r * z₀ = -σ * (r * z₀) by ring, hr_prod,
          exp_neg_mul_twoGroupKappa hσ hε₀ hε₁]
      have e3 : Real.exp (-ε * r * z₀) = (twoGroupAlpha σ ε) ^ ε := by
        rw [show -ε * r * z₀ = -ε * (r * z₀) by ring, hr_prod,
          exp_neg_mul_twoGroupKappa hσ hε₀ hε₁]
      rw [← hf1_eq, twoGroupF1_def, e1, e2, e3]
    have hr_eq : r = twoGroupRStar N₁ N₂ σ ε v := by
      rw [twoGroupRStar_def, ← hZstar_den, ← hr_prod, mul_div_cancel_right₀ _ hz₀_pos.ne']
    exact hrne hr_eq
  exact div_ne_zero hg_ne hdenom_pos.ne'

/-- Transition basic reproduction number `R₀*` in terms of `N₁, N₂, σ, ε, v, α`. -/
noncomputable def twoGroupR0Star (N₁ N₂ σ ε v : ℝ) : ℝ :=
  (N₁ + N₂ * σ) * Real.log (1 / twoGroupAlpha σ ε) /
    (1 - N₁ * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
      v * ((twoGroupAlpha σ ε) ^ ε - twoGroupAlpha σ ε))

theorem twoGroupR0Star_def (N₁ N₂ σ ε v : ℝ) :
    twoGroupR0Star N₁ N₂ σ ε v =
      (N₁ + N₂ * σ) * Real.log (1 / twoGroupAlpha σ ε) /
        (1 - N₁ * twoGroupAlpha σ ε - N₂ * (twoGroupAlpha σ ε) ^ σ -
          v * ((twoGroupAlpha σ ε) ^ ε - twoGroupAlpha σ ε)) := by
  rfl

/-- `R₀* = (N₁ + N₂ * σ) * r*`. -/
theorem twoGroupR0Star_eq_mul_twoGroupRStar (N₁ N₂ σ ε v : ℝ) :
    twoGroupR0Star N₁ N₂ σ ε v = (N₁ + N₂ * σ) * twoGroupRStar N₁ N₂ σ ε v := by
  rw [twoGroupR0Star_def, twoGroupRStar_def, twoGroupKappa_def, twoGroupRStar_denom_eq]
  ring

/-- Equivalence between `R₀ < R₀*` and `r < r*`. -/
theorem twoGroupR0_lt_twoGroupR0Star_iff {N₁ N₂ σ : ℝ} (hN : 0 < N₁ + σ * N₂) (ε v r : ℝ) :
    twoGroupR0 N₁ N₂ σ r < twoGroupR0Star N₁ N₂ σ ε v ↔
      r < twoGroupRStar N₁ N₂ σ ε v := by
  rw [twoGroupR0_def, twoGroupR0Star_eq_mul_twoGroupRStar, show N₁ + N₂ * σ = N₁ + σ * N₂ by ring,
    mul_comm r, mul_lt_mul_iff_right₀ hN]

/-- Equivalence between `R₀* < R₀` and `r* < r`. -/
theorem twoGroupR0Star_lt_twoGroupR0_iff {N₁ N₂ σ : ℝ} (hN : 0 < N₁ + σ * N₂) (ε v r : ℝ) :
    twoGroupR0Star N₁ N₂ σ ε v < twoGroupR0 N₁ N₂ σ r ↔
      twoGroupRStar N₁ N₂ σ ε v < r := by
  rw [twoGroupR0_def, twoGroupR0Star_eq_mul_twoGroupRStar, show N₁ + N₂ * σ = N₁ + σ * N₂ by ring,
    mul_comm r, mul_lt_mul_iff_right₀ hN]

/-- Main two-group phase-transition theorem (low-`R₀` regime): when `R₀ < R₀*`, allocating all
vaccines to the more susceptible group `(0, v)` minimizes the final epidemic size `Z(v₁, v₂)` over
all feasible allocations `v₁, v₂ ≥ 0`, `v₁ + v₂ = v`. -/
theorem twoGroup_main_lt_R0Star {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hv₀ : 0 < v) (hv₁N : v < N₁) (hv₂N : v < N₂) (hr₀ : 0 < r)
    (hR0 : twoGroupR0 N₁ N₂ σ r < twoGroupR0Star N₁ N₂ σ ε v) :
    ∀ v₁ v₂ : ℝ, 0 ≤ v₁ → 0 ≤ v₂ → v₁ + v₂ = v →
      twoGroupFinalSize N₁ N₂ σ ε r 0 v ≤ twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ := by
  intro v₁ v₂ hv₁0 hv₂0 hsum
  have hNσ : 0 < N₁ + σ * N₂ := by positivity
  have hr : r < twoGroupRStar N₁ N₂ σ ε v :=
    (twoGroupR0_lt_twoGroupR0Star_iff hNσ ε v r).1 hR0
  by_cases hr₂ : twoGroupR2 N₁ N₂ σ ε v < r
  · rcases eq_or_lt_of_le hv₁0 with rfl | hv₁_pos
    · have : v₂ = v := by linarith
      rw [this]
    · have hv₁v : v₁ ≤ v := by linarith
      have := twoGroup_lemma_mixed_gt_zero_of_lt_rStar hN₁ hN₂ hN hv₁N.le hv₂N.le
        hσ hε₀ hε₁ hr₂ hr hv₁_pos hv₁v
      rw [twoGroupZeta_zero, twoGroupZeta_def, twoGroupZ2_def] at this
      have hv₂eq : v₂ = v - v₁ := by linarith
      rw [hv₂eq]
      exact this.le
  · push Not at hr₂
    have hzero : twoGroupFinalSize N₁ N₂ σ ε r 0 v = 0 :=
      twoGroupFinalSize_eq_zero_of_le_rCrit hN le_rfl hN₁.le hv₀.le hv₂N.le hσ hε₀ hr₀
        (by simpa using hr₂)
    rw [hzero]
    exact twoGroupFinalSize_nonneg _ _ _ _ _ _ _

/-- Strict optimality in the low-`R₀` regime when herd immunity is not achieved (`R₀ > R₀^crit`,
i.e., `r > r₂`): for every allocation `(v₁, v₂) ≠ (0, v)`, `Z(0, v) < Z(v₁, v₂)`. -/
theorem twoGroup_main_lt_R0Star_strict {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hv₁N : v < N₁) (hv₂N : v < N₂)
    (hcrit : twoGroupR0Crit N₁ N₂ σ ε v < twoGroupR0 N₁ N₂ σ r)
    (hR0 : twoGroupR0 N₁ N₂ σ r < twoGroupR0Star N₁ N₂ σ ε v) :
    ∀ v₁ v₂ : ℝ, 0 ≤ v₁ → 0 ≤ v₂ → v₁ + v₂ = v → (v₁, v₂) ≠ (0, v) →
      twoGroupFinalSize N₁ N₂ σ ε r 0 v < twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ := by
  intro v₁ v₂ hv₁0 hv₂0 hsum hne
  have hNσ : 0 < N₁ + σ * N₂ := by positivity
  have hr₂ : twoGroupR2 N₁ N₂ σ ε v < r := (twoGroupR0Crit_lt_twoGroupR0_iff hNσ ε v r).1 hcrit
  have hr : r < twoGroupRStar N₁ N₂ σ ε v := (twoGroupR0_lt_twoGroupR0Star_iff hNσ ε v r).1 hR0
  have hv₁_pos : 0 < v₁ := by
    rcases eq_or_lt_of_le hv₁0 with rfl | hpos
    · exact False.elim (hne (by ext <;> linarith))
    · exact hpos
  have hv₁v : v₁ ≤ v := by linarith
  have hlt := twoGroup_lemma_mixed_gt_zero_of_lt_rStar hN₁ hN₂ hN hv₁N.le hv₂N.le
    hσ hε₀ hε₁ hr₂ hr hv₁_pos hv₁v
  rw [twoGroupZeta_zero, twoGroupZeta_def, twoGroupZ2_def] at hlt
  have hv₂eq : v₂ = v - v₁ := by linarith
  rwa [hv₂eq]

/-- Main two-group phase-transition theorem (high-`R₀` regime): when `R₀ > R₀*`, allocating all
vaccines to the less susceptible group `(v, 0)` is the unique minimizer of the final epidemic size
`Z(v₁, v₂)` over all feasible allocations `v₁, v₂ ≥ 0`, `v₁ + v₂ = v`. -/
theorem twoGroup_main_gt_R0Star {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hv₁N : v < N₁) (hv₂N : v < N₂)
    (hR0 : twoGroupR0Star N₁ N₂ σ ε v < twoGroupR0 N₁ N₂ σ r) :
    ∀ v₁ v₂ : ℝ, 0 ≤ v₁ → 0 ≤ v₂ → v₁ + v₂ = v → (v₁, v₂) ≠ (v, 0) →
      twoGroupFinalSize N₁ N₂ σ ε r v 0 < twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ := by
  intro v₁ v₂ hv₁0 hv₂0 hsum hne
  have hNσ : 0 < N₁ + σ * N₂ := by positivity
  have hr : twoGroupRStar N₁ N₂ σ ε v < r := (twoGroupR0Star_lt_twoGroupR0_iff hNσ ε v r).1 hR0
  have hv₁v : v₁ < v := by
    have hv₁le : v₁ ≤ v := by linarith
    rcases eq_or_lt_of_le hv₁le with rfl | hlt
    · exact False.elim (hne (by ext <;> linarith))
    · exact hlt
  have hlt := twoGroup_lemma_mixed_gt_v_of_rStar_lt hN₁ hN₂ hN hv₁N.le hv₂N.le
    hσ hε₀ hε₁ hr hv₁0 hv₁v
  rw [twoGroupZeta_v, twoGroupZeta_def, twoGroupZ1_def] at hlt
  have hv₂eq : v₂ = v - v₁ := by linarith
  rwa [hv₂eq]

/-! ### Section 6: Concrete two-group benchmark (Section 5.5) -/

/-- Non-vacuity and explicit threshold evaluation for the concrete two-group benchmark
`N₁ = 1/2`, `N₂ = 1/2`, `σ = 2`, `ε = 1/5`, `v = 2/5`: all theorem hypotheses hold jointly,
`r₁ = 50/59 < r₂ = 50/43 < r*`, and `R₀^crit = 75/43 < R₀*`. -/
theorem twoGroupExample_nonvacuous :
    let N₁ : ℝ := 1 / 2
    let N₂ : ℝ := 1 / 2
    let σ : ℝ := 2
    let ε : ℝ := 1 / 5
    let v : ℝ := 2 / 5
    (0 < N₁ ∧ 0 < N₂ ∧ N₁ + N₂ = 1 ∧ 1 < σ ∧ 0 < ε ∧ ε < 1 ∧
      0 < v ∧ v < N₁ ∧ v < N₂) ∧
      twoGroupR1 N₁ N₂ σ ε v = 50 / 59 ∧
      twoGroupR2 N₁ N₂ σ ε v = 50 / 43 ∧
      twoGroupR0Crit N₁ N₂ σ ε v = 75 / 43 ∧
      twoGroupR1 N₁ N₂ σ ε v < twoGroupR2 N₁ N₂ σ ε v ∧
      twoGroupR2 N₁ N₂ σ ε v < twoGroupRStar N₁ N₂ σ ε v ∧
      twoGroupR0Crit N₁ N₂ σ ε v < twoGroupR0Star N₁ N₂ σ ε v := by
  dsimp only
  have hN₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have hN₂ : (0 : ℝ) < 1 / 2 := by norm_num
  have hN : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hσ : (1 : ℝ) < 2 := by norm_num
  have hε₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hε₁ : (1 / 5 : ℝ) < 1 := by norm_num
  have hv₀ : (0 : ℝ) < 2 / 5 := by norm_num
  have hv₁ : (2 / 5 : ℝ) < 1 / 2 := by norm_num
  have hr1 : twoGroupR1 (1 / 2) (1 / 2) 2 (1 / 5) (2 / 5) = 50 / 59 := by
    rw [twoGroupR1_def]
    ring_nf
  have hr2 : twoGroupR2 (1 / 2) (1 / 2) 2 (1 / 5) (2 / 5) = 50 / 43 := by
    rw [twoGroupR2_def]
    ring_nf
  have hR0c : twoGroupR0Crit (1 / 2) (1 / 2) 2 (1 / 5) (2 / 5) = 75 / 43 := by
    rw [twoGroupR0Crit_def]
    ring_nf
  have hat := twoGroup_at_rStar hN₁ hN₂ hN hv₀.le hv₁.le hv₁.le hσ hε₀ hε₁
  have hNσ : (0 : ℝ) < 1 / 2 + 2 * (1 / 2) := by norm_num
  have hR0lt : twoGroupR0Crit (1 / 2) (1 / 2) 2 (1 / 5) (2 / 5) <
      twoGroupR0Star (1 / 2) (1 / 2) 2 (1 / 5) (2 / 5) := by
    rw [twoGroupR0Crit_eq_mul_twoGroupR2 hNσ.ne', twoGroupR0Star_eq_mul_twoGroupRStar,
      show (1 / 2 : ℝ) + (1 / 2) * 2 = 1 / 2 + 2 * (1 / 2) by norm_num]
    exact mul_lt_mul_of_pos_left hat.2.1 hNσ
  exact ⟨⟨hN₁, hN₂, hN, hσ, hε₀, hε₁, hv₀, hv₁, hv₁⟩, hr1, hr2, hR0c,
    twoGroup_lemma_bp_iv hN₁ hN₂ hv₀ hv₁.le hσ hε₀ hε₁, hat.2.1, hR0lt⟩

end Papers.arxiv_2202_03909
