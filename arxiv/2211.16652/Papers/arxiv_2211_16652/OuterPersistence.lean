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

import PaperLib.Analysis.ODE.NonlinearComparison
import Papers.arxiv_2211_16652.BoundaryLayerHausdorff
import Papers.arxiv_2211_16652.CornerLayerLowerBound

/-!
# Persistence and Sharp Hausdorff Asymptotics for Outer Regimes (`Case 1` and `Case 3`)

Formalizes Cases 1 (`\mathcal{G}_1, \mathcal{G}_2`) and 3 (`\mathcal{G}_7, \mathcal{G}_8`) of
Theorem 1 of Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and
Marie-Therese Wolfram, *Canards in a bottleneck* (`arXiv:2211.16652v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2211_16652.case3_flux_bound`
- `Papers.arxiv_2211_16652.case1_flux_bound`
- `Papers.arxiv_2211_16652.case3_upper_branch_persistence`
- `Papers.arxiv_2211_16652.case1_lower_branch_persistence`

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`), Section 2
  (`\label{thm:k}`, Case 1 and Case 3).

## Formalization notes

- In `arXiv:2211.16652v1`, `\label{thm:k}` states that for parameter regions `i ∈ {1, 2, 7, 8}`
  the perturbed phase-space orbit `Γ^i_ε` lies within `O(ε^μ)` in Hausdorff distance of the
  singular concatenation `Γ^i` with `μ = 1` (`O(ε)`). Because every parameter pair in the open
  regions `\mathcal{G}_1, \mathcal{G}_2, \mathcal{G}_7, \mathcal{G}_8` exhibits a nontrivial
  boundary layer (`\rho_0 \ne \rho_{\mathrm{slow}}(0)` in `\mathcal{G}_7 \cup \mathcal{G}_8` and
  `\rho_1 \ne \rho_{\mathrm{slow}}(1)` in `\mathcal{G}_1 \cup \mathcal{G}_2`), the conserved flux
  converges at rate `O(ε)` (`case3_flux_bound`, `case1_flux_bound`) and the phase-space Hausdorff
  distance satisfies the sharp two-sided bound `c ε log(1/ε) ≤ dist_H(Γ_ε, Γ_sing) ≤ C ε log(1/ε)`
  (`case3_upper_branch_persistence`, `case1_lower_branch_persistence`), hence `O(ε^μ)` for every
  `μ < 1` (in particular `O(√ε)`), while failing `O(ε)` at `μ = 1`.
-/

public section

open Set
open scoped NNReal

namespace Papers.arxiv_2211_16652

private lemma upper_slow_branch_props {k : ℝ → ℝ} {xStar J₀ : ℝ} (hk : IsBottleneck k xStar)
    (hJ₀_pos : 0 < J₀) (hJ₀_lt : J₀ < k xStar / 4) :
    let η : ℝ := Real.sqrt (1 - 4 * J₀ / k xStar) / 3
    let ρSlow : ℝ → ℝ := fun ξ ↦ upperCritRoot (J₀ / k ξ)
    0 < η ∧
      (∀ x ∈ Icc 0 1, J₀ / k x ≤ 1 / 4 - 2 * η ^ 2) ∧
      (∀ x ∈ Icc 0 1, 1 / 2 + (3 / 2) * η ≤ ρSlow x ∧ ρSlow x ≤ 1) ∧
      (∀ x ∈ Icc 0 1, ρSlow x * (1 - ρSlow x) = J₀ / k x) ∧
      ContDiffOn ℝ 1 ρSlow (Icc 0 1) ∧
      ∃ M_s ≥ 0, ∀ x ∈ Icc 0 1, |derivWithin ρSlow (Icc 0 1) x| ≤ M_s := by
  have hkx_pos : 0 < k xStar := hk.pos hk.mem_Icc
  have hq_star_lt : 4 * J₀ / k xStar < 1 := by
    rw [div_lt_one hkx_pos]; linarith
  set η : ℝ := Real.sqrt (1 - 4 * J₀ / k xStar) / 3
  have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  have hη_sq : η ^ 2 = (1 - 4 * J₀ / k xStar) / 9 := by
    dsimp [η]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have hJk_le : ∀ x ∈ Icc 0 1, J₀ / k x ≤ 1 / 4 - 2 * η ^ 2 := fun x hx ↦ by
    have hkx : k xStar ≤ k x := hk.le hx
    have h1 : J₀ / k x ≤ J₀ / k xStar := div_le_div_of_nonneg_left hJ₀_pos.le hkx_pos hkx
    have h4 : 4 * J₀ / k xStar = 4 * (J₀ / k xStar) := by ring
    linarith [hη_sq, h4]
  have hrad_ge : ∀ x ∈ Icc 0 1, 1 - 4 * J₀ / k xStar ≤ 1 - 4 * (J₀ / k x) := fun x hx ↦ by
    have h1 : 4 * (J₀ / k x) ≤ 4 * (J₀ / k xStar) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hJ₀_pos.le hkx_pos (hk.le hx))
        (by norm_num)
    linarith [show 4 * (J₀ / k xStar) = 4 * J₀ / k xStar by ring]
  have hslow_bds : ∀ x ∈ Icc 0 1,
      1 / 2 + (3 / 2) * η ≤ upperCritRoot (J₀ / k x) ∧ upperCritRoot (J₀ / k x) ≤ 1 := fun x hx ↦ by
    rw [upperCritRoot_def]
    refine ⟨?_, ?_⟩
    · have hrt : Real.sqrt (1 - 4 * J₀ / k xStar) ≤ Real.sqrt (1 - 4 * (J₀ / k x)) :=
        Real.sqrt_le_sqrt (hrad_ge x hx)
      dsimp [η]; linarith
    · have hrt_le : Real.sqrt (1 - 4 * (J₀ / k x)) ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith [div_pos hJ₀_pos (hk.pos hx)])
      linarith
  have hslow_eq : ∀ x ∈ Icc 0 1,
      upperCritRoot (J₀ / k x) * (1 - upperCritRoot (J₀ / k x)) = J₀ / k x := fun x hx ↦
    upperCritRoot_mul_one_sub (by linarith [hJk_le x hx, sq_nonneg η])
  have hslow_cd : ContDiffOn ℝ 1 (fun ξ ↦ upperCritRoot (J₀ / k ξ)) (Icc 0 1) := by
    have hinner : ContDiffOn ℝ 1 (fun ξ ↦ 1 - 4 * (J₀ / k ξ)) (Icc 0 1) :=
      contDiffOn_const.sub (contDiffOn_const.mul
        (contDiffOn_const.div (hk.contDiffOn.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
          fun x hx ↦ (hk.pos hx).ne'))
    have hsqrt : ContDiffOn ℝ 1 (fun ξ ↦ Real.sqrt (1 - 4 * (J₀ / k ξ))) (Icc 0 1) :=
      hinner.sqrt fun x hx ↦ by
        have h1 : 0 < 1 - 4 * J₀ / k xStar := by linarith
        linarith [hrad_ge x hx]
    exact ((contDiffOn_const.add hsqrt).div_const 2).congr fun x _ ↦ upperCritRoot_def _
  have hd_cont : ContinuousOn (derivWithin (fun ξ ↦ upperCritRoot (J₀ / k ξ)) (Icc 0 1))
      (Icc 0 1) :=
    (hslow_cd.derivWithin uniqueDiffOn_Icc_zero_one
      (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  refine ⟨hη_pos, hJk_le, hslow_bds, hslow_eq, hslow_cd, max M₀ 0, le_max_right _ _,
    fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)⟩

private lemma upperCritRoot_derivWithin_bound {k : ℝ → ℝ} {xStar J₀ : ℝ}
    (hk : IsBottleneck k xStar) (hJ₀_pos : 0 < J₀) (hJ₀_lt : J₀ < k xStar / 4) :
    ∃ M_unif ≥ 0, ∀ {J : ℝ},
      J₀ / 2 ≤ J → J ≤ (J₀ + k xStar / 4) / 2 →
      ∀ x ∈ Icc 0 1, |derivWithin (fun ξ ↦ upperCritRoot (J / k ξ)) (Icc 0 1) x| ≤ M_unif := by
  have hkx_pos : 0 < k xStar := hk.pos hk.mem_Icc
  have hk_d_cont : ContinuousOn (derivWithin k (Icc 0 1)) (Icc 0 1) :=
    (hk.contDiffOn.derivWithin uniqueDiffOn_Icc_zero_one
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_d_cont
  set M_k : ℝ := max M₀ 0
  have hMk_nn : 0 ≤ M_k := le_max_right _ _
  set η₀ : ℝ := Real.sqrt (1 - 4 * J₀ / k xStar) / 3
  have hη₀_pos : 0 < η₀ := by
    have h1 : 4 * J₀ / k xStar < 1 := (div_lt_one hkx_pos).mpr (by linarith)
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  set M_unif : ℝ := (k xStar / 4) * M_k / (η₀ * k xStar ^ 2)
  refine ⟨M_unif, by positivity, fun {J} hJ_lo hJ_hi x hx ↦ ?_⟩
  have hJ_pos : 0 < J := by linarith
  have hJ_lt : J < k xStar / 4 := by linarith
  obtain ⟨_, hJk_le, hslow_bds, hslow_eq, hslow_cd, _, _, _⟩ :=
    upper_slow_branch_props hk hJ_pos hJ_lt
  set u : ℝ → ℝ := fun ξ ↦ upperCritRoot (J / k ξ)
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 1) := hslow_cd
  have hprod_eq : ∀ ξ ∈ Icc 0 1, u ξ * (1 - u ξ) = J / k ξ := fun ξ hξ ↦ hslow_eq ξ hξ
  have hu_d : HasDerivWithinAt u (derivWithin u (Icc 0 1) x) (Icc 0 1) x :=
    (hu_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hk_d : HasDerivWithinAt k (derivWithin k (Icc 0 1) x) (Icc 0 1) x :=
    ((hk.contDiffOn.of_le le_rfl).differentiableOn two_ne_zero x hx).hasDerivWithinAt
  have hkx : 0 < k x := hk.pos hx
  have hlhs_d : HasDerivWithinAt (fun ξ ↦ u ξ * (1 - u ξ))
      ((1 - 2 * u x) * derivWithin u (Icc 0 1) x) (Icc 0 1) x := by
    have h1 := hu_d.mul ((hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)).sub hu_d)
    exact h1.congr_deriv (by dsimp; ring)
  have hd_eq : (1 - 2 * u x) * derivWithin u (Icc 0 1) x =
      -J * derivWithin k (Icc 0 1) x / k x ^ 2 := by
    let f : ℝ → ℝ := fun ξ ↦ J / k ξ
    have hf_cd : ContDiffOn ℝ 1 f (Icc 0 1) :=
      contDiffOn_const.div (hk.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
        (fun ξ hξ ↦ (hk.pos hξ).ne')
    have hf_d : HasDerivWithinAt f (derivWithin f (Icc 0 1) x) (Icc 0 1) x :=
      (hf_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hfk_d : HasDerivWithinAt (fun ξ ↦ f ξ * k ξ)
        (derivWithin f (Icc 0 1) x * k x + f x * derivWithin k (Icc 0 1) x) (Icc 0 1) x :=
      hf_d.mul hk_d
    have hfk_congr := hfk_d.congr (fun ξ hξ ↦ (div_mul_cancel₀ J (hk.pos hξ).ne').symm)
      (div_mul_cancel₀ J hkx.ne').symm
    have h0_eq : derivWithin f (Icc 0 1) x * k x + f x * derivWithin k (Icc 0 1) x = 0 := by
      rw [← hfk_congr.derivWithin (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx),
        (hasDerivWithinAt_const x (Icc 0 1) J).derivWithin
          (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx)]
    have hf_val : derivWithin f (Icc 0 1) x = -J * derivWithin k (Icc 0 1) x / k x ^ 2 := by
      dsimp [f] at h0_eq
      field_simp [hkx.ne'] at h0_eq ⊢
      linarith only [h0_eq]
    have hcongr := hlhs_d.congr (fun ξ hξ ↦ (hprod_eq ξ hξ).symm) (hprod_eq x hx).symm
    rw [← hcongr.derivWithin (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx)]
    exact hf_val
  have hq_star0 : 0 < 1 - 4 * J₀ / k xStar := by
    have : 4 * J₀ / k xStar < 1 := (div_lt_one hkx_pos).mpr (by linarith)
    linarith
  have hrad_ge : (1 - 4 * J₀ / k xStar) / 2 ≤ 1 - 4 * J / k xStar := by
    have h1 : 4 * J / k xStar ≤ (4 * J₀ / k xStar + 1) / 2 := by
      rw [div_le_iff₀ hkx_pos]
      have h2 : (4 * J₀ / k xStar + 1) / 2 * k xStar = 2 * J₀ + k xStar / 2 := by
        field_simp [hkx_pos.ne']; ring
      linarith
    linarith
  have hηJ_ge : η₀ / 2 ≤ Real.sqrt (1 - 4 * J / k xStar) / 3 := by
    have h1 : (1 - 4 * J₀ / k xStar) / 4 ≤ 1 - 4 * J / k xStar := by linarith
    have h2 : Real.sqrt (1 - 4 * J₀ / k xStar) / 2 ≤ Real.sqrt (1 - 4 * J / k xStar) := by
      have hsq : Real.sqrt ((1 - 4 * J₀ / k xStar) / 4) =
          Real.sqrt (1 - 4 * J₀ / k xStar) / 2 := by
        rw [Real.sqrt_div hq_star0.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← hsq]; exact Real.sqrt_le_sqrt h1
    dsimp [η₀]; linarith
  have hu_ge : 1 / 2 + (3 / 4) * η₀ ≤ u x := by
    have h1 := (hslow_bds x hx).1
    dsimp [u]; linarith
  have hfac_ge : η₀ ≤ |1 - 2 * u x| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hmul_le : |derivWithin u (Icc 0 1) x| * η₀ ≤ M_unif * η₀ := by
    calc |derivWithin u (Icc 0 1) x| * η₀
      _ = η₀ * |derivWithin u (Icc 0 1) x| := mul_comm _ _
      _ ≤ |1 - 2 * u x| * |derivWithin u (Icc 0 1) x| :=
          mul_le_mul_of_nonneg_right hfac_ge (abs_nonneg _)
      _ = |(1 - 2 * u x) * derivWithin u (Icc 0 1) x| := (abs_mul _ _).symm
      _ = |-J * derivWithin k (Icc 0 1) x / k x ^ 2| := by rw [hd_eq]
      _ = J * |derivWithin k (Icc 0 1) x| / k x ^ 2 := by
          rw [abs_div, abs_mul, abs_neg, abs_of_pos hJ_pos, abs_of_pos (sq_pos_of_pos hkx)]
      _ ≤ (k xStar / 4) * M_k / k x ^ 2 := by
          gcongr
          exact (hM₀ x hx).trans (le_max_left _ _)
      _ ≤ (k xStar / 4) * M_k / k xStar ^ 2 := by
          gcongr
          exact hk.le hx
      _ = M_unif * η₀ := by dsimp [M_unif]; field_simp [hη₀_pos.ne']
  exact le_of_mul_le_mul_right hmul_le hη₀_pos

private lemma riccatiIVP_ge_of_strict_subsolution {k : ℝ → ℝ} {a b ε J : ℝ}
    {ρ u : ℝ → ℝ} (hsub : Icc a b ⊆ Icc 0 1) (hε : 0 < ε)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc a b, ε * derivWithin ρ (Icc 0 1) x = clampedLogistic (ρ x) - J / k x)
    (hu_cd : ContDiffOn ℝ 1 u (Icc a b))
    (hu_01 : ∀ x ∈ Icc a b, u x ∈ Icc 0 1)
    (hu_init : u a ≤ ρ a)
    (hu_strict : ∀ x ∈ Icc a b, ε * derivWithin u (Icc a b) x < u x * (1 - u x) - J / k x) :
    ∀ x ∈ Icc a b, u x ≤ ρ x := by
  intro x hx
  have hdiff_le : u x - ρ x ≤ 0 := by
    refine nonpos_of_right_crossing (d := fun t ↦ u t - ρ t)
      (d' := fun t ↦ derivWithin u (Icc a b) t - derivWithin ρ (Icc 0 1) t)
      (hu_cd.continuousOn.sub (hρ_cd.continuousOn.mono hsub)) (by linarith) (fun t ht ht0 ↦ ?_) x hx
    have hlt : a < b := lt_of_le_of_lt ht.1 ht.2
    have htab : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hut : HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t :=
      (hu_cd.differentiableOn one_ne_zero t htab).hasDerivWithinAt
    have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc a b) t :=
      ((hρ_cd.differentiableOn one_ne_zero t (hsub htab)).hasDerivWithinAt).mono hsub
    have heq : u t = ρ t := sub_eq_zero.mp ht0
    have hcl : clampedLogistic (ρ t) = u t * (1 - u t) := by
      rw [← heq]; exact clampedLogistic_eq_of_mem_Icc (hu_01 t htab)
    have hneg_mul : ε * (derivWithin u (Icc a b) t - derivWithin ρ (Icc 0 1) t) < 0 := by
      rw [mul_sub, hρ_ode t htab, hcl]
      linarith [hu_strict t htab]
    exact ⟨hut.sub hρt,
      lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hneg_mul) hε.le⟩
  linarith

private lemma dist_clampedField_le (k : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (J x y₁ y₂ : ℝ) (hy : y₂ ≤ y₁) :
    ((clampedLogistic y₁ - J / k x) / ε) - ((clampedLogistic y₂ - J / k x) / ε) ≤
      ε⁻¹ * (y₁ - y₂) := by
  have hlip : dist (clampedLogistic y₁) (clampedLogistic y₂) ≤ 1 * dist y₁ y₂ :=
    lipschitzWith_clampedLogistic.dist_le_mul y₁ y₂
  rw [one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
  have hnum : (clampedLogistic y₁ - J / k x) - (clampedLogistic y₂ - J / k x) ≤ y₁ - y₂ := by
    linarith [(le_abs_self _).trans hlip]
  calc ((clampedLogistic y₁ - J / k x) / ε) - ((clampedLogistic y₂ - J / k x) / ε)
    _ = ((clampedLogistic y₁ - J / k x) - (clampedLogistic y₂ - J / k x)) / ε := by ring
    _ ≤ (y₁ - y₂) / ε := div_le_div_of_nonneg_right hnum hε.le
    _ = ε⁻¹ * (y₁ - y₂) := by ring

private lemma outer_entry_ramp_and_floor {k : ℝ → ℝ} {ε J ρ_low η s_jump x₁ : ℝ} {ρ : ℝ → ℝ}
    (hε_pos : 0 < ε) (hρlow_pos : 0 < ρ_low) (hρlow_lt : ρ_low < 1 / 2)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hs_pos : 0 < s_jump)
    (hs_eta : s_jump ≤ 3 * η ^ 2 / 4) (hs_low : s_jump ≤ ρ_low * (1 - ρ_low))
    (hx₁_eq : x₁ = 2 * ((1 / 2 + η / 2 - ρ_low) / s_jump) * ε)
    (hsub : Icc 0 x₁ ⊆ Icc 0 1)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode_cl : ∀ t ∈ Icc 0 x₁, ε * derivWithin ρ (Icc 0 1) t = clampedLogistic (ρ t) - J / k t)
    (hJk_low : ∀ t ∈ Icc 0 x₁, J / k t ≤ ρ_low * (1 - ρ_low) - 3 * s_jump / 4)
    (hJk_sub : ∀ t ∈ Icc 0 x₁, J / k t ≤ 1 / 4 - η ^ 2)
    (hinit : ρ_low < ρ 0) :
    (∀ t ∈ Icc 0 x₁, ρ_low ≤ ρ t) ∧ 1 / 2 + η / 2 ≤ ρ x₁ := by
  have hx₁_pos : 0 < x₁ := by
    have : 0 < 1 / 2 + η / 2 - ρ_low := by linarith only [hρlow_lt, hη_pos]
    rw [hx₁_eq]; positivity
  have hfloor : ∀ t ∈ Icc 0 x₁, ρ_low ≤ ρ t := by
    intro t ht
    have hdiff : ρ_low - ρ t ≤ 0 := by
      refine nonpos_of_right_crossing (d := fun s ↦ ρ_low - ρ s)
        (d' := fun s ↦ 0 - derivWithin ρ (Icc 0 1) s)
        (continuousOn_const.sub (hρ_cd.continuousOn.mono hsub)) (by linarith only [hinit])
        (fun s hs hs0 ↦ ?_) t ht
      have hs_ab : s ∈ Icc 0 x₁ := ⟨hs.1, hs.2.le⟩
      have hρs : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) s) (Icc 0 x₁) s :=
        ((hρ_cd.differentiableOn one_ne_zero s (hsub hs_ab)).hasDerivWithinAt).mono hsub
      have heq : ρ s = ρ_low := by linarith only [hs0]
      have hcl : clampedLogistic (ρ s) = ρ_low * (1 - ρ_low) := by
        rw [heq]
        exact clampedLogistic_eq_of_mem_Icc ⟨hρlow_pos.le, by linarith only [hρlow_lt]⟩
      have hode_s := hρ_ode_cl s hs_ab
      rw [hcl] at hode_s
      have hquad_pos : 0 < ρ_low * (1 - ρ_low) - J / k s := by
        linarith only [hJk_low s hs_ab, hs_pos]
      have hderiv_pos : 0 < derivWithin ρ (Icc 0 1) s :=
        lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hode_s ▸ hquad_pos) hε_pos.le
      exact ⟨(hasDerivWithinAt_const s (Icc 0 x₁) ρ_low).sub hρs, by linarith only [hderiv_pos]⟩
    linarith only [hdiff]
  refine ⟨hfloor, ?_⟩
  by_contra hlt_x₁
  push Not at hlt_x₁
  let gap : ℝ := min ((1 / 2 + η / 2 - ρ x₁) / 2) (s_jump / 8)
  have hgap_pos : 0 < gap := lt_min (half_pos (sub_pos.mpr hlt_x₁)) (by positivity)
  have hgap_le_s : gap ≤ s_jump / 8 := min_le_right _ _
  let u : ℝ → ℝ := fun t ↦ ρ_low - gap + (s_jump / (2 * ε)) * t
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 x₁) :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffOn
  have hu_slope_x₁ : (s_jump / (2 * ε)) * x₁ = 1 / 2 + η / 2 - ρ_low := by
    rw [hx₁_eq]; field_simp [hε_pos.ne', hs_pos.ne']
  have hu_x₁_gt : ρ x₁ < u x₁ := by
    have hgap_half : gap ≤ (1 / 2 + η / 2 - ρ x₁) / 2 := min_le_left _ _
    dsimp [u]; rw [hu_slope_x₁]; linarith only [hlt_x₁, hgap_half]
  have hcomp := riccatiIVP_ge_of_strict_subsolution hsub hε_pos hρ_cd hρ_ode_cl hu_cd
    (fun t ht ↦ by
      have hnn : 0 ≤ (s_jump / (2 * ε)) * t := mul_nonneg (by positivity) ht.1
      have hle : (s_jump / (2 * ε)) * t ≤ (s_jump / (2 * ε)) * x₁ :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      have hgap_le : gap ≤ ρ_low / 2 := by
        have h1 : s_jump ≤ ρ_low := by nlinarith only [hs_low, hρlow_pos, hρlow_lt]
        linarith only [hgap_le_s, h1, hρlow_pos]
      dsimp [u]
      exact ⟨by linarith only [hnn, hgap_le, hρlow_pos],
        by linarith only [hle, hu_slope_x₁, hη_le1, hgap_pos]⟩)
    (by dsimp [u]; linarith only [hinit, hgap_pos])
    (fun t ht ↦ by
      have hu_d : HasDerivWithinAt u (s_jump / (2 * ε)) (Icc 0 x₁) t := by
        have h1 : HasDerivWithinAt (fun s : ℝ ↦ (s_jump / (2 * ε)) * s)
            ((s_jump / (2 * ε)) * 1) (Icc 0 x₁) t :=
          (hasDerivWithinAt_id t (Icc 0 x₁)).const_mul _
        simpa [u] using h1.const_add (ρ_low - gap)
      rw [hu_d.derivWithin ((uniqueDiffOn_Icc hx₁_pos).uniqueDiffWithinAt ht)]
      have heps_mul : ε * (s_jump / (2 * ε)) = s_jump / 2 := by field_simp [hε_pos.ne']
      rw [heps_mul]
      have hu_ge : ρ_low - gap ≤ u t := by
        have hnn : 0 ≤ (s_jump / (2 * ε)) * t := mul_nonneg (by positivity) ht.1
        dsimp [u]; linarith only [hnn]
      have hu_le : u t ≤ 1 / 2 + η / 2 := by
        have hle : (s_jump / (2 * ε)) * t ≤ (s_jump / (2 * ε)) * x₁ :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        dsimp [u]; linarith only [hle, hu_slope_x₁, hgap_pos]
      have hquad_lo : u t * (1 - u t) ≥
          min ((ρ_low - gap) * (1 - (ρ_low - gap))) ((1 / 2 + η / 2) * (1 - (1 / 2 + η / 2))) := by
        have hfac1 : u t * (1 - u t) - (ρ_low - gap) * (1 - (ρ_low - gap)) =
            (u t - (ρ_low - gap)) * (1 - (u t + (ρ_low - gap))) := by ring
        have hfac2 : u t * (1 - u t) - (1 / 2 + η / 2) * (1 - (1 / 2 + η / 2)) =
            ((1 / 2 + η / 2) - u t) * ((u t + (1 / 2 + η / 2)) - 1) := by ring
        rcases le_total (u t) (1 / 2) with hhalf | hhalf
        · refine (min_le_left _ _).trans ?_
          have hnn : 0 ≤ (u t - (ρ_low - gap)) * (1 - (u t + (ρ_low - gap))) :=
            mul_nonneg (by linarith only [hu_ge]) (by linarith only [hhalf, hρlow_lt, hgap_pos])
          linarith only [hfac1, hnn]
        · refine (min_le_right _ _).trans ?_
          have hnn : 0 ≤ ((1 / 2 + η / 2) - u t) * ((u t + (1 / 2 + η / 2)) - 1) :=
            mul_nonneg (by linarith only [hu_le]) (by linarith only [hhalf, hη_pos])
          linarith only [hfac2, hnn]
      have hJk0_t := hJk_low t ht
      have hJkb_t := hJk_sub t ht
      have hb1 : s_jump / 2 < (ρ_low - gap) * (1 - (ρ_low - gap)) - J / k t := by
        have hfac : (ρ_low - gap) * (1 - (ρ_low - gap)) =
            ρ_low * (1 - ρ_low) - gap * (1 - 2 * ρ_low + gap) := by ring
        have hgap_le_2r : gap ≤ 2 * ρ_low :=
          by nlinarith only [hρlow_pos, hρlow_lt, hs_low, hgap_le_s]
        have hterm_le : gap * (1 - 2 * ρ_low + gap) ≤ gap * 1 :=
          mul_le_mul_of_nonneg_left (by linarith only [hgap_le_2r]) hgap_pos.le
        linarith only [hfac, hterm_le, hgap_le_s, hJk0_t, hs_pos]
      have hb2 : s_jump / 2 < (1 / 2 + η / 2) * (1 - (1 / 2 + η / 2)) - J / k t := by
        have hfac : (1 / 2 + η / 2) * (1 - (1 / 2 + η / 2)) = 1 / 4 - η ^ 2 / 4 := by ring
        linarith only [hfac, hs_eta, hJkb_t, hs_pos]
      rcases le_total ((ρ_low - gap) * (1 - (ρ_low - gap)))
          ((1 / 2 + η / 2) * (1 - (1 / 2 + η / 2))) with hmin | hmin
      · rw [min_eq_left hmin] at hquad_lo; linarith only [hquad_lo, hb1]
      · rw [min_eq_right hmin] at hquad_lo; linarith only [hquad_lo, hb2])
    x₁ ⟨hx₁_pos.le, le_rfl⟩
  linarith only [hcomp, hu_x₁_gt]

private lemma riccati_upper_branch_family_bound {k : ℝ → ℝ} {xStar J₀ α M_unif : ℝ}
    (hk : IsBottleneck k xStar) (hJ₀_pos : 0 < J₀) (hJ₀_lt : J₀ < k xStar / 4)
    (hα : 0 < α) (hρ₀_gt : 1 - upperCritRoot (J₀ / k 0) < 1 - J₀ / (α * k 0))
    (hMunif : 0 ≤ M_unif) :
    let η₀ : ℝ := Real.sqrt (1 - 4 * J₀ / k xStar) / 3
    ∃ δ_J > 0, ∃ ε₁ > 0, ∀ {ε J : ℝ} {ρ : ℝ → ℝ},
      ε ∈ Ioo 0 ε₁ →
      |J - J₀| ≤ δ_J →
      IsRiccatiIVPSol k ε J (1 - J / (α * k 0)) ρ →
      (∀ x ∈ Icc 0 1, |derivWithin (fun ξ ↦ upperCritRoot (J / k ξ)) (Icc 0 1) x| ≤ M_unif) →
      (∀ x ∈ Icc 0 1, ρ x ∈ Icc 0 1) ∧
        |ρ 1 - upperCritRoot (J / k 1)| ≤ (M_unif / (η₀ / 2) + 2 / (η₀ / 2) + 1) * ε := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hk0 : 0 < k 0 := hk.pos h0_mem
  obtain ⟨hη₀_pos, hJk₀_le, hslow₀_bds, _, _, _, _, _⟩ :=
    upper_slow_branch_props hk hJ₀_pos hJ₀_lt
  let η₀ : ℝ := Real.sqrt (1 - 4 * J₀ / k xStar) / 3
  let η : ℝ := η₀ / 2
  have hη_pos : 0 < η := by positivity
  let ρ_plus₀ : ℝ := upperCritRoot (J₀ / k 0)
  let ρ_minus₀ : ℝ := lowerCritRoot (J₀ / k 0)
  have hq0_le : J₀ / k 0 ≤ 1 / 4 := by
    have h1 := hJk₀_le 0 h0_mem
    linarith only [h1, sq_nonneg (Real.sqrt (1 - 4 * J₀ / k xStar) / 3)]
  have hplus₀_ge : 1 / 2 + (3 / 2) * η₀ ≤ ρ_plus₀ := (hslow₀_bds 0 h0_mem).1
  have hminus₀_eq : ρ_minus₀ = 1 - ρ_plus₀ := (one_sub_upperCritRoot (J₀ / k 0)).symm
  have hminus₀_lt_half : ρ_minus₀ < 1 / 2 := by
    have hη₀_def : η₀ = Real.sqrt (1 - 4 * J₀ / k xStar) / 3 := rfl
    linarith only [hminus₀_eq, hplus₀_ge, hη₀_pos, hη₀_def]
  have hminus₀_pos : 0 < ρ_minus₀ := by
    rw [hminus₀_eq]; have h2 := (hslow₀_bds 0 h0_mem).2
    by_contra hle; push Not at hle
    have h1 : ρ_plus₀ = 1 := by linarith only [h2, hle]
    have hprod := upperCritRoot_mul_one_sub hq0_le
    change ρ_plus₀ * (1 - ρ_plus₀) = J₀ / k 0 at hprod
    rw [h1, sub_self, mul_zero] at hprod
    linarith only [hprod, div_pos hJ₀_pos hk0]
  have hprod0 : ρ_minus₀ * ρ_plus₀ = J₀ / k 0 := by
    rw [hminus₀_eq, mul_comm]; exact upperCritRoot_mul_one_sub hq0_le
  let gap : ℝ := (1 - J₀ / (α * k 0)) - ρ_minus₀
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith only [hρ₀_gt, hminus₀_eq]
  let δ₀ : ℝ := min (gap / 4) ((1 / 2 - ρ_minus₀) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by linarith only [hminus₀_lt_half])
  let ρ_low : ℝ := ρ_minus₀ + δ₀
  have hρ_low_pos : 0 < ρ_low := by dsimp [ρ_low]; positivity
  have hρ_low_lt_half : ρ_low < 1 / 2 := by
    have h1 : δ₀ ≤ (1 / 2 - ρ_minus₀) / 2 := min_le_right _ _
    dsimp [ρ_low]; linarith only [h1, hminus₀_lt_half]
  let s_low : ℝ := ρ_low * (1 - ρ_low) - J₀ / k 0
  have hs_low_pos : 0 < s_low := by
    have hfac : ρ_low * (1 - ρ_low) - ρ_minus₀ * (1 - ρ_minus₀) =
        δ₀ * (1 - 2 * ρ_minus₀ - δ₀) := by dsimp [ρ_low]; ring
    have h1 : δ₀ ≤ (1 / 2 - ρ_minus₀) / 2 := min_le_right _ _
    have hprod_m : ρ_minus₀ * (1 - ρ_minus₀) = J₀ / k 0 := by
      have : 1 - ρ_minus₀ = ρ_plus₀ := by linarith only [hminus₀_eq]
      rw [this]; exact hprod0
    have hpos : 0 < δ₀ * (1 - 2 * ρ_minus₀ - δ₀) :=
      mul_pos hδ₀_pos (by linarith only [h1, hminus₀_lt_half])
    dsimp [s_low]; linarith only [hfac, hprod_m, hpos]
  let s_jump : ℝ := min (s_low / 2) (3 * η ^ 2 / 4)
  have hs_jump_pos : 0 < s_jump := lt_min (half_pos hs_low_pos) (by positivity)
  let τ_k : ℝ := min (k 0 / 2) (k 0 ^ 2 * s_jump / (16 * (k xStar / 4 + 1)))
  have hτk_pos : 0 < τ_k := lt_min (half_pos hk0) (by positivity)
  obtain ⟨δ_k0, hδk0_pos, hδk0⟩ := Metric.continuousWithinAt_iff.mp
    (hk.contDiffOn.continuousOn 0 h0_mem) τ_k hτk_pos
  let δ_J : ℝ := min (min (J₀ / 2) ((k xStar / 4 - J₀) / 2))
    (min (α * k 0 * (gap / 2)) (min (k xStar * (3 * η ^ 2)) (k 0 * (s_jump / 8))))
  have hδJ_pos : 0 < δ_J :=
    lt_min (lt_min (by positivity) (by linarith only [hJ₀_lt]))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let C_jump : ℝ := 2 * ((1 / 2 + η / 2 - ρ_low) / s_jump + 1)
  have hC_jump_pos : 0 < C_jump := by
    have : 0 < 1 / 2 + η / 2 - ρ_low := by linarith only [hρ_low_lt_half, hη_pos]
    positivity
  let C_tot : ℝ := C_jump + 6 / η
  have hC_tot_pos : 0 < C_tot := by positivity
  let ε₁ : ℝ := min (1 / (2 * C_tot)) (δ_k0 / (2 * C_jump))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (div_pos one_pos (by positivity)) (div_pos hδk0_pos (by positivity))
  refine ⟨δ_J, hδJ_pos, ε₁, hε₁_pos, fun {ε J ρ} hε hJ_band hivp hslow_d ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hJ_pos : 0 < J := by
    have h1 := (abs_le.mp hJ_band).1
    have h2 : δ_J ≤ J₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [h1, h2, hJ₀_pos]
  have hJ_lt : J < k xStar / 4 := by
    have h1 := (abs_le.mp hJ_band).2
    have h2 : δ_J ≤ (k xStar / 4 - J₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h1, h2, hJ₀_lt]
  obtain ⟨_, _, hslowJ_bds, hslowJ_eq, hslowJ_cd, _, _, _⟩ :=
    upper_slow_branch_props hk hJ_pos hJ_lt
  have hJk_sub_all : ∀ t ∈ Icc 0 1, J / k t ≤ 1 / 4 - η ^ 2 := fun t ht ↦ by
    have h1 : J₀ / k t ≤ 1 / 4 - 2 * (Real.sqrt (1 - 4 * J₀ / k xStar) / 3) ^ 2 := hJk₀_le t ht
    have hkt_ge : k xStar ≤ k t := hk.le ht
    have hkt_pos : 0 < k t := hkx.trans_le hkt_ge
    have hdiff : J / k t - J₀ / k t ≤ 3 * η ^ 2 := by
      have : J / k t - J₀ / k t = (J - J₀) / k t := by ring
      rw [this]
      have hdiv1 : (J - J₀) / k t ≤ δ_J / k xStar :=
        (div_le_div_of_nonneg_right ((le_abs_self _).trans hJ_band) hkt_pos.le).trans
          (div_le_div_of_nonneg_left hδJ_pos.le hkx hkt_ge)
      have h2 : δ_J ≤ k xStar * (3 * η ^ 2) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact hdiv1.trans ((div_le_iff₀ hkx).mpr (by linarith only [h2]))
    have hη_sq : (Real.sqrt (1 - 4 * J₀ / k xStar) / 3) ^ 2 = 4 * η ^ 2 := by dsimp [η, η₀]; ring
    linarith only [h1, hdiff, hη_sq, sq_nonneg η]
  have hslowJ_ge : ∀ t ∈ Icc 0 1, 1 / 2 + η ≤ upperCritRoot (J / k t) := fun t ht ↦ by
    have h1 := (hslowJ_bds t ht).1
    dsimp only at h1
    have hq_star : 0 < 1 - 4 * J₀ / k xStar := by
      have : 4 * J₀ / k xStar < 1 := (div_lt_one hkx).mpr (by linarith only [hJ₀_lt])
      linarith only [this]
    have hrad : (1 - 4 * J₀ / k xStar) / 2 ≤ 1 - 4 * J / k xStar := by
      have hJ_hi : J ≤ (J₀ + k xStar / 4) / 2 := by
        have h2 : δ_J ≤ (k xStar / 4 - J₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith only [(abs_le.mp hJ_band).2, h2]
      have h2 : 4 * J / k xStar ≤ (4 * J₀ / k xStar + 1) / 2 := by
        rw [div_le_iff₀ hkx]
        have h3 : (4 * J₀ / k xStar + 1) / 2 * k xStar = 2 * J₀ + k xStar / 2 := by
          field_simp [hkx.ne']; ring
        linarith only [hJ_hi, h3]
      linarith only [h2]
    have hrt : Real.sqrt (1 - 4 * J₀ / k xStar) / 2 ≤ Real.sqrt (1 - 4 * J / k xStar) := by
      have hsq : Real.sqrt ((1 - 4 * J₀ / k xStar) / 4) =
          Real.sqrt (1 - 4 * J₀ / k xStar) / 2 := by
        rw [Real.sqrt_div hq_star.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← hsq]; exact Real.sqrt_le_sqrt (by linarith only [hrad, hq_star])
    have hη_def : η = (Real.sqrt (1 - 4 * J₀ / k xStar) / 3) / 2 := rfl
    linarith only [h1, hrt, hη_def, Real.sqrt_nonneg (1 - 4 * J₀ / k xStar)]
  have hρ0_gt : ρ_low < ρ 0 := by
    rw [hivp.init]
    have h1 : δ_J ≤ α * k 0 * (gap / 2) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : J - J₀ ≤ α * k 0 * (gap / 2) := (abs_le.mp hJ_band).2.trans h1
    have h3 : (J - J₀) / (α * k 0) ≤ gap / 2 := by
      rw [div_le_iff₀ (mul_pos hα hk0)]; linarith only [h2]
    have h4 : (1 - J₀ / (α * k 0)) - (1 - J / (α * k 0)) = (J - J₀) / (α * k 0) := by ring
    have h5 : δ₀ ≤ gap / 4 := min_le_left _ _
    dsimp [ρ_low, gap] at h3 ⊢; linarith only [h3, h4, h5, hgap_pos]
  have hρ0_le1 : ρ 0 ≤ 1 := by rw [hivp.init]; linarith [div_pos hJ_pos (mul_pos hα hk0)]
  have hρ_le1 : ∀ x ∈ Icc 0 1, ρ x ≤ 1 :=
    _root_.ODE.ode_comparison_le_of_le (K := ε⁻¹) (F := fun t y ↦ (clampedLogistic y - J / k t) / ε)
      (inv_nonneg.mpr hε_pos.le) hivp.continuousOn continuousOn_const
      (fun t ht ↦ hivp.hasDerivAt_Ioo hε_pos ht) (fun t _ ↦ hasDerivAt_const t (1 : ℝ))
      (fun t _ y₁ y₂ hy ↦ dist_clampedField_le k hε_pos J t y₁ y₂ hy)
      (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by
        rw [clampedLogistic_one, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_pos hJ_pos (hk.pos (Ioo_subset_Icc_self ht))).le) hε_pos.le)
      hρ0_le1
  have hCtot_le : C_tot * ε ≤ 1 / 2 := by
    have h1 := mul_lt_mul_of_pos_left (hε.2.trans_le (min_le_left _ _)) hC_tot_pos
    have h2 : C_tot * (1 / (2 * C_tot)) = 1 / 2 := by field_simp [hC_tot_pos.ne']
    linarith only [h1, h2]
  have hCjump_δ : C_jump * ε ≤ δ_k0 / 2 := by
    have h1 := mul_lt_mul_of_pos_left (hε.2.trans_le (min_le_right _ _)) hC_jump_pos
    have h2 : C_jump * (δ_k0 / (2 * C_jump)) = δ_k0 / 2 := by field_simp [hC_jump_pos.ne']
    linarith only [h1, h2]
  let x₁ : ℝ := 2 * ((1 / 2 + η / 2 - ρ_low) / s_jump) * ε
  have hx₁_pos : 0 < x₁ := by
    have : 0 < 1 / 2 + η / 2 - ρ_low := by linarith only [hρ_low_lt_half, hη_pos]
    positivity
  have hx₁_lt_Cjump : x₁ < C_jump * ε := by
    have hlt : 2 * ((1 / 2 + η / 2 - ρ_low) / s_jump) < C_jump := by dsimp [C_jump]; linarith
    exact mul_lt_mul_of_pos_right hlt hε_pos
  have hx₁_le_half : x₁ ≤ 1 / 2 := by
    have h1 : x₁ ≤ C_tot * ε := by
      dsimp [C_tot]; nlinarith only [hx₁_lt_Cjump, hε_pos, show 0 < 6 / η by positivity]
    linarith only [hCtot_le, h1]
  have hx₁_lt1 : x₁ < 1 := by linarith only [hx₁_le_half]
  have hsub_x₁ : Icc 0 x₁ ⊆ Icc 0 1 := Icc_subset_Icc_right hx₁_lt1.le
  have hJk_low_x₁ : ∀ t ∈ Icc 0 x₁, J / k t ≤ ρ_low * (1 - ρ_low) - 3 * s_jump / 4 := fun t ht ↦ by
    have ht01 : t ∈ Icc 0 1 := hsub_x₁ ht
    have hdist_t : dist t 0 < δ_k0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith only [ht.2, hx₁_lt_Cjump, hCjump_δ, hδk0_pos]
    have hkt_close : |k t - k 0| < τ_k := by
      simpa only [Real.dist_eq] using hδk0 ht01 hdist_t
    have hkt_ge : k 0 / 2 ≤ k t := by
      have h1 : τ_k ≤ k 0 / 2 := min_le_left _ _
      linarith only [(abs_lt.mp hkt_close).1, h1]
    have hkt_pos : 0 < k t := (half_pos hk0).trans_le hkt_ge
    have hJ_close : J / k 0 ≤ J₀ / k 0 + s_jump / 8 := by
      have h1 : δ_J ≤ k 0 * (s_jump / 8) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : (J - J₀) / k 0 ≤ s_jump / 8 := by
        rw [div_le_iff₀ hk0]; linarith only [(abs_le.mp hJ_band).2, h1]
      have h3 : J / k 0 - J₀ / k 0 = (J - J₀) / k 0 := by ring
      linarith only [h2, h3]
    have hkt_step : J / k t ≤ J / k 0 + s_jump / 8 := by
      rcases le_total (k 0) (k t) with hkt_ge0 | hkt_lt0
      · have hdiv_le : J / k t ≤ J / k 0 := div_le_div_of_nonneg_left hJ_pos.le hk0 hkt_ge0
        linarith only [hdiv_le, hs_jump_pos]
      · have hdiff_eq : J / k t - J / k 0 = J * (k 0 - k t) / (k t * k 0) := by
          field_simp [hkt_pos.ne', hk0.ne']
        have hkt_diff_le : k 0 - k t ≤ τ_k := by linarith only [(abs_lt.mp hkt_close).1]
        have hτ_le : τ_k ≤ k 0 ^ 2 * s_jump / (16 * (k xStar / 4 + 1)) := min_le_right _ _
        have hnum_le : J * (k 0 - k t) ≤ (k xStar / 4 + 1) * τ_k :=
          mul_le_mul (by linarith only [hJ_lt]) hkt_diff_le (sub_nonneg.mpr hkt_lt0)
            (by positivity)
        have hnum_le2 : (k xStar / 4 + 1) * τ_k ≤ (k 0 ^ 2 / 2) * (s_jump / 8) := by
          have h1 : (k xStar / 4 + 1) * (k 0 ^ 2 * s_jump / (16 * (k xStar / 4 + 1))) =
              (k 0 ^ 2 / 2) * (s_jump / 8) := by
            field_simp [(by positivity : 0 < k xStar / 4 + 1).ne']; ring
          have h2 := mul_le_mul_of_nonneg_left hτ_le (by positivity : 0 ≤ k xStar / 4 + 1)
          linarith only [h1, h2]
        have hden_ge : k 0 ^ 2 / 2 ≤ k t * k 0 := by nlinarith only [hk0, hkt_ge]
        have hfrac_le : J * (k 0 - k t) / (k t * k 0) ≤ s_jump / 8 := by
          rw [div_le_iff₀ (mul_pos hkt_pos hk0)]
          nlinarith only [hnum_le, hnum_le2, hden_ge, hs_jump_pos]
        linarith only [hdiff_eq, hfrac_le]
    have hs_le_low : s_jump ≤ s_low / 2 := min_le_left _ _
    dsimp [s_low] at hs_le_low
    linarith only [hJ_close, hkt_step, hs_le_low, hs_jump_pos]
  have hs_le_prod : s_jump ≤ ρ_low * (1 - ρ_low) := by
    have hs_le_low : s_jump ≤ s_low / 2 := min_le_left _ _
    dsimp [s_low] at hs_le_low
    linarith only [hs_le_low, div_pos hJ₀_pos hk0, hs_jump_pos]
  have hη_le1 : η ≤ 1 := by
    have hq_pos : 0 < 4 * J₀ / k xStar := div_pos (by positivity) hkx
    have hrt : Real.sqrt (1 - 4 * J₀ / k xStar) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    dsimp [η, η₀]; linarith
  obtain ⟨hρ_low_x₁, h_after_jump⟩ := outer_entry_ramp_and_floor hε_pos hρ_low_pos
    hρ_low_lt_half hη_pos hη_le1 hs_jump_pos (min_le_right _ _) hs_le_prod rfl hsub_x₁
    hivp.contDiffOn (fun t ht ↦ hivp.ode_eq (hsub_x₁ ht)) hJk_low_x₁
    (fun t ht ↦ hJk_sub_all t (hsub_x₁ ht)) hρ0_gt
  have hsub_x₁1 : Icc x₁ 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hx₁_pos.le
  have hρ_low_x₁1 : ∀ t ∈ Icc x₁ 1, 1 / 2 + η / 2 ≤ ρ t :=
    riccatiIVP_ge_of_strict_subsolution (u := fun _ ↦ 1 / 2 + η / 2)
      hsub_x₁1 hε_pos hivp.contDiffOn (fun s hs ↦ hivp.ode_eq (hsub_x₁1 hs)) contDiffOn_const
      (fun _ _ ↦ ⟨by linarith only [hη_pos], by
        have hq_pos : 0 < 4 * J₀ / k xStar := div_pos (by positivity) hkx
        have hrt : Real.sqrt (1 - 4 * J₀ / k xStar) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        dsimp [η, η₀]; linarith⟩)
      h_after_jump (fun s hs ↦ by
        rw [(hasDerivWithinAt_const s (Icc x₁ 1) (1 / 2 + η / 2)).derivWithin
          ((uniqueDiffOn_Icc hx₁_lt1).uniqueDiffWithinAt hs), mul_zero]
        have hJk := hJk_sub_all s (hsub_x₁1 hs)
        have hfac : (1 / 2 + η / 2) * (1 - (1 / 2 + η / 2)) = 1 / 4 - η ^ 2 / 4 := by ring
        nlinarith only [hJk, hfac, hη_pos])
  have hρ_01 : ∀ x ∈ Icc 0 1, ρ x ∈ Icc 0 1 := fun x hx ↦ by
    refine ⟨?_, hρ_le1 x hx⟩
    rcases le_total x x₁ with hle | hge
    · exact hρ_low_pos.le.trans (hρ_low_x₁ x ⟨hx.1, hle⟩)
    · linarith only [hρ_low_lt_half, hη_pos, hρ_low_x₁1 x ⟨hge, hx.2⟩]
  have hρ_ode : ∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x :=
    fun x hx ↦ by rw [hivp.ode_eq hx, clampedLogistic_eq_of_mem_Icc (hρ_01 x hx)]
  let ρSlowJ : ℝ → ℝ := fun ξ ↦ upperCritRoot (J / k ξ)
  have hslowJ_cd' : ContDiffOn ℝ 1 ρSlowJ (Icc x₁ 1) := hslowJ_cd.mono hsub_x₁1
  have hslowJ_d' : ∀ t ∈ Icc x₁ 1, |derivWithin ρSlowJ (Icc x₁ 1) t| ≤ M_unif := fun t ht ↦ by
    have hd0 := (hslowJ_cd.differentiableOn one_ne_zero t (hsub_x₁1 ht)).hasDerivWithinAt
    have hd1 := hd0.mono hsub_x₁1
    rw [hd1.derivWithin ((uniqueDiffOn_Icc hx₁_lt1).uniqueDiffWithinAt ht)]
    exact hslow_d t (hsub_x₁1 ht)
  have hdecay := riccati_attracting_exp_decay hsub_x₁1 hx₁_lt1.le hε_pos hη_pos hkx
    hMunif le_rfl hivp.contDiffOn (fun t ht ↦ hρ_ode t (hsub_x₁1 ht)) hρ_low_x₁1 hslowJ_cd'
    (fun t ht ↦ hslowJ_eq t (hsub_x₁1 ht)) (fun t ht ↦ hslowJ_ge t (hsub_x₁1 ht))
    hslowJ_d' (fun t ht ↦ hk.le (hsub_x₁1 ht))
    (by rw [sub_self, abs_zero, zero_mul]) 1 ⟨hx₁_lt1.le, le_rfl⟩
  have hx₁_mem : x₁ ∈ Icc 0 1 := ⟨hx₁_pos.le, hx₁_lt1.le⟩
  have hdiff_le1 : |ρ x₁ - ρSlowJ x₁| ≤ 1 := by
    have h1 := hρ_01 x₁ hx₁_mem
    have h2 : ρSlowJ x₁ ∈ Icc 0 1 := by
      have hb := hslowJ_bds x₁ hx₁_mem; dsimp only at hb
      exact ⟨by linarith [hslowJ_ge x₁ hx₁_mem], hb.2⟩
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hgap_x : 1 / 2 ≤ 1 - x₁ := by linarith
  have hexp_le : Real.exp (-(η * (1 - x₁) / ε)) ≤ 2 / η * ε := by
    have hu_pos : 0 < η * (1 - x₁) / ε := div_pos (mul_pos hη_pos (by linarith)) hε_pos
    have h_ebound : Real.exp (-(η * (1 - x₁) / ε)) ≤ ε / (η * (1 - x₁)) := by
      have h1 : η * (1 - x₁) / ε + 1 ≤ Real.exp (η * (1 - x₁) / ε) := by
        linarith [Real.add_one_le_exp (η * (1 - x₁) / ε)]
      rw [Real.exp_neg]
      calc (Real.exp (η * (1 - x₁) / ε))⁻¹
        _ ≤ (η * (1 - x₁) / ε)⁻¹ := inv_anti₀ hu_pos (by linarith)
        _ = ε / (η * (1 - x₁)) := by field_simp
    calc Real.exp (-(η * (1 - x₁) / ε))
      _ ≤ ε / (η * (1 - x₁)) := h_ebound
      _ ≤ ε / (η * (1 / 2)) :=
          div_le_div_of_nonneg_left hε_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hgap_x hη_pos.le)
      _ = 2 / η * ε := by ring
  refine ⟨hρ_01, ?_⟩
  calc |ρ 1 - ρSlowJ 1|
    _ ≤ |ρ x₁ - ρSlowJ x₁| * Real.exp (-(η * (1 - x₁) / ε)) + (M_unif + 0 / k xStar) / η * ε :=
        hdecay
    _ ≤ 1 * (2 / η * ε) + M_unif / η * ε := by
        have h1 : (M_unif + 0 / k xStar) / η * ε = M_unif / η * ε := by ring
        rw [h1]
        exact add_le_add_left (mul_le_mul hdiff_le1 hexp_le (Real.exp_pos _).le zero_le_one) _
    _ ≤ (M_unif / (η₀ / 2) + 2 / (η₀ / 2) + 1) * ε := by dsimp [η]; nlinarith [hε_pos]

/-- **Case 3 (`\mathcal{G}_7, \mathcal{G}_8`) `O(\varepsilon)` conserved flux bound**:
for `(\alpha, \beta) \in \mathcal{G}_7 \cup \mathcal{G}_8`,
`|J_\varepsilon - J_0(\alpha, \beta)| \le C_J \varepsilon` for sufficiently small
`\varepsilon > 0`. -/
theorem case3_flux_bound {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG7 k xStar ∪ regionG8 k xStar) :
    ∃ C_J > 0, ∃ ε₀ > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      |riccatiBVPFlux k α β ε - singularFlux k xStar α β| ≤ C_J * ε := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hk0 : 0 < k 0 := hk.pos h0_mem
  have hk1 : 0 < k 1 := hk.pos h1_mem
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hβ₀ : 0 < β := by
    rcases hp with h7 | h8
    · rw [mem_regionG7_iff] at h7; exact h7.2.2.1
    · rw [mem_regionG8_iff] at h8; exact h8.2.2.1
  have hβc : β < 1 - canardExitRho k xStar := by
    rcases hp with h7 | h8
    · rw [mem_regionG7_iff] at h7; exact h7.2.2.2
    · rw [mem_regionG8_iff] at h8; exact h8.2.2.2
  have hβ_half : β < 1 / 2 := by linarith
  have hα_lo : 1 - betaEntryMap k xStar β < α := by
    rcases hp with h7 | h8
    · rw [mem_regionG7_iff] at h7; exact h7.1
    · rw [mem_regionG8_iff] at h8
      have hb := (betaEntryMap_bounds hk hβ₀ hβc).1
      have hα1 := h8.1
      linarith
  have hα₀ : 0 < α := by linarith [(betaEntryMap_bounds hk hβ₀ hβc).2, hα_lo]
  have hnot_lhs : ¬ (α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β) := by
    rintro ⟨hαc, hβ_gt⟩
    have h1 := (alpha_lt_one_sub_betaEntryMap_iff hk hα₀ hαc hβ₀ hβc).mpr hβ_gt
    linarith
  set J₀ : ℝ := singularFlux k xStar α β
  have hJ₀_eq : J₀ = k 1 * (β * (1 - β)) := by
    dsimp [J₀]; rw [singularFlux_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs),
      ite_eq_left_iff.mpr (fun h ↦ absurd hβc h)]
  have hJ₀_pos : 0 < J₀ := by rw [hJ₀_eq]; exact mul_pos hk1 (mul_pos hβ₀ (by linarith))
  have hJ₀_lt : J₀ < k xStar / 4 := by
    rw [hJ₀_eq]
    have hfac : canardExitRho k xStar * (1 - canardExitRho k xStar) - β * (1 - β) =
        ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) := by ring
    have hq_lt : β * (1 - β) < canardExitRho k xStar * (1 - canardExitRho k xStar) := by
      have hpos : 0 < ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) :=
        mul_pos (sub_pos.mpr hβc) (by linarith)
      linarith
    calc k 1 * (β * (1 - β))
      _ < k 1 * (canardExitRho k xStar * (1 - canardExitRho k xStar)) :=
          mul_lt_mul_of_pos_left hq_lt hk1
      _ = k 1 * (k xStar / (4 * k 1)) := by rw [canardExitRho_mul_one_sub hk]
      _ = k xStar / 4 := by field_simp [hk1.ne']
  have hslow_0 : upperCritRoot (J₀ / k 0) = betaEntryMap k xStar β := by
    rw [hJ₀_eq, betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
    congr 1; field_simp [hk0.ne']
  have hslow_1 : upperCritRoot (J₀ / k 1) = 1 - β := by
    rw [hJ₀_eq, mul_div_cancel_left₀ _ hk1.ne', upperCritRoot_def]
    have hsq : Real.sqrt (1 - 4 * (β * (1 - β))) = 1 - 2 * β := by
      have hid : 1 - 4 * (β * (1 - β)) = (1 - 2 * β) ^ 2 := by ring
      rw [hid, Real.sqrt_sq (by linarith)]
    linarith
  have hρ₀_gt : 1 - upperCritRoot (J₀ / k 0) < 1 - J₀ / (α * k 0) := by
    rw [hslow_0]
    have hprod0 : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) = J₀ / k 0 := by
      rw [← hslow_0]
      exact upperCritRoot_mul_one_sub ((div_le_iff₀ hk0).mpr (by linarith [hk.le h0_mem]))
    have hid : (1 - J₀ / (α * k 0)) - (1 - betaEntryMap k xStar β) =
        betaEntryMap k xStar β * (α - (1 - betaEntryMap k xStar β)) / α := by
      have hk0_prod : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) * k 0 = J₀ := by
        have := congrArg (· * k 0) hprod0
        simpa [div_mul_cancel₀ _ hk0.ne'] using this
      field_simp [hα₀.ne', hk0.ne']
      linear_combination hk0_prod
    have hpos : 0 < betaEntryMap k xStar β * (α - (1 - betaEntryMap k xStar β)) / α :=
      div_pos (mul_pos (by linarith [(betaEntryMap_bounds hk hβ₀ hβc).1, canardEntryRho_lt_half hk])
        (sub_pos.mpr hα_lo)) hα₀
    linarith
  let η₀ : ℝ := Real.sqrt (1 - 4 * J₀ / k xStar) / 3
  obtain ⟨M_unif, hMunif_nn, hderiv_unif⟩ := upperCritRoot_derivWithin_bound hk hJ₀_pos hJ₀_lt
  obtain ⟨δ_J, hδJ_pos, ε₁, hε₁_pos, hfam⟩ :=
    riccati_upper_branch_family_bound hk hJ₀_pos hJ₀_lt hα₀ hρ₀_gt hMunif_nn
  let B₀ : ℝ := M_unif / (η₀ / 2) + 2 / (η₀ / 2) + 1
  have hB₀_pos : 0 < B₀ := by positivity
  let C_J : ℝ := k 1 * (B₀ + 1) + 1
  have hCJ_pos : 0 < C_J := by positivity
  let ε₀ : ℝ := min ε₁ (min (δ_J / C_J) (min (J₀ / (2 * C_J)) ((k xStar / 4 - J₀) / (2 * C_J))))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (lt_min (div_pos hδJ_pos hCJ_pos)
    (lt_min (div_pos hJ₀_pos (by positivity)) (div_pos (by linarith) (by positivity))))
  refine ⟨C_J, hCJ_pos, ε₀, hε₀_pos, fun {ε} hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε_pos
  have hivp_ε := hbvp.isRiccatiIVPSol (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε_pos
  let J_ε : ℝ := riccatiBVPFlux k α β ε
  let ρ_ε : ℝ → ℝ := riccatiBVPSol k α β ε
  have hCJ_ε_le : C_J * ε ≤ min δ_J (min (J₀ / 2) ((k xStar / 4 - J₀) / 2)) := by
    refine le_min ?_ (le_min ?_ ?_)
    · have h1 := mul_lt_mul_of_pos_left
        (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hCJ_pos
      have h2 : C_J * (δ_J / C_J) = δ_J := by field_simp [hCJ_pos.ne']
      linarith
    · have h1 := mul_lt_mul_of_pos_left
        (hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        hCJ_pos
      have h2 : C_J * (J₀ / (2 * C_J)) = J₀ / 2 := by field_simp [hCJ_pos.ne']
      linarith
    · have h1 := mul_lt_mul_of_pos_left
        (hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        hCJ_pos
      have h2 : C_J * ((k xStar / 4 - J₀) / (2 * C_J)) = (k xStar / 4 - J₀) / 2 := by
        field_simp [hCJ_pos.ne']
      linarith
  have hbc1_ε : ρ_ε 1 = J_ε / (β * k 1) := by
    have h := hbvp.right_bc; field_simp [hβ₀.ne', hk1.ne'] at h ⊢; linarith
  have hupper_J : J_ε ≤ J₀ + C_J * ε := by
    by_contra hgt; push Not at hgt
    let J_p : ℝ := J₀ + C_J * ε
    have hJp_pos : 0 < J_p := by dsimp [J_p]; linarith [mul_pos hCJ_pos hε_pos]
    have hJp_lt : J_p < k xStar / 4 := by
      have := hCJ_ε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      dsimp [J_p]; linarith
    have hJp_band : |J_p - J₀| ≤ δ_J := by
      rw [show J_p - J₀ = C_J * ε by dsimp [J_p]; ring, abs_of_pos (mul_pos hCJ_pos hε_pos)]
      exact hCJ_ε_le.trans (min_le_left _ _)
    let ρ_p : ℝ → ℝ := riccatiIVPSol k ε J_p (1 - J_p / (α * k 0))
    have hivp_p := isRiccatiIVPSol_riccatiIVPSol hk_cont (fun _ hx ↦ hk.pos hx) hε_pos
      J_p (1 - J_p / (α * k 0))
    have hinit_le : 1 - J_ε / (α * k 0) ≤ 1 - J_p / (α * k 0) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hgt.le (mul_pos hα₀ hk0).le) 1
    have h1_le : ρ_ε 1 ≤ ρ_p 1 :=
      riccatiIVPSol_le_of_flux_le_of_init_ge hivp_p hivp_ε
        (fun x hx ↦ hk.pos (Ioo_subset_Icc_self hx)) hε_pos hgt.le hinit_le 1 h1_mem
    have hclose_p : |ρ_p 1 - upperCritRoot (J_p / k 1)| ≤ B₀ * ε :=
      (hfam ⟨hε_pos, hε.2.trans_le (min_le_left _ _)⟩ hJp_band hivp_p
      (fun x hx ↦ hderiv_unif (by
        have := hCJ_ε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        dsimp [J_p]; linarith [mul_pos hCJ_pos hε_pos]) (by
        have := hCJ_ε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        dsimp [J_p]; linarith) x hx)).2
    have hslow_shift : upperCritRoot (J_p / k 1) ≤ (1 - β) - (C_J / k 1) * ε := by
      have hJp_div_le : J_p / k 1 ≤ 1 / 4 :=
        (div_le_iff₀ hk1).mpr (by linarith [hJp_lt, hk.le h1_mem])
      have hJ0_div_le : J₀ / k 1 ≤ 1 / 4 :=
        (div_le_iff₀ hk1).mpr (by linarith [hJ₀_lt, hk.le h1_mem])
      have hq1_p := upperCritRoot_mul_one_sub hJp_div_le
      have hq1_0 : (1 - β) * (1 - (1 - β)) = J₀ / k 1 := by
        rw [← hslow_1]; exact upperCritRoot_mul_one_sub hJ0_div_le
      have hfac : (1 - β) * (1 - (1 - β)) -
          upperCritRoot (J_p / k 1) * (1 - upperCritRoot (J_p / k 1)) =
          (upperCritRoot (J_p / k 1) - (1 - β)) * ((1 - β) + upperCritRoot (J_p / k 1) - 1) := by
        ring
      have hdiff_q : J₀ / k 1 - J_p / k 1 = -((C_J / k 1) * ε) := by dsimp [J_p]; ring
      have hJp_div_lt : J_p / k 1 < 1 / 4 :=
        (div_lt_iff₀ hk1).mpr (by linarith [hJp_lt, hk.le h1_mem])
      have hsum_gt : 0 < (1 - β) + upperCritRoot (J_p / k 1) - 1 := by
        have h1 := half_lt_upperCritRoot hJp_div_lt
        linarith
      have hsum_le1 : (1 - β) + upperCritRoot (J_p / k 1) - 1 ≤ 1 := by
        have hdiv_pos : 0 < J_p / k 1 := div_pos hJp_pos hk1
        have h1 : upperCritRoot (J_p / k 1) ≤ 1 := by
          rw [upperCritRoot_def]
          linarith [Real.sqrt_le_one.mpr (by linarith : 1 - 4 * (J_p / k 1) ≤ 1)]
        linarith
      have hsub_eq : (1 - β) * (1 - (1 - β)) -
          upperCritRoot (J_p / k 1) * (1 - upperCritRoot (J_p / k 1)) =
          -((C_J / k 1) * ε) := by linarith only [hq1_p, hq1_0, hdiff_q]
      rw [hfac] at hsub_eq
      have hprod_eq : ((1 - β) - upperCritRoot (J_p / k 1)) *
          ((1 - β) + upperCritRoot (J_p / k 1) - 1) = (C_J / k 1) * ε := by
        linarith only [hsub_eq]
      have hdiff_pos : 0 < (1 - β) - upperCritRoot (J_p / k 1) :=
        pos_of_mul_pos_left (by rw [hprod_eq]; positivity) hsum_gt.le
      nlinarith only [hprod_eq, hdiff_pos, hsum_le1]
    have hρp1_lt : ρ_p 1 < J_p / (β * k 1) := by
      have h1 : ρ_p 1 ≤ (1 - β) - (C_J / k 1 - B₀) * ε := by
        linarith only [(abs_le.mp hclose_p).2, hslow_shift]
      have h2 : 1 < C_J / k 1 - B₀ := by
        dsimp [C_J]; field_simp [hk1.ne']; linarith [hk1]
      have h3 : (1 - β) < J_p / (β * k 1) := by
        rw [lt_div_iff₀ (mul_pos hβ₀ hk1)]
        have : (1 - β) * (β * k 1) = J₀ := by rw [hJ₀_eq]; ring
        dsimp [J_p]; linarith [mul_pos hCJ_pos hε_pos]
      have hmul : ε < (C_J / k 1 - B₀) * ε := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right h2 hε_pos
      linarith only [h1, h3, hmul, hε_pos]
    have hJ_div_lt : J_p / (β * k 1) < J_ε / (β * k 1) :=
      div_lt_div_of_pos_right hgt (mul_pos hβ₀ hk1)
    linarith only [hbc1_ε, h1_le, hρp1_lt, hJ_div_lt]
  have hlower_J : J₀ - C_J * ε ≤ J_ε := by
    by_contra hlt; push Not at hlt
    let J_m : ℝ := J₀ - C_J * ε
    have hJm_pos : 0 < J_m := by
      have := hCJ_ε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      dsimp [J_m]; linarith
    have hJm_lt : J_m < k xStar / 4 := by dsimp [J_m]; linarith [mul_pos hCJ_pos hε_pos]
    have hJm_band : |J_m - J₀| ≤ δ_J := by
      rw [show J_m - J₀ = -(C_J * ε) by dsimp [J_m]; ring, abs_neg,
        abs_of_pos (mul_pos hCJ_pos hε_pos)]
      exact hCJ_ε_le.trans (min_le_left _ _)
    let ρ_m : ℝ → ℝ := riccatiIVPSol k ε J_m (1 - J_m / (α * k 0))
    have hivp_m := isRiccatiIVPSol_riccatiIVPSol hk_cont (fun _ hx ↦ hk.pos hx) hε_pos
      J_m (1 - J_m / (α * k 0))
    have hinit_le : 1 - J_m / (α * k 0) ≤ 1 - J_ε / (α * k 0) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hlt.le (mul_pos hα₀ hk0).le) 1
    have h1_le : ρ_m 1 ≤ ρ_ε 1 :=
      riccatiIVPSol_le_of_flux_le_of_init_ge hivp_ε hivp_m
        (fun x hx ↦ hk.pos (Ioo_subset_Icc_self hx)) hε_pos hlt.le hinit_le 1 h1_mem
    have hclose_m : |ρ_m 1 - upperCritRoot (J_m / k 1)| ≤ B₀ * ε :=
      (hfam ⟨hε_pos, hε.2.trans_le (min_le_left _ _)⟩ hJm_band hivp_m
      (fun x hx ↦ hderiv_unif (by
        have := hCJ_ε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        dsimp [J_m]; linarith) (by
        have := hCJ_ε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        dsimp [J_m]; linarith [mul_pos hCJ_pos hε_pos]) x hx)).2
    have hslow_shift_m : (1 - β) + (C_J / k 1) * ε ≤ upperCritRoot (J_m / k 1) := by
      have hJm_div_le : J_m / k 1 ≤ 1 / 4 :=
        (div_le_iff₀ hk1).mpr (by linarith [hJm_lt, hk.le h1_mem])
      have hJ0_div_le : J₀ / k 1 ≤ 1 / 4 :=
        (div_le_iff₀ hk1).mpr (by linarith [hJ₀_lt, hk.le h1_mem])
      have hq1_m := upperCritRoot_mul_one_sub hJm_div_le
      have hq1_0 : (1 - β) * (1 - (1 - β)) = J₀ / k 1 := by
        rw [← hslow_1]; exact upperCritRoot_mul_one_sub hJ0_div_le
      have hfac : upperCritRoot (J_m / k 1) * (1 - upperCritRoot (J_m / k 1)) -
          (1 - β) * (1 - (1 - β)) =
          (upperCritRoot (J_m / k 1) - (1 - β)) * (1 - (1 - β) - upperCritRoot (J_m / k 1)) := by
        ring
      have hdiff_q : J_m / k 1 - J₀ / k 1 = -((C_J / k 1) * ε) := by dsimp [J_m]; ring
      have hJm_div_lt : J_m / k 1 < 1 / 4 :=
        (div_lt_iff₀ hk1).mpr (by linarith [hJm_lt, hk.le h1_mem])
      have hsum_gt : 0 < (1 - β) + upperCritRoot (J_m / k 1) - 1 := by
        have h1 := half_lt_upperCritRoot hJm_div_lt
        linarith
      have hsum_le1 : (1 - β) + upperCritRoot (J_m / k 1) - 1 ≤ 1 := by
        have hdiv_pos : 0 < J_m / k 1 := div_pos hJm_pos hk1
        have h1 : upperCritRoot (J_m / k 1) ≤ 1 := by
          rw [upperCritRoot_def]
          linarith [Real.sqrt_le_one.mpr (by linarith : 1 - 4 * (J_m / k 1) ≤ 1)]
        linarith
      have hsub_eq : upperCritRoot (J_m / k 1) * (1 - upperCritRoot (J_m / k 1)) -
          (1 - β) * (1 - (1 - β)) = -((C_J / k 1) * ε) := by linarith only [hq1_m, hq1_0, hdiff_q]
      rw [hfac] at hsub_eq
      have hprod_eq : (upperCritRoot (J_m / k 1) - (1 - β)) *
          ((1 - β) + upperCritRoot (J_m / k 1) - 1) = (C_J / k 1) * ε := by
        linarith only [hsub_eq]
      have hdiff_pos : 0 < upperCritRoot (J_m / k 1) - (1 - β) :=
        pos_of_mul_pos_left (by rw [hprod_eq]; positivity) hsum_gt.le
      nlinarith only [hprod_eq, hdiff_pos, hsum_le1]
    have hρm1_gt : J_m / (β * k 1) < ρ_m 1 := by
      have h1 : (1 - β) + (C_J / k 1 - B₀) * ε ≤ ρ_m 1 := by
        linarith only [(abs_le.mp hclose_m).1, hslow_shift_m]
      have h2 : 1 < C_J / k 1 - B₀ := by
        dsimp [C_J]; field_simp [hk1.ne']; linarith [hk1]
      have h3 : J_m / (β * k 1) < (1 - β) := by
        rw [div_lt_iff₀ (mul_pos hβ₀ hk1)]
        have : (1 - β) * (β * k 1) = J₀ := by rw [hJ₀_eq]; ring
        dsimp [J_m]; linarith [mul_pos hCJ_pos hε_pos]
      have hmul : ε < (C_J / k 1 - B₀) * ε := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right h2 hε_pos
      linarith only [h1, h3, hmul, hε_pos]
    have hJ_div_lt : J_ε / (β * k 1) < J_m / (β * k 1) :=
      div_lt_div_of_pos_right hlt (mul_pos hβ₀ hk1)
    linarith only [hbc1_ε, h1_le, hρm1_gt, hJ_div_lt]
  exact abs_le.mpr ⟨by linarith only [hlower_J], by linarith only [hupper_J]⟩

/-- **Case 1 (`\mathcal{G}_1, \mathcal{G}_2`) `O(\varepsilon)` conserved flux bound**:
for `(\alpha, \beta) \in \mathcal{G}_1 \cup \mathcal{G}_2`,
`|J_\varepsilon - J_0(\alpha, \beta)| \le C_J \varepsilon` for sufficiently small `\varepsilon > 0`,
obtained by spatial–density reflection from `case3_flux_bound`. -/
theorem case1_flux_bound {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG1 k xStar ∪ regionG2 k xStar) :
    ∃ C_J > 0, ∃ ε₀ > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      |riccatiBVPFlux k α β ε - singularFlux k xStar α β| ≤ C_J * ε := by
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hrc1 : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hα₀ : 0 < α := by
    rcases hp with h1 | h2
    · rw [mem_regionG1_iff] at h1; exact h1.1
    · rw [mem_regionG2_iff] at h2; exact h2.1
  have hβ₀ : 0 < β := by
    rcases hp with h1 | h2
    · rw [mem_regionG1_iff] at h1
      linarith [(alphaExitMap_bounds hk hα₀ h1.2.1).1, h1.2.2.1]
    · rw [mem_regionG2_iff] at h2
      have hb := (alphaExitMap_bounds hk hα₀ h2.2.1).2
      have hβ1 := h2.2.2.1
      linarith
  have hp_ref : (β, α) ∈ regionG7 (fun x ↦ k (1 - x)) (1 - xStar) ∪
      regionG8 (fun x ↦ k (1 - x)) (1 - xStar) := by
    rcases hp with h1 | h2
    · exact Or.inl (paramRegion_reflect_G1_G2.1 h1)
    · exact Or.inr (paramRegion_reflect_G1_G2.2 h2)
  obtain ⟨C_J, hCJ_pos, ε₀, hε₀_pos, hbound⟩ := case3_flux_bound (isBottleneck_reflect hk) hp_ref
  obtain ⟨hJ0_ref, _, _, _⟩ := singular_reflect_G1_G2 hk hp
  refine ⟨C_J, hCJ_pos, ε₀, hε₀_pos, fun {ε} hε ↦ ?_⟩
  have hJ_ref := (riccatiBVP_reflect_eq hk_cont (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε.1).1
  rw [← hJ_ref, ← hJ0_ref]
  exact hbound hε

/-- **Case 3 (`\mathcal{G}_7, \mathcal{G}_8`) persistence and sharp Hausdorff asymptotics**:
for any `(\alpha, \beta) \in \mathcal{G}_7 \cup \mathcal{G}_8`, there exist `0 < c \le C` and
`\varepsilon_0 > 0` such that for every `\varepsilon \in (0, \varepsilon_0)`, the unique
Fokker–Planck BVP solution `(J_\varepsilon, \rho_\varepsilon)` satisfies
`c \varepsilon \log(1/\varepsilon) \le \mathrm{dist}_H(\Gamma_\varepsilon, \Gamma_{\mathrm{sing}})
\le C \varepsilon \log(1/\varepsilon)` (hence `\le 2 C \varepsilon^{1/2}` and in particular
`\mathcal{O}(\varepsilon^\mu)` for every `\mu < 1`, clarifying the corner-layer logarithmic
correction in Theorem 1 of `arXiv:2211.16652v1`). -/
theorem case3_upper_branch_persistence {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG7 k xStar ∪ regionG8 k xStar) :
    ∃ c > 0, ∃ C > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      let Γ_ε : Set (ℝ × ℝ × ℝ) :=
        { p | ∃ x ∈ Icc 0 1, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
      let Γ_sing : Set (ℝ × ℝ × ℝ) :=
        singularOrbitTrace k (singularFlux k xStar α β)
          (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
          (singularSlowProfile k xStar α β)
      c * ε * Real.log (1 / ε) ≤ Metric.hausdorffDist Γ_ε Γ_sing ∧
        Metric.hausdorffDist Γ_ε Γ_sing ≤ C * ε * Real.log (1 / ε) ∧
        Metric.hausdorffDist Γ_ε Γ_sing ≤ (2 * C) * Real.sqrt ε := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hk0 : 0 < k 0 := hk.pos h0_mem
  have hk1 : 0 < k 1 := hk.pos h1_mem
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
  have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
  have hβ₀ : 0 < β := by
    rcases hp with h7 | h8
    · rw [mem_regionG7_iff] at h7; exact h7.2.2.1
    · rw [mem_regionG8_iff] at h8; exact h8.2.2.1
  have hβc : β < 1 - canardExitRho k xStar := by
    rcases hp with h7 | h8
    · rw [mem_regionG7_iff] at h7; exact h7.2.2.2
    · rw [mem_regionG8_iff] at h8; exact h8.2.2.2
  have hβ_half : β < 1 / 2 := by linarith
  have hα_lo : 1 - betaEntryMap k xStar β < α := by
    rcases hp with h7 | h8
    · rw [mem_regionG7_iff] at h7; exact h7.1
    · rw [mem_regionG8_iff] at h8
      have hb := (betaEntryMap_bounds hk hβ₀ hβc).1
      have hα1 := h8.1
      linarith
  have hα₀ : 0 < α := by linarith [(betaEntryMap_bounds hk hβ₀ hβc).2, hα_lo]
  have hnot_lhs : ¬ (α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β) := by
    rintro ⟨hαc, hβ_gt⟩
    have h1 := (alpha_lt_one_sub_betaEntryMap_iff hk hα₀ hαc hβ₀ hβc).mpr hβ_gt
    linarith
  set J₀ : ℝ := singularFlux k xStar α β
  set ρ₀ : ℝ := singularEntryRho k xStar α β
  set ρ₁ : ℝ := singularExitRho k xStar α β
  set ρSlow : ℝ → ℝ := singularSlowProfile k xStar α β
  have hJ₀_eq : J₀ = k 1 * (β * (1 - β)) := by
    dsimp [J₀]; rw [singularFlux_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs),
      ite_eq_left_iff.mpr (fun h ↦ absurd hβc h)]
  have hρ₀_eq : ρ₀ = 1 - J₀ / (α * k 0) := by
    dsimp [ρ₀]; rw [singularEntryRho_def, hJ₀_eq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs),
      ite_eq_left_iff.mpr (fun h ↦ absurd hβc h)]
    ring
  have hρ₁_eq : ρ₁ = 1 - β := by
    dsimp [ρ₁]; rw [singularExitRho_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs),
      ite_eq_left_iff.mpr (fun h ↦ absurd hβc h)]
  have hslow_eq : ρSlow = fun ξ ↦ upperCritRoot (J₀ / k ξ) := by
    ext ξ; dsimp [ρSlow, J₀]
    rw [singularSlowProfile_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lhs),
      ite_eq_left_iff.mpr (fun h ↦ absurd hβc h)]
  have hJ₀_pos : 0 < J₀ := by rw [hJ₀_eq]; exact mul_pos hk1 (mul_pos hβ₀ (by linarith))
  have hJ₀_lt : J₀ < k xStar / 4 := by
    rw [hJ₀_eq]
    have hfac : canardExitRho k xStar * (1 - canardExitRho k xStar) - β * (1 - β) =
        ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) := by ring
    have hq_lt : β * (1 - β) < canardExitRho k xStar * (1 - canardExitRho k xStar) := by
      have hpos : 0 < ((1 - canardExitRho k xStar) - β) * (canardExitRho k xStar - β) :=
        mul_pos (sub_pos.mpr hβc) (by linarith)
      linarith
    calc k 1 * (β * (1 - β))
      _ < k 1 * (canardExitRho k xStar * (1 - canardExitRho k xStar)) :=
          mul_lt_mul_of_pos_left hq_lt hk1
      _ = k 1 * (k xStar / (4 * k 1)) := by rw [canardExitRho_mul_one_sub hk]
      _ = k xStar / 4 := by field_simp [hk1.ne']
  obtain ⟨hη_pos, hJk_le, hslow_bds, hslow_eq_quad, hslow_cd, M_s, hMs_nn, hslow_d⟩ :=
    upper_slow_branch_props hk hJ₀_pos hJ₀_lt
  set η : ℝ := Real.sqrt (1 - 4 * J₀ / k xStar) / 3
  have hslow_0 : upperCritRoot (J₀ / k 0) = betaEntryMap k xStar β := by
    rw [hJ₀_eq, betaEntryMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβc.le h)]
    congr 1; field_simp [hk0.ne']
  have hslow_1 : upperCritRoot (J₀ / k 1) = 1 - β := by
    rw [hJ₀_eq, mul_div_cancel_left₀ _ hk1.ne', upperCritRoot_def]
    have hsq : Real.sqrt (1 - 4 * (β * (1 - β))) = 1 - 2 * β := by
      have hid : 1 - 4 * (β * (1 - β)) = (1 - 2 * β) ^ 2 := by ring
      rw [hid, Real.sqrt_sq (by linarith)]
    linarith
  have hρSlow_1 : ρSlow 1 = ρ₁ := by rw [hslow_eq]; dsimp only; rw [hslow_1, hρ₁_eq]
  have hΓ_eq : singularOrbitTrace k J₀ ρ₀ ρ₁ ρSlow =
      { p | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
        { p | ∃ ξ ∈ Icc 0 1, p = (J₀ / k ξ, ξ, ρSlow ξ) } := by
    rw [singularOrbitTrace_def, hρSlow_1, uIcc_self]
    ext p
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro ((⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr ⟨ξ, hξ, rfl⟩
      · rw [mem_singleton_iff] at ht; subst ht; exact Or.inr ⟨1, h1_mem, by rw [hρSlow_1]⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩)
      · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
      · exact Or.inl (Or.inr ⟨ξ, hξ, rfl⟩)
  obtain ⟨C_J, hCJ_pos, ε_J, hεJ_pos, hJ_bound⟩ := case3_flux_bound hk hp
  set C₀ : ℝ := C_J / (α * k 0)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hgap_ρ₀ : ρ₀ ≠ ρSlow 0 := by
    rw [hslow_eq]; dsimp only; rw [hslow_0]
    rcases hp with h7 | h8
    · rw [mem_regionG7_iff] at h7
      have h1 := h7.2.1
      have hprod0 : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) = J₀ / k 0 := by
        rw [← hslow_0]
        exact upperCritRoot_mul_one_sub ((div_le_iff₀ hk0).mpr (by linarith [hk.le h0_mem]))
      have hid : betaEntryMap k xStar β - ρ₀ =
          (1 - betaEntryMap k xStar β) * (betaEntryMap k xStar β - α) / α := by
        rw [hρ₀_eq]; field_simp [hα₀.ne', hk0.ne'] at hprod0 ⊢; linarith
      have hpos : 0 < (1 - betaEntryMap k xStar β) * (betaEntryMap k xStar β - α) / α :=
        div_pos (mul_pos (by linarith [(betaEntryMap_bounds hk hβ₀ hβc).2]) (sub_pos.mpr h1)) hα₀
      linarith
    · rw [mem_regionG8_iff] at h8
      have h1 := h8.1
      have hprod0 : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) = J₀ / k 0 := by
        rw [← hslow_0]
        exact upperCritRoot_mul_one_sub ((div_le_iff₀ hk0).mpr (by linarith [hk.le h0_mem]))
      have hid : betaEntryMap k xStar β - ρ₀ =
          (1 - betaEntryMap k xStar β) * (betaEntryMap k xStar β - α) / α := by
        rw [hρ₀_eq]; field_simp [hα₀.ne', hk0.ne'] at hprod0 ⊢; linarith
      have hneg : (1 - betaEntryMap k xStar β) * (betaEntryMap k xStar β - α) / α < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
          (by linarith [(betaEntryMap_bounds hk hβ₀ hβc).2]) (sub_neg.mpr h1)) hα₀
      linarith
  have hk_d_cont : ContinuousOn (derivWithin k (Icc 0 1)) (Icc 0 1) :=
    (hk.contDiffOn.derivWithin uniqueDiffOn_Icc_zero_one
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  obtain ⟨Mk₀, hMk₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_d_cont
  set M_k : ℝ := max Mk₀ 0
  have hMk_nn : 0 ≤ M_k := le_max_right _ _
  have hk_lip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |k x - k y| ≤ M_k * |x - y| :=
    lipschitz_of_derivWithin_Icc (hk.contDiffOn.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
      fun x hx ↦ (hMk₀ x hx).trans (le_max_left _ _)
  have hslow_lip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |ρSlow x - ρSlow y| ≤ M_s * |x - y| :=
    lipschitz_of_derivWithin_Icc (hslow_eq ▸ hslow_cd) (hslow_eq ▸ hslow_d)
  let M_s_nn : ℝ≥0 := ⟨M_s, hMs_nn⟩
  have hρSlow_lip : LipschitzOnWith M_s_nn ρSlow (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact hslow_lip x hx y hy
  have hjSlow_bdd : ∃ M_j : ℝ, ∀ ξ ∈ Icc 0 1, |J₀ / k ξ| ≤ M_j :=
    ⟨J₀ / k xStar, fun ξ hξ ↦ by
      rw [abs_of_pos (div_pos hJ₀_pos (hk.pos hξ))]
      exact div_le_div_of_nonneg_left hJ₀_pos.le hkx (hk.le hξ)⟩
  obtain ⟨c, hc_pos, ε_lo, hε_lo_mem, hlower_hd⟩ :=
    riccati_corner_hausdorffDist_ge_mul_eps_log hk_cont (fun _ hx ↦ hk.pos hx)
      (fun _ hx ↦ hk.le hx) hkx hα₀ hβ₀ hCJ_pos.le hC₀_nn
      hjSlow_bdd hρSlow_lip hgap_ρ₀
  have hρ₀_gt : 1 - ρSlow 0 < ρ₀ := by
    rw [hslow_eq]; dsimp only
    rw [hρ₀_eq, hslow_0]
    have hprod0 : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) = J₀ / k 0 := by
      rw [← hslow_0]
      exact upperCritRoot_mul_one_sub ((div_le_iff₀ hk0).mpr (by linarith [hk.le h0_mem]))
    have hid : (1 - J₀ / (α * k 0)) - (1 - betaEntryMap k xStar β) =
        betaEntryMap k xStar β * (α - (1 - betaEntryMap k xStar β)) / α := by
      have hk0_prod : betaEntryMap k xStar β * (1 - betaEntryMap k xStar β) * k 0 = J₀ := by
        have := congrArg (· * k 0) hprod0
        simpa [div_mul_cancel₀ _ hk0.ne'] using this
      field_simp [hα₀.ne', hk0.ne']
      linear_combination hk0_prod
    have hpos : 0 < betaEntryMap k xStar β * (α - (1 - betaEntryMap k xStar β)) / α :=
      div_pos (mul_pos (by linarith [(betaEntryMap_bounds hk hβ₀ hβc).1, canardEntryRho_lt_half hk])
        (sub_pos.mpr hα_lo)) hα₀
    linarith
  obtain ⟨C, hC_pos, ε_up, hε_up_mem, hupper_hd⟩ :=
    riccati_leftLayer_hausdorffDist_le_mul_eps_log (b := 1) subset_rfl zero_lt_one hη_pos hkx
      hMk_nn hMs_nn hCJ_pos.le hC₀_nn hρ₀_gt hk_lip (fun _ hx ↦ hk.le hx)
      (hslow_eq ▸ hslow_cd)
      (fun x hx ↦ hslow_eq ▸ hslow_eq_quad x hx)
      (fun x hx ↦ by rw [hslow_eq]; linarith [(hslow_bds x hx).1])
      (fun x hx ↦ by rw [hslow_eq]; exact (hslow_bds x hx).2)
      (hslow_eq ▸ hslow_d)
  set ε₀ : ℝ := min ε_J (min ε_lo (min ε_up (η ^ 2 * k xStar / (C_J + 1))))
  have hη_sq_pos : 0 < η ^ 2 * k xStar / (C_J + 1) := by positivity
  have hε₀_pos : 0 < ε₀ :=
    lt_min hεJ_pos (lt_min hε_lo_mem.1 (lt_min hε_up_mem.1 hη_sq_pos))
  have hε₀_lt1 : ε₀ < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hε_lo_mem.2
  refine ⟨c, hc_pos, C, hC_pos, ε₀, ⟨hε₀_pos, hε₀_lt1⟩, fun {ε} hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_J : ε < ε_J := hε.2.trans_le (min_le_left _ _)
  have hε_lt_lo : ε < ε_lo := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_up : ε < ε_up :=
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_eta : ε ≤ η ^ 2 * k xStar / (C_J + 1) :=
    hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε_pos
  have hJ_close : |riccatiBVPFlux k α β ε - J₀| ≤ C_J * ε := hJ_bound ⟨hε_pos, hε_lt_J⟩
  have hρ0_close : |riccatiBVPSol k α β ε 0 - ρ₀| ≤ C₀ * ε := by
    have hbc0 : riccatiBVPSol k α β ε 0 = 1 - riccatiBVPFlux k α β ε / (α * k 0) := by
      have h := hbvp.left_bc; field_simp [hα₀.ne', hk0.ne'] at h ⊢; linarith
    rw [hbc0, hρ₀_eq]
    have hsub : 1 - riccatiBVPFlux k α β ε / (α * k 0) - (1 - J₀ / (α * k 0)) =
        -(riccatiBVPFlux k α β ε - J₀) / (α * k 0) := by ring
    rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hα₀ hk0)]
    calc |riccatiBVPFlux k α β ε - J₀| / (α * k 0)
      _ ≤ (C_J * ε) / (α * k 0) := div_le_div_of_nonneg_right hJ_close (mul_pos hα₀ hk0).le
      _ = C₀ * ε := by dsimp [C₀]; ring
  have hmem01 := hbvp.mem_Ioo (fun _ hx ↦ hk.pos hx) hα₀ hβ₀ hε_pos
  have hJk_sub : ∀ x ∈ Icc 0 1, riccatiBVPFlux k α β ε / k x ≤ 1 / 4 - η ^ 2 := by
    intro x hx
    have hkx_ge : k xStar ≤ k x := hk.le hx
    have hkx_pos : 0 < k x := hkx.trans_le hkx_ge
    have hq_pos : 0 < 1 - 4 * J₀ / k xStar := by
      rw [sub_pos, div_lt_one hkx]; linarith
    have hη_sq : η ^ 2 = (1 - 4 * J₀ / k xStar) / 9 := by
      dsimp [η]; rw [div_pow, Real.sq_sqrt hq_pos.le]; norm_num
    have h3 : J₀ / k x ≤ 1 / 4 - 2 * η ^ 2 := hJk_le x hx
    have hJ_err_x : riccatiBVPFlux k α β ε / k x - J₀ / k x ≤ η ^ 2 := by
      have hsub : riccatiBVPFlux k α β ε / k x - J₀ / k x =
          (riccatiBVPFlux k α β ε - J₀) / k x := by ring
      rw [hsub]
      have hdiv : (riccatiBVPFlux k α β ε - J₀) / k x ≤ (C_J * ε) / k xStar :=
        (div_le_div_of_nonneg_right ((le_abs_self _).trans hJ_close) hkx_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hkx hkx_ge)
      have hCJ_bd : C_J * ε ≤ η ^ 2 * k xStar := by
        have h1' : C_J * ε ≤ (C_J + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
        have h2' : (C_J + 1) * ε ≤ (C_J + 1) * (η ^ 2 * k xStar / (C_J + 1)) :=
          mul_le_mul_of_nonneg_left hε_le_eta (by positivity)
        have h3' : (C_J + 1) * (η ^ 2 * k xStar / (C_J + 1)) = η ^ 2 * k xStar := by
          field_simp [(by positivity : 0 < C_J + 1).ne']
        linarith
      calc (riccatiBVPFlux k α β ε - J₀) / k x
        _ ≤ (C_J * ε) / k xStar := hdiv
        _ ≤ (η ^ 2 * k xStar) / k xStar := div_le_div_of_nonneg_right hCJ_bd hkx.le
        _ = η ^ 2 := mul_div_cancel_right₀ _ hkx.ne'
    linarith
  have hlo := hlower_hd ⟨hε_pos, hε_lt_lo⟩ hbvp hJ_close hρ0_close
  have hup := hupper_hd ⟨hε_pos, hε_lt_up⟩ hbvp.contDiffOn
    (fun x hx ↦ ⟨(hmem01 x hx).1.le, (hmem01 x hx).2.le⟩)
    (fun x hx ↦ hbvp.ode_eq hx) hJk_sub hρ0_close hJ_close
  dsimp only
  rw [hΓ_eq]
  refine ⟨hlo, hup, hup.trans ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (1 / ε) := Real.sqrt_pos.mpr (one_div_pos.mpr hε_pos)
  have hlog_sqrt : Real.log (Real.sqrt (1 / ε)) ≤ Real.sqrt (1 / ε) :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have h2 : Real.log (1 / ε) = 2 * Real.log (Real.sqrt (1 / ε)) := by
    have hsq : (1 / ε) = (Real.sqrt (1 / ε)) ^ 2 := (Real.sq_sqrt (one_div_pos.mpr hε_pos).le).symm
    conv_lhs => rw [hsq, Real.log_pow]
    norm_num
  have hsqrt_mul : ε * Real.sqrt (1 / ε) = Real.sqrt ε := by
    have hsq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε_pos.le
    have hinv : Real.sqrt (1 / ε) = (Real.sqrt ε)⁻¹ := by rw [one_div, Real.sqrt_inv]
    calc ε * Real.sqrt (1 / ε)
      _ = (Real.sqrt ε) ^ 2 * (Real.sqrt ε)⁻¹ := by rw [hsq, hinv]
      _ = Real.sqrt ε := by field_simp [(Real.sqrt_pos.mpr hε_pos).ne']
  have heps_log : ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by nlinarith
  calc C * ε * Real.log (1 / ε) = C * (ε * Real.log (1 / ε)) := by ring
    _ ≤ C * (2 * Real.sqrt ε) := mul_le_mul_of_nonneg_left heps_log hC_pos.le
    _ = (2 * C) * Real.sqrt ε := by ring

/-- **Case 1 (`\mathcal{G}_1, \mathcal{G}_2`) persistence and sharp Hausdorff asymptotics**:
for any `(\alpha, \beta) \in \mathcal{G}_1 \cup \mathcal{G}_2`, there exist `0 < c \le C` and
`\varepsilon_0 > 0` such that for every `\varepsilon \in (0, \varepsilon_0)`, the unique
Fokker–Planck BVP solution `(J_\varepsilon, \rho_\varepsilon)` satisfies
`c \varepsilon \log(1/\varepsilon) \le \mathrm{dist}_H(\Gamma_\varepsilon, \Gamma_{\mathrm{sing}})
\le C \varepsilon \log(1/\varepsilon)` (hence `\le 2 C \varepsilon^{1/2}`), obtained by
spatial–density reflection from `case3_upper_branch_persistence`. -/
theorem case1_lower_branch_persistence {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG1 k xStar ∪ regionG2 k xStar) :
    ∃ c > 0, ∃ C > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      let Γ_ε : Set (ℝ × ℝ × ℝ) :=
        { p | ∃ x ∈ Icc 0 1, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
      let Γ_sing : Set (ℝ × ℝ × ℝ) :=
        singularOrbitTrace k (singularFlux k xStar α β)
          (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
          (singularSlowProfile k xStar α β)
      c * ε * Real.log (1 / ε) ≤ Metric.hausdorffDist Γ_ε Γ_sing ∧
        Metric.hausdorffDist Γ_ε Γ_sing ≤ C * ε * Real.log (1 / ε) ∧
        Metric.hausdorffDist Γ_ε Γ_sing ≤ (2 * C) * Real.sqrt ε := by
  have hp_ref : (β, α) ∈ regionG7 (fun x ↦ k (1 - x)) (1 - xStar) ∪
      regionG8 (fun x ↦ k (1 - x)) (1 - xStar) := by
    rcases hp with h1 | h2
    · exact Or.inl (paramRegion_reflect_G1_G2.1 h1)
    · exact Or.inr (paramRegion_reflect_G1_G2.2 h2)
  obtain ⟨c, hc_pos, C, hC_pos, ε₀, hε₀_mem, hbound⟩ :=
    case3_upper_branch_persistence (isBottleneck_reflect hk) hp_ref
  refine ⟨c, hc_pos, C, hC_pos, ε₀, hε₀_mem, fun {ε} hε ↦ ?_⟩
  dsimp only
  rw [hausdorffDist_phaseReflect_bvp_singular hk hε.1 hp]
  exact hbound hε

end Papers.arxiv_2211_16652
