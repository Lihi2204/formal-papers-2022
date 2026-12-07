module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v2), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.EmpiricalPotentials

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Almost Sure and $L^2$ Convergence of Empirical Potentials in $\mathcal{G}^s$

Formalization of Lemma 3.3 (, `\eqref{norm_bound}`,
`sinkhornFINAL.tex:362–408`, `420`, `473`) of `arXiv:2204.09105v2`: deterministic weak-convergence
stability in $\|\cdot\|_s$, almost sure convergence of one-sample and two-sample empirical
normalized optimal potentials in $\mathcal{G}^s$, and dominated $L^2(\mu)$ convergence across all
smoothness orders $s \in \mathbb{N}$ and regularization parameters $\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2204_09105.tendsto_normGs_of_weak_subgaussian`: deterministic $\|\cdot\|_s$
  convergence of normalized optimal potentials along weakly convergent uniformly subgaussian
  sequences.
- `tendsto_normGs_empiricalPotentials_ae`: **Lemma 3.3** — almost sure $\|\cdot\|_s$ convergence
  for one-sample, diagonal
  two-sample $(P_n, Q_n)$, and general two-sample $(P_n, Q_m)$ empirical optimal potentials.
- `Papers.arxiv_2204_09105.tendsto_integral_normGs_empiricalPotentials_sq`: $L^2(\mu)$
  integrability and convergence to zero of $\|f_{n,\varepsilon} - f^*_\varepsilon\|_s^2$ and
  $\|g_{n,m,\varepsilon} - g^*_\varepsilon\|_s^2$.

## Source correspondence

-  & `\eqref{norm_bound}` (`sinkhornFINAL.tex:362–408`, `418–420`, `473`):
  `tendsto_normGs_of_weak_subgaussian`, `tendsto_normGs_empiricalPotentials_ae`,
  `tendsto_integral_normGs_empiricalPotentials_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private lemma ratio_pow_le_four_div_one_add (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t ^ m) / (1 + t ^ (m + 1)) ≤ 4 / (1 + t) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases h1 : t ≤ 1
  · have htm : t ^ m ≤ 1 := pow_le_one₀ ht h1
    have htm1 : 0 ≤ t ^ (m + 1) := pow_nonneg ht (m + 1)
    nlinarith
  · push Not at h1
    have ht_le : t ≤ t ^ (m + 1) := le_self_pow₀ h1.le (Nat.succ_ne_zero m)
    have htm_le : t ^ m ≤ t ^ (m + 1) := pow_le_pow_right₀ h1.le (Nat.le_succ m)
    have hprod : (1 + t ^ m) * (1 + t) = 1 + t + t ^ m + t ^ (m + 1) := by ring
    linarith

private lemma euclidPartialDeriv_sub_smooth {d : ℕ} (α : Fin d → ℕ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) f₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.euclideanPartialDeriv α (f₁ - f₂) x =
      Analysis.euclideanPartialDeriv α f₁ x - Analysis.euclideanPartialDeriv α f₂ x := by
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
    Analysis.euclideanPartialDeriv_def,
    iteratedFDeriv_sub_apply (h₁.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (h₂.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    sub_apply]

private lemma empiricalMeasure_eq_fintype {α : Type*} [MeasurableSpace α] (x : ℕ → α) (n : ℕ) :
    TauCeti.Probability.empiricalMeasure x n =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

private lemma normGs_dilate_le {d : ℕ} (s : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_c : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_mem : u ∈ weightedSpaceGs d s) :
    normGs s (fun x ↦ c * u (a • x)) ≤
      (c * max (max 1 (a ^ 3)) (max 1 (a ^ (s + 1))) * (1 + a ^ s)) * normGs s u := by
  let E := EuclideanSpace ℝ (Fin d)
  let A_dil : ℝ := c * max (max 1 (a ^ 3)) (max 1 (a ^ (s + 1))) * (1 + a ^ s)
  have hu_cls := mem_weightedClassGs_normGs hu_mem
  rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hu_cls
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hder : ∀ (α : Fin d → ℕ) (x : E),
      Analysis.euclideanPartialDeriv α (fun z ↦ c * u (a • z)) x =
        c * a ^ (∑ i, α i) * Analysis.euclideanPartialDeriv α u (a • x) := by
    intro α x
    have hcomp : (fun z ↦ c * u (a • z)) = c • (u ∘ L) := rfl
    rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def, hcomp,
      iteratedFDeriv_const_smul_apply ((hu_c.comp L.contDiff).contDiffAt.of_le
        (WithTop.coe_le_coe.2 le_top)),
      L.iteratedFDeriv_comp_right hu_c x (WithTop.coe_le_coe.2 le_top)]
    simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hden_m : ∀ (m : ℕ) (x : E),
      (1 + ‖a • x‖ ^ m) / (1 + ‖x‖ ^ m) ≤ max 1 (a ^ m) := fun m x ↦ by
    rw [norm_smul, Real.norm_of_nonneg ha.le, mul_pow, div_le_iff₀ (by positivity)]
    rcases le_total (a ^ m) 1 with hle | hge
    · rw [max_eq_left hle, one_mul]; nlinarith [pow_nonneg (norm_nonneg x) m]
    · rw [max_eq_right hge]; nlinarith
  have hbdd_u0 : BddAbove (range fun z : E ↦ |u z| / (1 + ‖z‖ ^ 3)) :=
    ⟨normGs s u, by
      rintro _ ⟨z, rfl⟩
      dsimp only
      exact (div_le_iff₀ (by positivity)).2 (hu_cls.2.1 z)⟩
  have hbdd_uα : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s →
      BddAbove (range fun z : E ↦ |Analysis.euclideanPartialDeriv α u z| / (1 + ‖z‖ ^ (s + 1))) :=
    fun α h1 hs' ↦ ⟨normGs s u, by
      rintro _ ⟨z, rfl⟩
      dsimp only
      exact (div_le_iff₀ (by positivity)).2 (hu_cls.2.2 α h1 hs' z)⟩
  change normGs s _ ≤ A_dil * normGs s u
  rw [normGs_def, normGs_def, ProbabilityTheory.weightedSmoothNorm_def,
    ProbabilityTheory.weightedSmoothNorm_def, mul_add]
  refine add_le_add (ciSup_le fun x ↦ ?_) ?_
  · rw [abs_mul, abs_of_pos hc]
    have h1 : c * |u (a • x)| / (1 + ‖x‖ ^ 3) =
        (c * ((1 + ‖a • x‖ ^ 3) / (1 + ‖x‖ ^ 3))) *
          (|u (a • x)| / (1 + ‖a • x‖ ^ 3)) := by
      field_simp [(by positivity : (0 : ℝ) < 1 + ‖a • x‖ ^ 3).ne']
    rw [h1]
    have hsup_nn : 0 ≤ ⨆ z : E, |u z| / (1 + ‖z‖ ^ 3) :=
      le_ciSup_of_le hbdd_u0 0 (div_nonneg (abs_nonneg _) (by positivity))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hden_m 3 x) hc.le)
      (le_ciSup hbdd_u0 (a • x)) (div_nonneg (abs_nonneg _) (by positivity))
      (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hsup_nn
    dsimp only [A_dil]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha.le s]))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hk' := Finset.mem_Icc.1 hk
    have hα' := (Finset.mem_filter.1 hα).2
    have h1 : 1 ≤ ∑ i, α i := by omega
    have hs' : ∑ i, α i ≤ s := by omega
    refine ciSup_le fun x ↦ ?_
    rw [hder α x, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (pow_pos ha _)]
    have hsplit : c * a ^ (∑ i, α i) * |Analysis.euclideanPartialDeriv α u (a • x)| /
        (1 + ‖x‖ ^ (s + 1)) =
        (c * ((1 + ‖a • x‖ ^ (s + 1)) / (1 + ‖x‖ ^ (s + 1))) * a ^ (∑ i, α i)) *
          (|Analysis.euclideanPartialDeriv α u (a • x)| / (1 + ‖a • x‖ ^ (s + 1))) := by
      field_simp [(by positivity : (0 : ℝ) < 1 + ‖a • x‖ ^ (s + 1)).ne']
    rw [hsplit]
    have ha_pow : a ^ (∑ i, α i) ≤ 1 + a ^ s := by
      rcases le_total a 1 with hle | hge
      · linarith [pow_le_one₀ ha.le hle (n := ∑ i, α i), pow_nonneg ha.le s]
      · linarith [pow_le_pow_right₀ hge hs', pow_nonneg ha.le s]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      ((hden_m (s + 1) x).trans (le_max_right _ _)) hc.le) ha_pow
      (pow_nonneg ha.le _) (by positivity))
      (le_ciSup (hbdd_uα α h1 hs') (a • x))
      (div_nonneg (abs_nonneg _) (by positivity)) (by dsimp only [A_dil]; positivity)

private lemma subgaussian_potential_diff_normGs_tail {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ K_sd : ℝ, 0 < K_sd ∧
      ∀ {τ : ℝ} {P₁ Q₁ P₂ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
        [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂],
      IsEuclideanSubgaussian τ P₁ → IsEuclideanSubgaussian τ Q₁ →
      IsEuclideanSubgaussian τ P₂ → IsEuclideanSubgaussian τ Q₂ →
      ∀ {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin d) → ℝ},
      IsNormalizedOptimalPotentialPair 1 P₁ Q₁ f₁ g₁ →
      IsNormalizedOptimalPotentialPair 1 P₂ Q₂ f₂ g₂ →
        (f₁ - f₂) ∈ weightedSpaceGs d s ∧ (g₁ - g₂) ∈ weightedSpaceGs d s ∧
        normGs s (f₁ - f₂) ≤ K_sd * (1 + τ ^ max 4 (3 * s)) ∧
        normGs s (g₁ - g₂) ≤ K_sd * (1 + τ ^ max 4 (3 * s)) ∧
        (∀ x, |(f₁ - f₂) x| / (1 + ‖x‖ ^ 3) ≤
          K_sd * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) ∧
          |(g₁ - g₂) x| / (1 + ‖x‖ ^ 3) ≤
          K_sd * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖)) ∧
        (∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → ∀ x,
          |Analysis.euclideanPartialDeriv α (f₁ - f₂) x| / (1 + ‖x‖ ^ (s + 1)) ≤
            K_sd * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) ∧
          |Analysis.euclideanPartialDeriv α (g₁ - g₂) x| / (1 + ‖x‖ ^ (s + 1)) ≤
            K_sd * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖)) := by
  obtain ⟨C₀, C_s, hC₀, hC_s, hbds⟩ := global_potential_bounds_subgaussian (d := d) s
  let N_idx : ℝ := ((s + 1) ^ d : ℕ)
  let B_raw : ℝ := 16 * (C₀ + C_s)
  refine ⟨(1 + N_idx) * B_raw, by positivity,
    fun {τ P₁ Q₁ P₂ Q₂} _ _ _ _ hP₁ hQ₁ hP₂ hQ₂ {f₁ g₁ f₂ g₂} hfg₁ hfg₂ ↦ ?_⟩
  have hτ_pos := hP₁.sigma_pos
  obtain ⟨hf₁_c, hg₁_c, h0_1, hder_1⟩ := hbds hP₁ hQ₁ hfg₁
  obtain ⟨hf₂_c, hg₂_c, h0_2, hder_2⟩ := hbds hP₂ hQ₂ hfg₂
  have hτ4 : 1 + τ ^ 4 ≤ 2 * (1 + τ ^ max 4 (3 * s)) := by
    rcases le_total τ 1 with hle1 | hge1
    · linarith [pow_le_one₀ (n := 4) hτ_pos.le hle1, pow_nonneg hτ_pos.le (max 4 (3 * s))]
    · linarith [pow_le_pow_right₀ hge1 (le_max_left 4 (3 * s)),
        pow_nonneg hτ_pos.le (max 4 (3 * s))]
  have hτ3s : 1 + τ ^ (3 * s) ≤ 2 * (1 + τ ^ max 4 (3 * s)) := by
    rcases le_total τ 1 with hle1 | hge1
    · linarith [pow_le_one₀ (n := 3 * s) hτ_pos.le hle1, pow_nonneg hτ_pos.le (max 4 (3 * s))]
    · linarith [pow_le_pow_right₀ hge1 (le_max_right 4 (3 * s)),
        pow_nonneg hτ_pos.le (max 4 (3 * s))]
  have hτ_nn : 0 ≤ 1 + τ ^ (max 4 (3 * s) : ℕ) := by positivity
  have hpt0 : ∀ x, |(f₁ - f₂) x| / (1 + ‖x‖ ^ 3) ≤ B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) ∧
      |(g₁ - g₂) x| / (1 + ‖x‖ ^ 3) ≤ B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) := fun x ↦ by
    have hrat := ratio_pow_le_four_div_one_add 2 (norm_nonneg x)
    have hmul0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ4 hC₀.le) (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
    have hf_s : |(f₁ - f₂) x| ≤ 4 * C₀ * (1 + τ ^ max 4 (3 * s)) * (1 + ‖x‖ ^ 2) := by
      rw [Pi.sub_apply]
      have h := (abs_sub _ _).trans (add_le_add (h0_1 x).1 (h0_2 x).1)
      linarith
    have hg_s' : |(g₁ - g₂) x| ≤ 4 * C₀ * (1 + τ ^ max 4 (3 * s)) * (1 + ‖x‖ ^ 2) := by
      rw [Pi.sub_apply]
      have h := (abs_sub _ _).trans (add_le_add (h0_1 x).2 (h0_2 x).2)
      linarith
    refine ⟨?_, ?_⟩
    · calc |(f₁ - f₂) x| / (1 + ‖x‖ ^ 3)
        _ ≤ (4 * C₀ * (1 + τ ^ max 4 (3 * s))) * ((1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 3)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hf_s (by positivity)
        _ ≤ (4 * C₀ * (1 + τ ^ max 4 (3 * s))) * (4 / (1 + ‖x‖)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) := by
            rw [← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            dsimp only [B_raw]; nlinarith [hτ_nn, hC₀, hC_s]
    · calc |(g₁ - g₂) x| / (1 + ‖x‖ ^ 3)
        _ ≤ (4 * C₀ * (1 + τ ^ max 4 (3 * s))) * ((1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 3)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hg_s' (by positivity)
        _ ≤ (4 * C₀ * (1 + τ ^ max 4 (3 * s))) * (4 / (1 + ‖x‖)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) := by
            rw [← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            dsimp only [B_raw]; nlinarith [hτ_nn, hC₀, hC_s]
  have hptα : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → ∀ x,
      |Analysis.euclideanPartialDeriv α (f₁ - f₂) x| / (1 + ‖x‖ ^ (s + 1)) ≤
        B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) ∧
      |Analysis.euclideanPartialDeriv α (g₁ - g₂) x| / (1 + ‖x‖ ^ (s + 1)) ≤
        B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) := fun α h1 hs' x ↦ by
    have hs_ge1 : 1 ≤ s := h1.trans hs'
    have hrat := ratio_pow_le_four_div_one_add s (norm_nonneg x)
    have hmul_s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ3s hC_s.le) (by positivity : 0 ≤ 1 + ‖x‖ ^ s)
    rw [euclidPartialDeriv_sub_smooth α hf₁_c hf₂_c x,
      euclidPartialDeriv_sub_smooth α hg₁_c hg₂_c x]
    have hf_d := (abs_sub _ _).trans
      (add_le_add (hder_1 hs_ge1 α h1 hs' x).1 (hder_2 hs_ge1 α h1 hs' x).1)
    have hg_d := (abs_sub _ _).trans
      (add_le_add (hder_1 hs_ge1 α h1 hs' x).2 (hder_2 hs_ge1 α h1 hs' x).2)
    have hf_s : |Analysis.euclideanPartialDeriv α f₁ x - Analysis.euclideanPartialDeriv α f₂ x| ≤
        4 * C_s * (1 + τ ^ max 4 (3 * s)) * (1 + ‖x‖ ^ s) := by linarith
    have hg_s : |Analysis.euclideanPartialDeriv α g₁ x - Analysis.euclideanPartialDeriv α g₂ x| ≤
        4 * C_s * (1 + τ ^ max 4 (3 * s)) * (1 + ‖x‖ ^ s) := by linarith
    refine ⟨?_, ?_⟩
    · calc |Analysis.euclideanPartialDeriv α f₁ x - Analysis.euclideanPartialDeriv α f₂ x| /
          (1 + ‖x‖ ^ (s + 1))
        _ ≤ (4 * C_s * (1 + τ ^ max 4 (3 * s))) * ((1 + ‖x‖ ^ s) / (1 + ‖x‖ ^ (s + 1))) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hf_s (by positivity)
        _ ≤ (4 * C_s * (1 + τ ^ max 4 (3 * s))) * (4 / (1 + ‖x‖)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) := by
            rw [← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            dsimp only [B_raw]; nlinarith [hτ_nn, hC₀, hC_s]
    · calc |Analysis.euclideanPartialDeriv α g₁ x - Analysis.euclideanPartialDeriv α g₂ x| /
          (1 + ‖x‖ ^ (s + 1))
        _ ≤ (4 * C_s * (1 + τ ^ max 4 (3 * s))) * ((1 + ‖x‖ ^ s) / (1 + ‖x‖ ^ (s + 1))) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hg_s (by positivity)
        _ ≤ (4 * C_s * (1 + τ ^ max 4 (3 * s))) * (4 / (1 + ‖x‖)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ B_raw * (1 + τ ^ max 4 (3 * s)) / (1 + ‖x‖) := by
            rw [← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            dsimp only [B_raw]; nlinarith [hτ_nn, hC₀, hC_s]
  have h1_le_K : B_raw ≤ (1 + N_idx) * B_raw :=
    le_mul_of_one_le_left (by dsimp only [B_raw]; positivity)
      (by
        dsimp only [N_idx]
        linarith [(Nat.cast_nonneg ((s + 1) ^ d) : (0 : ℝ) ≤ ((s + 1) ^ d : ℕ))])
  have hmem_f : (f₁ - f₂) ∈ weightedClassGs d s (B_raw * (1 + τ ^ max 4 (3 * s))) := by
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
    refine ⟨(hf₁_c.sub hf₂_c).of_le (WithTop.coe_le_coe.2 le_top), fun u ↦ ?_,
      fun α h1 hs' u ↦ ?_⟩
    · refine (div_le_iff₀ (by positivity)).1 ((hpt0 u).1.trans ?_)
      exact div_le_self (by dsimp only [B_raw]; positivity) (by linarith [norm_nonneg u])
    · refine (div_le_iff₀ (by positivity)).1 ((hptα α h1 hs' u).1.trans ?_)
      exact div_le_self (by dsimp only [B_raw]; positivity) (by linarith [norm_nonneg u])
  have hmem_g : (g₁ - g₂) ∈ weightedClassGs d s (B_raw * (1 + τ ^ max 4 (3 * s))) := by
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
    refine ⟨(hg₁_c.sub hg₂_c).of_le (WithTop.coe_le_coe.2 le_top), fun u ↦ ?_,
      fun α h1 hs' u ↦ ?_⟩
    · refine (div_le_iff₀ (by positivity)).1 ((hpt0 u).2.trans ?_)
      exact div_le_self (by dsimp only [B_raw]; positivity) (by linarith [norm_nonneg u])
    · refine (div_le_iff₀ (by positivity)).1 ((hptα α h1 hs' u).2.trans ?_)
      exact div_le_self (by dsimp only [B_raw]; positivity) (by linarith [norm_nonneg u])
  have hnorm_bound : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ x, |h x| / (1 + ‖x‖ ^ 3) ≤ B_raw * (1 + τ ^ max 4 (3 * s))) →
      (∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → ∀ x,
        |Analysis.euclideanPartialDeriv α h x| / (1 + ‖x‖ ^ (s + 1)) ≤
          B_raw * (1 + τ ^ max 4 (3 * s))) →
      normGs s h ≤ (1 + N_idx) * B_raw * (1 + τ ^ max 4 (3 * s)) := by
    intro h hh0 hhα
    let M := B_raw * (1 + τ ^ max 4 (3 * s))
    have hM_nn : 0 ≤ M := by dsimp only [M, B_raw]; positivity
    rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
    have hs0 : (⨆ u, |h u| / (1 + ‖u‖ ^ 3)) ≤ M := ciSup_le hh0
    have hsum_card : (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
        Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℝ)) ≤ N_idx := by
      have hbi : (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
          Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℕ)) ≤
          ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)).card) := by
        rw [← Finset.sum_biUnion]
        · rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ ↦ Finset.filter_subset _ _)
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.2 fun a ha₁ ha₂ ↦
            hne ((Finset.mem_filter.1 ha₁).2.symm.trans (Finset.mem_filter.1 ha₂).2)
      simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hbi
      dsimp only [N_idx]
      exact_mod_cast hbi
    have hsα : (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
        Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
        (⨆ u, |Analysis.euclideanPartialDeriv α h u| / (1 + ‖u‖ ^ (s + 1)))) ≤ N_idx * M := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
            Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℝ) * M :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun α hα ↦ by
            rw [one_mul]
            have hk' := Finset.mem_Icc.1 hk
            have hα' := (Finset.mem_filter.1 hα).2
            exact ciSup_le (hhα α (by omega) (by omega))
        _ = (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
            Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℝ)) * M := by
          simp_rw [← Finset.sum_mul]
        _ ≤ N_idx * M := mul_le_mul_of_nonneg_right hsum_card hM_nn
    linarith [show (1 + N_idx) * B_raw * (1 + τ ^ max 4 (3 * s)) = M + N_idx * M by
      dsimp only [M]; ring]
  refine ⟨mem_iUnion₂.2 ⟨_, by dsimp only [B_raw]; positivity, hmem_f⟩,
    mem_iUnion₂.2 ⟨_, by dsimp only [B_raw]; positivity, hmem_g⟩,
    hnorm_bound (fun x ↦ (hpt0 x).1.trans (div_le_self (by dsimp only [B_raw]; positivity)
      (by linarith [norm_nonneg x])))
      (fun α h1 hs' x ↦ (hptα α h1 hs' x).1.trans (div_le_self
        (by dsimp only [B_raw]; positivity) (by linarith [norm_nonneg x]))),
    hnorm_bound (fun x ↦ (hpt0 x).2.trans (div_le_self (by dsimp only [B_raw]; positivity)
      (by linarith [norm_nonneg x])))
      (fun α h1 hs' x ↦ (hptα α h1 hs' x).2.trans (div_le_self
        (by dsimp only [B_raw]; positivity) (by linarith [norm_nonneg x]))),
    fun x ↦ ⟨(hpt0 x).1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1_le_K (by positivity)) (by positivity)),
      (hpt0 x).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1_le_K (by positivity)) (by positivity))⟩,
    fun α h1 hs' x ↦ ⟨(hptα α h1 hs' x).1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1_le_K (by positivity)) (by positivity)),
      (hptα α h1 hs' x).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1_le_K (by positivity)) (by positivity))⟩⟩

/-- Deterministic convergence in $\|\cdot\|_s$ of normalized optimal potentials along weakly
convergent uniformly $\tau$-subgaussian sequences (`sinkhornFINAL.tex:385–401`). -/
theorem tendsto_normGs_of_weak_subgaussian {d : ℕ} [NeZero d] (s : ℕ)
    {P₀ Q₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μseq νseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ_weak : Tendsto μseq atTop (𝓝 P₀)) (hν_weak : Tendsto νseq atTop (𝓝 Q₀))
    {τ : ℝ} (hP_sub : IsEuclideanSubgaussian τ (P₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hQ_sub : IsEuclideanSubgaussian τ (Q₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hμ_sub : ∀ n, IsEuclideanSubgaussian τ (μseq n : Measure (EuclideanSpace ℝ (Fin d))))
    (hν_sub : ∀ n, IsEuclideanSubgaussian τ (νseq n : Measure (EuclideanSpace ℝ (Fin d))))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsNormalizedOptimalPotentialPair 1 (P₀ : Measure _) (Q₀ : Measure _) f g)
    {u v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huv : ∀ n, IsNormalizedOptimalPotentialPair 1 (μseq n : Measure _) (νseq n : Measure _)
      (u n) (v n)) :
    Tendsto (fun n ↦ normGs s (u n - f)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ normGs s (v n - g)) atTop (𝓝 0) := by
  obtain ⟨K_sd, hK_pos, htail⟩ := subgaussian_potential_diff_normGs_tail (d := d) s
  let N_idx : ℕ := ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)).card)
  let M_tot : ℝ := 1 + (N_idx : ℝ)
  have hM_pos : 0 < M_tot := by dsimp only [M_tot]; positivity
  have hτ_pos := hP_sub.sigma_pos
  obtain ⟨_, _, _, _, hbds0⟩ := global_potential_bounds_subgaussian (d := d) 0
  obtain ⟨hf_c, hg_c, -, -⟩ := hbds0 hP_sub hQ_sub hfg
  have huv_c : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n) ∧ ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n ↦ by
    obtain ⟨h1, h2, -, -⟩ := hbds0 (hμ_sub n) (hν_sub n) (huv n)
    exact ⟨h1, h2⟩
  have hcard_sum : (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
      Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℝ)) ≤ N_idx := by
    have hbi : (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
        Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℕ)) ≤ N_idx := by
      rw [← Finset.sum_biUnion]
      · rw [Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ ↦ Finset.filter_subset _ _)
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.2 fun a ha₁ ha₂ ↦
          hne ((Finset.mem_filter.1 ha₁).2.symm.trans (Finset.mem_filter.1 ha₂).2)
    exact_mod_cast hbi
  have hfg_s := (isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 hfg
  have huv_s : ∀ n, IsNormalizedSchroedingerPair 1 (μseq n : Measure _) (νseq n : Measure _)
      (u n) (v n) := fun n ↦ (isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 (huv n)
  refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · let R : ℝ := 2 * M_tot * K_sd * (1 + τ ^ max 4 (3 * s)) / ε + 1
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    let δ : ℝ := ε / (2 * M_tot)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hunif_0 := tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
      hμ_weak hν_weak hP_sub hQ_sub hμ_sub hν_sub hfg_s huv_s
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) 0 hδ_pos
    have hunif_all : ∀ᶠ n in atTop, ∀ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)),
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          |Analysis.euclideanPartialDeriv α (u n) x -
            Analysis.euclideanPartialDeriv α f x| < δ := by
      rw [Filter.eventually_all_finset]
      intro α _
      exact (tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
        hμ_weak hν_weak hP_sub hQ_sub hμ_sub hν_sub hfg_s huv_s
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) α hδ_pos).mono
        fun n hn x hx ↦ by
          linarith [hn x hx, abs_nonneg (Analysis.euclideanPartialDeriv α (v n) x -
            Analysis.euclideanPartialDeriv α g x)]
    filter_upwards [hunif_0, hunif_all] with n hn0 hnα
    obtain ⟨-, -, -, -, hpt0, hptα⟩ := htail (hμ_sub n) (hν_sub n) hP_sub hQ_sub (huv n) hfg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (normGs_nonneg s _)]
    have hterm_le : (⨆ x, |(u n - f) x| / (1 + ‖x‖ ^ 3)) ≤ ε / (2 * M_tot) := by
      refine ciSup_le fun x ↦ ?_
      by_cases hx : ‖x‖ ≤ R
      · have hx_b : x ∈ Metric.closedBall 0 R := by simpa [Metric.mem_closedBall, dist_zero_right]
        have hlt := hn0 x hx_b
        simp only [Analysis.euclideanPartialDeriv_zero] at hlt
        rw [Pi.sub_apply]
        exact (div_le_self (abs_nonneg _) (by linarith [pow_nonneg (norm_nonneg x) 3])).trans
          (by linarith [abs_nonneg (v n x - g x)])
      · push Not at hx
        refine (hpt0 x).1.trans ?_
        have hR_le : 2 * M_tot * K_sd * (1 + τ ^ max 4 (3 * s)) / ε < 1 + ‖x‖ := by
          dsimp only [R] at hx; linarith
        have hmul := (div_lt_iff₀ hε).1 hR_le
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
    have hα_le : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s →
        (⨆ x, |Analysis.euclideanPartialDeriv α (u n - f) x| / (1 + ‖x‖ ^ (s + 1))) ≤
          ε / (2 * M_tot) := fun α h1 hs' ↦ by
      have hα_pi : α ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1) :=
        Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 <| by
          have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
      refine ciSup_le fun x ↦ ?_
      by_cases hx : ‖x‖ ≤ R
      · have hx_b : x ∈ Metric.closedBall 0 R := by simpa [Metric.mem_closedBall, dist_zero_right]
        have hlt := hnα α hα_pi x hx_b
        rw [euclidPartialDeriv_sub_smooth α (huv_c n).1 hf_c x]
        exact (div_le_self (abs_nonneg _)
          (by linarith [pow_nonneg (norm_nonneg x) (s + 1)])).trans hlt.le
      · push Not at hx
        refine (hptα α h1 hs' x).1.trans ?_
        have hR_le : 2 * M_tot * K_sd * (1 + τ ^ max 4 (3 * s)) / ε < 1 + ‖x‖ := by
          dsimp only [R] at hx; linarith
        have hmul := (div_lt_iff₀ hε).1 hR_le
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
    have hsum_α : (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
        Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
        (⨆ x, |Analysis.euclideanPartialDeriv α (u n - f) x| / (1 + ‖x‖ ^ (s + 1)))) ≤
        (N_idx : ℝ) * (ε / (2 * M_tot)) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
            Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
            (1 : ℝ) * (ε / (2 * M_tot)) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun α hα ↦ by
            rw [one_mul]
            have hk' := Finset.mem_Icc.1 hk
            have hα' := (Finset.mem_filter.1 hα).2
            exact hα_le α (by omega) (by omega)
        _ = (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
            Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℝ)) *
            (ε / (2 * M_tot)) := by simp_rw [← Finset.sum_mul]
        _ ≤ (N_idx : ℝ) * (ε / (2 * M_tot)) :=
          mul_le_mul_of_nonneg_right hcard_sum (by positivity)
    rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
    have hhalf : M_tot * (ε / (2 * M_tot)) = ε / 2 := by field_simp [hM_pos.ne']
    have htot_le : (⨆ x, |(u n - f) x| / (1 + ‖x‖ ^ 3)) +
        (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
          Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
          (⨆ x, |Analysis.euclideanPartialDeriv α (u n - f) x| / (1 + ‖x‖ ^ (s + 1)))) ≤
        ε / 2 := by
      calc _ ≤ ε / (2 * M_tot) + (N_idx : ℝ) * (ε / (2 * M_tot)) := add_le_add hterm_le hsum_α
        _ = M_tot * (ε / (2 * M_tot)) := by dsimp only [M_tot]; ring
        _ = ε / 2 := hhalf
    linarith
  · let R : ℝ := 2 * M_tot * K_sd * (1 + τ ^ max 4 (3 * s)) / ε + 1
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    let δ : ℝ := ε / (2 * M_tot)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hunif_0 := tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
      hμ_weak hν_weak hP_sub hQ_sub hμ_sub hν_sub hfg_s huv_s
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) 0 hδ_pos
    have hunif_all : ∀ᶠ n in atTop, ∀ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)),
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          |Analysis.euclideanPartialDeriv α (v n) x -
            Analysis.euclideanPartialDeriv α g x| < δ := by
      rw [Filter.eventually_all_finset]
      intro α _
      exact (tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
        hμ_weak hν_weak hP_sub hQ_sub hμ_sub hν_sub hfg_s huv_s
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) α hδ_pos).mono
        fun n hn x hx ↦ by
          linarith [hn x hx, abs_nonneg (Analysis.euclideanPartialDeriv α (u n) x -
            Analysis.euclideanPartialDeriv α f x)]
    filter_upwards [hunif_0, hunif_all] with n hn0 hnα
    obtain ⟨-, -, -, -, hpt0, hptα⟩ := htail (hμ_sub n) (hν_sub n) hP_sub hQ_sub (huv n) hfg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (normGs_nonneg s _)]
    have hterm_le : (⨆ x, |(v n - g) x| / (1 + ‖x‖ ^ 3)) ≤ ε / (2 * M_tot) := by
      refine ciSup_le fun x ↦ ?_
      by_cases hx : ‖x‖ ≤ R
      · have hx_b : x ∈ Metric.closedBall 0 R := by simpa [Metric.mem_closedBall, dist_zero_right]
        have hlt := hn0 x hx_b
        simp only [Analysis.euclideanPartialDeriv_zero] at hlt
        rw [Pi.sub_apply]
        exact (div_le_self (abs_nonneg _) (by linarith [pow_nonneg (norm_nonneg x) 3])).trans
          (by linarith [abs_nonneg (u n x - f x)])
      · push Not at hx
        refine (hpt0 x).2.trans ?_
        have hR_le : 2 * M_tot * K_sd * (1 + τ ^ max 4 (3 * s)) / ε < 1 + ‖x‖ := by
          dsimp only [R] at hx; linarith
        have hmul := (div_lt_iff₀ hε).1 hR_le
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
    have hα_le : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s →
        (⨆ x, |Analysis.euclideanPartialDeriv α (v n - g) x| / (1 + ‖x‖ ^ (s + 1))) ≤
          ε / (2 * M_tot) := fun α h1 hs' ↦ by
      have hα_pi : α ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1) :=
        Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 <| by
          have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
      refine ciSup_le fun x ↦ ?_
      by_cases hx : ‖x‖ ≤ R
      · have hx_b : x ∈ Metric.closedBall 0 R := by simpa [Metric.mem_closedBall, dist_zero_right]
        have hlt := hnα α hα_pi x hx_b
        rw [euclidPartialDeriv_sub_smooth α (huv_c n).2 hg_c x]
        exact (div_le_self (abs_nonneg _)
          (by linarith [pow_nonneg (norm_nonneg x) (s + 1)])).trans hlt.le
      · push Not at hx
        refine (hptα α h1 hs' x).2.trans ?_
        have hR_le : 2 * M_tot * K_sd * (1 + τ ^ max 4 (3 * s)) / ε < 1 + ‖x‖ := by
          dsimp only [R] at hx; linarith
        have hmul := (div_lt_iff₀ hε).1 hR_le
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
    have hsum_α : (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
        Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
        (⨆ x, |Analysis.euclideanPartialDeriv α (v n - g) x| / (1 + ‖x‖ ^ (s + 1)))) ≤
        (N_idx : ℝ) * (ε / (2 * M_tot)) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
            Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
            (1 : ℝ) * (ε / (2 * M_tot)) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun α hα ↦ by
            rw [one_mul]
            have hk' := Finset.mem_Icc.1 hk
            have hα' := (Finset.mem_filter.1 hα).2
            exact hα_le α (by omega) (by omega)
        _ = (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
            Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (1 : ℝ)) *
            (ε / (2 * M_tot)) := by simp_rw [← Finset.sum_mul]
        _ ≤ (N_idx : ℝ) * (ε / (2 * M_tot)) :=
          mul_le_mul_of_nonneg_right hcard_sum (by positivity)
    rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
    have hhalf : M_tot * (ε / (2 * M_tot)) = ε / 2 := by field_simp [hM_pos.ne']
    have htot_le : (⨆ x, |(v n - g) x| / (1 + ‖x‖ ^ 3)) +
        (∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
          Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
          (⨆ x, |Analysis.euclideanPartialDeriv α (v n - g) x| / (1 + ‖x‖ ^ (s + 1)))) ≤
        ε / 2 := by
      calc _ ≤ ε / (2 * M_tot) + (N_idx : ℝ) * (ε / (2 * M_tot)) := add_le_add hterm_le hsum_α
        _ = M_tot * (ε / (2 * M_tot)) := by dsimp only [M_tot]; ring
        _ = ε / 2 := hhalf
    linarith

private lemma measurable_normGs_of_joint_continuous {d : ℕ} (s : ℕ) {T : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {F : T → EuclideanSpace ℝ (Fin d) → ℝ} (hF_c : ∀ t, ContDiff ℝ s (F t))
    (h0_c : Continuous (fun p : T × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2))
    (hα_c : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s →
      Continuous (fun p : T × EuclideanSpace ℝ (Fin d) ↦
        Analysis.euclideanPartialDeriv α (F p.1) p.2)) :
    Measurable (fun t : T ↦ normGs s (F t)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨D_E, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (univ : Set E)
  obtain ⟨seqE, hseqE⟩ := hD_cnt.exists_eq_range (hD_dense.nonempty_iff.2 ⟨0, mem_univ 0⟩)
  let z : ℕ → E := fun k ↦ (seqE k).1
  have hsup_eq : ∀ {G : E → ℝ}, Continuous G → (∀ u, 0 ≤ G u) →
      (⨆ u : E, G u) = ⨆ k : ℕ, G (z k) := by
    intro G hG _
    by_cases hbdd : BddAbove (range G)
    · have hbdd_z : BddAbove (range fun k : ℕ ↦ G (z k)) :=
        hbdd.mono (by rintro _ ⟨k, rfl⟩; exact ⟨z k, rfl⟩)
      refine le_antisymm ?_ (ciSup_le fun k ↦ le_ciSup hbdd (z k))
      refine ciSup_le fun u ↦ ?_
      obtain ⟨v_seq, hv_mem, hv_t⟩ := mem_closure_iff_seq_limit.1 (hD_dense ⟨u, mem_univ u⟩)
      refine le_of_tendsto (hG.continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp hv_t)) (Eventually.of_forall fun m ↦ ?_)
      rcases (hseqE ▸ hv_mem m : v_seq m ∈ range seqE) with ⟨k, hk⟩
      have hzk : (v_seq m).1 = z k := congr_arg Subtype.val hk.symm
      dsimp only [Function.comp_apply]
      rw [hzk]; exact le_ciSup hbdd_z k
    · have hnot_z : ¬ BddAbove (range fun k : ℕ ↦ G (z k)) := by
        rintro ⟨B, hB⟩
        refine hbdd ⟨B, ?_⟩
        rintro _ ⟨u, rfl⟩
        obtain ⟨v_seq, hv_mem, hv_t⟩ := mem_closure_iff_seq_limit.1 (hD_dense ⟨u, mem_univ u⟩)
        refine le_of_tendsto (hG.continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hv_t)) (Eventually.of_forall fun m ↦ ?_)
        rcases (hseqE ▸ hv_mem m : v_seq m ∈ range seqE) with ⟨k, hk⟩
        have hzk : (v_seq m).1 = z k := congr_arg Subtype.val hk.symm
        dsimp only [Function.comp_apply]
        rw [hzk]; exact hB ⟨k, rfl⟩
      rw [Real.iSup_of_not_bddAbove hbdd, Real.iSup_of_not_bddAbove hnot_z]
  have heq : (fun t : T ↦ normGs s (F t)) = fun t ↦
      (⨆ k : ℕ, |F t (z k)| / (1 + ‖z k‖ ^ 3)) +
      ∑ m ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)).filter
        (fun α : Fin d → ℕ ↦ ∑ i, α i = m),
        (⨆ k : ℕ, |Analysis.euclideanPartialDeriv α (F t) (z k)| / (1 + ‖z k‖ ^ (s + 1))) := by
    ext t
    rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
    congr 1
    · exact hsup_eq (((hF_c t).continuous.abs).div (by fun_prop) (fun _ ↦ by positivity))
        (fun _ ↦ div_nonneg (abs_nonneg _) (by positivity))
    · refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun α hα ↦ ?_
      have hm' := Finset.mem_Icc.1 hm
      have hα' := (Finset.mem_filter.1 hα).2
      have hc_der : Continuous (Analysis.euclideanPartialDeriv α (F t)) :=
        (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          ((hF_c t).of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i ≤ s)))).continuous
      exact hsup_eq ((hc_der.abs).div (by fun_prop) (fun _ ↦ by positivity))
        (fun _ ↦ div_nonneg (abs_nonneg _) (by positivity))
  rw [heq]
  refine (Measurable.iSup fun k ↦ ?_).add
    (Finset.measurable_sum _ fun m hm ↦ Finset.measurable_sum _ fun α hα ↦
      Measurable.iSup fun k ↦ ?_)
  · exact ((h0_c.comp (continuous_id.prodMk continuous_const)).abs.div_const _).measurable
  · have hm' := Finset.mem_Icc.1 hm
    have hα' := (Finset.mem_filter.1 hα).2
    exact (((hα_c α (by omega) (by omega)).comp
      (continuous_id.prodMk continuous_const)).abs.div_const _).measurable

/-- **Lemma 3.3** (, `sinkhornFINAL.tex:362–365`): for
$\sigma^2$-subgaussian marginals $P, Q \in \mathcal{P}(\mathbb{R}^d)$ and empirical measures
$P_n, Q_m$, the normalized optimal potentials converge in $\|\cdot\|_s$ almost surely in both the
one-sample and two-sample regimes (including $(P_n, Q_n)$) for any $\varepsilon > 0$. -/
theorem tendsto_normGs_empiricalPotentials_ae {d : ℕ} [NeZero d] (s : ℕ) {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ) :
    ∀ᵐ ω ∂μ,
      let Pn : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _);
      let Qm : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _);
      let f_pop := normalizedPotentialLeft ε P Q;
      let g_pop := normalizedPotentialRight ε P Q;
      Tendsto (fun n ↦ normGs s (normalizedPotentialLeft ε (Pn n) Q - f_pop)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ normGs s (normalizedPotentialRight ε (Pn n) Q - g_pop)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ normGs s (normalizedPotentialLeft ε (Pn n) (Qm n) - f_pop)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ normGs s (normalizedPotentialRight ε (Pn n) (Qm n) - g_pop)) atTop (𝓝 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ min n m →
        normGs s (normalizedPotentialLeft ε (Pn n) (Qm m) - f_pop) < δ ∧
        normGs s (normalizedPotentialRight ε (Pn n) (Qm m) - g_pop) < δ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have ha_pos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hε_pos)
  let A_dil : ℝ := (ε : ℝ) * max (max 1 (a ^ 3)) (max 1 (a ^ (s + 1))) * (1 + a ^ s)
  let X' : ℕ → Ω₀ → E := fun i ω ↦ a • X i ω
  let Y' : ℕ → Ω₀ → E := fun j ω ↦ a • Y j ω
  have hP' := isEuclideanSubgaussian_rescaledMeasure hε hP
  have hQ' := isEuclideanSubgaussian_rescaledMeasure hε hQ
  have hX'_m : ∀ i, Measurable (X' i) :=
    fun i ↦ (continuous_const_smul a).measurable.comp (hX_meas i)
  have hY'_m : ∀ j, Measurable (Y' j) :=
    fun j ↦ (continuous_const_smul a).measurable.comp (hY_meas j)
  have hX'_ind : iIndepFun X' μ :=
    hX_indep.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hY'_ind : iIndepFun Y' μ :=
    hY_indep.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hX'_law : ∀ i, HasLaw (X' i) (rescaledMeasure ε P) μ := fun i ↦
    ⟨(hX'_m i).aemeasurable, by
      rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ X i) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hX_meas i), (hX_law i).map_eq]⟩
  have hY'_law : ∀ j, HasLaw (Y' j) (rescaledMeasure ε Q) μ := fun j ↦
    ⟨(hY'_m j).aemeasurable, by
      rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ Y j) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hY_meas j), (hY_law j).map_eq]⟩
  obtain ⟨σX, _, _, hσX_ae, -⟩ :=
    exists_empiricalEuclideanSubgaussian_proxy hP' hX'_m hX'_ind hX'_law
  obtain ⟨σY, _, _, hσY_ae, -⟩ :=
    exists_empiricalEuclideanSubgaussian_proxy hQ' hY'_m hY'_ind hY'_law
  have hX'_id : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i ↦ (hX'_law i).identDistrib (hX'_law 0)
  have hY'_id : ∀ j, IdentDistrib (Y' j) (Y' 0) μ μ := fun j ↦ (hY'_law j).identDistrib (hY'_law 0)
  have hX'_w := (TauCeti.Probability.ConditionallyIIDWith.of_iIndepFun_identDistrib
    hX'_ind hX'_id).tendsto_empiricalMeasure_ae
  have hY'_w := (TauCeti.Probability.ConditionallyIIDWith.of_iIndepFun_identDistrib
    hY'_ind hY'_id).tendsto_empiricalMeasure_ae
  have hP'_pm : (⟨μ.map (X' 0), (hX'_law 0).map_eq ▸ inferInstance⟩ : ProbabilityMeasure E) =
      ⟨rescaledMeasure ε P, inferInstance⟩ := Subtype.ext (hX'_law 0).map_eq
  have hQ'_pm : (⟨μ.map (Y' 0), (hY'_law 0).map_eq ▸ inferInstance⟩ : ProbabilityMeasure E) =
      ⟨rescaledMeasure ε Q, inferInstance⟩ := Subtype.ext (hY'_law 0).map_eq
  obtain ⟨_, _, htail⟩ := subgaussian_potential_diff_normGs_tail (d := d) s
  filter_upwards [hσX_ae, hσY_ae, hX'_w, hY'_w] with ω ⟨hP'_X, hPn'_X⟩ ⟨hQ'_Y, hQm'_Y⟩ hXw hYw
  rw [hP'_pm] at hXw; rw [hQ'_pm] at hYw
  let τ := max (σX ω) (σY ω)
  have hP'_τ : IsEuclideanSubgaussian τ (rescaledMeasure ε P) := hP'_X.mono (le_max_left _ _)
  have hQ'_τ : IsEuclideanSubgaussian τ (rescaledMeasure ε Q) := hQ'_Y.mono (le_max_right _ _)
  have hPn'_τ : ∀ n, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) :=
    fun n ↦ (hPn'_X n).mono (le_max_left _ _)
  have hQm'_τ : ∀ m, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) :=
    fun m ↦ (hQm'_Y m).mono (le_max_right _ _)
  have hresc_Pn : ∀ n, rescaledMeasure ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) =
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := fun n ↦ by
    rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    exact rescaledMeasure_empiricalMeasureOfFintype ε (fun i : Fin (n + 1) ↦ X i ω)
  have hresc_Qm : ∀ m, rescaledMeasure ε
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) =
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) := fun m ↦ by
    rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    exact rescaledMeasure_empiricalMeasureOfFintype ε (fun j : Fin (m + 1) ↦ Y j ω)
  obtain ⟨hf_pop_c, hg_pop_c, hfg_pop'⟩ := normalizedPotentialPair_spec one_ne_zero hP'_τ hQ'_τ
  obtain ⟨h1_f, h1_g⟩ := tendsto_normGs_of_weak_subgaussian s
    (P₀ := ⟨rescaledMeasure ε P, inferInstance⟩) (Q₀ := ⟨rescaledMeasure ε Q, inferInstance⟩)
    (νseq := fun _ ↦ ⟨rescaledMeasure ε Q, inferInstance⟩)
    hXw tendsto_const_nhds hP'_τ hQ'_τ hPn'_τ (fun _ ↦ hQ'_τ) hfg_pop'
    (fun n ↦ (normalizedPotentialPair_spec one_ne_zero (hPn'_τ n) hQ'_τ).2.2)
  obtain ⟨hdiag_f, hdiag_g⟩ := tendsto_normGs_of_weak_subgaussian s
    (P₀ := ⟨rescaledMeasure ε P, inferInstance⟩) (Q₀ := ⟨rescaledMeasure ε Q, inferInstance⟩)
    hXw hYw hP'_τ hQ'_τ hPn'_τ hQm'_τ hfg_pop'
    (fun n ↦ (normalizedPotentialPair_spec one_ne_zero (hPn'_τ n) (hQm'_τ n)).2.2)
  have hunscale : ∀ {M : Measure E} [IsProbabilityMeasure M],
      IsEuclideanSubgaussian τ (rescaledMeasure ε M) → IsEuclideanSubgaussian (a⁻¹ * τ) M :=
    fun {M} _ hM ↦ by
      have h := hM.map_smul (inv_pos.2 ha_pos)
      rw [rescaledMeasure_def, Measure.map_map (continuous_const_smul a⁻¹).measurable
        (continuous_const_smul a).measurable] at h
      have hid : ((fun x : E ↦ a⁻¹ • x) ∘ fun x : E ↦ a • x) = id := by
        ext x; simp [smul_smul, inv_mul_cancel₀ ha_pos.ne']
      rwa [hid, Measure.map_id] at h
  have hle_scale : ∀ (P₁ Q₁ : Measure E) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁],
      IsEuclideanSubgaussian τ (rescaledMeasure ε P₁) →
      IsEuclideanSubgaussian τ (rescaledMeasure ε Q₁) →
      normGs s (normalizedPotentialLeft ε P₁ Q₁ - normalizedPotentialLeft ε P Q) ≤
        A_dil * normGs s
          (normalizedPotentialLeft 1 (rescaledMeasure ε P₁) (rescaledMeasure ε Q₁) -
           normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)) ∧
      normGs s (normalizedPotentialRight ε P₁ Q₁ - normalizedPotentialRight ε P Q) ≤
        A_dil * normGs s
          (normalizedPotentialRight 1 (rescaledMeasure ε P₁) (rescaledMeasure ε Q₁) -
           normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)) := by
    intro P₁ Q₁ _ _ hP₁' hQ₁'
    obtain ⟨hf1_eq, hg1_eq⟩ := normalizedPotential_rescaled_eq hε (hunscale hP₁') (hunscale hQ₁')
    obtain ⟨hf0_eq, hg0_eq⟩ := normalizedPotential_rescaled_eq hε (hunscale hP'_τ) (hunscale hQ'_τ)
    obtain ⟨hu1_c, hv1_c, huv1⟩ := normalizedPotentialPair_spec one_ne_zero hP₁' hQ₁'
    obtain ⟨hu_mem, hv_mem, -⟩ := htail hP₁' hQ₁' hP'_τ hQ'_τ huv1 hfg_pop'
    have hdiff_f : normalizedPotentialLeft ε P₁ Q₁ - normalizedPotentialLeft ε P Q =
        fun x ↦ (ε : ℝ) *
          (normalizedPotentialLeft 1 (rescaledMeasure ε P₁) (rescaledMeasure ε Q₁) -
           normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)) (a • x) := by
      ext x; rw [Pi.sub_apply, hf1_eq, hf0_eq, Pi.sub_apply]; ring
    have hdiff_g : normalizedPotentialRight ε P₁ Q₁ - normalizedPotentialRight ε P Q =
        fun x ↦ (ε : ℝ) *
          (normalizedPotentialRight 1 (rescaledMeasure ε P₁) (rescaledMeasure ε Q₁) -
           normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)) (a • x) := by
      ext x; rw [Pi.sub_apply, hg1_eq, hg0_eq, Pi.sub_apply]; ring
    rw [hdiff_f, hdiff_g]
    exact ⟨normGs_dilate_le s hε_pos ha_pos (hu1_c.sub hf_pop_c) hu_mem,
      normGs_dilate_le s hε_pos ha_pos (hv1_c.sub hg_pop_c) hv_mem⟩
  have hsqz : ∀ {u v : ℕ → ℝ}, Tendsto v atTop (𝓝 0) → (∀ n, 0 ≤ u n) →
      (∀ n, u n ≤ v n) → Tendsto u atTop (𝓝 0) :=
    fun hv hu huv ↦ Metric.tendsto_nhds.2 fun δ hδ ↦
      (Metric.tendsto_nhds.1 hv δ hδ).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
        rw [Real.dist_eq, sub_zero] at hn
        exact (huv n).trans_lt ((le_abs_self _).trans_lt hn)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hsqz (by simpa only [mul_zero] using h1_f.const_mul A_dil)
      (fun _ ↦ normGs_nonneg s _)
      (fun n ↦ by
        have h := (hle_scale
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q
          (by rw [hresc_Pn]; exact hPn'_τ n) hQ'_τ).1
        rwa [hresc_Pn] at h)
  · exact hsqz (by simpa only [mul_zero] using h1_g.const_mul A_dil)
      (fun _ ↦ normGs_nonneg s _)
      (fun n ↦ by
        have h := (hle_scale
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q
          (by rw [hresc_Pn]; exact hPn'_τ n) hQ'_τ).2
        rwa [hresc_Pn] at h)
  · exact hsqz (by simpa only [mul_zero] using hdiag_f.const_mul A_dil)
      (fun _ ↦ normGs_nonneg s _)
      (fun n ↦ by
        have h := (hle_scale
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) n : Measure E)
          (by rw [hresc_Pn]; exact hPn'_τ n)
          (by rw [hresc_Qm]; exact hQm'_τ n)).1
        rwa [hresc_Pn, hresc_Qm] at h)
  · exact hsqz (by simpa only [mul_zero] using hdiag_g.const_mul A_dil)
      (fun _ ↦ normGs_nonneg s _)
      (fun n ↦ by
        have h := (hle_scale
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) n : Measure E)
          (by rw [hresc_Pn]; exact hPn'_τ n)
          (by rw [hresc_Qm]; exact hQm'_τ n)).2
        rwa [hresc_Pn, hresc_Qm] at h)
  · intro δ hδ
    by_contra hnot; push Not at hnot
    choose n_seq m_seq hmin_ge hfail using hnot
    have hn_t : Tendsto n_seq atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hmin_ge k).trans (min_le_left _ _)) tendsto_id
    have hm_t : Tendsto m_seq atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hmin_ge k).trans (min_le_right _ _)) tendsto_id
    obtain ⟨hf_sub, hg_sub⟩ := tendsto_normGs_of_weak_subgaussian s
      (P₀ := ⟨rescaledMeasure ε P, inferInstance⟩) (Q₀ := ⟨rescaledMeasure ε Q, inferInstance⟩)
      (hXw.comp hn_t) (hYw.comp hm_t) hP'_τ hQ'_τ
      (fun k ↦ hPn'_τ (n_seq k)) (fun k ↦ hQm'_τ (m_seq k)) hfg_pop'
      (fun k ↦ (normalizedPotentialPair_spec one_ne_zero
        (hPn'_τ (n_seq k)) (hQm'_τ (m_seq k))).2.2)
    have hf_lim : Tendsto (fun k ↦ A_dil * normGs s
        (normalizedPotentialLeft 1
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) (n_seq k) : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) (m_seq k) : Measure E) -
         normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)))
        atTop (𝓝 0) := by simpa only [mul_zero] using hf_sub.const_mul A_dil
    have hg_lim : Tendsto (fun k ↦ A_dil * normGs s
        (normalizedPotentialRight 1
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) (n_seq k) : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) (m_seq k) : Measure E) -
         normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)))
        atTop (𝓝 0) := by simpa only [mul_zero] using hg_sub.const_mul A_dil
    obtain ⟨k, hkf, hkg⟩ :=
      ((Metric.tendsto_nhds.1 hf_lim δ hδ).and (Metric.tendsto_nhds.1 hg_lim δ hδ)).exists
    rw [Real.dist_eq, sub_zero] at hkf hkg
    obtain ⟨hle1, hle2⟩ := hle_scale
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n_seq k) : Measure E)
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m_seq k) : Measure E)
      (by rw [hresc_Pn]; exact hPn'_τ (n_seq k))
      (by rw [hresc_Qm]; exact hQm'_τ (m_seq k))
    rw [hresc_Pn, hresc_Qm] at hle1 hle2
    have hlt1 := hle1.trans_lt ((le_abs_self _).trans_lt hkf)
    have hlt2 := hle2.trans_lt ((le_abs_self _).trans_lt hkg)
    linarith [hfail k hlt1]

/-- Mean-squared $L^2(\mu)$ convergence $\mathbb{E}[\|f_{n,\varepsilon} - f^*_\varepsilon\|_s^2]
\to 0$ and $\mathbb{E}[\|g_{n,m,\varepsilon} - g^*_\varepsilon\|_s^2] \to 0$
(`sinkhornFINAL.tex:403–420`, `473`). -/
theorem tendsto_integral_normGs_empiricalPotentials_sq {d : ℕ} [NeZero d] (s : ℕ)
    {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _);
    let Qm : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _);
    let f_pop := normalizedPotentialLeft ε P Q;
    let g_pop := normalizedPotentialRight ε P Q;
    (∀ n, Integrable (fun ω ↦ (normGs s (normalizedPotentialLeft ε (Pn ω n) Q - f_pop)) ^ 2) μ ∧
          Integrable (fun ω ↦ (normGs s (normalizedPotentialRight ε (Pn ω n) Q - g_pop)) ^ 2) μ) ∧
    (∀ n m, Integrable
          (fun ω ↦ (normGs s (normalizedPotentialLeft ε (Pn ω n) (Qm ω m) - f_pop)) ^ 2) μ ∧
        Integrable
          (fun ω ↦ (normGs s (normalizedPotentialRight ε (Pn ω n) (Qm ω m) - g_pop)) ^ 2) μ) ∧
    Tendsto (fun n ↦ ∫ ω, (normGs s (normalizedPotentialLeft ε (Pn ω n) Q - f_pop)) ^ 2 ∂μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ ω, (normGs s (normalizedPotentialRight ε (Pn ω n) Q - g_pop)) ^ 2 ∂μ)
      atTop (𝓝 0) ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ min n m →
      ∫ ω, (normGs s (normalizedPotentialLeft ε (Pn ω n) (Qm ω m) - f_pop)) ^ 2 ∂μ < δ ∧
      ∫ ω, (normGs s (normalizedPotentialRight ε (Pn ω n) (Qm ω m) - g_pop)) ^ 2 ∂μ < δ := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have ha_pos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hε_pos)
  let A_dil : ℝ := (ε : ℝ) * max (max 1 (a ^ 3)) (max 1 (a ^ (s + 1))) * (1 + a ^ s)
  have hA_dil_pos : 0 < A_dil := by dsimp only [A_dil]; positivity
  obtain ⟨hf_pop_c, hg_pop_c, -⟩ := normalizedPotentialPair_spec hε hP hQ
  have hm_1f : ∀ n : ℕ, Measurable (fun ω ↦
      normGs s (normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
        normalizedPotentialLeft ε P Q)) := fun n ↦ by
    let F : (Fin (n + 1) → E) → E → ℝ := fun w ↦
      normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q -
        normalizedPotentialLeft ε P Q
    have hmF : Measurable (fun w : Fin (n + 1) → E ↦ normGs s (F w)) := by
      refine measurable_normGs_of_joint_continuous s
        (fun w ↦ ((normalizedPotentialPair_spec hε
          (isEuclideanSubgaussian_empiricalMeasureOfFintype w) hQ).1.sub hf_pop_c).of_le
          (WithTop.coe_le_coe.2 le_top)) ?_ (fun α _ _ ↦ ?_)
      · obtain ⟨hc0, -⟩ := continuous_partialDeriv_empiricalPotential_oneSample
          (κ := Fin (n + 1)) hε hQ 0
        simp only [Analysis.euclideanPartialDeriv_zero] at hc0
        exact hc0.sub (hf_pop_c.continuous.comp continuous_snd)
      · obtain ⟨hcα, -⟩ := continuous_partialDeriv_empiricalPotential_oneSample
          (κ := Fin (n + 1)) hε hQ α
        have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 1) α
          (hf_pop_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
        have heq : (fun p : (Fin (n + 1) → E) × E ↦ Analysis.euclideanPartialDeriv α (F p.1) p.2) =
            fun p ↦ Analysis.euclideanPartialDeriv α
              (normalizedPotentialLeft ε
                (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure E) Q) p.2 -
              Analysis.euclideanPartialDeriv α (normalizedPotentialLeft ε P Q) p.2 :=
          funext fun p ↦ euclidPartialDeriv_sub_smooth α
            (normalizedPotentialPair_spec hε
              (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ).1 hf_pop_c p.2
        rw [heq]; exact hcα.sub (hpop_α.comp continuous_snd)
    have hcomp_eq : (fun ω ↦ normGs s (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
          normalizedPotentialLeft ε P Q)) =
        (fun w ↦ normGs s (F w)) ∘ (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
      funext fun ω ↦ by dsimp only [Function.comp_apply, F]; rw [empiricalMeasure_eq_fintype]
    rw [hcomp_eq]
    exact hmF.comp (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_meas i)
  have hm_1g : ∀ n : ℕ, Measurable (fun ω ↦
      normGs s (normalizedPotentialRight ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
        normalizedPotentialRight ε P Q)) := fun n ↦ by
    let G : (Fin (n + 1) → E) → E → ℝ := fun w ↦
      normalizedPotentialRight ε (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q -
        normalizedPotentialRight ε P Q
    have hmG : Measurable (fun w : Fin (n + 1) → E ↦ normGs s (G w)) := by
      refine measurable_normGs_of_joint_continuous s
        (fun w ↦ ((normalizedPotentialPair_spec hε
          (isEuclideanSubgaussian_empiricalMeasureOfFintype w) hQ).2.1.sub hg_pop_c).of_le
          (WithTop.coe_le_coe.2 le_top)) ?_ (fun α _ _ ↦ ?_)
      · obtain ⟨-, hc0⟩ := continuous_partialDeriv_empiricalPotential_oneSample
          (κ := Fin (n + 1)) hε hQ 0
        simp only [Analysis.euclideanPartialDeriv_zero] at hc0
        exact hc0.sub (hg_pop_c.continuous.comp continuous_snd)
      · obtain ⟨-, hcα⟩ := continuous_partialDeriv_empiricalPotential_oneSample
          (κ := Fin (n + 1)) hε hQ α
        have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 1) α
          (hg_pop_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
        have heq : (fun p : (Fin (n + 1) → E) × E ↦ Analysis.euclideanPartialDeriv α (G p.1) p.2) =
            fun p ↦ Analysis.euclideanPartialDeriv α
              (normalizedPotentialRight ε
                (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure E) Q) p.2 -
              Analysis.euclideanPartialDeriv α (normalizedPotentialRight ε P Q) p.2 :=
          funext fun p ↦ euclidPartialDeriv_sub_smooth α
            (normalizedPotentialPair_spec hε
              (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ).2.1 hg_pop_c p.2
        rw [heq]; exact hcα.sub (hpop_α.comp continuous_snd)
    have hcomp_eq : (fun ω ↦ normGs s (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
          normalizedPotentialRight ε P Q)) =
        (fun w ↦ normGs s (G w)) ∘ (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
      funext fun ω ↦ by dsimp only [Function.comp_apply, G]; rw [empiricalMeasure_eq_fintype]
    rw [hcomp_eq]
    exact hmG.comp (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_meas i)
  have hm_2 : ∀ n m : ℕ,
      Measurable (fun ω ↦ normGs s (normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        normalizedPotentialLeft ε P Q)) ∧
      Measurable (fun ω ↦ normGs s (normalizedPotentialRight ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        normalizedPotentialRight ε P Q)) := fun n m ↦ by
    have hm_pair : Measurable (fun ω ↦
        ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω))) :=
      (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_meas i).prodMk
        (Measurable.of_eval fun j : Fin (m + 1) ↦ Y j |> fun _ ↦ hY_meas j)
    let F2 : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) → E → ℝ := fun uv ↦
      normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E) -
        normalizedPotentialLeft ε P Q
    let G2 : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) → E → ℝ := fun uv ↦
      normalizedPotentialRight ε
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E) -
        normalizedPotentialRight ε P Q
    have hmF2 : Measurable (fun uv : (Fin (n + 1) → E) × (Fin (m + 1) → E) ↦ normGs s (F2 uv)) := by
      refine measurable_normGs_of_joint_continuous s
        (fun uv ↦ ((normalizedPotentialPair_spec hε
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.1)
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.2)).1.sub hf_pop_c).of_le
          (WithTop.coe_le_coe.2 le_top)) ?_ (fun α _ _ ↦ ?_)
      · obtain ⟨hc0, -⟩ := continuous_partialDeriv_empiricalPotential_twoSample (d := d)
          (κ := Fin (n + 1)) (ι := Fin (m + 1)) hε 0
        simp only [Analysis.euclideanPartialDeriv_zero] at hc0
        exact hc0.sub (hf_pop_c.continuous.comp continuous_snd)
      · obtain ⟨hcα, -⟩ := continuous_partialDeriv_empiricalPotential_twoSample (d := d)
          (κ := Fin (n + 1)) (ι := Fin (m + 1)) hε α
        have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 1) α
          (hf_pop_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
        have heq : (fun p : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) × E ↦
            Analysis.euclideanPartialDeriv α (F2 p.1) p.2) =
            fun p ↦ Analysis.euclideanPartialDeriv α
              (normalizedPotentialLeft ε
                (TauCeti.Probability.empiricalMeasureOfFintype p.1.1 : Measure E)
                (TauCeti.Probability.empiricalMeasureOfFintype p.1.2 : Measure E)) p.2 -
              Analysis.euclideanPartialDeriv α (normalizedPotentialLeft ε P Q) p.2 :=
          funext fun p ↦ euclidPartialDeriv_sub_smooth α
            (normalizedPotentialPair_spec hε
              (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
              (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)).1 hf_pop_c p.2
        rw [heq]; exact hcα.sub (hpop_α.comp continuous_snd)
    have hmG2 : Measurable (fun uv : (Fin (n + 1) → E) × (Fin (m + 1) → E) ↦ normGs s (G2 uv)) := by
      refine measurable_normGs_of_joint_continuous s
        (fun uv ↦ ((normalizedPotentialPair_spec hε
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.1)
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.2)).2.1.sub hg_pop_c).of_le
          (WithTop.coe_le_coe.2 le_top)) ?_ (fun α _ _ ↦ ?_)
      · obtain ⟨-, hc0⟩ := continuous_partialDeriv_empiricalPotential_twoSample (d := d)
          (κ := Fin (n + 1)) (ι := Fin (m + 1)) hε 0
        simp only [Analysis.euclideanPartialDeriv_zero] at hc0
        exact hc0.sub (hg_pop_c.continuous.comp continuous_snd)
      · obtain ⟨-, hcα⟩ := continuous_partialDeriv_empiricalPotential_twoSample (d := d)
          (κ := Fin (n + 1)) (ι := Fin (m + 1)) hε α
        have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 1) α
          (hg_pop_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
        have heq : (fun p : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) × E ↦
            Analysis.euclideanPartialDeriv α (G2 p.1) p.2) =
            fun p ↦ Analysis.euclideanPartialDeriv α
              (normalizedPotentialRight ε
                (TauCeti.Probability.empiricalMeasureOfFintype p.1.1 : Measure E)
                (TauCeti.Probability.empiricalMeasureOfFintype p.1.2 : Measure E)) p.2 -
              Analysis.euclideanPartialDeriv α (normalizedPotentialRight ε P Q) p.2 :=
          funext fun p ↦ euclidPartialDeriv_sub_smooth α
            (normalizedPotentialPair_spec hε
              (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
              (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)).2.1 hg_pop_c p.2
        rw [heq]; exact hcα.sub (hpop_α.comp continuous_snd)
    have heqF : (fun ω ↦ normGs s (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
          normalizedPotentialLeft ε P Q)) =
        (fun uv ↦ normGs s (F2 uv)) ∘
          (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω))) :=
      funext fun ω ↦ by
        dsimp only [Function.comp_apply, F2]
        rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    have heqG : (fun ω ↦ normGs s (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
          normalizedPotentialRight ε P Q)) =
        (fun uv ↦ normGs s (G2 uv)) ∘
          (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω))) :=
      funext fun ω ↦ by
        dsimp only [Function.comp_apply, G2]
        rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    rw [heqF, heqG]
    exact ⟨hmF2.comp hm_pair, hmG2.comp hm_pair⟩
  let X' : ℕ → Ω₀ → E := fun i ω ↦ a • X i ω
  let Y' : ℕ → Ω₀ → E := fun j ω ↦ a • Y j ω
  have hP' := isEuclideanSubgaussian_rescaledMeasure hε hP
  have hQ' := isEuclideanSubgaussian_rescaledMeasure hε hQ
  have hX'_m : ∀ i, Measurable (X' i) :=
    fun i ↦ (continuous_const_smul a).measurable.comp (hX_meas i)
  have hY'_m : ∀ j, Measurable (Y' j) :=
    fun j ↦ (continuous_const_smul a).measurable.comp (hY_meas j)
  have hX'_ind : iIndepFun X' μ :=
    hX_indep.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hY'_ind : iIndepFun Y' μ :=
    hY_indep.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hX'_law : ∀ i, HasLaw (X' i) (rescaledMeasure ε P) μ := fun i ↦
    ⟨(hX'_m i).aemeasurable, by
      rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ X i) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hX_meas i), (hX_law i).map_eq]⟩
  have hY'_law : ∀ j, HasLaw (Y' j) (rescaledMeasure ε Q) μ := fun j ↦
    ⟨(hY'_m j).aemeasurable, by
      rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ Y j) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hY_meas j), (hY_law j).map_eq]⟩
  obtain ⟨σX, _, hσX_ge, hσX_ae, hσX_mom⟩ :=
    empirical_subgaussian_proxy hP' hX'_m hX'_ind hX'_law
  obtain ⟨σY, _, hσY_ge, hσY_ae, hσY_mom⟩ :=
    empirical_subgaussian_proxy hQ' hY'_m hY'_ind hY'_law
  obtain ⟨K_sd, _, htail⟩ := subgaussian_potential_diff_normGs_tail (d := d) s
  let p_exp : ℕ := max 4 (3 * s)
  let dom : Ω₀ → ℝ := fun ω ↦
    2 * (A_dil * K_sd) ^ 2 * (1 + σX ω ^ (2 * p_exp) + σY ω ^ (2 * p_exp))
  have hdom_int : Integrable dom μ :=
    (((integrable_const 1).add (hσX_mom p_exp).1).add (hσY_mom p_exp).1).const_mul _
  have hae_dom : ∀ᵐ ω ∂μ,
      let Pn := fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E);
      let Qm := fun m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E);
      (∀ n, (normGs s (normalizedPotentialLeft ε (Pn n) Q - normalizedPotentialLeft ε P Q)) ^ 2 ≤
          dom ω ∧
        (normGs s (normalizedPotentialRight ε (Pn n) Q - normalizedPotentialRight ε P Q)) ^ 2 ≤
          dom ω) ∧
      (∀ n m, (normGs s (normalizedPotentialLeft ε (Pn n) (Qm m) -
          normalizedPotentialLeft ε P Q)) ^ 2 ≤ dom ω ∧
        (normGs s (normalizedPotentialRight ε (Pn n) (Qm m) -
          normalizedPotentialRight ε P Q)) ^ 2 ≤ dom ω) := by
    filter_upwards [hσX_ae, hσY_ae] with ω ⟨hP'_X, hPn'_X⟩ ⟨hQ'_Y, hQm'_Y⟩
    let τ := max (σX ω) (σY ω)
    have hP'_τ : IsEuclideanSubgaussian τ (rescaledMeasure ε P) := hP'_X.mono (le_max_left _ _)
    have hQ'_τ : IsEuclideanSubgaussian τ (rescaledMeasure ε Q) := hQ'_Y.mono (le_max_right _ _)
    have hPn'_τ : ∀ n, IsEuclideanSubgaussian τ
        (rescaledMeasure ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) := fun n ↦ by
      rw [empiricalMeasure_eq_fintype, rescaledMeasure_empiricalMeasureOfFintype]
      have heq_f : TauCeti.Probability.empiricalMeasureOfFintype
            (fun i : Fin (n + 1) ↦ (Real.sqrt (ε : ℝ))⁻¹ • X i ω) =
          TauCeti.Probability.empiricalMeasure (fun k ↦ X' k ω) n :=
        (empiricalMeasure_eq_fintype (fun k ↦ X' k ω) n).symm
      rw [heq_f]
      exact (hPn'_X n).mono (le_max_left _ _)
    have hQm'_τ : ∀ m, IsEuclideanSubgaussian τ
        (rescaledMeasure ε
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) := fun m ↦ by
      rw [empiricalMeasure_eq_fintype, rescaledMeasure_empiricalMeasureOfFintype]
      have heq_f : TauCeti.Probability.empiricalMeasureOfFintype
            (fun j : Fin (m + 1) ↦ (Real.sqrt (ε : ℝ))⁻¹ • Y j ω) =
          TauCeti.Probability.empiricalMeasure (fun k ↦ Y' k ω) m :=
        (empiricalMeasure_eq_fintype (fun k ↦ Y' k ω) m).symm
      rw [heq_f]
      exact (hQm'_Y m).mono (le_max_right _ _)
    have hτ_pow_dom : (1 + τ ^ p_exp) ^ 2 ≤
        2 * (1 + σX ω ^ (2 * p_exp) + σY ω ^ (2 * p_exp)) := by
      have hsq : (1 + τ ^ p_exp) ^ 2 ≤ 2 * (1 + τ ^ (2 * p_exp)) := by
        linarith [sq_nonneg (1 - τ ^ p_exp), add_sq (1 : ℝ) (τ ^ p_exp),
          sub_sq (1 : ℝ) (τ ^ p_exp), show (τ ^ p_exp) ^ 2 = τ ^ (2 * p_exp) by
            rw [← pow_mul, mul_comm]]
      have hmax_p : τ ^ (2 * p_exp) ≤ σX ω ^ (2 * p_exp) + σY ω ^ (2 * p_exp) := by
        rcases max_choice (σX ω) (σY ω) with h | h
        · change (max (σX ω) (σY ω)) ^ (2 * p_exp) ≤ _; rw [h]
          linarith [pow_nonneg (hQ'.sigma_pos.trans_le (hσY_ge ω)).le (2 * p_exp)]
        · change (max (σX ω) (σY ω)) ^ (2 * p_exp) ≤ _; rw [h]
          linarith [pow_nonneg (hP'.sigma_pos.trans_le (hσX_ge ω)).le (2 * p_exp)]
      linarith
    have hpair_dom : ∀ (P₁ Q₁ : Measure E) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁],
        IsEuclideanSubgaussian τ (rescaledMeasure ε P₁) →
        IsEuclideanSubgaussian τ (rescaledMeasure ε Q₁) →
        (normGs s (normalizedPotentialLeft ε P₁ Q₁ - normalizedPotentialLeft ε P Q)) ^ 2 ≤
          dom ω ∧
        (normGs s (normalizedPotentialRight ε P₁ Q₁ - normalizedPotentialRight ε P Q)) ^ 2 ≤
          dom ω := by
      intro P₁ Q₁ _ _ hP₁' hQ₁'
      have hunscale : ∀ {M : Measure E} [IsProbabilityMeasure M],
          IsEuclideanSubgaussian τ (rescaledMeasure ε M) →
          IsEuclideanSubgaussian (a⁻¹ * τ) M := fun {M} _ hM ↦ by
        have h := hM.map_smul (inv_pos.2 ha_pos)
        rw [rescaledMeasure_def, Measure.map_map (continuous_const_smul a⁻¹).measurable
          (continuous_const_smul a).measurable] at h
        have hid : ((fun x : E ↦ a⁻¹ • x) ∘ fun x : E ↦ a • x) = id := by
          ext x; simp [smul_smul, inv_mul_cancel₀ ha_pos.ne']
        rwa [hid, Measure.map_id] at h
      obtain ⟨hf1_eq, hg1_eq⟩ := normalizedPotential_rescaled_eq hε (hunscale hP₁') (hunscale hQ₁')
      obtain ⟨hf0_eq, hg0_eq⟩ :=
        normalizedPotential_rescaled_eq hε (hunscale hP'_τ) (hunscale hQ'_τ)
      obtain ⟨hu1_c, hv1_c, huv1⟩ := normalizedPotentialPair_spec one_ne_zero hP₁' hQ₁'
      obtain ⟨hf0_c, hg0_c, hfg0'⟩ := normalizedPotentialPair_spec one_ne_zero hP'_τ hQ'_τ
      obtain ⟨hu_m, hv_m, hu_bd, hv_bd, -⟩ := htail hP₁' hQ₁' hP'_τ hQ'_τ huv1 hfg0'
      have hdf : normalizedPotentialLeft ε P₁ Q₁ - normalizedPotentialLeft ε P Q =
          fun x ↦ (ε : ℝ) *
            (normalizedPotentialLeft 1 (rescaledMeasure ε P₁) (rescaledMeasure ε Q₁) -
             normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)) (a • x) := by
        ext x; rw [Pi.sub_apply, hf1_eq, hf0_eq, Pi.sub_apply]; ring
      have hdg : normalizedPotentialRight ε P₁ Q₁ - normalizedPotentialRight ε P Q =
          fun x ↦ (ε : ℝ) *
            (normalizedPotentialRight 1 (rescaledMeasure ε P₁) (rescaledMeasure ε Q₁) -
             normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)) (a • x) := by
        ext x; rw [Pi.sub_apply, hg1_eq, hg0_eq, Pi.sub_apply]; ring
      have h1_le : normGs s (normalizedPotentialLeft ε P₁ Q₁ - normalizedPotentialLeft ε P Q) ≤
          A_dil * (K_sd * (1 + τ ^ p_exp)) := by
        rw [hdf]
        exact (normGs_dilate_le s hε_pos ha_pos (hu1_c.sub hf0_c) hu_m).trans
          (mul_le_mul_of_nonneg_left hu_bd hA_dil_pos.le)
      have h2_le : normGs s (normalizedPotentialRight ε P₁ Q₁ - normalizedPotentialRight ε P Q) ≤
          A_dil * (K_sd * (1 + τ ^ p_exp)) := by
        rw [hdg]
        exact (normGs_dilate_le s hε_pos ha_pos (hv1_c.sub hg0_c) hv_m).trans
          (mul_le_mul_of_nonneg_left hv_bd hA_dil_pos.le)
      refine ⟨?_, ?_⟩
      · calc (normGs s (normalizedPotentialLeft ε P₁ Q₁ - normalizedPotentialLeft ε P Q)) ^ 2
          _ ≤ (A_dil * (K_sd * (1 + τ ^ p_exp))) ^ 2 :=
              pow_le_pow_left₀ (normGs_nonneg s _) h1_le 2
          _ = (A_dil * K_sd) ^ 2 * (1 + τ ^ p_exp) ^ 2 := by ring
          _ ≤ dom ω := by
              dsimp only [dom]
              linarith [mul_le_mul_of_nonneg_left hτ_pow_dom (sq_nonneg (A_dil * K_sd))]
      · calc (normGs s (normalizedPotentialRight ε P₁ Q₁ - normalizedPotentialRight ε P Q)) ^ 2
          _ ≤ (A_dil * (K_sd * (1 + τ ^ p_exp))) ^ 2 :=
              pow_le_pow_left₀ (normGs_nonneg s _) h2_le 2
          _ = (A_dil * K_sd) ^ 2 * (1 + τ ^ p_exp) ^ 2 := by ring
          _ ≤ dom ω := by
              dsimp only [dom]
              linarith [mul_le_mul_of_nonneg_left hτ_pow_dom (sq_nonneg (A_dil * K_sd))]
    exact ⟨fun n ↦ hpair_dom _ _ (hPn'_τ n) hQ'_τ,
      fun n m ↦ hpair_dom _ _ (hPn'_τ n) (hQm'_τ m)⟩
  have hae_conv := tendsto_normGs_empiricalPotentials_ae s hε hP hQ
    hX_meas hX_indep hX_law hY_meas hY_indep hY_law
  have hint_1 : ∀ n,
      Integrable (fun ω ↦ (normGs s (normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
        normalizedPotentialLeft ε P Q)) ^ 2) μ ∧
      Integrable (fun ω ↦ (normGs s (normalizedPotentialRight ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
        normalizedPotentialRight ε P Q)) ^ 2) μ := fun n ↦
    ⟨hdom_int.mono' ((hm_1f n).pow_const 2).aestronglyMeasurable
      (hae_dom.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.1 n).1),
     hdom_int.mono' ((hm_1g n).pow_const 2).aestronglyMeasurable
      (hae_dom.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.1 n).2)⟩
  have hint_2 : ∀ n m,
      Integrable (fun ω ↦ (normGs s (normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        normalizedPotentialLeft ε P Q)) ^ 2) μ ∧
      Integrable (fun ω ↦ (normGs s (normalizedPotentialRight ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        normalizedPotentialRight ε P Q)) ^ 2) μ := fun n m ↦
    ⟨hdom_int.mono' ((hm_2 n m).1.pow_const 2).aestronglyMeasurable
      (hae_dom.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.2 n m).1),
     hdom_int.mono' ((hm_2 n m).2.pow_const 2).aestronglyMeasurable
      (hae_dom.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.2 n m).2)⟩
  have h0_int : (∫ _ : Ω₀, (0 : ℝ) ∂μ) = 0 := by simp
  have h0_sq : (0 : ℝ) ^ 2 = 0 := by norm_num
  refine ⟨hint_1, hint_2, ?_, ?_, ?_⟩
  · rw [← h0_int]
    exact tendsto_integral_of_dominated_convergence dom
      (fun n ↦ ((hm_1f n).pow_const 2).aestronglyMeasurable) hdom_int
      (fun n ↦ hae_dom.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.1 n).1)
      (hae_conv.mono fun ω h ↦ by rw [← h0_sq]; exact h.1.pow 2)
  · rw [← h0_int]
    exact tendsto_integral_of_dominated_convergence dom
      (fun n ↦ ((hm_1g n).pow_const 2).aestronglyMeasurable) hdom_int
      (fun n ↦ hae_dom.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.1 n).2)
      (hae_conv.mono fun ω h ↦ by rw [← h0_sq]; exact h.2.1.pow 2)
  · intro δ hδ
    by_contra hnot; push Not at hnot
    choose n_seq m_seq hmin_ge hfail using hnot
    have hf_lim : Tendsto (fun k ↦ ∫ ω, (normGs s (normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n_seq k) : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m_seq k) : Measure E) -
        normalizedPotentialLeft ε P Q)) ^ 2 ∂μ) atTop (𝓝 0) := by
      rw [← h0_int]
      exact tendsto_integral_of_dominated_convergence dom
        (fun k ↦ ((hm_2 (n_seq k) (m_seq k)).1.pow_const 2).aestronglyMeasurable) hdom_int
        (fun k ↦ hae_dom.mono fun ω h ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.2 (n_seq k) (m_seq k)).1)
        (hae_conv.mono fun ω h ↦ by
          have ht : Tendsto (fun k ↦ normGs s (normalizedPotentialLeft ε
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n_seq k) : Measure E)
              (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m_seq k) : Measure E) -
              normalizedPotentialLeft ε P Q)) atTop (𝓝 0) := by
            refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
            obtain ⟨N, hN⟩ := h.2.2.2.2 η hη
            filter_upwards [Filter.eventually_ge_atTop N] with k hk
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (normGs_nonneg s _)]
            exact (hN (n_seq k) (m_seq k) (hk.trans (hmin_ge k))).1
          rw [← h0_sq]; exact ht.pow 2)
    have hg_lim : Tendsto (fun k ↦ ∫ ω, (normGs s (normalizedPotentialRight ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n_seq k) : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m_seq k) : Measure E) -
        normalizedPotentialRight ε P Q)) ^ 2 ∂μ) atTop (𝓝 0) := by
      rw [← h0_int]
      exact tendsto_integral_of_dominated_convergence dom
        (fun k ↦ ((hm_2 (n_seq k) (m_seq k)).2.pow_const 2).aestronglyMeasurable) hdom_int
        (fun k ↦ hae_dom.mono fun ω h ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (h.2 (n_seq k) (m_seq k)).2)
        (hae_conv.mono fun ω h ↦ by
          have ht : Tendsto (fun k ↦ normGs s (normalizedPotentialRight ε
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n_seq k) : Measure E)
              (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m_seq k) : Measure E) -
              normalizedPotentialRight ε P Q)) atTop (𝓝 0) := by
            refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
            obtain ⟨N, hN⟩ := h.2.2.2.2 η hη
            filter_upwards [Filter.eventually_ge_atTop N] with k hk
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (normGs_nonneg s _)]
            exact (hN (n_seq k) (m_seq k) (hk.trans (hmin_ge k))).2
          rw [← h0_sq]; exact ht.pow 2)
    obtain ⟨k, hkf, hkg⟩ :=
      ((Metric.tendsto_nhds.1 hf_lim δ hδ).and (Metric.tendsto_nhds.1 hg_lim δ hδ)).exists
    rw [Real.dist_eq, sub_zero] at hkf hkg
    have hlt1 := (le_abs_self _).trans_lt hkf
    have hlt2 := (le_abs_self _).trans_lt hkg
    linarith [hfail k hlt1]

end Papers.arxiv_2204_09105
