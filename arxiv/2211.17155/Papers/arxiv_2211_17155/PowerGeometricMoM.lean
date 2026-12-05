module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import Papers.arxiv_2211_17155.EmpiricalChaining
public import Papers.arxiv_2211_17155.GeometricMoM
public import TauCeti.Topology.MetricSpace.CATZero

import Papers.arxiv_2211_17155.BlockTournament
import Papers.arxiv_2211_17155.Considerations
import Papers.arxiv_2211_17155.EmpiricalMeans
import Papers.arxiv_2211_17155.MetricEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Exponential Concentration for Power-Transform Geometric-Median-of-Means

Formalizes defeat-by-fraction monotonicity, $M_{\alpha,\rho}$ bounds, constants
$C_{q,\alpha,\rho}$ and $c_{q,\alpha,\rho,\zeta}$, finite- and infinite-dimensional exponential
concentration for $\eta = d^\alpha$ ($\alpha \in (1, 2), \rho \in (0, 1)$ and $(2, 1)$) for all
$\zeta > 0$, plus a joint non-vacuity witness on $\mathbb{R}$, under standard Lean axioms;
Corollaries 3--4 are omitted as refuted in `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Defeating-by-Fraction and `powerMomFactor` ($M_{\alpha, \rho}$) Properties -/

section DefeatingAndFactor

/-- Defeating by fraction `1` coincides with `Defeats`. -/
theorem defeatsByFraction_one_iff {M : Type*} {n k : ℕ} {B : BlockPartition n k}
    {X : Fin n → M} {η : M → M → ℝ} {a b : M} :
    DefeatsByFraction B X η 1 a b ↔ Defeats B X η a b := by rw [defeats_def]

/-- For nonnegative block objectives at `x`, `defeatingRegion B X η ρ x` is monotone in `ρ`. -/
theorem defeatingRegion_mono_rho {M : Type*} {n k : ℕ} (B : BlockPartition n k) (X : Fin n → M)
    (η : M → M → ℝ) (x : M) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hx : ∀ j : Fin k, 0 ≤ blockObjective B X η j x) :
    defeatingRegion B X η ρ₁ x ⊆ defeatingRegion B X η ρ₂ x :=
  fun _ ha ↦ mem_defeatingRegion.mpr (defeatsByFraction_mono hρ hx (mem_defeatingRegion.mp ha))

/-- For nonnegative block objectives at `x` and a bounded `ρ₂`-defeating region,
`defeatingRadius B X η ρ x` is monotone in `ρ`. -/
theorem defeatingRadius_mono_rho {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (x : M) {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hx : ∀ j : Fin k, 0 ≤ blockObjective B X η j x)
    (hbdd : Bornology.IsBounded (defeatingRegion B X η ρ₂ x)) :
    defeatingRadius B X η ρ₁ x ≤ defeatingRadius B X η ρ₂ x := by
  rcases (defeatingRegion B X η ρ₁ x).eq_empty_or_nonempty with hemp | hne
  · simpa only [defeatingRadius_def, hemp, Metric.circumradius_empty] using
      defeatingRadius_nonneg B X η ρ₂ x
  · rw [defeatingRadius_def]; exact Metric.circumradius_le hne fun _ ha ↦
      dist_le_defeatingRadius_of_mem_defeatingRegion B X η ρ₂ hbdd
        (defeatingRegion_mono_rho B X η x hρ hx ha)

/-- When `0 < k`, `0 < ρ < 1`, and every block objective at `x` is strictly positive, `x` does
not belong to its own `ρ`-defeating region. -/
theorem not_mem_defeatingRegion_self_of_pos {M : Type*} {n k : ℕ} (B : BlockPartition n k)
    (X : Fin n → M) (η : M → M → ℝ) (_hk : 0 < k) {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {x : M} (hx : ∀ j : Fin k, 0 < blockObjective B X η j x) :
    x ∉ defeatingRegion B X η ρ x := by
  intro hmem; rw [mem_defeatingRegion, defeatsByFraction_iff_nat] at hmem
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j : Fin k ↦
    blockObjective B X η j x ≤ ρ * blockObjective B X η j x).card)
  linarith [(Finset.mem_filter.mp hj).2, mul_lt_mul_of_pos_right hρ1 (hx j)]

/-- For `α ∈ (1, 2)` and `ρ ∈ (0, 1)`, the feasible set `powerMomSet α ρ` is nonempty. -/
theorem powerMomSet_nonempty {α ρ : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    (powerMomSet α ρ).Nonempty := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1; have h1ρ : 0 < 1 + ρ := by linarith [hρ.1]
  have hbase : 0 < (1 - ρ) / 2 := by linarith [hρ.2]
  let t := 1 - ((1 - ρ) / 2) ^ (2 / α); let δ := (1 - ρ) / (1 + ρ)
  have hδ : 0 < δ := div_pos (by linarith [hρ.2]) h1ρ
  have hpow0 := Real.rpow_pos_of_pos hbase (2 / α)
  have hpow1 := Real.rpow_lt_one hbase.le (by linarith [hρ.1]) (div_pos two_pos hα0)
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have h1δ : (1 + δ) ^ (1 - α / 2) ≤ 2 / (1 + ρ) :=
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hα.1])).trans_eq
      (Real.rpow_one _)).trans_eq (by dsimp [δ]; field_simp [h1ρ.ne']; ring)
  have h1mt : (1 - t) ^ (α / 2) = (1 - ρ) / 2 := by
    rw [show 1 - t = ((1 - ρ) / 2) ^ (2 / α) by dsimp [t]; ring, ← Real.rpow_mul hbase.le,
      show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one]
  have hsum : ρ * t ^ (α / 2) + (1 - t) ^ (α / 2) ≤ (1 + ρ) / 2 := by
    have := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one ht.1.le ht.2.le (by linarith : 0 ≤ α / 2)) hρ.1.le; linarith
  have hprod : (1 + δ) ^ (1 - α / 2) * (ρ * t ^ (α / 2) + (1 - t) ^ (α / 2)) ≤ 1 :=
    (mul_le_mul h1δ hsum (by have := ht.1.le; have := ht.2.le; have := hρ.1.le; positivity)
      (by positivity)).trans_eq (by field_simp [h1ρ.ne'])
  have hden : 0 < (1 + δ) ^ (1 - α / 2) * t ^ (α / 2) := by have := ht.1; positivity
  exact ⟨_, mem_powerMomSet.mpr ⟨t, ht, δ, hδ, (le_div_iff₀ hden).mpr (by linarith), rfl⟩⟩

/-- Every `v ∈ powerMomSet α ρ` for `α ∈ [1, 2]` and `0 < ρ` satisfies `0 < v ∧ v < 1`. -/
theorem mem_powerMomSet_pos_and_lt_one {α ρ v : ℝ} (hα : α ∈ Icc (1 : ℝ) 2) (hρ : 0 < ρ)
    (hv : v ∈ powerMomSet α ρ) : 0 < v ∧ v < 1 := by
  rw [mem_powerMomSet] at hv; rcases hv with ⟨t, ht, δ, hδ, hineq, rfl⟩
  have hden : 0 < (1 + δ) ^ (1 - α / 2) * t ^ (α / 2) := by have := ht.1; positivity
  have hprod : (1 + δ) ^ (1 - α / 2) * (1 - t) ^ (α / 2) < 1 := by
    have := (le_div_iff₀ hden).mp hineq; linarith [mul_pos hρ hden]
  have hδ_le := Real.rpow_le_rpow hδ.le (by linarith : δ ≤ 1 + δ)
    (by linarith [hα.2] : 0 ≤ 1 - α / 2)
  have ht_le := Real.rpow_le_one ht.1.le ht.2.le (by linarith [hα.1] : 0 ≤ α / 2)
  have h1mt : 0 < (1 - t) ^ (α / 2) := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
  refine ⟨by have := ht.1; positivity, ?_⟩
  have h1 : δ ^ (1 - α / 2) * t ^ (α / 2) ≤ (1 + δ) ^ (1 - α / 2) :=
    ((mul_le_mul_of_nonneg_left ht_le (Real.rpow_nonneg hδ.le _)).trans_eq (mul_one _)).trans hδ_le
  exact (mul_le_mul_of_nonneg_right h1 h1mt.le).trans_lt hprod

/-- For `α ∈ [1, 2]` and `0 < ρ`, `powerMomSet α ρ` is bounded above by `1`. -/
theorem powerMomSet_bddAbove {α ρ : ℝ} (hα : α ∈ Icc (1 : ℝ) 2) (hρ : 0 < ρ) :
    BddAbove (powerMomSet α ρ) := ⟨1, fun _ hv ↦ (mem_powerMomSet_pos_and_lt_one hα hρ hv).2.le⟩

/-- For `α ∈ [1, 2]` and `0 < ρ`, `powerMomFactor α ρ ≤ 1`. -/
theorem powerMomFactor_le_one {α ρ : ℝ} (hα : α ∈ Icc (1 : ℝ) 2) (hρ : 0 < ρ) :
    powerMomFactor α ρ ≤ 1 := by
  rw [powerMomFactor_def]
  exact Real.sSup_le (fun _ hv ↦ (mem_powerMomSet_pos_and_lt_one hα hρ hv).2.le) zero_le_one

/-- For `α ∈ (1, 2)` and `ρ ∈ (0, 1)`, `0 < powerMomFactor α ρ`. -/
theorem powerMomFactor_pos {α ρ : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    0 < powerMomFactor α ρ := by
  obtain ⟨v, hv⟩ := powerMomSet_nonempty hα hρ; rw [powerMomFactor_def]
  exact (mem_powerMomSet_pos_and_lt_one ⟨hα.1.le, hα.2.le⟩ hρ.1 hv).1.trans_le
    (le_csSup (powerMomSet_bddAbove ⟨hα.1.le, hα.2.le⟩ hρ.1) hv)

/-- For `0 < α < 2` and `1 ≤ ρ`, `powerMomSet α ρ` is empty. -/
theorem powerMomSet_empty_of_one_le {α ρ : ℝ} (_hα0 : 0 < α) (hα2 : α < 2) (hρ : 1 ≤ ρ) :
    powerMomSet α ρ = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro v hv; rw [mem_powerMomSet] at hv
  rcases hv with ⟨t, ht, δ, hδ, hineq, _⟩
  have hden : 0 < (1 + δ) ^ (1 - α / 2) * t ^ (α / 2) := by have := ht.1; positivity
  have hmul := (le_div_iff₀ hden).mp hineq; have := le_mul_of_one_le_left hden.le hρ
  have h1δ : 1 < (1 + δ) ^ (1 - α / 2) := Real.one_lt_rpow (by linarith) (by linarith)
  have ht_gt : t < t ^ (α / 2) :=
    (Real.rpow_one t).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 (by linarith))
  have h1mt : 1 - t < (1 - t) ^ (α / 2) := (Real.rpow_one (1 - t)).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr ht.2) (by linarith [ht.1]) (by linarith))
  have hprod : 1 < (1 + δ) ^ (1 - α / 2) * (t ^ (α / 2) + (1 - t) ^ (α / 2)) :=
    lt_of_lt_of_le h1δ ((mul_one _).symm.trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (zero_lt_one.trans h1δ).le))
  linarith

/-- For `0 < α < 2` and `1 ≤ ρ`, `powerMomFactor α ρ = 0`. -/
theorem powerMomFactor_eq_zero_of_one_le {α ρ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hρ : 1 ≤ ρ) :
    powerMomFactor α ρ = 0 := by
  rw [powerMomFactor_def, powerMomSet_empty_of_one_le hα0 hα2 hρ, Real.sSup_empty]

private lemma powerMomFactor_nonneg (α ρ : ℝ) : 0 ≤ powerMomFactor α ρ := by
  rw [powerMomFactor_def]; refine Real.sSup_nonneg fun v hv ↦ ?_; rw [mem_powerMomSet] at hv
  rcases hv with ⟨t, ht, δ, hδ, _, rfl⟩; have := ht.1.le; have := sub_nonneg.mpr ht.2.le
  positivity

/-- For `α ∈ (1, 2)`, `powerMomFactor α ρ` is antitone on `ρ ∈ (0, 1)`. -/
theorem powerMomFactor_antitone {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) : powerMomFactor α ρ₂ ≤ powerMomFactor α ρ₁ := by
  rw [powerMomFactor_def, powerMomFactor_def]
  exact csSup_le_csSup (powerMomSet_bddAbove ⟨hα.1.le, hα.2.le⟩ hρ₁)
    (powerMomSet_nonempty hα ⟨hρ₁.trans_le hρ, hρ₂⟩) fun v hv ↦ by
      rw [mem_powerMomSet] at hv ⊢; rcases hv with ⟨t, ht, δ, hδ, hineq, rfl⟩
      exact ⟨t, ht, δ, hδ, hρ.trans hineq, rfl⟩

/-- For `α ∈ (1, 2)`, `powerMomFactor α ρ ^ (-1 / α)` is monotone increasing on `ρ ∈ (0, 1)`. -/
theorem rpow_neg_inv_powerMomFactor_mono {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    powerMomFactor α ρ₁ ^ (-1 / α) ≤ powerMomFactor α ρ₂ ^ (-1 / α) := by
  have hM₂ : 0 < powerMomFactor α ρ₂ := powerMomFactor_pos hα ⟨hρ₁.trans_le hρ, hρ₂⟩
  have hanti := powerMomFactor_antitone hα hρ₁ hρ hρ₂
  rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg (hM₂.trans_le hanti).le,
    Real.rpow_neg hM₂.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hM₂ _)
    (Real.rpow_le_rpow hM₂.le hanti (one_div_nonneg.mpr (zero_lt_one.trans hα.1).le))

end DefeatingAndFactor

/-! ### Power-Transform Geometric-MoM Constants -/

section PowerConstants

private lemma quarter_rpow_neg_half : (1 / 4 : ℝ) ^ (-1 / (2 : ℝ)) = 2 := by
  rw [show (-1 / (2 : ℝ) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num

/-- Finite-dimensional power-transform geometric-MoM constant $C_{q, \alpha, \rho}$. -/
noncomputable def powerMomFinConst (A D B_α α q ρ : ℝ) : ℝ :=
  powerMomFactor α ρ ^ (-1 / α) *
    (16 * √(2 * powerVarConst α B_α) / q * (24 * √(A * D) + 2 / √(1 - 2 * q)))

/-- Definitional expansion of `powerMomFinConst`. -/
theorem powerMomFinConst_def (A D B_α α q ρ : ℝ) :
    powerMomFinConst A D B_α α q ρ = powerMomFactor α ρ ^ (-1 / α) *
      (16 * √(2 * powerVarConst α B_α) / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) := by rfl

/-- Specialization of `powerMomFinConst` at `B_α = 1`, `α = 2`, `ρ = 1` equals `momFinConst`. -/
theorem powerMomFinConst_two_one (A D q : ℝ) :
    powerMomFinConst A D 1 2 q 1 = momFinConst A D q := by
  rw [powerMomFinConst_def, momFinConst_def, powerVarConst_two_one, powerMomFactor_two le_rfl,
    quarter_rpow_neg_half, mul_one]; ring

/-- Monotonicity of `powerMomFinConst` in `ρ ∈ (0, 1)` for `α ∈ (1, 2)` and `0 < q`. -/
theorem powerMomFinConst_mono_rho {A D B_α α q ρ₁ ρ₂ : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2)
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) (hq : 0 < q) :
    powerMomFinConst A D B_α α q ρ₁ ≤ powerMomFinConst A D B_α α q ρ₂ := by
  rw [powerMomFinConst_def, powerMomFinConst_def]
  exact mul_le_mul_of_nonneg_right (rpow_neg_inv_powerMomFactor_mono hα hρ₁ hρ hρ₂) (by positivity)

/-- Infinite-dimensional power-transform geometric-MoM constant $c_{q, \alpha, \rho, \zeta}$. -/
noncomputable def powerMomInfConst (A B_α α ζ q ρ : ℝ) : ℝ :=
  √(powerVarConst α B_α) * powerMomFactor α ρ ^ (-1 / α) *
    (infConvConst A ζ / (q * √(1 - 2 * q)))

/-- Definitional expansion of `powerMomInfConst`. -/
theorem powerMomInfConst_def (A B_α α ζ q ρ : ℝ) :
    powerMomInfConst A B_α α ζ q ρ = √(powerVarConst α B_α) *
      powerMomFactor α ρ ^ (-1 / α) * (infConvConst A ζ / (q * √(1 - 2 * q))) := by rfl

/-- Specialization of `powerMomInfConst` at `B_α = 1`, `α = 2`, `ρ = 1` equals `momInfConst`. -/
theorem powerMomInfConst_two_one (A ζ q : ℝ) :
    powerMomInfConst A 1 2 ζ q 1 = momInfConst A ζ q := by
  rw [powerMomInfConst_def, momInfConst_def, powerVarConst_two_one, powerMomFactor_two le_rfl,
    Real.sqrt_one, one_mul, quarter_rpow_neg_half]; ring

/-- Monotonicity of `powerMomInfConst` in `ρ ∈ (0, 1)` for `α ∈ (1, 2)`, `0 < A`, `0 < ζ`,
and `0 < q`. -/
theorem powerMomInfConst_mono_rho {A B_α α ζ q ρ₁ ρ₂ : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2)
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) (hA : 0 < A) (hζ : 0 < ζ) (hq : 0 < q) :
    powerMomInfConst A B_α α ζ q ρ₁ ≤ powerMomInfConst A B_α α ζ q ρ₂ := by
  have := (infConvConst_pos hA hζ).le
  rw [powerMomInfConst_def, powerMomInfConst_def, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rpow_neg_inv_powerMomFactor_mono hα hρ₁ hρ hρ₂) (by positivity)) (Real.sqrt_nonneg _)

end PowerConstants

/-! ### Shared Power-Transform `CAT(0)` Block Separation and Aggregation Helpers -/

section PowerBlockHelpers

private lemma power_setup_bounds {α ρ B_α : ℝ}
    (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1)) (hB : 0 < B_α) :
    α ∈ Ioc (1 : ℝ) 2 ∧ α ∈ Icc (1 : ℝ) 2 ∧ 0 < ρ ∧ (powerMomSet α ρ).Nonempty ∧
      0 < powerMomFactor α ρ ∧ 0 < powerVarConst α B_α ∧ 2 - 2 / α ≤ 1 := by
  have hα : α ∈ Ioc (1 : ℝ) 2 := by
    rcases hαρ with ⟨hα, _⟩ | ⟨rfl, _⟩; exacts [⟨hα.1, hα.2.le⟩, ⟨by norm_num, le_rfl⟩]
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hρ : 0 < ρ := by rcases hαρ with ⟨_, hρ⟩ | ⟨_, rfl⟩; exacts [hρ.1, zero_lt_one]
  rcases hαρ with ⟨hα', hρ'⟩ | ⟨rfl, rfl⟩
  · exact ⟨hα, ⟨hα.1.le, hα.2⟩, hρ, powerMomSet_nonempty hα' hρ', powerMomFactor_pos hα' hρ',
      by rw [powerVarConst_def]; positivity, by linarith [(one_le_div hα0).mpr hα.2]⟩
  · exact ⟨hα, ⟨hα.1.le, hα.2⟩, hρ, ⟨1 / 4, mem_powerMomSet.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      1, one_pos, by norm_num, by norm_num⟩⟩, by rw [powerMomFactor_two le_rfl]; norm_num,
      by rw [powerVarConst_def]; positivity, by norm_num⟩

private lemma powerVarConst_rpow_mul {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 ≤ ε) :
    K ^ (1 / (2 - (2 - 2 / α))) * ε ^ (2 / (2 - (2 - 2 / α))) = (√K * ε) ^ α := by
  have h2 : 2 - (2 - 2 / α) = 2 / α := by ring
  rw [show 1 / (2 - (2 - 2 / α)) = α / 2 by rw [h2]; field_simp,
    show 2 / (2 - (2 - 2 / α)) = α by rw [h2]; field_simp, Real.mul_rpow (Real.sqrt_nonneg _) hε,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hK.le, show (1 / 2 : ℝ) * α = α / 2 by ring]

private lemma power_catZero_block_win {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    {m : ℕ} [NeZero m] (Y : Fin m → M) {α ρ E₀ : ℝ} (hα : α ∈ Icc (1 : ℝ) 2)
    (hne : (powerMomSet α ρ).Nonempty) (hMpos : 0 < powerMomFactor α ρ) (hE₀ : 0 ≤ E₀)
    {xStar : M} (hbound : ∀ z : M, empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) xStar -
      empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) z ≤ E₀ ^ α)
    {x : M} (hx : powerMomFactor α ρ ^ (-1 / α) * E₀ < dist x xStar) :
    ρ * empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) xStar <
      empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) x := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα.1
  have hpow : E₀ ^ α < powerMomFactor α ρ * dist x xStar ^ α := by
    have hmul : E₀ < powerMomFactor α ρ ^ (1 / α) * dist x xStar := by
      have := mul_lt_mul_of_pos_left hx (Real.rpow_pos_of_pos hMpos (1 / α))
      rwa [← mul_assoc, ← Real.rpow_add hMpos, show 1 / α + (-1 / α) = 0 by ring,
        Real.rpow_zero, one_mul] at this
    have hr := Real.rpow_lt_rpow hE₀ hmul hα0
    rwa [Real.mul_rpow (Real.rpow_nonneg hMpos.le _) dist_nonneg, ← Real.rpow_mul hMpos.le,
      one_div_mul_cancel hα0.ne', Real.rpow_one] at hr
  have hd : 0 < dist x xStar ^ α :=
    Real.rpow_pos_of_pos ((mul_nonneg (Real.rpow_nonneg hMpos.le _) hE₀).trans_lt hx) _
  obtain ⟨v, hv, hvg⟩ := exists_lt_of_lt_csSup hne
    (by rw [← powerMomFactor_def]; exact (div_lt_iff₀ hd).mpr hpow)
  have hvp : E₀ ^ α < v * dist x xStar ^ α := (div_lt_iff₀ hd).mp hvg
  rw [mem_powerMomSet] at hv; rcases hv with ⟨t, ht, δ, hδ, hineq, rfl⟩
  let γ := TauCeti.catZeroGeodesic xStar x t
  have hpen : δ ^ (1 - α / 2) * (t * (1 - t) * dist xStar x ^ 2) ^ (α / 2) =
      δ ^ (1 - α / 2) * t ^ (α / 2) * (1 - t) ^ (α / 2) * dist x xStar ^ α := by
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    rw [Real.mul_rpow (mul_nonneg ht.1.le ht1) (sq_nonneg _), Real.mul_rpow ht.1.le ht1,
      ← Real.rpow_natCast (dist xStar x) 2, ← Real.rpow_mul dist_nonneg,
      show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring, dist_comm xStar x]; ring
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hcn : empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) γ ≤
      (1 + δ) ^ (1 - α / 2) * (1 - t) ^ (α / 2) *
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) xStar +
      (1 + δ) ^ (1 - α / 2) * t ^ (α / 2) *
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) x -
      δ ^ (1 - α / 2) * t ^ (α / 2) * (1 - t) ^ (α / 2) * dist x xStar ^ α := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      thm_gen_CN_catZeroGeodesic xStar x hα hδ.le ⟨ht.1.le, ht.2.le⟩ (Y i)
    simp only [hpen, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    simp only [empiricalFrechetObjective_apply, empiricalExpectation_def, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm0.le)).trans_eq
      (by field_simp [hm0.ne'])
  have hden : 0 < (1 + δ) ^ (1 - α / 2) * t ^ (α / 2) := by have := ht.1; positivity
  have hnn : 0 ≤ empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) xStar := by
    simp only [empiricalFrechetObjective_apply, empiricalExpectation_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact (mul_le_mul_of_nonneg_right hineq hnn).trans_lt (by
    have := hbound γ; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith)

private lemma block_hoeffding_power_defeats {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k) {Δ q ρ R : ℝ}
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) (hρ : 0 < ρ) {η : M → M → ℝ}
    {xStar : M} (hblock : ∀ j : Fin k, ∃ E_j : Set (Fin (B.blocks j).card → M),
      MeasurableSet E_j ∧ 1 / 2 + q ≤ (Measure.pi fun _ : Fin (B.blocks j).card ↦ P).real E_j ∧
      ∀ Y ∈ E_j, ∀ x : M, R < dist x xStar →
        ρ * empiricalFrechetObjective Y η xStar < empiricalFrechetObjective Y η x) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, R < dist x xStar →
        DefeatsByFraction B X η (1 / ρ) xStar x ∧ ¬ DefeatsByFraction B X η ρ x xStar} := by
  classical
  choose E hEm hEp hE_win using hblock
  obtain ⟨_, _, _, hGp⟩ := block_hoeffding_delta P B hΔ hq hk E hEm hEp
  refine hGp.trans (measureReal_mono fun X hX x hx ↦ ?_)
  let S := Finset.univ.filter fun j : Fin k ↦ blockSample B j X ∈ E j
  have hcard_eq : (@Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
      (Classical.decPred _) Finset.univ).card = S.card := by congr 1
  rw [Set.mem_ofPred_eq, hcard_eq, div_lt_iff₀ zero_lt_two] at hX
  have hSk : k < 2 * S.card := by
    exact_mod_cast (by push_cast; linarith : (k : ℝ) < (2 * S.card : ℕ))
  have hlt_S : ∀ j ∈ S, ρ * blockObjective B X η j xStar < blockObjective B X η j x :=
    fun j hj ↦ by
      rw [blockObjective_eq_empiricalFrechetObjective_blockSample,
        blockObjective_eq_empiricalFrechetObjective_blockSample]
      exact hE_win j (blockSample B j X) (Finset.mem_filter.mp hj).2 x hx
  refine ⟨defeatsByFraction_iff_nat.mpr (lt_of_lt_of_le hSk (Nat.mul_le_mul_left 2
      (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        have hmul := mul_le_mul_of_nonneg_left (hlt_S j hj).le (one_div_nonneg.mpr hρ.le)
        rwa [← mul_assoc, one_div_mul_cancel hρ.ne', one_mul] at hmul⟩))), ?_⟩
  rw [defeatsByFraction_iff_nat, not_lt]
  let T := Finset.univ.filter fun j : Fin k ↦
    blockObjective B X η j x ≤ ρ * blockObjective B X η j xStar
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun j hjS hjT ↦
    absurd (hlt_S j hjS) (not_lt.mpr (Finset.mem_filter.mp hjT).2)
  have hsum : S.card + T.card ≤ k := (Finset.card_union_of_disjoint hdisj).symm ▸
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  change 2 * T.card ≤ k; omega

private lemma power_conv_setup {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} {B_α α ρ q : ℝ} {xStar : M}
    (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1)) (hB_pos : 0 < B_α)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < α ∧ HasQuadrupleInequality (fun u v : M ↦ dist u v ^ α) (powerGrowth α) ∧
      HasVarianceInequality P (fun u v : M ↦ dist u v ^ α) (powerGrowth α) xStar
        (powerVarConst α B_α) (2 - 2 / α) ∧ 2 - 2 / α ≤ 1 ∧
      (∀ x : M, Measurable fun y ↦ dist x y ^ α) ∧ (1 - 2 * q) / 2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hα_ioc, _, _, _, _, _, hβ⟩ := power_setup_bounds hαρ hB_pos
  have hα0 : 0 < α := zero_lt_one.trans hα_ioc.1
  exact ⟨hα0, hasQuadrupleInequality_dist_rpow hα_ioc,
    hasVarianceInequality_power hα_ioc hB_pos hB_ineq, hβ,
    fun _ ↦ (continuous_const.dist continuous_id).measurable.pow_const α,
    ⟨by linarith [hq.2], by linarith [hq.1]⟩⟩

private lemma power_mom_of_conv_bound {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ}
    (B : BlockPartition n k) {B_α α Δ q ρ ε : ℝ}
    (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1)) (hB_pos : 0 < B_α)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) (hε : 0 ≤ ε) {xStar : M}
    (hblk : ∀ j : Fin k, ∃ ε_j : ℝ, 0 ≤ ε_j ∧ ε_j ≤ ε ∧
      ∃ E_j : Set (Fin (B.blocks j).card → M), MeasurableSet E_j ∧
        1 - (1 - 2 * q) / 2 ≤ (Measure.pi fun _ : Fin (B.blocks j).card ↦ P).real E_j ∧
        ∀ Y ∈ E_j, ∀ z : M, empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) xStar -
          empiricalFrechetObjective Y (fun u v ↦ dist u v ^ α) z ≤
          powerVarConst α B_α ^ (1 / (2 - (2 - 2 / α))) * ε_j ^ (2 / (2 - (2 - 2 / α)))) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        powerMomFactor α ρ ^ (-1 / α) * (√(powerVarConst α B_α) * ε) < dist x xStar →
          DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
            ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  obtain ⟨hα_ioc, hα_icc, hρ_pos, hne, hMpos, hK_pos, _⟩ := power_setup_bounds hαρ hB_pos
  have hα0 : 0 < α := zero_lt_one.trans hα_ioc.1
  refine block_hoeffding_power_defeats B hΔ hq hk hρ_pos fun j ↦ ?_
  have : NeZero (B.blocks j).card := ⟨(B.card_pos j).ne'⟩
  obtain ⟨ε_j, hεj_nn, hεj_le, E_j, hEm, hEp, hEb⟩ := hblk j
  refine ⟨E_j, hEm, (by linarith : 1 / 2 + q ≤ 1 - (1 - 2 * q) / 2).trans hEp, fun Y hY x hx ↦
    power_catZero_block_win Y hα_icc hne hMpos (mul_nonneg (Real.sqrt_nonneg _) hε) (fun z ↦ ?_) hx⟩
  have hz := hEb Y hY z; rw [powerVarConst_rpow_mul hα0 hK_pos hεj_nn] at hz
  exact hz.trans (Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) hεj_nn)
    (mul_le_mul_of_nonneg_left hεj_le (Real.sqrt_nonneg _)) hα0.le)

private lemma power_defeats_mono_rad {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ} {B : BlockPartition n k} {η : M → M → ℝ}
    {xStar : M} {Δ ρ R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (hprob : 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, R₁ < dist x xStar →
        DefeatsByFraction B X η (1 / ρ) xStar x ∧ ¬ DefeatsByFraction B X η ρ x xStar}) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, R₂ < dist x xStar →
        DefeatsByFraction B X η (1 / ρ) xStar x ∧ ¬ DefeatsByFraction B X η ρ x xStar} :=
  hprob.trans (measureReal_mono fun _ hX x hx ↦ hX x (hR.trans_lt hx))

private lemma sqrt_block_ratio_le {c q Δ : ℝ} {n k : ℕ} (hq : 0 < q) (hn : 0 < n) (hc : 0 < c)
    (hk_le : (k : ℝ) ≤ c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) :
    √((k : ℝ) / n) ≤ √c / (√2 * q) * √(Real.log (1 / Δ) / n) := by
  have hdiv : (k : ℝ) / n ≤ c / (2 * q ^ 2) * (Real.log (1 / Δ) / n) :=
    (div_le_div_of_nonneg_right hk_le (Nat.cast_pos.mpr hn).le).trans_eq (by ring)
  refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div hc.le, Real.sqrt_mul zero_le_two,
    Real.sqrt_sq hq.le]

private lemma fin_power_mom_radius_of_k_le {M : Type*} [MeasurableSpace M] [PseudoMetricSpace M]
    (P : Measure M) (xStar : M) {A D B_α α Δ q ρ : ℝ} {n k : ℕ}
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hc_le : c ≤ 2)
    (hk_le : (k : ℝ) ≤ c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) :
    powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
        (16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n)) ≤
      powerMomFinConst A D B_α α q ρ * frechetStdDev P xStar * √(Real.log (1 / Δ) / n) := by
  have := hq.1
  have h1_2q : 0 < 1 - 2 * q := by linarith [hq.2]
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h12 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hpre : 0 ≤ powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
      (16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (powerMomFactor_nonneg α ρ) _) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) (frechetStdDev_nonneg P xStar))
  have hsqc : √c / (√2 * q) ≤ 1 / q := by
    calc √c / (√2 * q) ≤ √2 / (√2 * q) :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hc_le) (by positivity)
      _ = 1 / q := by field_simp [h2_ne, hq.1.ne']
  have hsqrt : √((k : ℝ) / n) ≤ (1 / q) * √(Real.log (1 / Δ) / n) :=
    (sqrt_block_ratio_le hq.1 hn hc hk_le).trans
      (mul_le_mul_of_nonneg_right hsqc (Real.sqrt_nonneg _))
  refine ((mul_le_mul_of_nonneg_left hsqrt hpre).trans_eq' (by ring)).trans ?_
  rw [powerMomFinConst_def, Real.sqrt_mul zero_le_two]
  have hrest : 0 ≤ powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
      (16 / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) * frechetStdDev P xStar *
      √(Real.log (1 / Δ) / n) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (powerMomFactor_nonneg α ρ) _)
      (Real.sqrt_nonneg _)) (by positivity)) (frechetStdDev_nonneg P xStar))
      (Real.sqrt_nonneg _)
  calc powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
          (16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar) *
          ((1 / q) * √(Real.log (1 / Δ) / n))
      = 1 * (powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
          (16 / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) * frechetStdDev P xStar *
          √(Real.log (1 / Δ) / n)) := by ring
    _ ≤ √2 * (powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
          (16 / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) * frechetStdDev P xStar *
          √(Real.log (1 / Δ) / n)) := mul_le_mul_of_nonneg_right h12 hrest
    _ = _ := by ring

private lemma curvatureRate_block_le {ζ : ℝ} (_hζ : 0 < ζ) {n k m : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hm_pos : 0 < m) (hmn : m ≤ n) (hm_ge : (n : ℝ) / k ≤ m) :
    curvatureRate ζ m ≤ if ζ < 1 then √((k : ℝ) / n)
      else if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
      else ((k : ℝ) / n) ^ (1 / (2 * ζ)) := by
  have hinv : 1 / (m : ℝ) ≤ (k : ℝ) / n := (one_div_le_one_div_of_le
    (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)) hm_ge).trans_eq (one_div_div _ _)
  have hsqrt : 1 / √(m : ℝ) ≤ √((k : ℝ) / n) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]; exact Real.sqrt_le_sqrt hinv
  rcases lt_trichotomy ζ 1 with hζ_lt | rfl | hζ_gt
  · simp only [curvatureRate_lt_one hζ_lt, hζ_lt, ite_true]; simpa only [one_div] using hsqrt
  · simp only [curvatureRate_one, lt_irrefl (1 : ℝ), ite_false, ite_true]
    exact (div_eq_mul_one_div _ _).trans_le (mul_le_mul (max_le_max le_rfl
      (Real.log_le_log (Nat.cast_pos.mpr hm_pos) (Nat.cast_le.mpr hmn)))
      hsqrt (by positivity) (by positivity))
  · simp only [curvatureRate_gt_one hζ_gt, not_lt.mpr hζ_gt.le, hζ_gt.ne', ite_false]
    rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.inv_rpow (Nat.cast_nonneg m), ← one_div]
    exact Real.rpow_le_rpow (by positivity) hinv (by positivity)

private lemma one_le_log_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ Real.log n := by
  have hlt : Real.exp 1 ≤ (n : ℝ) :=
    Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ n))
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlt

private lemma inf_rate_le {ζ Δ q : ℝ} {n k : ℕ} {c : ℝ} (hζ : 0 < ζ) (hΔ : Δ ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hn : 0 < n) (hc1 : 1 ≤ c)
    (hk_le : (k : ℝ) ≤ c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) :
    (if ζ < 1 then √((k : ℝ) / n) else if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
      else ((k : ℝ) / n) ^ (1 / (2 * ζ))) ≤
      (√c / (√2 * q)) * (if ζ < 1 then √(Real.log (1 / Δ) / n)
        else if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
        else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc1; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt := sqrt_block_ratio_le hq.1 hn hc0 hk_le
  rcases lt_trichotomy ζ 1 with hζ_lt | rfl | hζ_gt
  · simp only [hζ_lt, ite_true]; exact hsqrt
  · simp only [lt_irrefl (1 : ℝ), ite_false, ite_true]
    exact (mul_le_mul_of_nonneg_left hsqrt (zero_le_one.trans (le_max_left _ _))).trans_eq (by ring)
  · simp only [not_lt.mpr hζ_gt.le, hζ_gt.ne', ite_false]
    have hdiv : (k : ℝ) / n ≤ (c / (2 * q ^ 2)) * (Real.log (1 / Δ) / n) :=
      (div_le_div_of_nonneg_right hk_le hn0.le).trans_eq (by ring)
    have hlog : 0 ≤ Real.log (1 / Δ) / n :=
      div_nonneg (Real.log_pos ((one_lt_div hΔ.1).mpr hΔ.2)).le hn0.le
    have h2q2 : 0 < 2 * q ^ 2 := mul_pos two_pos (sq_pos_of_pos hq.1)
    have hpow : ((k : ℝ) / n) ^ (1 / (2 * ζ)) ≤
        (c / (2 * q ^ 2)) ^ (1 / (2 * ζ)) * (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)) :=
      (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans_eq
        (Real.mul_rpow (div_nonneg hc0.le h2q2.le) hlog)
    have hc_rpow : (c / (2 * q ^ 2)) ^ (1 / (2 * ζ)) ≤ √c / (√2 * q) :=
      (Real.rpow_le_rpow_of_exponent_le (by rw [one_le_div h2q2]; nlinarith [hq.1, hq.2])
        (one_div_le_one_div_of_le two_pos (by linarith))).trans_eq ((Real.sqrt_eq_rpow _).symm.trans
        (by rw [Real.sqrt_div hc0.le, Real.sqrt_mul zero_le_two, Real.sqrt_sq hq.1.le]))
    exact hpow.trans (mul_le_mul_of_nonneg_right hc_rpow (Real.rpow_nonneg hlog _))

private lemma inf_power_mom_radius_of_k_le {M : Type*} [MeasurableSpace M] [PseudoMetricSpace M]
    (P : Measure M) (xStar : M) {A ζ B_α α Δ q ρ : ℝ} {n k : ℕ} (hA : 0 < A) (hζ : 0 < ζ)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hn : 0 < n)
    {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hk_le : (k : ℝ) ≤ c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) :
    powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
        (infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
        (if ζ < 1 then √((k : ℝ) / n) else if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
          else ((k : ℝ) / n) ^ (1 / (2 * ζ))) ≤
      powerMomInfConst A B_α α ζ q ρ * frechetStdDev P xStar *
        (if ζ < 1 then √(Real.log (1 / Δ) / n)
          else if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
          else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) := by
  have := hq.1
  have h1_2q : 0 < 1 - 2 * q := by linarith [hq.2]
  have hinf := infConvConst_pos hA hζ
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpre : 0 ≤ powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
      (infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (powerMomFactor_nonneg α ρ) _)
      (Real.sqrt_nonneg _)) (by positivity)) (frechetStdDev_nonneg P xStar)
  have hrate_nn : 0 ≤ if ζ < 1 then √(Real.log (1 / Δ) / n)
      else if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
      else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)) := by
    have := (Real.log_pos ((one_lt_div hΔ.1).mpr hΔ.2)).le
    split_ifs <;> positivity
  have hsqc : √c / (√2 * q) ≤ 1 / q := by
    calc √c / (√2 * q) ≤ √2 / (√2 * q) :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hc2) (by positivity)
      _ = 1 / q := by field_simp [h2_ne, hq.1.ne']
  have hrate_le := (inf_rate_le hζ hΔ hq hn hc1 hk_le).trans
    (mul_le_mul_of_nonneg_right hsqc hrate_nn)
  refine (mul_le_mul_of_nonneg_left hrate_le hpre).trans_eq ?_
  rw [powerMomInfConst_def]
  field_simp [(Real.sqrt_pos.mpr h1_2q).ne', hq.1.ne']

end PowerBlockHelpers

/-! ### Finite- and Infinite-Dimensional Power-Transform Geometric-MoM Theorems -/

section PowerMoMTheorems

variable {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
  [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ}
  (B : BlockPartition n k) (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))

include B hcard

/-- Finite-dimensional exponential concentration (block-count form) around $x^*$ for
$\eta = d^\alpha$ under `(B1)`. -/
theorem thm_fin_power_mom_of_blockCount {A D B_α α Δ q ρ : ℝ}
    (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A D)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
          (16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n)) <
          dist x xStar → DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
            ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  obtain ⟨_, hA1, hA2, hβ, hm, hΔ₀⟩ := power_conv_setup hαρ hB_pos hB_ineq hq
  have hB1' := hasWeakVCEntropy_iff.mp hB1
  have hsqrt : √(2 / ((1 - 2 * q) / 2)) = 2 / √(1 - 2 * q) := by
    rw [div_div_eq_mul_div, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq zero_le_two]
  have hfac : 0 ≤ 16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) := by
    have := hB1'.1; have := hB1'.2.1; have := hΔ₀.1; positivity
  let ε := 16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n)
  have hε_nn : 0 ≤ ε := by have := frechetStdDev_nonneg P xStar; positivity
  refine power_defeats_mono_rad ?_
    (power_mom_of_conv_bound B hαρ hB_pos hΔ hq hk hε_nn fun j ↦ ?_)
  · exact le_of_eq (by dsimp [ε]; ring)
  · have : NeZero (B.blocks j).card := ⟨(B.card_pos j).ne'⟩
    obtain ⟨E_j, hEm, hEp, hEb⟩ :=
      thm_fin_conv_event_half hP2 hA1 hA2 hβ hxStar hB1 hm (B.blocks j).card hΔ₀
    have hεj_nn : 0 ≤ 16 * (24 * √(A * D) + √(2 / ((1 - 2 * q) / 2))) *
        (frechetStdDev P xStar / √((B.blocks j).card : ℝ)) := by
      have := hΔ₀.1; have := frechetStdDev_nonneg P xStar; rw [hsqrt]; positivity
    refine ⟨_, hεj_nn, ?_, E_j, hEm, hEp, fun Y hY z ↦ (hEb Y hY).1 z⟩
    rw [hsqrt, div_eq_mul_inv (frechetStdDev P xStar), ← one_div]
    have hinv : 1 / √((B.blocks j).card : ℝ) ≤ √((k : ℝ) / n) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt (block_card_inv_le B j (hcard j))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv
      (frechetStdDev_nonneg P xStar)) hfac).trans_eq (by dsimp [ε]; ring)

/-- Finite-dimensional exponential concentration around $x^*$ for $\eta = d^\alpha$ under `(B1)`
with $k = \lceil \log(1/\Delta) / (2 q^2) \rceil$ and $\Delta \le e^{-2 q^2}$. -/
theorem thm_fin_power_mom {A D B_α α Δ q ρ : ℝ}
    (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A D)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomFinConst A D B_α α q ρ * frechetStdDev P xStar *
          √(Real.log (1 / Δ) / n) < dist x xStar →
        DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
          ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} :=
  power_defeats_mono_rad (fin_power_mom_radius_of_k_le P xStar hq
    (ceil_mom_pos_and_le_n B hΔ hq hk_eq.symm.le).2 zero_lt_two le_rfl
    (ceil_blockCount_le_two_mul hΔ.1 hΔ_le hq hk_eq))
    (thm_fin_power_mom_of_blockCount B hcard hαρ hB_pos hP2 hxStar hB_ineq hB1 hΔ hq hk_eq.symm.le)

/-- Exact-integer-ceiling specialization of `thm_fin_power_mom` recovering `powerMomFinConst`. -/
theorem thm_fin_power_mom_of_eq {A D B_α α Δ q ρ : ℝ}
    (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A D)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hk_eq : (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomFinConst A D B_α α q ρ * frechetStdDev P xStar *
          √(Real.log (1 / Δ) / n) < dist x xStar →
        DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
          ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := Nat.ceil_le.mpr hk_eq.ge
  have hrad := fin_power_mom_radius_of_k_le (A := A) (D := D) (B_α := B_α) (α := α) (ρ := ρ)
    P xStar hq (ceil_mom_pos_and_le_n B hΔ hq hk_ge).2 zero_lt_one one_le_two
    (by rw [one_mul]; exact hk_eq.le)
  exact power_defeats_mono_rad hrad
    (thm_fin_power_mom_of_blockCount B hcard hαρ hB_pos hP2 hxStar hB_ineq hB1 hΔ hq hk_ge)

/-- Infinite-dimensional exponential concentration (block-count form) around $x^*$ for
$\eta = d^\alpha$ under `(B2)` across all $\zeta > 0$. -/
theorem thm_inf_power_mom_of_blockCount {A ζ B_α α Δ q ρ : ℝ}
    (hζ : 0 < ζ) (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A ζ)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomFactor α ρ ^ (-1 / α) * √(powerVarConst α B_α) *
          (infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
          (if ζ < 1 then √((k : ℝ) / n) else if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
            else ((k : ℝ) / n) ^ (1 / (2 * ζ))) < dist x xStar →
        DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
          ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  obtain ⟨hk_pos, hn_pos⟩ := ceil_mom_pos_and_le_n B hΔ hq hk
  obtain ⟨_, hA1, hA2, hβ, hm, hΔ₀⟩ := power_conv_setup hαρ hB_pos hB_ineq hq
  have hB2' := hasCurvatureEntropy_iff.mp hB2; have hinf := infConvConst_pos hB2'.1 hB2'.2.1
  have hsqrt : 1 / √((1 - 2 * q) / 2) = √2 / √(1 - 2 * q) := by
    rw [Real.sqrt_div (by linarith [hq.2] : 0 ≤ 1 - 2 * q), one_div_div]
  let rate := if ζ < 1 then √((k : ℝ) / n) else if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
    else ((k : ℝ) / n) ^ (1 / (2 * ζ))
  let ε := (infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar * rate
  have hε_nn : 0 ≤ ε := by
    have := frechetStdDev_nonneg P xStar; dsimp [ε, rate]; split_ifs <;> positivity
  refine power_defeats_mono_rad ?_
    (power_mom_of_conv_bound B hαρ hB_pos hΔ hq hk hε_nn fun j ↦ ?_)
  · exact le_of_eq (by dsimp [ε, rate]; ring)
  · have : NeZero (B.blocks j).card := ⟨(B.card_pos j).ne'⟩
    obtain ⟨E_j, hEm, hEp, hEb⟩ :=
      thm_inf_conv_event_div_sqrt_two hP2 hA1 hA2 hβ hxStar hB2 hm (B.blocks j).card hΔ₀
    have hmn : (B.blocks j).card ≤ n :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans B.sum_card_le
    have hrate := curvatureRate_block_le hζ hk_pos hn_pos (B.card_pos j) hmn (hcard j)
    have hεj_nn : 0 ≤ infConvConst A ζ / √2 * curvatureRate ζ (B.blocks j).card *
        (frechetStdDev P xStar / √((1 - 2 * q) / 2)) := by
      have := hinf.le; have := curvatureRate_pos hB2'.2.1 (B.blocks j).card
      have := frechetStdDev_nonneg P xStar; positivity
    refine ⟨_, hεj_nn, ?_, E_j, hEm, hEp, fun Y hY z ↦ (hEb Y hY).1 z⟩
    have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [div_eq_mul_inv (frechetStdDev P xStar), ← one_div, hsqrt]
    have hfac : 0 ≤ infConvConst A ζ * (frechetStdDev P xStar / √(1 - 2 * q)) := by
      have := frechetStdDev_nonneg P xStar; positivity
    calc infConvConst A ζ / √2 * curvatureRate ζ (B.blocks j).card *
            (frechetStdDev P xStar * (√2 / √(1 - 2 * q)))
        = infConvConst A ζ * (frechetStdDev P xStar / √(1 - 2 * q)) *
            curvatureRate ζ (B.blocks j).card := by field_simp [h2_ne]
      _ ≤ infConvConst A ζ * (frechetStdDev P xStar / √(1 - 2 * q)) * rate :=
          mul_le_mul_of_nonneg_left hrate hfac
      _ = ε := by dsimp [ε]; ring

/-- Infinite-dimensional exponential concentration around $x^*$ for $\eta = d^\alpha$ under `(B2)`
across all $\zeta > 0$ with $k = \lceil \log(1/\Delta) / (2 q^2) \rceil$ and
$\Delta \le e^{-2 q^2}$. -/
theorem thm_inf_power_mom {A ζ B_α α Δ q ρ : ℝ}
    (hζ : 0 < ζ) (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A ζ)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomInfConst A B_α α ζ q ρ * frechetStdDev P xStar *
          (if ζ < 1 then √(Real.log (1 / Δ) / n)
            else if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
            else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) < dist x xStar →
        DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
          ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} :=
  power_defeats_mono_rad (inf_power_mom_radius_of_k_le P xStar (hasCurvatureEntropy_iff.mp hB2).1
    hζ hΔ hq (ceil_mom_pos_and_le_n B hΔ hq hk_eq.symm.le).2 one_le_two le_rfl
    (ceil_blockCount_le_two_mul hΔ.1 hΔ_le hq hk_eq))
    (thm_inf_power_mom_of_blockCount B hcard hζ hαρ hB_pos hP2 hxStar hB_ineq hB2 hΔ hq
      hk_eq.symm.le)

/-- Specialization of `thm_inf_power_mom` at $\zeta = 1$ and $n \ge 3$ exposing `Real.log n`. -/
theorem thm_inf_power_mom_log {A B_α α Δ q ρ : ℝ}
    (hn3 : 3 ≤ n) (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A 1)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomInfConst A B_α α 1 q ρ * frechetStdDev P xStar *
          (Real.log n * √(Real.log (1 / Δ) / n)) < dist x xStar →
        DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
          ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  simpa only [lt_irrefl (1 : ℝ), ite_false, ite_true,
    max_eq_right (one_le_log_of_three_le hn3)] using
    thm_inf_power_mom B hcard zero_lt_one hαρ hB_pos hP2 hxStar hB_ineq hB2 hΔ hΔ_le hq hk_eq

/-- Specialization of `thm_inf_power_mom` to $0 < \zeta < 1$ exposing $\sqrt{\log(1/\Delta) / n}$.
-/
theorem thm_inf_power_mom_lt_one {A ζ B_α α Δ q ρ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A ζ)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomInfConst A B_α α ζ q ρ * frechetStdDev P xStar *
          √(Real.log (1 / Δ) / n) < dist x xStar →
        DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
          ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  simpa only [hζ1, ite_true] using
    thm_inf_power_mom B hcard hζ0 hαρ hB_pos hP2 hxStar hB_ineq hB2 hΔ hΔ_le hq hk_eq

/-- Exact-integer-ceiling specialization of `thm_inf_power_mom` recovering `powerMomInfConst`. -/
theorem thm_inf_power_mom_of_eq {A ζ B_α α Δ q ρ : ℝ}
    (hζ : 0 < ζ) (hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1))
    (hB_pos : 0 < B_α) (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB_ineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α B_α) (2 - 2 / α) A ζ)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hk_eq : (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, powerMomInfConst A B_α α ζ q ρ * frechetStdDev P xStar *
          (if ζ < 1 then √(Real.log (1 / Δ) / n)
            else if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
            else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) < dist x xStar →
        DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
          ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := Nat.ceil_le.mpr hk_eq.ge
  have hrad := inf_power_mom_radius_of_k_le (B_α := B_α) (α := α) (ρ := ρ)
    P xStar (hasCurvatureEntropy_iff.mp hB2).1 hζ hΔ hq
    (ceil_mom_pos_and_le_n B hΔ hq hk_ge).2 le_rfl one_le_two (by rw [one_mul]; exact hk_eq.le)
  exact power_defeats_mono_rad hrad
    (thm_inf_power_mom_of_blockCount B hcard hζ hαρ hB_pos hP2 hxStar hB_ineq hB2 hΔ hq hk_ge)

end PowerMoMTheorems

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section JointNonVacuity

private lemma hasCurvatureEntropy_one_of_hasWeakVCEntropy {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {P : Measure M} {η : M → M → ℝ} {xStar : M} {K β A D : ℝ}
    (hB1 : HasWeakVCEntropy P η xStar K β A D) : HasCurvatureEntropy P η xStar K β (D * A) 1 := by
  obtain ⟨hA, hD, hcov⟩ := hasWeakVCEntropy_iff.mp hB1; rw [hasCurvatureEntropy_iff]
  refine ⟨mul_pos hD hA, one_pos, fun δ hδ n _ X τ hτ hτ_le ↦ ?_⟩
  obtain ⟨hne, hle⟩ := hcov δ hδ n X τ hτ hτ_le; refine ⟨hne, ?_⟩
  rcases Nat.eq_zero_or_pos (Metric.externalCoveringNumber
      (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
      (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ)).toNat with
      hN0 | hN_pos
  · rw [hN0, Nat.cast_zero, Real.log_zero]; positivity
  · have hlog := Real.log_le_log (Nat.cast_pos.mpr hN_pos) hle
    have hAτ : 0 < A / τ := div_pos hA hτ; rw [Real.log_rpow hAτ] at hlog
    have hlin : Real.log (A / τ) ≤ A / τ := (Real.log_le_sub_one_of_pos hAτ).trans (by linarith)
    have hsq : A / τ ≤ A / τ ^ (2 * (1 : ℝ)) := by
      rw [mul_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        div_le_div_iff₀ hτ (sq_pos_of_pos hτ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith : τ ^ 2 ≤ τ) hA.le
    exact hlog.trans ((mul_le_mul_of_nonneg_left (hlin.trans hsq) hD.le).trans_eq
      (mul_div_assoc' D A (τ ^ (2 * (1 : ℝ)))))

private lemma hasMetricBallEntropy_real_zero : HasMetricBallEntropy (0 : ℝ) 4 1 := by
  rw [hasMetricBallEntropy_iff]; refine ⟨by norm_num, one_pos, fun r τ hτ hτr ↦ ?_⟩
  have hr0 : 0 ≤ r := hτ.le.trans hτr
  have hfin := TauCeti.coveringNumber_le_of_subset_closedBall (E := ℝ)
    (A := Metric.closedBall (0 : ℝ) r) (x := 0) (r := Real.toNNReal r)
    (ε := Real.toNNReal τ) (Real.toNNReal_pos.mpr hτ).ne' (by simp [Real.coe_toNNReal r hr0])
  rw [Module.finrank_self ℝ, pow_one] at hfin
  have hcov_lt_top : Metric.coveringNumber (Real.toNNReal τ) (Metric.closedBall (0 : ℝ) r) ≠ ⊤ :=
    fun htop ↦ by
    rw [htop, show ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ from rfl, top_le_iff] at hfin
    exact (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.div_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
      (ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hτ).ne')⟩) hfin
  obtain ⟨hne, hnat⟩ := enat_ne_top_and_toNat_le_of_le
    (Metric.externalCoveringNumber_le_coveringNumber _ _) hcov_lt_top
  have hrhs : (1 + 2 * (r.toNNReal : ℝ≥0∞) / (τ.toNNReal : ℝ≥0∞)) =
      ENNReal.ofReal (1 + 2 * r / τ) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr0,
      Real.coe_toNNReal τ hτ.le, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_div_of_pos hτ, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  have hcov_le : ((Metric.coveringNumber (Real.toNNReal τ)
      (Metric.closedBall (0 : ℝ) r)).toNat : ℝ) ≤ 1 + 2 * r / τ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_natCast, ← hrhs]
    rw [← ENat.natCast_toNat hcov_lt_top] at hfin; simpa only [ENat.toENNReal_coe] using hfin
  have h1r : 1 ≤ r / τ := (one_le_div hτ).mpr hτr
  exact ⟨hne, hnat.trans (hcov_le.trans (by
    rw [Real.rpow_one, mul_div_assoc, mul_div_assoc]; linarith))⟩

private lemma rpow_three_halves_add_ge_two (x : ℝ) :
    (2 : ℝ) ≤ |x + 1| ^ (3 / 2 : ℝ) + |x - 1| ^ (3 / 2 : ℝ) := by
  let u := √(|x + 1|); let v := √(|x - 1|)
  have hu := Real.sqrt_nonneg |x + 1|; have hv := Real.sqrt_nonneg |x - 1|
  have huv : 2 ≤ u ^ 2 + v ^ 2 := by
    rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    simpa only [show x + 1 - (x - 1) = (2 : ℝ) by ring,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using abs_sub (x + 1) (x - 1)
  have hr (a : ℝ) (ha : 0 ≤ a) : a ^ (3 / 2 : ℝ) = (√a) ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul ha,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hr _ (abs_nonneg _), hr _ (abs_nonneg _)]
  nlinarith [sq_nonneg (u - 1), sq_nonneg (v - 1), mul_nonneg (sq_nonneg (u - 1)) hu,
    mul_nonneg (sq_nonneg (v - 1)) hv]

/-- Intended-domain joint non-vacuity witness for `thm_fin_power_mom` and `thm_inf_power_mom`
on $\mathbb{R}$ with $P = \frac{1}{2}\delta_0 + \frac{1}{4}\delta_{-1} + \frac{1}{4}\delta_1$,
$\alpha = 3/2$, $\rho = 1/64$, $B_\alpha = 1/2$, $n = 100$, $k = 10$, $q = 1/4$,
$\Delta = e^{-5/4}$. -/
theorem powerGeometricMoM_joint_nonvacuity :
    let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
    let B : BlockPartition 100 10 := canonicalBlockPartition 10 10
    let α : ℝ := 3 / 2; let ρ : ℝ := 1 / 64; let B_α : ℝ := 1 / 2
    let q : ℝ := 1 / 4; let Δ : ℝ := Real.exp (-(5 / 4 : ℝ)); let xStar : ℝ := 0
    IsProbabilityMeasure P ∧ HasFiniteDistanceMoment 2 P ∧
      IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar ∧
      frechetStdDev P xStar = √(1 / 2) ∧ 0 < frechetStdDev P xStar ∧
      (∀ x : ℝ, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P) ∧
      1 / 2 ≤ powerGeodesicInfGap P α xStar ∧
      HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar (powerVarConst α B_α) (2 - 2 / α) 2 2 ∧
      HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
        (powerVarConst α B_α) (2 - 2 / α) 4 1 ∧
      1 - Δ ≤ (Measure.pi fun _ : Fin 100 ↦ P).real
        {X : Fin 100 → ℝ | ∀ x : ℝ,
          powerMomFinConst 2 2 B_α α q ρ * frechetStdDev P xStar *
              √(Real.log (1 / Δ) / 100) < dist x xStar →
            DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
              ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} ∧
      1 - Δ ≤ (Measure.pi fun _ : Fin 100 ↦ P).real
        {X : Fin 100 → ℝ | ∀ x : ℝ,
          powerMomInfConst 4 B_α α 1 q ρ * frechetStdDev P xStar *
              (Real.log 100 * √(Real.log (1 / Δ) / 100)) < dist x xStar →
            DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
              ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar} := by
  dsimp only
  let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
  let B : BlockPartition 100 10 := canonicalBlockPartition 10 10
  let α : ℝ := 3 / 2; let ρ : ℝ := 1 / 64; let B_α : ℝ := 1 / 2
  let q : ℝ := 1 / 4; let Δ : ℝ := Real.exp (-(5 / 4 : ℝ)); let xStar : ℝ := 0
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) ENNReal.one_ne_top, ENNReal.toReal_add (by simp)
      (by simp), ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_one]; simp; norm_num⟩
  have hdir (f : ℝ → ℝ) (a : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤) : Integrable f (c • Measure.dirac a) :=
    (integrable_dirac (f := f) (a := a) eNorm_lt_top).smul_measure hc
  have hint_all (f : ℝ → ℝ) : Integrable f P :=
    ((hdir f 0 _ (by simp)).add_measure (hdir f (-1) _ (by simp))).add_measure
      (hdir f 1 _ (by simp))
  have hint_eq (f : ℝ → ℝ) : ∫ y, f y ∂P =
      (1 / 2 : ℝ) * f 0 + (1 / 4 : ℝ) * f (-1) + (1 / 4 : ℝ) * f 1 := by
    dsimp only [P]
    rw [integral_add_measure ((hdir f 0 _ (by simp)).add_measure (hdir f (-1) _ (by simp)))
        (hdir f 1 _ (by simp)), integral_add_measure (hdir f 0 _ (by simp))
        (hdir f (-1) _ (by simp)), integral_smul_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]; simp [smul_eq_mul]
  have hP2 : HasFiniteDistanceMoment 2 P := hasFiniteDistanceMoment_two_iff.mpr ⟨0, hint_all _⟩
  have hσ_eq : frechetStdDev P xStar = √(1 / 2) := by
    rw [frechetStdDev_def, frechetVariance_def, hint_eq]; simp [xStar, Real.dist_eq]; norm_num
  have hσ_pos : 0 < frechetStdDev P xStar := by rw [hσ_eq]; positivity
  have hF_diff : ∀ x : ℝ, (1 / 2 : ℝ) * dist x xStar ^ α ≤
      ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P := fun x ↦ by
    rw [integral_sub (hint_all _) (hint_all _), hint_eq, hint_eq]
    simp only [xStar, Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_zero, abs_one, Real.one_rpow]
    have h_abs := rpow_three_halves_add_ge_two x
    rw [show x - (-1 : ℝ) = x + 1 by ring]; dsimp only [α]
    rw [Real.zero_rpow (by norm_num)]; linarith
  have hB_ineq : ∀ x : ℝ, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P :=
    fun x ↦ by have := hF_diff x; dsimp only [B_α]; linarith
  have hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar := by
    rw [isGeneralFrechetMean_iff]; refine ⟨fun x ↦ hint_all _, fun x ↦ ?_⟩
    have h := hF_diff x; rw [integral_sub (hint_all _) (hint_all _)] at h
    have : 0 ≤ (1 / 2 : ℝ) * dist x xStar ^ α := by positivity
    simp only [frechetObjective_apply]; linarith
  have hgap : 1 / 2 ≤ powerGeodesicInfGap P α xStar := by
    rw [powerGeodesicInfGap_def]; refine le_csInf ⟨_, (1 : ℝ), by norm_num, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hd : 0 < dist x xStar ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hx) _
    let F := frechetObjective P (fun u y ↦ dist u y ^ α)
    let r (t : ℝ) := (F (TauCeti.catZeroGeodesic xStar x t) -
      (t ^ (α / 2) + (1 - t) ^ (α / 2)) * F xStar) / (t ^ (α / 2) * dist x xStar ^ α)
    have hbdd : BddAbove (r '' Ioc 0 1) := ⟨(F x - F xStar) / dist x xStar ^ α, by
      rintro _ ⟨t, ht, rfl⟩
      have hpt (y : ℝ) : dist (TauCeti.catZeroGeodesic xStar x t) y ^ α ≤
          (1 - t) ^ (α / 2) * dist xStar y ^ α + t ^ (α / 2) * dist x y ^ α := by
        have h := thm_gen_CN_catZeroGeodesic xStar x (α := α) ⟨by norm_num, by norm_num⟩
          le_rfl ⟨ht.1.le, ht.2⟩ y
        rw [add_zero, Real.one_rpow, one_mul] at h
        have := sub_nonneg.mpr ht.2; have := ht.1.le; exact h.trans (sub_le_self _ (by positivity))
      have hint := integral_mono (hint_all _)
        (((hint_all _).const_mul _).add ((hint_all _).const_mul _)) hpt
      simp only [Pi.add_apply] at hint
      rw [integral_add ((hint_all _).const_mul _) ((hint_all _).const_mul _),
        integral_const_mul, integral_const_mul] at hint
      have hsub : ∫ y, dist (TauCeti.catZeroGeodesic xStar x t) y ^ α ∂P -
            (t ^ (α / 2) + (1 - t) ^ (α / 2)) * ∫ y, dist xStar y ^ α ∂P ≤
          t ^ (α / 2) * (∫ y, dist x y ^ α ∂P - ∫ y, dist xStar y ^ α ∂P) := by linarith
      dsimp only [r, F]; simp only [frechetObjective_apply]
      rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht.1 _) hd) hd]
      exact (mul_le_mul_of_nonneg_right hsub hd.le).trans_eq (by ring)⟩
    have h1m : (F x - F xStar) / dist x xStar ^ α ∈ r '' Ioc 0 1 := ⟨1, ⟨zero_lt_one, le_rfl⟩,
      by simp [r, F, TauCeti.catZeroGeodesic_one, Real.zero_rpow (by norm_num : α / 2 ≠ 0)]⟩
    have h1g : 1 / 2 ≤ (F x - F xStar) / dist x xStar ^ α := by
      dsimp only [F]; rw [le_div_iff₀ hd, frechetObjective_apply, frechetObjective_apply,
        ← integral_sub (hint_all _) (hint_all _)]; exact hF_diff x
    rw [powerGeodesicGap_def]; exact h1g.trans (le_csSup hbdd h1m)
  have hB1_raw := prop_npc_cover hP2 ⟨by norm_num, by norm_num⟩ hxStar
    (hasVarianceInequality_power (α := α) (B_α := B_α) ⟨by norm_num, by norm_num⟩
      (by norm_num) hB_ineq) hasMetricBallEntropy_real_zero
  have h4pow : (4 : ℝ) ^ (α - 1) = 2 := by
    dsimp only [α]; rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4pow, show (1 : ℝ) / (α - 1) = 2 by dsimp [α]; norm_num] at hB1_raw
  have hB2_raw := hasCurvatureEntropy_one_of_hasWeakVCEntropy hB1_raw
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hB2_raw
  have hΔ : Δ ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2) := Real.exp_le_exp.mpr (by dsimp [q]; norm_num)
  have hq : q ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hk_eq : 10 = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ := by
    rw [show (1 / (2 * q ^ 2)) * Real.log (1 / Δ) = (10 : ℝ) by
      dsimp [q, Δ]; rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; norm_num]; norm_num
  have hcard := uniform_card_ge_div (by norm_num)
    (isUniformBlockPartition_canonicalBlockPartition 10 10)
  have hαρ : (α ∈ Ioo (1 : ℝ) 2 ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (α = 2 ∧ ρ = 1) :=
    Or.inl ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  exact ⟨hP_prob, hP2, hxStar, hσ_eq, hσ_pos, hB_ineq, hgap, hB1_raw, hB2_raw,
    thm_fin_power_mom B hcard hαρ (by norm_num) hP2 hxStar hB_ineq hB1_raw hΔ hΔ_le hq hk_eq,
    thm_inf_power_mom_log B hcard (by norm_num) hαρ (by norm_num) hP2 hxStar hB_ineq hB2_raw
      hΔ hΔ_le hq hk_eq⟩

end JointNonVacuity

end Papers.arxiv_2211_17155

end
