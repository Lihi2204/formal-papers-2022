module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08443.Defs
public import PaperLib.Analysis.Semigroups.ComplexDual
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2207_08443.KreissCesaro
import Papers.arxiv_2207_08443.LpOrbitIntegral
import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Dyadic Duality Interpolation and Main $L^p$ Semigroup Growth Rate (`Section 3`)

This module formalizes Lemma 3.4, Remark 3.5, and Theorem 3.1 of Section 3 (`main.tex:413-525`)
of `arXiv:2207.08443` (L. Arnold and C. Coine, *Growth rate of eventually positive Kreiss bounded
$C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ. 2022), proved under standard Lean
axioms:

1. **Dyadic duality interpolation** (`norm_semigroup_isBigO_div_log_rpow`,
   `norm_semigroup_isBigO_t_div_log_max`): `Lemma 3.4` and `Remark 3.5`, proving $\|S_t\| =
   \mathcal{O}(f(t) / (\log t)^{1/p})$ and
   $\|S_t\| = \mathcal{O}(t / (\log t)^{\max\{1/p, 1/q\}})$ on reflexive complex Banach spaces.
2. **Main $L^p$ growth theorem** (`maintheorem_lp_growth_of_cesaroBounded`,
   `maintheorem_lp_growth`, `maintheorem_lp_growth_of_positive`): `Theorem 3.1`, proving
   $\|S_t\| = \mathcal{O}(t / (\log t)^{\max\{1/p, 1/q\}})$ for uniformly eventually positive
   Kreiss-bounded $C_0$-semigroups on `Lp ℂ p μ` ($1 < p < \infty$, `[SigmaFinite μ]`).

## Main declarations

- `Papers.arxiv_2207_08443.norm_semigroup_isBigO_div_log_rpow`
- `Papers.arxiv_2207_08443.norm_semigroup_isBigO_t_div_log_max`
- `Papers.arxiv_2207_08443.maintheorem_lp_growth_of_cesaroBounded`
- `Papers.arxiv_2207_08443.maintheorem_lp_growth`
- `Papers.arxiv_2207_08443.maintheorem_lp_growth_of_positive`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
-  (`main.tex:469-508`): `norm_semigroup_isBigO_div_log_rpow`.
-  (`main.tex:510-516`): `norm_semigroup_isBigO_t_div_log_max`.
-  (`main.tex:413-417`, `523-525`): `maintheorem_lp_growth`,
  `maintheorem_lp_growth_of_cesaroBounded`, `maintheorem_lp_growth_of_positive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08443

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Dyadic Duality Interpolation on Reflexive Banach Spaces (`Lemma 3.4` & `Remark 3.5`) -/

section ReflexiveLogInterpolation

private lemma two_pow_le_of_le_floor_log {t : ℝ} (ht : 2 ≤ t) {l : ℕ}
    (hl : l ≤ ⌊Real.log t / Real.log 2⌋₊) :
    ((2 : ℕ) ^ l : ℝ) ≤ t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hle_div : (l : ℝ) ≤ Real.log t / Real.log 2 :=
    (Nat.cast_le.mpr hl).trans (Nat.floor_le (div_nonneg hlogt.le hlog2.le))
  have hmul : (l : ℝ) * Real.log 2 ≤ Real.log t := (le_div_iff₀ hlog2).mp hle_div
  have hpow : (2 : ℝ) ^ l = Real.exp ((l : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have he : ((2 : ℕ) ^ l : ℝ) = (2 : ℝ) ^ l := by norm_cast
  rw [he, hpow]
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (by linarith))

private lemma le_two_mul_floor_div_log_two {t : ℝ} (ht : 4 ≤ t) :
    Real.log t / Real.log 2 ≤ 2 * (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_two_le : (2 : ℝ) ≤ Real.log t / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_rpow zero_lt_two]
    exact Real.log_le_log (by norm_num) (by norm_num at *; linarith)
  have h_one_le : (1 : ℝ) ≤ (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by
    have hfl : 1 ≤ ⌊Real.log t / Real.log 2⌋₊ := Nat.le_floor (by linarith)
    exact_mod_cast hfl
  have hlt : Real.log t / Real.log 2 < (⌊Real.log t / Real.log 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

private lemma one_le_floor_div_log_two_of_le {t : ℝ} (ht : 4 ≤ t) :
    (1 : ℝ) ≤ (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 1 ≤ ⌊Real.log t / Real.log 2⌋₊ := Nat.le_floor <| by
    rw [le_div_iff₀ hlog2]
    calc ((1 : ℕ) : ℝ) * Real.log 2 = Real.log 2 := by simp
      _ ≤ Real.log t := Real.log_le_log zero_lt_two (by linarith)
  exact_mod_cast h1

private lemma floor_log_inv_rpow_le {t p : ℝ} (ht : 4 ≤ t) (hp : 0 < p) :
    ((⌊Real.log t / Real.log 2⌋₊ : ℝ) ^ (1 / p))⁻¹ ≤
      (2 * Real.log 2) ^ (1 / p) * (Real.log t ^ (1 / p))⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hL_pos : 0 < (⌊Real.log t / Real.log 2⌋₊ : ℝ) :=
    zero_lt_one.trans_le (one_le_floor_div_log_two_of_le ht)
  have h1 : Real.log t ≤ (2 * Real.log 2) * (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (le_two_mul_floor_div_log_two ht) hlog2.le
    rwa [div_mul_cancel₀ _ hlog2.ne', mul_assoc,
      mul_comm (⌊Real.log t / Real.log 2⌋₊ : ℝ), ← mul_assoc] at h2
  have hlog_inv : (⌊Real.log t / Real.log 2⌋₊ : ℝ)⁻¹ ≤
      (2 * Real.log 2) * (Real.log t)⁻¹ := by
    rw [inv_eq_one_div, div_le_iff₀ hL_pos]
    calc (1 : ℝ) = Real.log t * (Real.log t)⁻¹ := (mul_inv_cancel₀ hlogt_pos.ne').symm
      _ ≤ ((2 * Real.log 2) * (⌊Real.log t / Real.log 2⌋₊ : ℝ)) * (Real.log t)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlogt_pos.le)
      _ = (2 * Real.log 2) * (Real.log t)⁻¹ * (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by ring
  calc ((⌊Real.log t / Real.log 2⌋₊ : ℝ) ^ (1 / p))⁻¹
      = ((⌊Real.log t / Real.log 2⌋₊ : ℝ)⁻¹) ^ (1 / p) :=
        (Real.inv_rpow hL_pos.le _).symm
    _ ≤ ((2 * Real.log 2) * (Real.log t)⁻¹) ^ (1 / p) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) hlog_inv (one_div_nonneg.mpr hp.le)
    _ = (2 * Real.log 2) ^ (1 / p) * ((Real.log t)⁻¹) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hlogt_pos.le)
    _ = (2 * Real.log 2) ^ (1 / p) * (Real.log t ^ (1 / p))⁻¹ := by
        rw [Real.inv_rpow hlogt_pos.le]

private lemma integral_rpow_norm_add_le_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} {x : X} {t : ℝ} (ht : 2 ≤ t)
    {p : ℝ} (hp : 1 < p) :
    let L : ℕ := ⌊Real.log t / Real.log 2⌋₊
    ∑ l ∈ Finset.range L,
        ∫ u in (t - ((2 : ℕ) ^ (l + 1) : ℝ))..(t - ((2 : ℕ) ^ l : ℝ)),
          ‖S.realOperator u x‖ ^ p ≤
      ∫ u in (0 : ℝ)..t, ‖S.realOperator u x‖ ^ p := by
  intro L
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hcont : Continuous (fun u : ℝ ↦ ‖S.realOperator u x‖ ^ p) :=
    (S.continuous_realOperator_apply x).norm.rpow_const fun _ ↦ Or.inr hp0
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ ↦ ‖S.realOperator u x‖ ^ p) volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have htele : ∀ m : ℕ, m ≤ L →
      ∑ l ∈ Finset.range m,
          ∫ u in (t - ((2 : ℕ) ^ (l + 1) : ℝ))..(t - ((2 : ℕ) ^ l : ℝ)),
            ‖S.realOperator u x‖ ^ p =
        ∫ u in (t - ((2 : ℕ) ^ m : ℝ))..(t - (1 : ℝ)), ‖S.realOperator u x‖ ^ p := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  rw [htele L le_rfl]
  have h2L : ((2 : ℕ) ^ L : ℝ) ≤ t := two_pow_le_of_le_floor_log ht le_rfl
  have h0_le : 0 ≤ t - ((2 : ℕ) ^ L : ℝ) := sub_nonneg.mpr h2L
  have hlo_le : t - ((2 : ℕ) ^ L : ℝ) ≤ t - (1 : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 : ℕ) ^ L : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hhi_le : t - (1 : ℝ) ≤ t := by linarith
  have hnn : ∀ u : ℝ, 0 ≤ ‖S.realOperator u x‖ ^ p := fun u ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hsplit1 : ∫ u in (0 : ℝ)..t, ‖S.realOperator u x‖ ^ p =
      (∫ u in (0 : ℝ)..(t - ((2 : ℕ) ^ L : ℝ)), ‖S.realOperator u x‖ ^ p) +
        (∫ u in (t - ((2 : ℕ) ^ L : ℝ))..t, ‖S.realOperator u x‖ ^ p) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hsplit2 : ∫ u in (t - ((2 : ℕ) ^ L : ℝ))..t, ‖S.realOperator u x‖ ^ p =
      (∫ u in (t - ((2 : ℕ) ^ L : ℝ))..(t - (1 : ℝ)), ‖S.realOperator u x‖ ^ p) +
        (∫ u in (t - (1 : ℝ))..t, ‖S.realOperator u x‖ ^ p) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hp1_nn : 0 ≤ ∫ u in (0 : ℝ)..(t - ((2 : ℕ) ^ L : ℝ)), ‖S.realOperator u x‖ ^ p :=
    intervalIntegral.integral_nonneg h0_le fun u _ ↦ hnn u
  have hp2_nn : 0 ≤ ∫ u in (t - (1 : ℝ))..t, ‖S.realOperator u x‖ ^ p :=
    intervalIntegral.integral_nonneg hhi_le fun u _ ↦ hnn u
  linarith

private lemma intervalIntegral_mul_le_rpow_mul_rpow {a b p q : ℝ} (hab : a ≤ b)
    (hpq : p.HolderConjugate q) {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hg₁_nn : ∀ s, 0 ≤ g₁ s) (hg₂_nn : ∀ s, 0 ≤ g₂ s) :
    ∫ s in a..b, g₁ s * g₂ s ≤
      (∫ s in a..b, g₁ s ^ p) ^ (1 / p) * (∫ s in a..b, g₂ s ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  simp_rw [← integral_indicator measurableSet_Ioc]
  have hind_mul : (fun s : ℝ ↦ (Ioc a b).indicator (fun u ↦ g₁ u * g₂ u) s) =
      fun s : ℝ ↦ (Ioc a b).indicator g₁ s * (Ioc a b).indicator g₂ s := by
    ext s; by_cases hs : s ∈ Ioc a b <;> simp [hs]
  have hind_p : (fun s : ℝ ↦ (Ioc a b).indicator (fun u ↦ g₁ u ^ p) s) =
      fun s : ℝ ↦ ((Ioc a b).indicator g₁ s) ^ p := by
    ext s; by_cases hs : s ∈ Ioc a b <;> simp [hs, Real.zero_rpow hp0.ne']
  have hind_q : (fun s : ℝ ↦ (Ioc a b).indicator (fun u ↦ g₂ u ^ q) s) =
      fun s : ℝ ↦ ((Ioc a b).indicator g₂ s) ^ q := by
    ext s; by_cases hs : s ∈ Ioc a b <;> simp [hs, Real.zero_rpow hq0.ne']
  rw [hind_mul, hind_p, hind_q]
  have hμ_fin : volume (Ioc a b) ≠ ∞ := measure_Ioc_lt_top.ne
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hg₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hg₂.continuousOn
  have hmem₁ : MemLp ((Ioc a b).indicator g₁) (ENNReal.ofReal p) volume :=
    TauCeti.memLp_indicator_of_continuousOn_of_norm_le measurableSet_Ioc hμ_fin
      hg₁.continuousOn fun s hs ↦ hM₁ s (Ioc_subset_Icc_self hs)
  have hmem₂ : MemLp ((Ioc a b).indicator g₂) (ENNReal.ofReal q) volume :=
    TauCeti.memLp_indicator_of_continuousOn_of_norm_le measurableSet_Ioc hμ_fin
      hg₂.continuousOn fun s hs ↦ hM₂ s (Ioc_subset_Icc_self hs)
  exact MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun s ↦ Set.indicator_nonneg (fun _ _ ↦ hg₁_nn _) s)
    (Eventually.of_forall fun s ↦ Set.indicator_nonneg (fun _ _ ↦ hg₂_nn _) s)
    hmem₁ hmem₂

private lemma norm_semigroup_apply_rpow_le_of_duality {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {p q Cstar ft : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q) (hCstar : 0 ≤ Cstar)
    {t : ℝ} (ht : 2 ≤ t) (x : X)
    (hx_bd : ∫ u in (0 : ℝ)..t, ‖S.realOperator u x‖ ^ p ≤ ft ^ p * ‖x‖ ^ p)
    (hxstar_bd : ∀ (xstar : StrongDual ℂ X) (b : ℝ), 1 ≤ b → b ≤ t →
      ∫ s in (0 : ℝ)..b, ‖(S.complexDualSemigroup hS hrefl).realOperator s xstar‖ ^ q ≤
        (Cstar * b) ^ q * ‖xstar‖ ^ q) :
    ((⌊Real.log t / Real.log 2⌋₊ : ℝ) * ‖S.realOperator t x‖ ^ p) ≤
      (2 * Cstar) ^ p * (ft ^ p * ‖x‖ ^ p) := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hpq.symm.pos
  let Sstar := S.complexDualSemigroup hS hrefl
  let L : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hdyadic : ∀ l ∈ Finset.range L,
      ‖S.realOperator t x‖ ^ p ≤
        (2 * Cstar) ^ p *
          ∫ u in (t - ((2 : ℕ) ^ (l + 1) : ℝ))..(t - ((2 : ℕ) ^ l : ℝ)),
            ‖S.realOperator u x‖ ^ p := by
    intro l hl
    have hl_lt : l < L := Finset.mem_range.mp hl
    let α : ℝ := ((2 : ℕ) ^ l : ℝ)
    let β : ℝ := ((2 : ℕ) ^ (l + 1) : ℝ)
    have hα_ge1 : (1 : ℝ) ≤ α := by
      dsimp [α]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ (2 : ℕ) ^ l)
    have hβ_ge1 : (1 : ℝ) ≤ β := by
      dsimp [β]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ (2 : ℕ) ^ (l + 1))
    have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
    have hβ_eq : β = 2 * α := by dsimp [α, β]; rw [pow_succ]; ring
    have hβα : β - α = α := by linarith [hβ_eq]
    have hαβ : α ≤ β := by linarith [hβ_eq, hα_ge1]
    have hβ_le_t : β ≤ t := two_pow_le_of_le_floor_log ht hl_lt
    obtain ⟨xstar, hxstar_norm, hxstar_eq⟩ := exists_dual_vector'' ℂ (S.realOperator t x)
    let g₁ : ℝ → ℝ := fun s ↦ ‖S.realOperator (t - s) x‖
    let g₂ : ℝ → ℝ := fun s ↦ ‖Sstar.realOperator s xstar‖
    have hg₁_cont : Continuous g₁ :=
      ((S.continuous_realOperator_apply x).comp (continuous_const.sub continuous_id)).norm
    have hg₂_cont : Continuous g₂ := (Sstar.continuous_realOperator_apply xstar).norm
    let pair : ℝ → ℂ := fun s ↦ Sstar.realOperator s xstar (S.realOperator (t - s) x)
    have hpair_const : ∀ s ∈ uIcc α β, pair s = xstar (S.realOperator t x) := fun s hs ↦ by
      rw [uIcc_of_le hαβ] at hs
      have hs0 : 0 ≤ s := hα_pos.le.trans hs.1
      have hts0 : 0 ≤ t - s := sub_nonneg.mpr (hs.2.trans hβ_le_t)
      dsimp [pair, Sstar]
      rw [S.complexDualSemigroup_realOperator_apply hS hrefl s xstar _,
        ← S.realOperator_add_apply s (t - s) hs0 hts0 x, add_sub_cancel]
    have hpair_int : ∫ s in α..β, pair s = ((β - α : ℝ) : ℂ) * xstar (S.realOperator t x) := by
      rw [intervalIntegral.integral_congr hpair_const, intervalIntegral.integral_const,
        Complex.real_smul]
    have hpair_norm : ∀ s : ℝ, ‖pair s‖ ≤ g₁ s * g₂ s := fun s ↦ by
      have h1 : ‖Sstar.realOperator s xstar (S.realOperator (t - s) x)‖ ≤
          ‖Sstar.realOperator s xstar‖ * ‖S.realOperator (t - s) x‖ :=
        (Sstar.realOperator s xstar).le_opNorm _
      exact h1.trans_eq (mul_comm _ _)
    have hpair_eq_on : ∀ s ∈ uIcc α β, ‖pair s‖ = ‖xstar (S.realOperator t x)‖ :=
      fun s hs ↦ congrArg norm (hpair_const s hs)
    have hpair_norm_int : IntervalIntegrable (fun s ↦ ‖pair s‖) volume α β :=
      intervalIntegrable_const.congr fun s hs ↦ (hpair_eq_on s (uIoc_subset_uIcc hs)).symm
    have hα_mul : α * ‖S.realOperator t x‖ ≤ ∫ s in α..β, g₁ s * g₂ s := by
      calc α * ‖S.realOperator t x‖
          = (β - α) * ‖(‖S.realOperator t x‖ : ℂ)‖ := by
            rw [hβα, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        _ = (β - α) * ‖xstar (S.realOperator t x)‖ := by rw [hxstar_eq]; rfl
        _ = ‖((β - α : ℝ) : ℂ) * xstar (S.realOperator t x)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hαβ)]
        _ = ‖∫ s in α..β, pair s‖ := by rw [← hpair_int]
        _ ≤ ∫ s in α..β, ‖pair s‖ := intervalIntegral.norm_integral_le_integral_norm hαβ
        _ ≤ ∫ s in α..β, g₁ s * g₂ s :=
            intervalIntegral.integral_mono_on hαβ hpair_norm_int
              ((hg₁_cont.mul hg₂_cont).intervalIntegrable α β) fun s _ ↦ hpair_norm s
    have hholder := intervalIntegral_mul_le_rpow_mul_rpow hαβ hpq hg₁_cont hg₂_cont
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hg₁_shift : ∫ s in α..β, g₁ s ^ p =
        ∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p := by
      simpa [g₁] using intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ ‖S.realOperator u x‖ ^ p) t (a := α) (b := β)
    have hg₂_bound : ∫ s in α..β, g₂ s ^ q ≤ (Cstar * β) ^ q := by
      have hg₂_nn : ∀ s : ℝ, 0 ≤ g₂ s ^ q := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        ((hg₂_cont.rpow_const fun _ ↦ Or.inr hq0.le).intervalIntegrable (μ := volume) 0 α)
        ((hg₂_cont.rpow_const fun _ ↦ Or.inr hq0.le).intervalIntegrable (μ := volume) α β)).symm
      have h0α_nn : 0 ≤ ∫ s in (0 : ℝ)..α, g₂ s ^ q :=
        intervalIntegral.integral_nonneg hα_pos.le fun s _ ↦ hg₂_nn s
      have h0β : ∫ s in (0 : ℝ)..β, g₂ s ^ q ≤ (Cstar * β) ^ q := by
        calc ∫ s in (0 : ℝ)..β, g₂ s ^ q
            ≤ (Cstar * β) ^ q * ‖xstar‖ ^ q := hxstar_bd xstar β hβ_ge1 hβ_le_t
          _ ≤ (Cstar * β) ^ q * (1 : ℝ) ^ q :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxstar_norm hq0.le)
                (Real.rpow_nonneg (mul_nonneg hCstar (zero_le_one.trans hβ_ge1)) q)
          _ = (Cstar * β) ^ q := by rw [Real.one_rpow, mul_one]
      linarith
    have hg₂_rpow : (∫ s in α..β, g₂ s ^ q) ^ (1 / q) ≤ Cstar * β := by
      have hCβ_nn : 0 ≤ Cstar * β := mul_nonneg hCstar (zero_le_one.trans hβ_ge1)
      have hnn : 0 ≤ ∫ s in α..β, g₂ s ^ q :=
        intervalIntegral.integral_nonneg hαβ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
      calc (∫ s in α..β, g₂ s ^ q) ^ (1 / q)
          ≤ ((Cstar * β) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow hnn hg₂_bound (one_div_nonneg.mpr hq0.le)
        _ = Cstar * β := by
            rw [← Real.rpow_mul hCβ_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hnorm_mul_le : α * ‖S.realOperator t x‖ ≤
        (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p) * (Cstar * β) := by
      calc α * ‖S.realOperator t x‖
          ≤ ∫ s in α..β, g₁ s * g₂ s := hα_mul
        _ ≤ (∫ s in α..β, g₁ s ^ p) ^ (1 / p) * (∫ s in α..β, g₂ s ^ q) ^ (1 / q) := hholder
        _ = (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p) *
              (∫ s in α..β, g₂ s ^ q) ^ (1 / q) := by rw [hg₁_shift]
        _ ≤ (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p) * (Cstar * β) :=
            mul_le_mul_of_nonneg_left hg₂_rpow
              (Real.rpow_nonneg (intervalIntegral.integral_nonneg (sub_le_sub_left hαβ t)
                fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
    have hdiv_α : ‖S.realOperator t x‖ ≤
        (2 * Cstar) * (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p) := by
      have h1 : α * ‖S.realOperator t x‖ ≤
          α * ((2 * Cstar) * (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p)) := by
        calc α * ‖S.realOperator t x‖
            ≤ (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p) *
                (Cstar * (2 * α)) := by rwa [← hβ_eq]
          _ = α * ((2 * Cstar) * (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p)) :=
              by ring
      exact le_of_mul_le_mul_left h1 hα_pos
    have hI_nn : 0 ≤ ∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p :=
      intervalIntegral.integral_nonneg (sub_le_sub_left hαβ t)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    calc ‖S.realOperator t x‖ ^ p
        ≤ ((2 * Cstar) * (∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hdiv_α hp0.le
      _ = (2 * Cstar) ^ p *
            ((∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p) ^ (1 / p)) ^ p :=
          Real.mul_rpow (mul_nonneg zero_le_two hCstar) (Real.rpow_nonneg hI_nn _)
      _ = (2 * Cstar) ^ p * ∫ u in (t - β)..(t - α), ‖S.realOperator u x‖ ^ p := by
          rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
  calc ((L : ℝ) * ‖S.realOperator t x‖ ^ p)
      = ∑ _ ∈ Finset.range L, ‖S.realOperator t x‖ ^ p := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ l ∈ Finset.range L, (2 * Cstar) ^ p *
          ∫ u in (t - ((2 : ℕ) ^ (l + 1) : ℝ))..(t - ((2 : ℕ) ^ l : ℝ)),
            ‖S.realOperator u x‖ ^ p := Finset.sum_le_sum hdyadic
    _ = (2 * Cstar) ^ p * ∑ l ∈ Finset.range L,
          ∫ u in (t - ((2 : ℕ) ^ (l + 1) : ℝ))..(t - ((2 : ℕ) ^ l : ℝ)),
            ‖S.realOperator u x‖ ^ p := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Cstar) ^ p * ∫ u in (0 : ℝ)..t, ‖S.realOperator u x‖ ^ p :=
        mul_le_mul_of_nonneg_left (integral_rpow_norm_add_le_sum ht hp)
          (Real.rpow_nonneg (mul_nonneg zero_le_two hCstar) p)
    _ ≤ (2 * Cstar) ^ p * (ft ^ p * ‖x‖ ^ p) :=
        mul_le_mul_of_nonneg_left hx_bd (Real.rpow_nonneg (mul_nonneg zero_le_two hCstar) p)

private lemma rpow_le_of_one_div_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (h : a ^ (1 / p) ≤ b) : 0 ≤ b ∧ a ≤ b ^ p := by
  have hb : 0 ≤ b := (Real.rpow_nonneg ha _).trans h
  have hmul : (a ^ (1 / p)) ^ p = a := by
    rw [← Real.rpow_mul ha, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨hb, ?_⟩
  calc a = (a ^ (1 / p)) ^ p := hmul.symm
    _ ≤ b ^ p := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hp.le

/-- **Lemma 3.4**: on a reflexive complex Banach space $X$ with
$1 < p < \infty$ and conjugate exponent $q$, if a complex-linear $C_0$-semigroup $S$ satisfies
$\left(\int_0^t \|S_s x\|^p\,\mathrm{d}s\right)^{1/p} \le f(t)\|x\|$ and
$\left(\int_0^t \|S_s^* x^*\|^q\,\mathrm{d}s\right)^{1/q} \le C t \|x^*\|$ for all $t \ge 2$, then
$\|S_t\| = \mathcal{O}(f(t) / (\log t)^{1/p})$ as $t \to \infty$. -/
theorem norm_semigroup_isBigO_div_log_rpow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {p q C : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hx_bd : ∀ t : ℝ, 2 ≤ t → ∀ x : X,
      (∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ^ p) ^ (1 / p) ≤ f t * ‖x‖)
    (hxstar_bd : ∀ t : ℝ, 2 ≤ t → ∀ xstar : StrongDual ℂ X,
      (∫ s in (0 : ℝ)..t, ‖(S.complexDualSemigroup hS hrefl).realOperator s xstar‖ ^ q) ^ (1 / q) ≤
        C * t * ‖xstar‖) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ f t / Real.log t ^ (1 / p)) := by
  by_cases hsub : Subsingleton X
  · refine IsBigO.of_bound 0 (Eventually.of_forall fun t ↦ ?_)
    have h0 : S.realOperator t = 0 := Subsingleton.elim _ _
    simp [h0]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hq0 : 0 < q := hpq.symm.pos
    have hq_gt1 : 1 < q := hpq.symm.lt
    have hf_nn : ∀ t : ℝ, 2 ≤ t → 0 ≤ f t := fun t ht ↦ by
      have h_int : 0 ≤ ∫ s in (0 : ℝ)..t, ‖S.realOperator s x₀‖ ^ p :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      have h1 := Real.rpow_nonneg h_int (1 / p)
      exact nonneg_of_mul_nonneg_left (h1.trans (hx_bd t ht x₀)) (norm_pos_iff.mpr hx₀)
    let Sstar := S.complexDualSemigroup hS hrefl
    obtain ⟨ω₀, M₀, hb₀⟩ := Sstar.existsGrowthBound
    let ω : ℝ := max ω₀ 0
    let M : ℝ := max M₀ 1
    have hb : Sstar.HasGrowthBound ω M := hb₀.mono (le_max_left _ _) (le_max_left _ _)
    let Cstar : ℝ := max C (M * Real.exp (ω * 2))
    have hCstar_nn : 0 ≤ Cstar := hC.trans (le_max_left _ _)
    have hxstar_all : ∀ (xstar : StrongDual ℂ X) (b : ℝ), 1 ≤ b →
        ∫ s in (0 : ℝ)..b, ‖Sstar.realOperator s xstar‖ ^ q ≤ (Cstar * b) ^ q * ‖xstar‖ ^ q := by
      intro xstar b hb1
      rcases lt_or_ge b 2 with hb2 | hb2
      · have hb_nn : 0 ≤ b := zero_le_one.trans hb1
        calc ∫ s in (0 : ℝ)..b, ‖Sstar.realOperator s xstar‖ ^ q
            ≤ ∫ _ in (0 : ℝ)..b, (M * Real.exp (ω * 2) * ‖xstar‖) ^ q := by
              refine intervalIntegral.integral_mono_on hb_nn
                (((Sstar.continuous_realOperator_apply xstar).norm.rpow_const
                  fun _ ↦ Or.inr hq0.le).intervalIntegrable 0 b)
                intervalIntegrable_const fun s hs ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hq0.le
              calc ‖Sstar.realOperator s xstar‖
                  ≤ ‖Sstar.realOperator s‖ * ‖xstar‖ := (Sstar.realOperator s).le_opNorm _
                _ ≤ (M * Real.exp (ω * s)) * ‖xstar‖ :=
                    mul_le_mul_of_nonneg_right (hb.bound s hs.1) (norm_nonneg _)
                _ ≤ M * Real.exp (ω * 2) * ‖xstar‖ := by gcongr; linarith [hs.2, hb2]
          _ = b * ((M * Real.exp (ω * 2)) ^ q * ‖xstar‖ ^ q) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
                Real.mul_rpow (by positivity) (norm_nonneg _)]
          _ ≤ b ^ q * (Cstar ^ q * ‖xstar‖ ^ q) := by
              refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq0.le)
                (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity) (by positivity)
              calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
                _ ≤ b ^ q := Real.rpow_le_rpow_of_exponent_le hb1 hq_gt1.le
          _ = (Cstar * b) ^ q * ‖xstar‖ ^ q := by
              rw [Real.mul_rpow hCstar_nn hb_nn]; ring
      · have h_bd := hxstar_bd b hb2 xstar
        have h1 : (∫ s in (0 : ℝ)..b, ‖Sstar.realOperator s xstar‖ ^ q) ^ (1 / q) ≤
            Cstar * b * ‖xstar‖ := by
          refine h_bd.trans ?_; gcongr; exact le_max_left _ _
        have h_nn : 0 ≤ ∫ s in (0 : ℝ)..b, ‖Sstar.realOperator s xstar‖ ^ q :=
          intervalIntegral.integral_nonneg (zero_le_one.trans hb1)
            fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
        have h2 := (rpow_le_of_one_div_rpow_le h_nn hq0 h1).2
        rw [Real.mul_rpow (mul_nonneg hCstar_nn (zero_le_one.trans hb1)) (norm_nonneg _)] at h2
        exact h2
    let C_big : ℝ := (2 * Cstar) * (2 * Real.log 2) ^ (1 / p)
    refine IsBigO.of_bound C_big (eventually_atTop.mpr ⟨4, fun t ht ↦ ?_⟩)
    have ht2 : 2 ≤ t := by linarith
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    let L : ℕ := ⌊Real.log t / Real.log 2⌋₊
    have hL_pos : 0 < (L : ℝ) := zero_lt_one.trans_le (one_le_floor_div_log_two_of_le ht)
    have hop_le : ‖S.realOperator t‖ ≤ C_big * (f t / Real.log t ^ (1 / p)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hf_nn t ht2]) fun x ↦ ?_
      have hx_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ^ p :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      have hx_rpow := (rpow_le_of_one_div_rpow_le hx_int_nn hp0 (hx_bd t ht2 x)).2
      rw [Real.mul_rpow (hf_nn t ht2) (norm_nonneg x)] at hx_rpow
      have hmul := norm_semigroup_apply_rpow_le_of_duality hS hrefl hp hpq hCstar_nn ht2 x
        hx_rpow (fun xstar b hb1 _ ↦ hxstar_all xstar b hb1)
      have hdiv_L : ‖S.realOperator t x‖ ^ p ≤
          ((2 * Cstar) * f t * ‖x‖ / (L : ℝ) ^ (1 / p)) ^ p := by
        have h1 : ‖S.realOperator t x‖ ^ p ≤ (2 * Cstar) ^ p * (f t ^ p * ‖x‖ ^ p) / (L : ℝ) :=
          (le_div_iff₀' hL_pos).mpr hmul
        refine h1.trans_eq ?_
        have hL_rpow : ((L : ℝ) ^ (1 / p)) ^ p = (L : ℝ) := by
          rw [← Real.rpow_mul hL_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
        rw [Real.div_rpow (by positivity [hf_nn t ht2]) (Real.rpow_nonneg hL_pos.le _), hL_rpow,
          Real.mul_rpow (by positivity [hf_nn t ht2]) (norm_nonneg x),
          Real.mul_rpow (mul_nonneg zero_le_two hCstar_nn) (hf_nn t ht2)]
        ring
      have hnorm_x : ‖S.realOperator t x‖ ≤ (2 * Cstar) * f t * ‖x‖ / (L : ℝ) ^ (1 / p) := by
        have h_nonneg : 0 ≤ (2 * Cstar) * f t * ‖x‖ / (L : ℝ) ^ (1 / p) :=
          div_nonneg (by positivity [hf_nn t ht2]) (Real.rpow_nonneg hL_pos.le _)
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) h_nonneg hp0).mp hdiv_L
      calc ‖S.realOperator t x‖
          ≤ (2 * Cstar) * f t * ‖x‖ * ((L : ℝ) ^ (1 / p))⁻¹ := by
            rwa [div_eq_mul_inv] at hnorm_x
        _ ≤ (2 * Cstar) * f t * ‖x‖ *
              ((2 * Real.log 2) ^ (1 / p) * (Real.log t ^ (1 / p))⁻¹) :=
            mul_le_mul_of_nonneg_left (floor_log_inv_rpow_le ht hp0) (by positivity [hf_nn t ht2])
        _ = C_big * (f t / Real.log t ^ (1 / p)) * ‖x‖ := by
            dsimp [C_big]; rw [div_eq_mul_inv]; ring
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
      (div_nonneg (hf_nn t ht2) (Real.rpow_nonneg hlogt_pos.le _))]
    exact hop_le

private lemma isBigO_log_rpow_max {α : Type*} {f : α → ℝ} {l : Filter α}
    (g : α → ℝ) (hlog : α → ℝ) {a b : ℝ}
    (ha : f =O[l] (fun t ↦ g t / hlog t ^ a))
    (hb : f =O[l] (fun t ↦ g t / hlog t ^ b)) :
    f =O[l] (fun t ↦ g t / hlog t ^ max a b) := by
  rcases le_total a b with hab | hba
  · simpa only [max_eq_right hab] using hb
  · simpa only [max_eq_left hba] using ha

/-- **Remark 3.5**: on a reflexive complex Banach space $X$ with
$1 < p < \infty$ and conjugate exponent $q$, if a complex-linear $C_0$-semigroup $S$ satisfies
$\int_0^t \|S_s x\|^p\,\mathrm{d}s \le C t^p \|x\|^p$ and
$\int_0^t \|S_s^* x^*\|^q\,\mathrm{d}s \le C t^q \|x^*\|^q$ for all $t \ge 2$, then
$\|S_t\| = \mathcal{O}(t / (\log t)^{\max\{1/p, 1/q\}})$ as $t \to \infty$. -/
theorem norm_semigroup_isBigO_t_div_log_max {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {p q C : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q) (hC : 0 ≤ C)
    (hx_bd : ∀ t : ℝ, 2 ≤ t → ∀ x : X,
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ^ p ≤ C * t ^ p * ‖x‖ ^ p)
    (hxstar_bd : ∀ t : ℝ, 2 ≤ t → ∀ xstar : StrongDual ℂ X,
      ∫ s in (0 : ℝ)..t, ‖(S.complexDualSemigroup hS hrefl).realOperator s xstar‖ ^ q ≤
        C * t ^ q * ‖xstar‖ ^ q) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t / Real.log t ^ max (1 / p) (1 / q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hx_root : ∀ t : ℝ, 2 ≤ t → ∀ x : X,
      (∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ^ p) ^ (1 / p) ≤ (C ^ (1 / p) * t) * ‖x‖ := by
    intro t ht x
    have ht0 : 0 ≤ t := by linarith
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ^ p :=
      intervalIntegral.integral_nonneg ht0 fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    calc (∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ^ p) ^ (1 / p)
        ≤ (C * t ^ p * ‖x‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hnn (hx_bd t ht x) (one_div_nonneg.mpr hp0.le)
      _ = (C ^ (1 / p) * t) * ‖x‖ := by
          rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg ht0 p))
              (Real.rpow_nonneg (norm_nonneg _) p),
            Real.mul_rpow hC (Real.rpow_nonneg ht0 p), ← Real.rpow_mul ht0,
            ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp0.ne', Real.rpow_one,
            Real.rpow_one]
  have hxstar_root : ∀ t : ℝ, 2 ≤ t → ∀ xstar : StrongDual ℂ X,
      (∫ s in (0 : ℝ)..t,
          ‖(S.complexDualSemigroup hS hrefl).realOperator s xstar‖ ^ q) ^ (1 / q) ≤
        C ^ (1 / q) * t * ‖xstar‖ := by
    intro t ht xstar
    have ht0 : 0 ≤ t := by linarith
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t,
        ‖(S.complexDualSemigroup hS hrefl).realOperator s xstar‖ ^ q :=
      intervalIntegral.integral_nonneg ht0 fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
    calc (∫ s in (0 : ℝ)..t,
            ‖(S.complexDualSemigroup hS hrefl).realOperator s xstar‖ ^ q) ^ (1 / q)
        ≤ (C * t ^ q * ‖xstar‖ ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow hnn (hxstar_bd t ht xstar) (one_div_nonneg.mpr hq0.le)
      _ = C ^ (1 / q) * t * ‖xstar‖ := by
          rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg ht0 q))
              (Real.rpow_nonneg (norm_nonneg _) q),
            Real.mul_rpow hC (Real.rpow_nonneg ht0 q), ← Real.rpow_mul ht0,
            ← Real.rpow_mul (norm_nonneg xstar), mul_one_div_cancel hq0.ne', Real.rpow_one,
            Real.rpow_one]
  have h_p_raw := norm_semigroup_isBigO_div_log_rpow hS hrefl hp hpq
    (Real.rpow_nonneg hC (1 / q)) hx_root hxstar_root
  have h_p : (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t / Real.log t ^ (1 / p)) := by
    refine h_p_raw.trans (IsBigO.of_bound (C ^ (1 / p)) (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩))
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hC _) (by linarith))
        (Real.rpow_nonneg hlogt _)),
      Real.norm_of_nonneg (div_nonneg (by linarith) (Real.rpow_nonneg hlogt _)), mul_div_assoc']
  let Sstar := S.complexDualSemigroup hS hrefl
  let hSstar := S.isComplexLinear_complexDualSemigroup hS hrefl
  let hrefl_star : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ X)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
  let J : X ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ) hrefl
  have hSss_norm : ∀ (s : ℝ) (Φ : StrongDual ℂ (StrongDual ℂ X)),
      ‖(Sstar.complexDualSemigroup hSstar hrefl_star).realOperator s Φ‖ =
        ‖S.realOperator s (J.symm Φ)‖ := by
    intro s Φ
    have hΦ : (Sstar.complexDualSemigroup hSstar hrefl_star).realOperator s Φ =
        J (S.realOperator s (J.symm Φ)) := by
      ext φ
      rw [Sstar.complexDualSemigroup_realOperator_apply hSstar hrefl_star s Φ φ]
      have hJ_app : ∀ (y : X) (ψ : StrongDual ℂ X), J y ψ = ψ y := fun _ _ ↦ rfl
      have hJ_symm : Φ (Sstar.realOperator s φ) = Sstar.realOperator s φ (J.symm Φ) := by
        calc Φ (Sstar.realOperator s φ) = J (J.symm Φ) (Sstar.realOperator s φ) := by
              rw [J.apply_symm_apply]
          _ = Sstar.realOperator s φ (J.symm Φ) := rfl
      rw [hJ_symm, S.complexDualSemigroup_realOperator_apply hS hrefl s φ (J.symm Φ), hJ_app]
    rw [hΦ, J.norm_map]
  have hSss_root : ∀ t : ℝ, 2 ≤ t → ∀ Φ : StrongDual ℂ (StrongDual ℂ X),
      (∫ s in (0 : ℝ)..t,
          ‖(Sstar.complexDualSemigroup hSstar hrefl_star).realOperator s Φ‖ ^ p) ^ (1 / p) ≤
        C ^ (1 / p) * t * ‖Φ‖ := by
    intro t ht Φ
    have hcongr : ∫ s in (0 : ℝ)..t,
          ‖(Sstar.complexDualSemigroup hSstar hrefl_star).realOperator s Φ‖ ^ p =
        ∫ s in (0 : ℝ)..t, ‖S.realOperator s (J.symm Φ)‖ ^ p :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [hSss_norm s Φ]
    rw [hcongr, ← J.symm.norm_map Φ]
    simpa [mul_assoc] using hx_root t ht (J.symm Φ)
  have h_q_raw := norm_semigroup_isBigO_div_log_rpow hSstar hrefl_star hq hpq.symm
    (Real.rpow_nonneg hC (1 / p)) hxstar_root hSss_root
  have h_q : (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t / Real.log t ^ (1 / q)) := by
    have h_eq : ∀ᶠ t : ℝ in atTop, ‖S.realOperator t‖ = ‖Sstar.realOperator t‖ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [← Real.coe_toNNReal t ht, S.realOperator_coe, Sstar.realOperator_coe]
      exact (S.norm_complexDualSemigroup hS hrefl t.toNNReal).symm
    have h1 := (IsBigO.of_bound (f := fun t : ℝ ↦ ‖S.realOperator t‖)
      (g := fun t : ℝ ↦ ‖Sstar.realOperator t‖) 1 (by
        filter_upwards [h_eq] with t ht
        rw [ht, Real.norm_of_nonneg (norm_nonneg _), one_mul])).trans h_q_raw
    refine h1.trans (IsBigO.of_bound (C ^ (1 / q)) (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩))
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hC _) (by linarith))
        (Real.rpow_nonneg hlogt _)),
      Real.norm_of_nonneg (div_nonneg (by linarith) (Real.rpow_nonneg hlogt _)), mul_div_assoc']
  exact isBigO_log_rpow_max _ _ h_p h_q

end ReflexiveLogInterpolation

/-! ### 2. Main $L^p$ Growth Rate Theorem (`Theorem 3.1`) -/

section LpSemigroupGrowth

private lemma lp_norm_realOperator_rpow_of_dual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear)
    (hpos : IsLpUniformlyEventuallyPositive S) (hces : IsCesaroBounded S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t →
      ∀ xstar : StrongDual ℂ (Lp ℂ p μ),
        ∫ s in (0 : ℝ)..t,
            ‖(S.complexDualSemigroup hS
              (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (E := ℂ) (μ := μ)
                hp1 hp_top)).realOperator s xstar‖ ^ q.toReal ≤
          C * t ^ q.toReal * ‖xstar‖ ^ q.toReal := by
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1 |>.ne
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (Lp ℂ p μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (E := ℂ) (μ := μ) hp1 hp_top
  let Sstar := S.complexDualSemigroup hS hrefl
  have hSstar := S.isComplexLinear_complexDualSemigroup hS hrefl
  let eDual : Lp ℂ q μ ≃ₗᵢ[ℂ] StrongDual ℂ (Lp ℂ p μ) :=
    MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ q p hp_top
  let S_q : StronglyContinuousSemigroup (Lp ℂ q μ) :=
    Sstar.similar (eDual.symm.toContinuousLinearEquiv.restrictScalars' ℝ)
  have hS_q : S_q.IsComplexLinear :=
    isComplexLinear_similar hSstar eDual.symm.toContinuousLinearEquiv
  have hpos_q : IsLpUniformlyEventuallyPositive S_q := by
    obtain ⟨t₀, ht₀⟩ := isLpUniformlyEventuallyPositive_iff.mp hpos
    refine isLpUniformlyEventuallyPositive_iff.mpr ⟨t₀, fun t ht g hg ↦ ?_⟩
    rw [MeasureTheory.Lp.dualEquivOfHolderConjugate_nonneg_iff (μ := μ) hp_top]
    intro f hf
    have hev : (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ q p hp_top) (S_q t g) f =
        (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ q p hp_top) g (S t f) := by
      have hSq : S_q t g =
          eDual.symm (Sstar t (eDual g)) := by
        dsimp [S_q]
        rw [StronglyContinuousSemigroup.similar_apply_apply]
        simp only [ContinuousLinearEquiv.coe_restrictScalars',
          ContinuousLinearEquiv.coe_restrictScalars'_symm,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.symm_symm]
        rfl
      rw [hSq, eDual.apply_symm_apply]
      exact S.complexDualSemigroup_apply hS hrefl t (eDual g) f
    rw [hev]
    exact (MeasureTheory.Lp.dualEquivOfHolderConjugate_nonneg_iff (μ := μ) hp_top g).mp hg
      (S t f) (ht₀ t ht hf)
  have hces_q : IsCesaroBounded S_q := by
    obtain ⟨C₀, hC₀, hbd⟩ := isCesaroBounded_iff_norm_integral_le.mp hces
    refine isCesaroBounded_iff_norm_integral_le.mpr ⟨C₀, hC₀, fun t ht g ↦ ?_⟩
    have hnorm_eq : ‖∫ s in (0 : ℝ)..t, S_q.realOperator s g‖ =
        ‖∫ s in (0 : ℝ)..t, Sstar.realOperator s (eDual g)‖ := by
      have hcomm : ∫ s in (0 : ℝ)..t, S_q.realOperator s g =
          eDual.symm (∫ s in (0 : ℝ)..t, Sstar.realOperator s (eDual g)) := by
        have hcongr : (fun s : ℝ ↦ S_q.realOperator s g) =
            fun s : ℝ ↦ eDual.symm (Sstar.realOperator s (eDual g)) := funext fun s ↦ by
          dsimp [S_q]; rw [StronglyContinuousSemigroup.similar_realOperator_apply]
          simp only [ContinuousLinearEquiv.coe_restrictScalars',
            ContinuousLinearEquiv.coe_restrictScalars'_symm,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.symm_symm]
          rfl
        rw [hcongr]
        simpa using ((eDual.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
          |>.intervalIntegral_comp_comm
            ((Sstar.continuous_realOperator_apply (eDual g)).intervalIntegrable
              (μ := volume) 0 t))
      rw [hcomm, eDual.symm.norm_map]
    rw [hnorm_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hev : (∫ s in (0 : ℝ)..t, Sstar.realOperator s (eDual g)) f =
        eDual g (∫ s in (0 : ℝ)..t, S.realOperator s f) := by
      let ev : StrongDual ℂ (Lp ℂ p μ) →L[ℝ] ℂ :=
        (NormedSpace.inclusionInDoubleDual ℂ (Lp ℂ p μ) f).restrictScalars ℝ
      have h1 : (∫ s in (0 : ℝ)..t, Sstar.realOperator s (eDual g)) f =
          ∫ s in (0 : ℝ)..t, Sstar.realOperator s (eDual g) f := by
        simpa [ev, NormedSpace.dual_def] using
          (ev.intervalIntegral_comp_comm
            ((Sstar.continuous_realOperator_apply (eDual g)).intervalIntegrable
              (μ := volume) 0 t)).symm
      have h2 : ∫ s in (0 : ℝ)..t, Sstar.realOperator s (eDual g) f =
          ∫ s in (0 : ℝ)..t, eDual g (S.realOperator s f) :=
        intervalIntegral.integral_congr fun s _ ↦
          S.complexDualSemigroup_realOperator_apply hS hrefl s (eDual g) f
      have h3 : ∫ s in (0 : ℝ)..t, eDual g (S.realOperator s f) =
          eDual g (∫ s in (0 : ℝ)..t, S.realOperator s f) :=
        ((eDual g).restrictScalars ℝ).intervalIntegral_comp_comm
          ((S.continuous_realOperator_apply f).intervalIntegrable (μ := volume) 0 t)
      exact h1.trans (h2.trans h3)
    rw [hev]
    calc ‖eDual g (∫ s in (0 : ℝ)..t, S.realOperator s f)‖
        ≤ ‖eDual g‖ * ‖∫ s in (0 : ℝ)..t, S.realOperator s f‖ := (eDual g).le_opNorm _
      _ ≤ ‖g‖ * (C₀ * t * ‖f‖) := by
          rw [eDual.norm_map]; exact mul_le_mul_of_nonneg_left (hbd t ht f) (norm_nonneg g)
      _ = C₀ * t * ‖g‖ * ‖f‖ := by ring
  obtain ⟨C, hC, hbd⟩ := integral_norm_rpow_le_of_lp_cesaroBounded hq_top hS_q hpos_q hces_q
  refine ⟨C, hC.le, fun t ht xstar ↦ ?_⟩
  have h1 : ∀ s : ℝ, Sstar.realOperator s xstar = eDual (S_q.realOperator s (eDual.symm xstar)) :=
    fun s ↦ by
      dsimp [S_q]
      rw [StronglyContinuousSemigroup.similar_realOperator_apply]
      simp [eDual.apply_symm_apply]
  have hcongr : ∫ s in (0 : ℝ)..t, ‖Sstar.realOperator s xstar‖ ^ q.toReal =
      ∫ s in (0 : ℝ)..t, ‖S_q.realOperator s (eDual.symm xstar)‖ ^ q.toReal :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [h1 s, eDual.norm_map]
  rw [hcongr]
  have h2 := hbd (eDual.symm xstar) t (by linarith)
  rwa [eDual.symm.norm_map] at h2

/-- **Theorem 3.1 — Cesàro-bounded version**: for $1 < p < \infty$ with
conjugate exponent $q$ and a $\sigma$-finite measure $\mu$, every uniformly eventually positive,
Cesàro-bounded complex-linear $C_0$-semigroup $S$ on `Lp ℂ p μ` satisfies
$\|S_t\| = \mathcal{O}(t / (\log t)^{\max\{1/p, 1/q\}})$ as $t \to \infty$. -/
theorem maintheorem_lp_growth_of_cesaroBounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpUniformlyEventuallyPositive S) (hces : IsCesaroBounded S) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t / Real.log t ^ max (1 / p.toReal) (1 / q.toReal)) := by
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1 |>.ne
  have hpq_real : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp_real : 1 < p.toReal := hpq_real.lt
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (Lp ℂ p μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (E := ℂ) (μ := μ) hp1 hp_top
  obtain ⟨C₁, hC₁, hbd₁⟩ := integral_norm_rpow_le_of_lp_cesaroBounded hp_top hS hpos hces
  obtain ⟨C₂, hC₂, hbd₂⟩ := lp_norm_realOperator_rpow_of_dual (q := q) hp1 hp_top hS hpos hces
  exact norm_semigroup_isBigO_t_div_log_max hS hrefl hp_real hpq_real
    (le_max_of_le_left hC₁.le)
    (fun t ht x ↦ (hbd₁ x t (by linarith)).trans (by gcongr; exact le_max_left C₁ C₂))
    (fun t ht xstar ↦ (hbd₂ t ht xstar).trans (by gcongr; exact le_max_right C₁ C₂))

/-- **Theorem 3.1**: for $1 < p < \infty$ with conjugate exponent $q$ and
a $\sigma$-finite measure $\mu$, every uniformly eventually positive, Kreiss-bounded complex-linear
$C_0$-semigroup $S$ on `Lp ℂ p μ` satisfies
$\|S_t\| = \mathcal{O}(t / (\log t)^{\max\{1/p, 1/q\}})$ as $t \to \infty$. -/
theorem maintheorem_lp_growth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpUniformlyEventuallyPositive S)
    (hkreiss : IsKreissBounded S hS) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t / Real.log t ^ max (1 / p.toReal) (1 / q.toReal)) :=
  maintheorem_lp_growth_of_cesaroBounded hp1 hp_top hS hpos
    ((isKreissBounded_iff_isCesaroBounded_of_lpIndividuallyEventuallyPositive hS
      hpos.isLpIndividuallyEventuallyPositive).mp hkreiss)

/-- **Theorem 3.1 — positive semigroup specialization**: every positive
Kreiss-bounded complex-linear $C_0$-semigroup on `Lp ℂ p μ` ($1 < p < \infty$, `[SigmaFinite μ]`)
satisfies $\|S_t\| = \mathcal{O}(t / (\log t)^{\max\{1/p, 1/q\}})$. -/
theorem maintheorem_lp_growth_of_positive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpPositiveSemigroup S)
    (hkreiss : IsKreissBounded S hS) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t / Real.log t ^ max (1 / p.toReal) (1 / q.toReal)) :=
  maintheorem_lp_growth hp1 hp_top hS hpos.isLpUniformlyEventuallyPositive hkreiss

end LpSemigroupGrowth

end Papers.arxiv_2207_08443

end
