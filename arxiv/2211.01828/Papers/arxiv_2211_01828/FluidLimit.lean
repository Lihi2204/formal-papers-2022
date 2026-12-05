module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.PoissonLimit
public import Papers.arxiv_2211_01828.WalkRepresentation

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Fluid Limit, Survival Probability `β(c)`, and Giant Excursion Endpoints

This module formalizes Section 2.1 (fluid limit and giant excursion endpoints) of Nicolas Curien's
*Erdős–Rényi Poissonized* (`arXiv:2211.01828`, lines 232–253):

1. **Canonical Poisson-process link (`eq:lukapoisson`)**:
   `identDistrib_lukasiewiczWalk_stdPoissonProcess` connects `lukasiewiczWalk` to
   `stdPoissonProcess` on `stdExpSpace`.
2. **Fluid drift and survival probability `β(c)`**: `sparseEdgeProb`, `fluidDrift`, and
   `giantFraction`, proving uniqueness, sign structure on `(0, β(c))` and `(β(c), ∞)`, and
   `c * (1 - β(c)) < 1` for `c > 1`.
3. **Compact-uniform fluid limit (`prop:fluid`)**: deterministic uniform convergence of
   `lukaRate (α n) (sparseEdgeProb c n) ⌊n t⌋₊ / n → 1 - exp (-c t)` and convergence in
   probability over compacts (`prop_fluid_limit_general`, `prop_fluid_limit`,
   `prop_fluid_limit_iSup_general`, `prop_fluid_limit_iSup`).
4. **Giant excursion endpoints (`I^{(n)}, J^{(n)}, \tilde{I}^{(n)}, \tilde{J}^{(n)}`)**:
   `earliestArgminOn`, `giantStartIndex`, `giantEndIndex`, `coreGiantStartIndex`, and
   `coreGiantEndIndex`, with measurability and convergence in probability.
5. **Proof-step witnesses**: positive-probability witnesses on `poissonErdosRenyi α p`
   (`erratum_argmin_from_one_not_running_min` and `erratum_core_split_index_and_count`).

## Source correspondence

`PoissonER.tex` (lines 232–253):
- `\label{eq:lukapoisson}` with `stdPoissonProcess`:
  `identDistrib_lukasiewiczWalk_stdPoissonProcess`.
- Proposition `\label{prop:fluid}`: `sparseEdgeProb`, `fluidDrift`, `giantFraction`,
  `eventually_forall_abs_lukaRate_div_sub_lt`, `prop_fluid_limit_general`, `prop_fluid_limit`,
  `prop_fluid_limit_iSup_general`, `prop_fluid_limit_iSup`.
- Proof of Corollary `\label{cor:giant}` (lines 251–252): `earliestArgminOn`, `giantStartIndex`,
  `giantEndIndex`, `coreGiantStartIndex`, `coreGiantEndIndex`, and convergence theorems.

## Formalization notes

Two discrepancies in the proof of Corollary 3 (`arXiv:2211.01828`,
lines 251–252) are witnessed by `erratum_argmin_from_one_not_running_min` and
`erratum_core_split_index_and_count` (see `README.md`).
-/

public section

namespace Papers.arxiv_2211_01828

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Finset

/-! ### 1. Standard Poisson Process Link (`eq:lukapoisson`) -/

/-- Simultaneous equality in distribution (`eq:lukapoisson`) between `lukasiewiczWalk` under
`G_{Poi}(α, p)` and the time-changed canonical Poisson process `stdPoissonProcess` on
`stdExpSpace`. -/
theorem identDistrib_lukasiewiczWalk_stdPoissonProcess (α : ℝ≥0) (p : unitInterval) :
    IdentDistrib (fun g k ↦ lukasiewiczWalk g k)
      (fun ω k ↦ (stdPoissonProcess (lukaRate α p k) ω : ℤ) - (k : ℤ))
      (poissonErdosRenyi α p) stdExpSpace :=
  identDistrib_lukasiewiczWalk_of_poissonProcess measurable_stdPoissonProcess
    hasIndepIncrements_stdPoissonProcess (fun _ _ hst ↦ hasLaw_sub_stdPoissonProcess hst)
    (funext stdPoissonProcess_zero) monotone_stdPoissonProcess α p

/-! ### 2. Sparse Edge Probability, Fluid Drift, and Survival Probability `β(c)` -/

/-- Clamped sparse edge probability `c / n` in `unitInterval`. -/
@[expose] noncomputable def sparseEdgeProb (c : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ))

/-- Definitional unfolding of `sparseEdgeProb`. -/
theorem sparseEdgeProb_def (c : ℝ) (n : ℕ) :
    sparseEdgeProb c n = Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ)) := rfl

/-- When `0 ≤ c ≤ n`, `(sparseEdgeProb c n : ℝ) = c / n`. -/
@[simp]
theorem coe_sparseEdgeProb {c : ℝ} {n : ℕ} (hc : 0 ≤ c) (hcn : c ≤ (n : ℝ)) :
    (sparseEdgeProb c n : ℝ) = c / (n : ℝ) := by
  have hmem : c / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hc (Nat.cast_nonneg n), by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr hcn⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- The deterministic fluid-limit drift function `t ↦ 1 - exp (-c t) - t`. -/
@[expose] noncomputable def fluidDrift (c t : ℝ) : ℝ :=
  1 - Real.exp (-c * t) - t

/-- Definitional unfolding of `fluidDrift`. -/
theorem fluidDrift_def (c t : ℝ) : fluidDrift c t = 1 - Real.exp (-c * t) - t := rfl

/-- Continuity of `fluidDrift c`. -/
@[fun_prop]
theorem continuous_fluidDrift (c : ℝ) : Continuous (fluidDrift c) := by
  unfold fluidDrift; fun_prop

/-- At `t = 0`, the fluid drift vanishes. -/
@[simp]
theorem fluidDrift_zero (c : ℝ) : fluidDrift c 0 = 0 := by simp [fluidDrift]

/-- In the subcritical and critical regimes `c ≤ 1`, `fluidDrift c t < 0` for all `t > 0`. -/
theorem fluidDrift_neg_of_le_one {c t : ℝ} (hc : c ≤ 1) (ht : 0 < t) :
    fluidDrift c t < 0 := by
  have h1 : (-t) + 1 < Real.exp (-t) := Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
  have h2 : Real.exp (-t) ≤ Real.exp (-c * t) := Real.exp_le_exp.mpr (by nlinarith)
  rw [fluidDrift_def]; linarith

private lemma hasDerivAt_fluidDrift (c t : ℝ) :
    HasDerivAt (fluidDrift c) (c * Real.exp (-c * t) - 1) t := by
  have h1 : HasDerivAt (fun x ↦ -c * x) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h3 := ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).sub (hasDerivAt_id t)
  have heq : c * Real.exp (-c * t) - 1 = 0 - Real.exp (-c * t) * (-c) - 1 := by ring
  rw [heq]; exact h3

private lemma strictMonoOn_fluidDrift_Iic {c : ℝ} (hc : 1 < c) :
    StrictMonoOn (fluidDrift c) (Set.Iic (Real.log c / c)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_fluidDrift c).continuousOn fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [(hasDerivAt_fluidDrift c x).deriv]
  have hcx : c * x < Real.log c := by rw [mul_comm]; exact (lt_div_iff₀ hc0).mp hx
  have hexp : c⁻¹ < Real.exp (-c * x) :=
    calc c⁻¹ = Real.exp (-Real.log c) := by rw [Real.exp_neg, Real.exp_log hc0]
      _ < Real.exp (-c * x) := Real.exp_lt_exp.mpr (by linarith)
  have hmul : 1 < c * Real.exp (-c * x) :=
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc0.ne').symm
      _ < c * Real.exp (-c * x) := mul_lt_mul_of_pos_left hexp hc0
  linarith

private lemma strictAntiOn_fluidDrift_Ici {c : ℝ} (hc : 1 < c) :
    StrictAntiOn (fluidDrift c) (Set.Ici (Real.log c / c)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_fluidDrift c).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_fluidDrift c x).deriv]
  have hcx : Real.log c < c * x := by rw [mul_comm]; exact (div_lt_iff₀ hc0).mp hx
  have hexp : Real.exp (-c * x) < c⁻¹ :=
    calc Real.exp (-c * x) < Real.exp (-Real.log c) := Real.exp_lt_exp.mpr (by linarith)
      _ = c⁻¹ := by rw [Real.exp_neg, Real.exp_log hc0]
  have hmul : c * Real.exp (-c * x) < 1 :=
    calc c * Real.exp (-c * x) < c * c⁻¹ := mul_lt_mul_of_pos_left hexp hc0
      _ = 1 := mul_inv_cancel₀ hc0.ne'
  linarith

private lemma log_div_pos_and_lt_one {c : ℝ} (hc : 1 < c) :
    0 < Real.log c / c ∧ Real.log c / c < 1 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  exact ⟨div_pos (Real.log_pos hc) hc0,
    (div_lt_one hc0).mpr (by linarith [Real.log_le_sub_one_of_pos hc0])⟩

private lemma exists_giantFraction {c : ℝ} (hc : 1 < c) :
    ∃ t : ℝ, Real.log c / c < t ∧ t < 1 ∧ fluidDrift c t = 0 := by
  obtain ⟨ht0, ht1⟩ := log_div_pos_and_lt_one hc
  have hpos : 0 < fluidDrift c (Real.log c / c) := by
    simpa only [fluidDrift_zero] using strictMonoOn_fluidDrift_Iic hc
      (Set.mem_Iic.mpr ht0.le) (Set.mem_Iic.mpr le_rfl) ht0
  have hneg : fluidDrift c 1 < 0 := by rw [fluidDrift_def]; linarith [Real.exp_pos (-c * 1)]
  obtain ⟨t, ⟨htl, htr⟩, ht0'⟩ := intermediate_value_Icc' ht1.le
    (continuous_fluidDrift c).continuousOn ⟨hneg.le, hpos.le⟩
  exact ⟨t, lt_of_le_of_ne htl fun h ↦ by linarith [h ▸ ht0'],
    lt_of_le_of_ne htr fun h ↦ by linarith [h ▸ ht0'], ht0'⟩

/-- The survival probability / giant component fraction `β(c)` for `c > 1`, defined as the unique
positive root of `1 - exp (-c t) - t = 0` (and `0` for `c ≤ 1`). -/
noncomputable def giantFraction (c : ℝ) : ℝ :=
  if hc : 1 < c then (exists_giantFraction hc).choose else 0

/-- For `c ≤ 1`, `giantFraction c = 0`. -/
theorem giantFraction_of_le_one {c : ℝ} (hc : c ≤ 1) : giantFraction c = 0 := by
  simp [giantFraction, not_lt.mpr hc]

private lemma log_div_lt_giantFraction {c : ℝ} (hc : 1 < c) :
    Real.log c / c < giantFraction c := by
  simp only [giantFraction, hc, ↓reduceDIte]; exact (exists_giantFraction hc).choose_spec.1

/-- For `c > 1`, `giantFraction c > 0`. -/
theorem giantFraction_pos {c : ℝ} (hc : 1 < c) : 0 < giantFraction c :=
  (log_div_pos_and_lt_one hc).1.trans (log_div_lt_giantFraction hc)

/-- For `c > 1`, `giantFraction c < 1`. -/
theorem giantFraction_lt_one {c : ℝ} (hc : 1 < c) : giantFraction c < 1 := by
  simp only [giantFraction, hc, ↓reduceDIte]; exact (exists_giantFraction hc).choose_spec.2.1

/-- For `c > 1`, `giantFraction c ∈ [0, 1]`. -/
theorem giantFraction_mem_unitInterval {c : ℝ} (hc : 1 < c) :
    giantFraction c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(giantFraction_pos hc).le, (giantFraction_lt_one hc).le⟩

/-- For `c > 1`, `giantFraction c` is a root of `fluidDrift c`. -/
theorem fluidDrift_giantFraction {c : ℝ} (hc : 1 < c) : fluidDrift c (giantFraction c) = 0 := by
  simp only [giantFraction, hc, ↓reduceDIte]; exact (exists_giantFraction hc).choose_spec.2.2

/-- Fixed-point equation `exp (-c * β(c)) = 1 - β(c)` for `c > 1`. -/
theorem exp_neg_mul_giantFraction {c : ℝ} (hc : 1 < c) :
    Real.exp (-c * giantFraction c) = 1 - giantFraction c := by
  have h := fluidDrift_giantFraction hc; rw [fluidDrift_def] at h; linarith

/-- On `(0, β(c))`, the fluid drift `fluidDrift c` is strictly positive. -/
theorem fluidDrift_pos_of_lt_giantFraction {c t : ℝ} (hc : 1 < c) (ht0 : 0 < t)
    (ht : t < giantFraction c) : 0 < fluidDrift c t := by
  rcases le_or_gt t (Real.log c / c) with hle | hgt
  · simpa only [fluidDrift_zero] using strictMonoOn_fluidDrift_Iic hc
      (Set.mem_Iic.mpr (log_div_pos_and_lt_one hc).1.le) (Set.mem_Iic.mpr hle) ht0
  · rw [← fluidDrift_giantFraction hc]
    exact strictAntiOn_fluidDrift_Ici hc (Set.mem_Ici.mpr hgt.le)
      (Set.mem_Ici.mpr (log_div_lt_giantFraction hc).le) ht

/-- On `(β(c), ∞)`, the fluid drift `fluidDrift c` is strictly negative. -/
theorem fluidDrift_neg_of_gt_giantFraction {c t : ℝ} (hc : 1 < c)
    (ht : giantFraction c < t) : fluidDrift c t < 0 := by
  rw [← fluidDrift_giantFraction hc]
  exact strictAntiOn_fluidDrift_Ici hc (Set.mem_Ici.mpr (log_div_lt_giantFraction hc).le)
    (Set.mem_Ici.mpr ((log_div_lt_giantFraction hc).trans ht).le) ht

/-- Uniqueness of the positive root `β(c)` of `fluidDrift c t = 0` for `c > 1`. -/
theorem giantFraction_unique {c t : ℝ} (hc : 1 < c) (ht : 0 < t)
    (h0 : fluidDrift c t = 0) : t = giantFraction c := by
  rcases lt_trichotomy t (giantFraction c) with hlt | heq | hgt
  · linarith [fluidDrift_pos_of_lt_giantFraction hc ht hlt]
  · exact heq
  · linarith [fluidDrift_neg_of_gt_giantFraction hc hgt]

/-- Dual subcriticality parameter `c^* = c (1 - β(c)) < 1` for `c > 1`. -/
theorem mul_one_sub_giantFraction_lt_one {c : ℝ} (hc : 1 < c) :
    c * (1 - giantFraction c) < 1 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  rw [← exp_neg_mul_giantFraction hc]
  have hlog : Real.log c < c * giantFraction c := by
    rw [mul_comm]; exact (div_lt_iff₀ hc0).mp (log_div_lt_giantFraction hc)
  have hexp : Real.exp (-c * giantFraction c) < c⁻¹ :=
    calc Real.exp (-c * giantFraction c) < Real.exp (-Real.log c) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = c⁻¹ := by rw [Real.exp_neg, Real.exp_log hc0]
  calc c * Real.exp (-c * giantFraction c) < c * c⁻¹ := mul_lt_mul_of_pos_left hexp hc0
    _ = 1 := mul_inv_cancel₀ hc0.ne'

/-! ### 3. Uniform Rate Convergence and Fluid Limit (`prop:fluid`) -/

private lemma pow_one_sub_bounds {x : ℝ} (hx1 : x ≤ 1 / 2) (k : ℕ) :
    Real.exp (-(k : ℝ) * (x + 2 * x ^ 2)) ≤ (1 - x) ^ k ∧
      (1 - x) ^ k ≤ Real.exp (-(k : ℝ) * x) := by
  have h1x : 0 ≤ 1 - x := by linarith
  have hlo : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
    have hpoly : (1 : ℝ) ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by
      have : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      nlinarith
    have hexp : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
      linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
    have hprod : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
      hpoly.trans (mul_le_mul_of_nonneg_left hexp h1x)
    rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · calc Real.exp (-(k : ℝ) * (x + 2 * x ^ 2))
        = Real.exp (-(x + 2 * x ^ 2)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - x) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hlo k
  · calc (1 - x) ^ k ≤ Real.exp (-x) ^ k :=
        pow_le_pow_left₀ h1x (by linarith [Real.add_one_le_exp (-x)]) k
      _ = Real.exp (-(k : ℝ) * x) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma abs_pow_one_sub_div_sub_exp_le {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : 2 * c ≤ (n : ℝ)) {T t : ℝ≥0} (ht : t ≤ T) :
    |(1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊ - Real.exp (-c * (t : ℝ))| ≤
      max (Real.exp (c / (n : ℝ)) - 1) (2 * c ^ 2 * (T : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx0 : 0 ≤ c / (n : ℝ) := div_nonneg hc.le hn_pos.le
  have hx1 : c / (n : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  set k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hn_pos.le t.coe_nonneg)
  have hk_gt : (n : ℝ) * (t : ℝ) - 1 < (k : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))]
  obtain ⟨hlo, hup⟩ := pow_one_sub_bounds hx1 k
  have hexp_le1 : Real.exp (-c * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hup_diff : (1 - c / (n : ℝ)) ^ k - Real.exp (-c * (t : ℝ)) ≤
      Real.exp (c / (n : ℝ)) - 1 := by
    have harg : -(k : ℝ) * (c / (n : ℝ)) ≤ -c * (t : ℝ) + c / (n : ℝ) := by
      have : (n : ℝ) * (t : ℝ) * (c / (n : ℝ)) = c * (t : ℝ) := by field_simp [hn_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right hk_gt.le hx0]
    have h1 : (1 - c / (n : ℝ)) ^ k ≤ Real.exp (-c * (t : ℝ)) * Real.exp (c / (n : ℝ)) :=
      hup.trans ((Real.exp_le_exp.mpr harg).trans_eq (Real.exp_add _ _))
    nlinarith [Real.exp_pos (-c * (t : ℝ)), Real.one_le_exp hx0]
  have hlo_diff : Real.exp (-c * (t : ℝ)) - (1 - c / (n : ℝ)) ^ k ≤
      2 * c ^ 2 * (T : ℝ) / (n : ℝ) := by
    have harg : -c * (t : ℝ) - 2 * c ^ 2 * (T : ℝ) / (n : ℝ) ≤
        -(k : ℝ) * (c / (n : ℝ) + 2 * (c / (n : ℝ)) ^ 2) := by
      have hpos : 0 ≤ c / (n : ℝ) + 2 * (c / (n : ℝ)) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hk_le hpos
      have h2 : (n : ℝ) * (t : ℝ) * (c / (n : ℝ) + 2 * (c / (n : ℝ)) ^ 2) =
          c * (t : ℝ) + 2 * c ^ 2 * (t : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
      have h3 : 2 * c ^ 2 * (t : ℝ) / (n : ℝ) ≤ 2 * c ^ 2 * (T : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity)) hn_pos.le
      linarith
    have h1 : Real.exp (-c * (t : ℝ)) * Real.exp (-(2 * c ^ 2 * (T : ℝ) / (n : ℝ))) ≤
        (1 - c / (n : ℝ)) ^ k := by
      rw [← Real.exp_add, ← sub_eq_add_neg]; exact (Real.exp_le_exp.mpr harg).trans hlo
    have h2 : 1 - Real.exp (-(2 * c ^ 2 * (T : ℝ) / (n : ℝ))) ≤ 2 * c ^ 2 * (T : ℝ) / (n : ℝ) := by
      linarith [Real.add_one_le_exp (-(2 * c ^ 2 * (T : ℝ) / (n : ℝ)))]
    have h3 : Real.exp (-(2 * c ^ 2 * (T : ℝ) / (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith [Real.exp_pos (-c * (t : ℝ))]
  rw [abs_le]
  exact ⟨by linarith [le_max_right (Real.exp (c / (n : ℝ)) - 1) (2 * c ^ 2 * (T : ℝ) / (n : ℝ))],
    by linarith [le_max_left (Real.exp (c / (n : ℝ)) - 1) (2 * c ^ 2 * (T : ℝ) / (n : ℝ))]⟩

/-- Deterministic compact-uniform convergence of the rescaled Poisson rate
`lukaRate (α n) (sparseEdgeProb c n) ⌊n t⌋₊ / n → 1 - exp (-c t)`. -/
theorem eventually_forall_abs_lukaRate_div_sub_lt {c : ℝ} (hc : 0 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
      |(lukaRate (α n) (sparseEdgeProb c n) ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) -
        (1 - Real.exp (-c * (t : ℝ)))| < ε := by
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * c ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * c))
  have h2 : ∀ᶠ n : ℕ in atTop, |(α n : ℝ) / (n : ℝ) - 1| < ε / 2 := by
    filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hα) (ε / 2) (half_pos hε))]
      with n hn using by simpa only [Real.dist_eq] using hn
  have h3_lim : Tendsto (fun n : ℕ ↦ max (Real.exp (c / (n : ℝ)) - 1)
      (2 * c ^ 2 * (T : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ ↦ Real.exp (c / (n : ℝ)) - 1) atTop (𝓝 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub_const 1
    simpa only [max_self] using ha.max (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [h1, h2, h3_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn1 hn2 hn3 t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcn : c ≤ (n : ℝ) := by linarith
  have hpow0 : 0 ≤ (1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊ :=
    pow_nonneg (by rw [sub_nonneg, div_le_one hn_pos]; exact hcn) _
  have hpow1 : (1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ 1 :=
    pow_le_one₀ (by rw [sub_nonneg, div_le_one hn_pos]; exact hcn)
      (by linarith [div_nonneg hc.le hn_pos.le])
  have hrate_eq : (lukaRate (α n) (sparseEdgeProb c n) ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) -
      (1 - Real.exp (-c * (t : ℝ))) =
      ((α n : ℝ) / (n : ℝ) - 1) * (1 - (1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊) -
        ((1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊ - Real.exp (-c * (t : ℝ))) := by
    rw [coe_lukaRate, coe_sparseEdgeProb hc.le hcn, mul_div_right_comm]; ring
  rw [hrate_eq]
  have habs_fac : |1 - (1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have htri := abs_sub
    (((α n : ℝ) / (n : ℝ) - 1) * (1 - (1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊))
    ((1 - c / (n : ℝ)) ^ ⌊(n : ℝ) * (t : ℝ)⌋₊ - Real.exp (-c * (t : ℝ)))
  rw [abs_mul] at htri
  have hterm1 := mul_le_of_le_one_right (abs_nonneg ((α n : ℝ) / (n : ℝ) - 1)) habs_fac
  linarith [abs_pow_one_sub_div_sub_exp_le hc hn1 ht]

private lemma measurableSet_of_depends_on_le (M : ℕ) (P : (ℕ → ℤ) → Prop)
    (hP : ∀ S₁ S₂ : ℕ → ℤ, (∀ k ≤ M, S₁ k = S₂ k) → (P S₁ ↔ P S₂)) :
    MeasurableSet {S : ℕ → ℤ | P S} := by
  let proj : (ℕ → ℤ) → (Fin (M + 1) → ℤ) := fun S i ↦ S i.1
  let A : Set (Fin (M + 1) → ℤ) := {v | P fun k ↦ if hk : k < M + 1 then v ⟨k, hk⟩ else 0}
  have heq : {S : ℕ → ℤ | P S} = proj ⁻¹' A := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, proj]
    exact hP S _ fun k hk ↦ by simp [Nat.lt_succ_of_le hk]
  rw [heq]
  exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (Set.to_countable A).measurableSet

/-- **Proposition `prop:fluid` (general `α n / n → 1`)**: for any `c > 0`, `α n / n → 1`, and
compact horizon `[0, T]`, `n⁻¹ S^{(n)}_{⌊n t⌋₊}` converges in probability uniformly on `[0, T]`
to `fluidDrift c`. -/
theorem prop_fluid_limit_general {c : ℝ} (hc : 0 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | ∃ t : ℝ≥0, t ≤ T ∧
        ε ≤ |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t|})
      atTop (𝓝 0) := by
  have hP_lim := tendstoInMeasure_sup_abs_stdPoissonProcess_div
    tendsto_natCast_atTop_atTop (2 : ℝ≥0) (by positivity : 0 < ε / 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  have hα_le : ∀ᶠ n : ℕ in atTop, (α n : ℝ) / (n : ℝ) ≤ 2 :=
    hα.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hn_inv : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < ε / 3 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by positivity))
  have hrate := eventually_forall_abs_lukaRate_div_sub_lt hc hα T (by positivity : 0 < ε / 3)
  filter_upwards [hα_le, hn_inv, eventually_ge_atTop 1, hrate] with n hαn hn_inv hn1 hrate_n
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let E : Set (ℕ → ℤ) :=
    {S | ∃ t : ℝ≥0, t ≤ T ∧ ε ≤ |(S ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t|}
  have hE_meas : MeasurableSet E :=
    measurableSet_of_depends_on_le ⌊(n : ℝ) * (T : ℝ)⌋₊ _ fun S₁ S₂ hS ↦
      exists_congr fun t ↦ and_congr_right fun ht ↦ by
        rw [hS _ (Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hnR.le))]
  change poissonErdosRenyi (α n) (sparseEdgeProb c n) ((fun g k ↦ lukasiewiczWalk g k) ⁻¹' E) ≤ _
  rw [(identDistrib_lukasiewiczWalk_stdPoissonProcess (α n) (sparseEdgeProb c n)).measure_mem_eq
    hE_meas]
  refine measure_mono fun ω ⟨t, ht, hdiff⟩ ↦ ?_
  set k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  set r : ℝ≥0 := lukaRate (α n) (sparseEdgeProb c n) k
  set s : ℝ≥0 := r / (n : ℝ≥0)
  have hs_le : s ≤ (2 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    have hr_le : (r : ℝ) ≤ (α n : ℝ) := by
      rw [coe_lukaRate]
      have := pow_nonneg (sub_nonneg.mpr (unitInterval.le_one (sparseEdgeProb c n))) k
      nlinarith [(α n).coe_nonneg]
    exact (div_le_div_of_nonneg_right hr_le hnR.le).trans hαn
  have hns : Real.toNNReal ((n : ℝ) * (s : ℝ)) = r := NNReal.coe_injective <| by
    rw [Real.coe_toNNReal _ (mul_nonneg hnR.le s.coe_nonneg)]
    simp [s, mul_div_cancel₀ _ hnR.ne']
  have hfloor : |(t : ℝ) - (k : ℝ) / (n : ℝ)| < ε / 3 := by
    have hk1 : (k : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hnR.le t.coe_nonneg)
    have hk2 : (n : ℝ) * (t : ℝ) - 1 < (k : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))]
    rw [abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hnR]; linarith)]
    exact (show (t : ℝ) - (k : ℝ) / (n : ℝ) < (1 : ℝ) / (n : ℝ) by
      rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hnR]; linarith).trans hn_inv
  have hrate_t : |(s : ℝ) - (1 - Real.exp (-c * (t : ℝ)))| < ε / 3 := by
    simpa [s, r, k] using hrate_n t ht
  refine ⟨s, hs_le, ?_⟩
  rw [hns]
  have hsplit : (((stdPoissonProcess r ω : ℤ) - (k : ℤ) : ℤ) : ℝ) / (n : ℝ) - fluidDrift c t =
      ((stdPoissonProcess r ω : ℝ) / (n : ℝ) - (s : ℝ)) +
        ((s : ℝ) - (1 - Real.exp (-c * (t : ℝ)))) + ((t : ℝ) - (k : ℝ) / (n : ℝ)) := by
    rw [fluidDrift_def]; push_cast; ring
  rw [hsplit] at hdiff
  have htri := (abs_add_le
    (((stdPoissonProcess r ω : ℝ) / (n : ℝ) - (s : ℝ)) +
      ((s : ℝ) - (1 - Real.exp (-c * (t : ℝ))))) ((t : ℝ) - (k : ℝ) / (n : ℝ))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma tendsto_nat_div_self :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp [div_self hnR]

/-- **Proposition `prop:fluid`**: for `c > 0` and compact horizon `[0, T]`, `n⁻¹ S^{(n)}_{⌊n t⌋₊}`
of `G_{Poi}(n, c / n)` converges in probability uniformly on `[0, T]` to `fluidDrift c`. -/
theorem prop_fluid_limit {c : ℝ} (hc : 0 < c) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | ∃ t : ℝ≥0, t ≤ T ∧
        ε ≤ |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t|})
      atTop (𝓝 0) :=
  prop_fluid_limit_general hc tendsto_nat_div_self T hε

private lemma bddAbove_abs_walk_sub_fluidDrift {c : ℝ} (hc : 0 < c) (T : ℝ≥0) (n : ℕ)
    (g : PoissonERGraph) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦
      |(lukasiewiczWalk g ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t.1|) := by
  refine ⟨((g.1 : ℝ) + (⌊(n : ℝ) * (T : ℝ)⌋₊ : ℝ)) / (n : ℝ) + (1 + (T : ℝ)), ?_⟩
  rintro _ ⟨t, rfl⟩
  set k : ℕ := ⌊(n : ℝ) * (t.1 : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ (⌊(n : ℝ) * (T : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr t.2.2) (Nat.cast_nonneg n)))
  have hSk_abs : |(lukasiewiczWalk g k : ℝ)| ≤ (g.1 : ℝ) + (k : ℝ) := by
    rw [lukasiewiczWalk_eq_card_visited_sub]; push_cast; rw [abs_le]
    have hcard : ((traceVisitedCore k g).card : ℝ) ≤ (g.1 : ℝ) := by
      exact_mod_cast (by have := card_traceVisitedCore_add k g; omega :
        (traceVisitedCore k g).card ≤ g.1)
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (traceVisitedCore k g).card],
      by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hdiv : |(lukasiewiczWalk g k : ℝ) / (n : ℝ)| ≤
      ((g.1 : ℝ) + (⌊(n : ℝ) * (T : ℝ)⌋₊ : ℝ)) / (n : ℝ) := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have hdrift : |fluidDrift c t.1| ≤ 1 + (T : ℝ) := by
    rw [fluidDrift_def, abs_le]
    have hexp1 : Real.exp (-c * (t.1 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.1.coe_nonneg])
    exact ⟨by linarith [NNReal.coe_le_coe.mpr t.2.2],
      by linarith [Real.exp_pos (-c * (t.1 : ℝ)), t.1.coe_nonneg, T.coe_nonneg]⟩
  exact (abs_sub _ _).trans (add_le_add hdiv hdrift)

/-- **Proposition `prop:fluid` (uniform-supremum form, general `α n / n → 1`)**:
`⨆ t ∈ [0, T], |n⁻¹ S^{(n)}_{⌊n t⌋₊} - fluidDrift c t| → 0` in probability. -/
theorem prop_fluid_limit_iSup_general {c : ℝ} (hc : 0 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | ε ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T,
        |(lukasiewiczWalk g ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t.1|})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (prop_fluid_limit_general hc hα T (half_pos hε)) (fun _ ↦ bot_le) fun n ↦
    measure_mono fun g hg ↦ ?_
  have hne : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  obtain ⟨t, ht⟩ := (lt_ciSup_iff (bddAbove_abs_walk_sub_fluidDrift hc T n g)).mp
    (lt_of_lt_of_le (half_lt_self hε) hg)
  exact ⟨t.1, t.2.2, ht.le⟩

/-- **Proposition `prop:fluid` (uniform-supremum form for `G_{Poi}(n, c / n)`)**. -/
theorem prop_fluid_limit_iSup {c : ℝ} (hc : 0 < c) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | ε ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T,
        |(lukasiewiczWalk g ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t.1|})
      atTop (𝓝 0) :=
  prop_fluid_limit_iSup_general hc tendsto_nat_div_self T hε

/-! ### 4. Earliest Argmin and Giant Excursion Endpoints -/

/-- Earliest index `i ∈ [a, b]` minimizing `S i` (returning `a` when `b < a`). -/
@[expose] noncomputable def earliestArgminOn (S : ℕ → ℤ) (a b : ℕ) : ℕ :=
  if h : a ≤ b then
    ((Finset.Icc a b).filter fun i ↦
      S i = ((Finset.Icc a b).image S).min' ((Finset.nonempty_Icc.mpr h).image S)).min' (by
      obtain ⟨i, hi, him⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((Finset.Icc a b).image S) ((Finset.nonempty_Icc.mpr h).image S))
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, him⟩⟩)
  else a

private lemma earliestArgminOn_spec {S : ℕ → ℤ} {a b : ℕ} (h : a ≤ b) :
    earliestArgminOn S a b ∈ Finset.Icc a b ∧
      S (earliestArgminOn S a b) =
        ((Finset.Icc a b).image S).min' ((Finset.nonempty_Icc.mpr h).image S) ∧
      ∀ j ∈ Finset.Icc a b,
        S j = ((Finset.Icc a b).image S).min' ((Finset.nonempty_Icc.mpr h).image S) →
        earliestArgminOn S a b ≤ j := by
  simp only [earliestArgminOn, h, ↓reduceDIte]
  set F : Finset ℕ := (Finset.Icc a b).filter fun i ↦
    S i = ((Finset.Icc a b).image S).min' ((Finset.nonempty_Icc.mpr h).image S)
  have hF : F.Nonempty := by
    obtain ⟨i, hi, him⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((Finset.Icc a b).image S) ((Finset.nonempty_Icc.mpr h).image S))
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem F hF)
  exact ⟨hmem.1, hmem.2, fun j hj1 hj2 ↦ Finset.min'_le F j (Finset.mem_filter.mpr ⟨hj1, hj2⟩)⟩

/-- When `b < a`, `earliestArgminOn S a b` defaults to `a`. -/
theorem earliestArgminOn_of_lt {S : ℕ → ℤ} {a b : ℕ} (h : b < a) :
    earliestArgminOn S a b = a := by simp [earliestArgminOn, not_le.mpr h]

/-- `earliestArgminOn S a b` is always at least `a`. -/
theorem earliestArgminOn_ge (S : ℕ → ℤ) (a b : ℕ) : a ≤ earliestArgminOn S a b := by
  by_cases h : a ≤ b
  · exact (Finset.mem_Icc.mp (earliestArgminOn_spec h).1).1
  · rw [earliestArgminOn_of_lt (not_le.mp h)]

/-- For `a ≤ b`, `earliestArgminOn S a b ≤ b`. -/
theorem earliestArgminOn_le {S : ℕ → ℤ} {a b : ℕ} (h : a ≤ b) : earliestArgminOn S a b ≤ b :=
  (Finset.mem_Icc.mp (earliestArgminOn_spec h).1).2

/-- `earliestArgminOn S a b` minimizes `S` over all `j ∈ [a, b]`. -/
theorem earliestArgminOn_min {S : ℕ → ℤ} {a b j : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    S (earliestArgminOn S a b) ≤ S j := by
  rw [(earliestArgminOn_spec (S := S) (haj.trans hjb)).2.1]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem S (Finset.mem_Icc.mpr ⟨haj, hjb⟩))

/-- `earliestArgminOn S a b` is strictly smaller in value than every earlier index `j ∈ [a, i)`. -/
theorem earliestArgminOn_lt {S : ℕ → ℤ} {a b j : ℕ} (haj : a ≤ j)
    (hj : j < earliestArgminOn S a b) : S (earliestArgminOn S a b) < S j := by
  have hab : a ≤ b := by by_contra! hba; rw [earliestArgminOn_of_lt hba] at hj; omega
  have hjb : j ≤ b := hj.le.trans (earliestArgminOn_le hab)
  refine lt_of_le_of_ne (earliestArgminOn_min haj hjb) fun heq ↦ ?_
  have hspec := earliestArgminOn_spec (S := S) hab
  have hle_j := hspec.2.2 j (Finset.mem_Icc.mpr ⟨haj, hjb⟩) (heq.symm.trans hspec.2.1)
  omega

private lemma measurable_of_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] {f : Ω → α}
    (hf : ∀ y : α, MeasurableSet (f ⁻¹' {y})) : Measurable f := fun s _ ↦ by
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hf y

/-- Measurability of `earliestArgminOn` for measurable walks and measurable endpoints. -/
theorem measurable_earliestArgminOn {Ω : Type*} [MeasurableSpace Ω] {S : Ω → ℕ → ℤ}
    (hS : ∀ k, Measurable fun ω ↦ S ω k) {a b : Ω → ℕ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun ω ↦ earliestArgminOn (S ω) (a ω) (b ω) := by
  refine measurable_of_preimage_singleton fun k ↦ ?_
  have heq : (fun ω ↦ earliestArgminOn (S ω) (a ω) (b ω)) ⁻¹' {k} =
      ⋃ a₀ : ℕ, ⋃ b₀ : ℕ, ((a ⁻¹' {a₀}) ∩ (b ⁻¹' {b₀})) ∩
        ((fun ω ↦ S ω) ⁻¹' {f : ℕ → ℤ | earliestArgminOn f a₀ b₀ = k}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨a ω, b ω, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, hk⟩ ↦ by rw [h1, h2]; exact hk⟩
  rw [heq]
  refine MeasurableSet.iUnion fun a₀ ↦ MeasurableSet.iUnion fun b₀ ↦
    ((ha (measurableSet_singleton a₀)).inter (hb (measurableSet_singleton b₀))).inter
      ((measurable_pi_iff.mpr hS) (measurableSet_of_depends_on_le b₀ _ fun f₁ f₂ hf ↦ ?_))
  have harg : earliestArgminOn f₁ a₀ b₀ = earliestArgminOn f₂ a₀ b₀ := by
    by_cases hab : a₀ ≤ b₀
    · set i₁ := earliestArgminOn f₁ a₀ b₀; set i₂ := earliestArgminOn f₂ a₀ b₀
      have hi₁ : a₀ ≤ i₁ ∧ i₁ ≤ b₀ := ⟨earliestArgminOn_ge _ _ _, earliestArgminOn_le hab⟩
      have hi₂ : a₀ ≤ i₂ ∧ i₂ ≤ b₀ := ⟨earliestArgminOn_ge _ _ _, earliestArgminOn_le hab⟩
      have h12 : f₁ i₁ = f₁ i₂ := le_antisymm (earliestArgminOn_min hi₂.1 hi₂.2)
        (by rw [hf i₁ hi₁.2, hf i₂ hi₂.2]; exact earliestArgminOn_min hi₁.1 hi₁.2)
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · have := earliestArgminOn_lt (S := f₂) hi₁.1 hlt
        change f₂ i₂ < f₂ i₁ at this
        rw [← hf i₁ hi₁.2, ← hf i₂ hi₂.2] at this; omega
      · exact heq
      · have := earliestArgminOn_lt (S := f₁) hi₂.1 hgt
        change f₁ i₁ < f₁ i₂ at this; omega
    · rw [earliestArgminOn_of_lt (not_le.mp hab), earliestArgminOn_of_lt (not_le.mp hab)]
  rw [harg]

/-- Measurability of `firstHitBelow` for measurable walks and measurable start/target. -/
theorem measurable_firstHitBelow {Ω : Type*} [MeasurableSpace Ω] {S : Ω → ℕ → ℤ}
    (hS : ∀ k, Measurable fun ω ↦ S ω k) {a : Ω → ℕ} (ha : Measurable a)
    {m : Ω → ℤ} (hm : Measurable m) :
    Measurable fun ω ↦ firstHitBelow (S ω) (a ω) (m ω) := by
  refine measurable_of_preimage_singleton fun k ↦ ?_
  have heq : (fun ω ↦ firstHitBelow (S ω) (a ω) (m ω)) ⁻¹' {k} =
      ⋃ a₀ : ℕ, ⋃ m₀ : ℤ, ((a ⁻¹' {a₀}) ∩ (m ⁻¹' {m₀})) ∩
        {ω | firstHitBelow (S ω) a₀ m₀ = k} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨a ω, m ω, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, hk⟩ ↦ by rw [h1, h2]; exact hk⟩
  rw [heq]
  refine MeasurableSet.iUnion fun a₀ ↦ MeasurableSet.iUnion fun m₀ ↦
    ((ha (measurableSet_singleton a₀)).inter (hm (measurableSet_singleton m₀))).inter ?_
  rcases lt_trichotomy k a₀ with hlt | rfl | hgt
  · have hemp : {ω | firstHitBelow (S ω) a₀ m₀ = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ by
        have h' : firstHitBelow (S ω) a₀ m₀ = k := h
        have := firstHitBelow_ge (S ω) a₀ m₀; omega
    rw [hemp]; exact MeasurableSet.empty
  · have hset : {ω | firstHitBelow (S ω) k m₀ = k} =
        {ω | S ω k = m₀} ∪ ⋂ i : ℕ, ⋂ (_ : k ≤ i), {ω | S ω i ≠ m₀} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, ne_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_cases hex : ∃ i ≥ k, S ω i = m₀
        · exact Or.inl (h ▸ firstHitBelow_eq hex)
        · exact Or.inr fun i hi hEq ↦ hex ⟨i, hi, hEq⟩
      · rcases h with hk | hno
        · exact le_antisymm (firstHitBelow_le le_rfl hk) (firstHitBelow_ge _ _ _)
        · exact firstHitBelow_of_not_exists fun ⟨i, hi, hEq⟩ ↦ hno i hi hEq
    rw [hset]
    exact ((hS k) (measurableSet_singleton m₀)).union (MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun _ ↦ ((hS i) (measurableSet_singleton m₀)).compl)
  · have hset : {ω | firstHitBelow (S ω) a₀ m₀ = k} =
        {ω | S ω k = m₀} ∩ ⋂ i ∈ Finset.Ico a₀ k, {ω | S ω i ≠ m₀} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico, ne_eq]
      refine ⟨fun h ↦ ?_, fun ⟨hk, hprev⟩ ↦ ?_⟩
      · have hex : ∃ i ≥ a₀, S ω i = m₀ := by
          by_contra hno
          rw [firstHitBelow_of_not_exists hno] at h; omega
        exact ⟨h ▸ firstHitBelow_eq hex, fun i ⟨hai, hik⟩ hiEq ↦ by
          have := firstHitBelow_le hai hiEq; omega⟩
      · refine le_antisymm (firstHitBelow_le hgt.le hk) ?_
        by_contra! hlt
        exact hprev _ ⟨firstHitBelow_ge _ _ _, hlt⟩ (firstHitBelow_eq ⟨k, hgt.le, hk⟩)
    rw [hset]
    exact ((hS k) (measurableSet_singleton m₀)).inter
      (Finset.measurableSet_biInter _ fun i _ ↦ ((hS i) (measurableSet_singleton m₀)).compl)

private lemma measurable_walk_eval {τ : PoissonERGraph → ℕ} (hτ : Measurable τ) :
    Measurable fun g ↦ lukasiewiczWalk g (τ g) := by
  refine measurable_of_preimage_singleton fun z ↦ ?_
  have heq : (fun g ↦ lukasiewiczWalk g (τ g)) ⁻¹' {z} =
      ⋃ k : ℕ, (τ ⁻¹' {k}) ∩ ((fun g ↦ lukasiewiczWalk g k) ⁻¹' {z}) := by
    ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨τ g, rfl, h⟩, fun ⟨k, hk, hz⟩ ↦ by rw [hk]; exact hz⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (hτ (measurableSet_singleton k)).inter
      ((measurable_lukasiewiczWalk k) (measurableSet_singleton z))

/-- Giant excursion start index `I^{(n)} = argmin_{0 ≤ i ≤ ⌊ε n⌋₊} S_i`. -/
@[expose] noncomputable def giantStartIndex (ε : ℝ) (n : ℕ) (g : PoissonERGraph) : ℕ :=
  earliestArgminOn (lukasiewiczWalk g) 0 ⌊ε * (n : ℝ)⌋₊

/-- Giant excursion end index `J^{(n)} = firstHitBelow S I^{(n)} (S_{I^{(n)}} - 1)`. -/
@[expose] noncomputable def giantEndIndex (ε : ℝ) (n : ℕ) (g : PoissonERGraph) : ℕ :=
  firstHitBelow (lukasiewiczWalk g) (giantStartIndex ε n g)
    (lukasiewiczWalk g (giantStartIndex ε n g) - 1)

/-- Core giant sub-excursion start index
`\tilde{I}^{(n)} = argmin_{I^{(n)} + 1 ≤ i ≤ ⌊ε n⌋₊} S_i`. -/
@[expose] noncomputable def coreGiantStartIndex (ε : ℝ) (n : ℕ) (g : PoissonERGraph) : ℕ :=
  earliestArgminOn (lukasiewiczWalk g) (giantStartIndex ε n g + 1) ⌊ε * (n : ℝ)⌋₊

/-- Core giant sub-excursion end index
`\tilde{J}^{(n)} = firstHitBelow S \tilde{I}^{(n)} (S_{\tilde{I}^{(n)}} - 1)`. -/
@[expose] noncomputable def coreGiantEndIndex (ε : ℝ) (n : ℕ) (g : PoissonERGraph) : ℕ :=
  firstHitBelow (lukasiewiczWalk g) (coreGiantStartIndex ε n g)
    (lukasiewiczWalk g (coreGiantStartIndex ε n g) - 1)

/-- Measurability of `giantStartIndex ε n`. -/
@[fun_prop]
theorem measurable_giantStartIndex (ε : ℝ) (n : ℕ) : Measurable (giantStartIndex ε n) :=
  measurable_earliestArgminOn measurable_lukasiewiczWalk measurable_const measurable_const

/-- Measurability of `giantEndIndex ε n`. -/
@[fun_prop]
theorem measurable_giantEndIndex (ε : ℝ) (n : ℕ) : Measurable (giantEndIndex ε n) :=
  measurable_firstHitBelow measurable_lukasiewiczWalk (measurable_giantStartIndex ε n)
    ((measurable_walk_eval (measurable_giantStartIndex ε n)).sub measurable_const)

/-- Measurability of `coreGiantStartIndex ε n`. -/
@[fun_prop]
theorem measurable_coreGiantStartIndex (ε : ℝ) (n : ℕ) : Measurable (coreGiantStartIndex ε n) :=
  measurable_earliestArgminOn measurable_lukasiewiczWalk
    ((measurable_giantStartIndex ε n).add measurable_const) measurable_const

/-- Measurability of `coreGiantEndIndex ε n`. -/
@[fun_prop]
theorem measurable_coreGiantEndIndex (ε : ℝ) (n : ℕ) : Measurable (coreGiantEndIndex ε n) :=
  measurable_firstHitBelow measurable_lukasiewiczWalk (measurable_coreGiantStartIndex ε n)
    ((measurable_walk_eval (measurable_coreGiantStartIndex ε n)).sub measurable_const)

/-- Deterministically, the giant excursion end index `J^{(n)}` always strictly exceeds the
search horizon `⌊ε n⌋₊`. -/
theorem floor_lt_giantEndIndex (ε : ℝ) (n : ℕ) (g : PoissonERGraph) :
    ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g := by
  by_contra! hle
  have hJeq : lukasiewiczWalk g (giantEndIndex ε n g) =
      lukasiewiczWalk g (giantStartIndex ε n g) - 1 :=
    firstHitBelow_eq (exists_lukasiewiczWalk_eq g (by omega))
  have hmin : lukasiewiczWalk g (giantStartIndex ε n g) ≤
      lukasiewiczWalk g (giantEndIndex ε n g) := earliestArgminOn_min (Nat.zero_le _) hle
  omega

private lemma floor_lt_coreGiantEndIndex (ε : ℝ) (n : ℕ) (g : PoissonERGraph) :
    ⌊ε * (n : ℝ)⌋₊ < coreGiantEndIndex ε n g := by
  by_contra! hle
  have hJeq : lukasiewiczWalk g (coreGiantEndIndex ε n g) =
      lukasiewiczWalk g (coreGiantStartIndex ε n g) - 1 :=
    firstHitBelow_eq (exists_lukasiewiczWalk_eq g (by omega))
  have hge : giantStartIndex ε n g + 1 ≤ coreGiantEndIndex ε n g :=
    (earliestArgminOn_ge _ _ _).trans (firstHitBelow_ge _ _ _)
  have hmin : lukasiewiczWalk g (coreGiantStartIndex ε n g) ≤
      lukasiewiczWalk g (coreGiantEndIndex ε n g) := earliestArgminOn_min hge hle
  omega

private lemma exists_pos_min_fluidDrift_Icc {c : ℝ} (hc : 1 < c) (a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hb : b < giantFraction c) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc a b, m ≤ fluidDrift c t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩
    (continuous_fluidDrift c).continuousOn
  exact ⟨fluidDrift c t₀, fluidDrift_pos_of_lt_giantFraction hc (ha.trans_le ht₀.1)
    (ht₀.2.trans_lt hb), fun t ht ↦ hmin ht⟩

private lemma exists_fluid_event_controls_indices {c ε δ : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ g : PoissonERGraph,
      (∀ t : ℝ≥0, t ≤ (2 : ℝ≥0) →
        |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t| < η) →
      (giantStartIndex ε n g : ℝ) / (n : ℝ) < δ ∧
        |(giantEndIndex ε n g : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
        (coreGiantStartIndex ε n g : ℝ) / (n : ℝ) < δ ∧
        |(coreGiantEndIndex ε n g : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
        giantStartIndex ε n g + 1 ≤ ⌊ε * (n : ℝ)⌋₊ ∧
        ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g := by
  set β := giantFraction c
  have hβ0 : 0 < β := giantFraction_pos hc
  have hβ1 : β < 1 := giantFraction_lt_one hc
  set δ₀ : ℝ := min (min δ (ε / 2)) ((β - 2 * ε) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ (half_pos hε0)) (by linarith)
  have hδ₀_le_δ : δ₀ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_le_ε2 : δ₀ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_le_gap : δ₀ ≤ (β - 2 * ε) / 2 := min_le_right _ _
  obtain ⟨m₁, hm₁_pos, hm₁⟩ :=
    exists_pos_min_fluidDrift_Icc hc δ₀ ε hδ₀_pos (by linarith) (by linarith)
  obtain ⟨m₃, hm₃_pos, hm₃⟩ :=
    exists_pos_min_fluidDrift_Icc hc ε (β - δ₀) hε0 (by linarith) (by linarith)
  set m := min m₁ m₃
  have hm_pos : 0 < m := lt_min hm₁_pos hm₃_pos
  have hcont0 := (continuous_fluidDrift c).continuousAt (x := 0)
  rw [Metric.continuousAt_iff, fluidDrift_zero] at hcont0
  obtain ⟨r, hr_pos, hr⟩ := hcont0 (m / 4) (by positivity)
  set δ₁ : ℝ := min (r / 2) (δ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hr_pos) (half_pos hδ₀_pos)
  have hδ₁_le_δ₀2 : δ₁ ≤ δ₀ / 2 := min_le_right _ _
  obtain ⟨m₂, hm₂_pos, hm₂⟩ :=
    exists_pos_min_fluidDrift_Icc hc (δ₁ / 2) ε (half_pos hδ₁_pos) (by linarith) (by linarith)
  set v : ℝ := -fluidDrift c (β + δ₀ / 2)
  have hv_pos : 0 < v := neg_pos.mpr (fluidDrift_neg_of_gt_giantFraction hc (by linarith))
  have hcont_hi := (continuous_fluidDrift c).continuousAt (x := β + δ₀ / 2)
  rw [Metric.continuousAt_iff] at hcont_hi
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hcont_hi (v / 2) (half_pos hv_pos)
  set η : ℝ := min (min (m / 4) (m₂ / 2)) (v / 6)
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη_m : η ≤ m / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_m₂ : η ≤ m₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_v : η ≤ v / 6 := min_le_right _ _
  refine ⟨η, hη_pos, ?_⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      max (max (2 / δ₁) (1 / r₂)) (max (6 / v) (4 / ε)) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop 1, hbound] with n hn1 hbn g hgood
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_δ₁ : 2 / δ₁ < (n : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hbn
  have hn_r₂ : 1 / r₂ < (n : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hbn
  have hn_v : 6 / v < (n : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hbn
  have hn_ε : 4 / ε < (n : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hbn
  have hgood_k : ∀ k : ℕ, (k : ℝ) / (n : ℝ) ≤ 2 →
      |(lukasiewiczWalk g k : ℝ) / (n : ℝ) - fluidDrift c ((k : ℝ) / (n : ℝ))| < η := fun k hk ↦ by
    let t : ℝ≥0 := ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) hnR.le⟩
    have hfl : ⌊(n : ℝ) * (t : ℝ)⌋₊ = k := by
      change ⌊(n : ℝ) * ((k : ℝ) / (n : ℝ))⌋₊ = k
      rw [mul_div_cancel₀ _ hnR.ne', Nat.floor_natCast]
    have hg := hgood t (NNReal.coe_le_coe.mp hk); rw [hfl] at hg; exact hg
  set M : ℕ := ⌊ε * (n : ℝ)⌋₊
  set I := giantStartIndex ε n g; set It := coreGiantStartIndex ε n g
  have hle_ε : ∀ k ≤ M, (k : ℝ) / (n : ℝ) ≤ ε := fun k hk ↦
    (div_le_iff₀ hnR).mpr ((Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hε0.le hnR.le)))
  have hI_le_M : I ≤ M := earliestArgminOn_le (Nat.zero_le M)
  have hSI_div : (lukasiewiczWalk g I : ℝ) / (n : ℝ) ≤ 0 := by
    have hSI_le0 : lukasiewiczWalk g I ≤ 0 := by
      simpa only [I, giantStartIndex, M, lukasiewiczWalk_zero] using
        earliestArgminOn_min (S := lukasiewiczWalk g) (a := 0) (b := M) le_rfl (Nat.zero_le M)
    exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hSI_le0) hnR.le
  have hI_lt_δ₁2 : (I : ℝ) / (n : ℝ) < δ₁ / 2 := by
    by_contra! hge
    have hmin_I := hm₂ ((I : ℝ) / (n : ℝ)) ⟨hge, hle_ε I hI_le_M⟩
    linarith [(abs_lt.mp (hgood_k I (by linarith [hle_ε I hI_le_M]))).1]
  have hI1_div_le_δ₁ : ((I + 1 : ℕ) : ℝ) / (n : ℝ) ≤ δ₁ := by
    have hinv : (1 : ℝ) / (n : ℝ) < δ₁ / 2 :=
      (div_lt_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)).mpr
        (by linarith [(div_lt_iff₀ hδ₁_pos).mp hn_δ₁])
    push_cast; rw [add_div]; linarith
  have hI1_le_M : I + 1 ≤ M := by
    have h1 : ((I + 1 : ℕ) : ℝ) ≤ δ₁ * (n : ℝ) := (div_le_iff₀ hnR).mp hI1_div_le_δ₁
    have h2 : (4 : ℝ) < ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε0).mp hn_ε]
    exact Nat.le_floor (by nlinarith)
  have hSI1_bound : (lukasiewiczWalk g (I + 1) : ℝ) / (n : ℝ) < m / 2 := by
    have hdist : dist (((I + 1 : ℕ) : ℝ) / (n : ℝ)) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact lt_of_le_of_lt (hI1_div_le_δ₁.trans (min_le_left _ _)) (half_lt_self hr_pos)
    have hres := hr hdist; rw [Real.dist_eq, sub_zero] at hres
    have hle := le_abs_self (fluidDrift c (((I + 1 : ℕ) : ℝ) / (n : ℝ)))
    linarith [(abs_lt.mp (hgood_k (I + 1) (by linarith))).2]
  have hIt_le_M : It ≤ M := earliestArgminOn_le hI1_le_M
  have hSIt_bound : (lukasiewiczWalk g It : ℝ) / (n : ℝ) < m / 2 :=
    (div_le_div_of_nonneg_right (Int.cast_le.mpr
      (earliestArgminOn_min (S := lukasiewiczWalk g) (a := I + 1) (b := M) le_rfl hI1_le_M))
      hnR.le).trans_lt hSI1_bound
  have hIt_lt_δ₀ : (It : ℝ) / (n : ℝ) < δ₀ := by
    by_contra! hge
    have hmin_It : m ≤ fluidDrift c ((It : ℝ) / (n : ℝ)) :=
      (min_le_left m₁ m₃).trans (hm₁ _ ⟨hge, hle_ε It hIt_le_M⟩)
    linarith [(abs_lt.mp (hgood_k It (by linarith [hle_ε It hIt_le_M]))).1]
  have hEnd_bound : ∀ (s : ℕ), s ≤ M → (lukasiewiczWalk g s : ℝ) / (n : ℝ) < m / 2 →
      M < firstHitBelow (lukasiewiczWalk g) s (lukasiewiczWalk g s - 1) →
      |(firstHitBelow (lukasiewiczWalk g) s (lukasiewiczWalk g s - 1) : ℝ) / (n : ℝ) - β| < δ := by
    intro s hsM hSs_lt hMe
    set e := firstHitBelow (lukasiewiczWalk g) s (lukasiewiczWalk g s - 1)
    have hex : ∃ i ≥ s, lukasiewiczWalk g i = lukasiewiczWalk g s - 1 :=
      exists_lukasiewiczWalk_eq g (by omega)
    have he_eq : lukasiewiczWalk g e = lukasiewiczWalk g s - 1 := firstHitBelow_eq hex
    have he_gt_ε : ε < (e : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hnR]
      have hM1 : (M : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hMe
      linarith [Nat.lt_floor_add_one (ε * (n : ℝ))]
    have hlo_e : β - δ₀ < (e : ℝ) / (n : ℝ) := by
      by_contra! hle
      have hmin_e : m ≤ fluidDrift c ((e : ℝ) / (n : ℝ)) :=
        (min_le_right m₁ m₃).trans (hm₃ _ ⟨he_gt_ε.le, hle⟩)
      have hSe_lt : (lukasiewiczWalk g e : ℝ) / (n : ℝ) < m / 2 := by
        rw [he_eq]; push_cast; rw [sub_div]; linarith [div_pos one_pos hnR]
      linarith [(abs_lt.mp (hgood_k e (by linarith))).1]
    set k_hi : ℕ := ⌊(β + δ₀ / 2) * (n : ℝ)⌋₊
    have hs_le_khi : s ≤ k_hi :=
      hsM.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hnR.le))
    have hkhi_div_le : (k_hi : ℝ) / (n : ℝ) ≤ β + δ₀ / 2 :=
      (div_le_iff₀ hnR).mpr (Nat.floor_le (by positivity))
    have hkhi_dist : dist ((k_hi : ℝ) / (n : ℝ)) (β + δ₀ / 2) < r₂ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hkhi_div_le), neg_sub]
      have h1 : (β + δ₀ / 2) - (k_hi : ℝ) / (n : ℝ) < 1 / (n : ℝ) := by
        rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hnR]
        linarith [Nat.lt_floor_add_one ((β + δ₀ / 2) * (n : ℝ))]
      exact h1.trans ((div_lt_iff₀ hnR).mpr (by linarith [(div_lt_iff₀ hr₂_pos).mp hn_r₂]))
    have hdrift_khi : fluidDrift c ((k_hi : ℝ) / (n : ℝ)) < -v / 2 := by
      have hres := hr₂ hkhi_dist; rw [Real.dist_eq] at hres; linarith [(abs_lt.mp hres).2]
    have hSkhi_lt : (lukasiewiczWalk g k_hi : ℝ) / (n : ℝ) < -v / 3 := by
      linarith [(abs_lt.mp (hgood_k k_hi (by linarith))).2]
    have hdrift_s_nonneg : 0 ≤ fluidDrift c ((s : ℝ) / (n : ℝ)) := by
      rcases eq_or_lt_of_le (div_nonneg (Nat.cast_nonneg s) hnR.le) with h0 | hpos
      · rw [← h0, fluidDrift_zero]
      · exact (fluidDrift_pos_of_lt_giantFraction hc hpos (by linarith [hle_ε s hsM])).le
    have hSs_gt : -η < (lukasiewiczWalk g s : ℝ) / (n : ℝ) := by
      linarith [(abs_lt.mp (hgood_k s (by linarith [hle_ε s hsM]))).1]
    have hinv_v : (1 : ℝ) / (n : ℝ) < v / 6 :=
      (div_lt_div_iff₀ hnR (by norm_num : (0 : ℝ) < 6)).mpr
        (by linarith [(div_lt_iff₀ hv_pos).mp hn_v])
    have hSkhi_le : lukasiewiczWalk g k_hi ≤ lukasiewiczWalk g s - 1 := by
      have hR : (lukasiewiczWalk g k_hi : ℝ) / (n : ℝ) <
          ((lukasiewiczWalk g s - 1 : ℤ) : ℝ) / (n : ℝ) := by
        push_cast; rw [sub_div]; linarith
      exact (Int.cast_lt (R := ℝ).mp ((div_lt_div_iff_of_pos_right hnR).mp hR)).le
    have he_le_khi : e ≤ k_hi := by
      by_contra! hlt
      have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex (by omega) hs_le_khi hlt
      omega
    have hhi_e : (e : ℝ) / (n : ℝ) ≤ β + δ₀ / 2 :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr he_le_khi) hnR.le).trans hkhi_div_le
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  exact ⟨by linarith, hEnd_bound I hI_le_M (by linarith) (floor_lt_giantEndIndex ε n g),
    hIt_lt_δ₀.trans_le hδ₀_le_δ,
    hEnd_bound It hIt_le_M hSIt_bound (floor_lt_coreGiantEndIndex ε n g),
    hI1_le_M, floor_lt_giantEndIndex ε n g⟩

private lemma tendsto_zero_of_eventually_fluid_imp {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) {E : ℕ → Set PoissonERGraph}
    {η : ℝ} (hη : 0 < η)
    (himp : ∀ᶠ n : ℕ in atTop, ∀ g : PoissonERGraph,
      (∀ t : ℝ≥0, t ≤ (2 : ℝ≥0) →
        |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t| < η) →
      g ∉ E n) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n) (E n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (prop_fluid_limit_general (zero_lt_one.trans hc) hα (2 : ℝ≥0) hη)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [himp] with n hn
  refine measure_mono fun g hg ↦ ?_
  by_contra hno
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hno
  exact hn g hno hg

/-- Convergence in probability `I^{(n)} / n → 0` for `α n / n → 1` (`c > 1`, `0 < ε < β(c)/2`). -/
theorem tendsto_prob_giantStartIndex_div_general {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ (giantStartIndex ε n g : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hev⟩ := exists_fluid_event_controls_indices hc hε0 hε hδ
  exact tendsto_zero_of_eventually_fluid_imp hc hα hη
    (hev.mono fun _ hn g hg ↦ not_le_of_gt (hn g hg).1)

/-- Convergence in probability `I^{(n)} / n → 0` for `G_{Poi}(n, c / n)`. -/
theorem tendsto_prob_giantStartIndex_div {c : ℝ} (hc : 1 < c)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | δ ≤ (giantStartIndex ε n g : ℝ) / (n : ℝ)}) atTop (𝓝 0) :=
  tendsto_prob_giantStartIndex_div_general hc tendsto_nat_div_self hε0 hε hδ

/-- Convergence in probability `J^{(n)} / n → β(c)` for `α n / n → 1`. -/
theorem tendsto_prob_giantEndIndex_div_general {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ |(giantEndIndex ε n g : ℝ) / (n : ℝ) - giantFraction c|}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hev⟩ := exists_fluid_event_controls_indices hc hε0 hε hδ
  exact tendsto_zero_of_eventually_fluid_imp hc hα hη
    (hev.mono fun _ hn g hg ↦ not_le_of_gt (hn g hg).2.1)

/-- Convergence in probability `J^{(n)} / n → β(c)` for `G_{Poi}(n, c / n)`. -/
theorem tendsto_prob_giantEndIndex_div {c : ℝ} (hc : 1 < c)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | δ ≤ |(giantEndIndex ε n g : ℝ) / (n : ℝ) - giantFraction c|}) atTop (𝓝 0) :=
  tendsto_prob_giantEndIndex_div_general hc tendsto_nat_div_self hε0 hε hδ

/-- Convergence in probability `\tilde{I}^{(n)} / n → 0` for `α n / n → 1`. -/
theorem tendsto_prob_coreGiantStartIndex_div_general {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ (coreGiantStartIndex ε n g : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hev⟩ := exists_fluid_event_controls_indices hc hε0 hε hδ
  exact tendsto_zero_of_eventually_fluid_imp hc hα hη
    (hev.mono fun _ hn g hg ↦ not_le_of_gt (hn g hg).2.2.1)

/-- Convergence in probability `\tilde{I}^{(n)} / n → 0` for `G_{Poi}(n, c / n)`. -/
theorem tendsto_prob_coreGiantStartIndex_div {c : ℝ} (hc : 1 < c)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | δ ≤ (coreGiantStartIndex ε n g : ℝ) / (n : ℝ)}) atTop (𝓝 0) :=
  tendsto_prob_coreGiantStartIndex_div_general hc tendsto_nat_div_self hε0 hε hδ

/-- Convergence in probability `\tilde{J}^{(n)} / n → β(c)` for `α n / n → 1`. -/
theorem tendsto_prob_coreGiantEndIndex_div_general {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ |(coreGiantEndIndex ε n g : ℝ) / (n : ℝ) - giantFraction c|}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hev⟩ := exists_fluid_event_controls_indices hc hε0 hε hδ
  exact tendsto_zero_of_eventually_fluid_imp hc hα hη
    (hev.mono fun _ hn g hg ↦ not_le_of_gt (hn g hg).2.2.2.1)

/-- Convergence in probability `\tilde{J}^{(n)} / n → β(c)` for `G_{Poi}(n, c / n)`. -/
theorem tendsto_prob_coreGiantEndIndex_div {c : ℝ} (hc : 1 < c)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | δ ≤ |(coreGiantEndIndex ε n g : ℝ) / (n : ℝ) - giantFraction c|}) atTop (𝓝 0) :=
  tendsto_prob_coreGiantEndIndex_div_general hc tendsto_nat_div_self hε0 hε hδ

/-- With probability tending to `1`, the giant excursion brackets the search horizon:
`I^{(n)} + 1 ≤ ⌊ε n⌋₊ < J^{(n)}`, discharging the structural hypotheses of
`argmin_excursion_component_card_ge`. -/
theorem tendsto_prob_giantStartIndex_lt_horizon_lt_giantEndIndex_general {c : ℝ} (hc : 1 < c)
    {α : ℕ → ℝ≥0} (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | giantStartIndex ε n g + 1 ≤ ⌊ε * (n : ℝ)⌋₊ ∧
        ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g}) atTop (𝓝 1) := by
  obtain ⟨η, hη, hev⟩ := exists_fluid_event_controls_indices hc hε0 hε one_pos
  have hcompl := tendsto_zero_of_eventually_fluid_imp hc hα hη
    (E := fun n ↦ {g | giantStartIndex ε n g + 1 ≤ ⌊ε * (n : ℝ)⌋₊ ∧
      ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g}ᶜ)
    (hev.mono fun _ hn g hg hnot ↦ hnot ⟨(hn g hg).2.2.2.2.1, (hn g hg).2.2.2.2.2⟩)
  have h1 : Tendsto (fun n ↦ (1 : ℝ≥0∞) - poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | giantStartIndex ε n g + 1 ≤ ⌊ε * (n : ℝ)⌋₊ ∧
        ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g}ᶜ) atTop (𝓝 (1 - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hcompl (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hmeas : MeasurableSet {g | giantStartIndex ε n g + 1 ≤ ⌊ε * (n : ℝ)⌋₊ ∧
      ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g} :=
    (measurableSet_le ((measurable_giantStartIndex ε n).add measurable_const)
      measurable_const).inter (measurableSet_lt measurable_const (measurable_giantEndIndex ε n))
  rw [prob_compl_eq_one_sub hmeas, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- Specialization of `tendsto_prob_giantStartIndex_lt_horizon_lt_giantEndIndex_general` to
`G_{Poi}(n, c / n)`. -/
theorem tendsto_prob_giantStartIndex_lt_horizon_lt_giantEndIndex {c : ℝ} (hc : 1 < c)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | giantStartIndex ε n g + 1 ≤ ⌊ε * (n : ℝ)⌋₊ ∧
        ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g}) atTop (𝓝 1) :=
  tendsto_prob_giantStartIndex_lt_horizon_lt_giantEndIndex_general hc tendsto_nat_div_self hε0 hε

/-! ### 5. Erratum 1 Counterexamples (`arXiv:2211.01828`, lines 251–252) -/

/-- **Erratum 1(a) (`arXiv:2211.01828`, line 251)**: Taking the argmin over `1 ≤ j ≤ M` instead
of `0 ≤ j ≤ M` need not yield a running minimum of `lukasiewiczWalk g`. For every `α > 0` and
`p > 0`, there is a measurable event of strictly positive `poissonErdosRenyi α p`-measure where
`earliestArgminOn (lukasiewiczWalk g) 1 1 = 1` has `lukasiewiczWalk g 1 > lukasiewiczWalk g 0`,
so `1` is not a running minimum. -/
theorem erratum_argmin_from_one_not_running_min {α : ℝ≥0} (hα : 0 < α) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∃ E : Set PoissonERGraph, MeasurableSet E ∧ 0 < poissonErdosRenyi α p E ∧
      ∀ g ∈ E,
        earliestArgminOn (lukasiewiczWalk g) 1 1 = 1 ∧
        lukasiewiczWalk g 0 < lukasiewiczWalk g 1 ∧
        ¬ (∀ j < earliestArgminOn (lukasiewiczWalk g) 1 1,
          lukasiewiczWalk g (earliestArgminOn (lukasiewiczWalk g) 1 1) < lukasiewiczWalk g j) := by
  let E : Set PoissonERGraph := stepDiscovery 1 ⁻¹' {2}
  have hE_meas : MeasurableSet E := (measurable_stepDiscovery 1) (measurableSet_singleton 2)
  have hE_pos : 0 < poissonErdosRenyi α p E := by
    have hmap := Measure.map_apply (measurable_stepDiscovery 1) (measurableSet_singleton 2)
      (μ := poissonErdosRenyi α p)
    rw [((iIndepFun_stepDiscovery α p).2 0).map_eq, pow_zero, mul_one] at hmap
    change 0 < poissonErdosRenyi α p (stepDiscovery 1 ⁻¹' {2})
    rw [← hmap, pos_iff_ne_zero, TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
    left
    have hp_nn : 0 < unitInterval.toNNReal p := by
      rw [← NNReal.coe_lt_coe]; simpa [unitInterval.coe_toNNReal] using hp
    exact (mul_pos hα hp_nn).ne'
  refine ⟨E, hE_meas, hE_pos, fun g hg ↦ ?_⟩
  have hg2 : stepDiscovery 1 g = 2 := hg
  have harg : earliestArgminOn (lukasiewiczWalk g) 1 1 = 1 :=
    le_antisymm (earliestArgminOn_le le_rfl) (earliestArgminOn_ge _ 1 1)
  have hS1 : lukasiewiczWalk g 1 = 1 := by
    rw [lukasiewiczWalk_succ, lukasiewiczWalk_zero, hg2]; norm_num
  refine ⟨harg, by rw [lukasiewiczWalk_zero, hS1]; norm_num, fun hmin ↦ ?_⟩
  have h0 := hmin 0 (by omega); rw [harg, lukasiewiczWalk_zero, hS1] at h0; omega

/-- **Erratum 1(b)–(c) (`arXiv:2211.01828`, line 251)**: For every `α > 0` and `0 < p < 1`,
under `poissonErdosRenyi α p`:
1. With strictly positive probability, `i₀ = 1` is a strict running minimum (`S_0 = 0`, `S_1 = -1`)
   whose excursion `[1, 3]` discovers `1` core vertex (`stepDiscovery 2 g = 1`, forming `1` core
   component), yet `ΔS_1 + 1 = (S_1 - S_0) + 1 = 0 ≠ 1 = ΔS_2 + 1` (off-by-one index shift).
2. With strictly positive probability, `i₀ = 0` is a strict running minimum with
   `stepDiscovery 1 g = 2` (so `ΔS_1 + 1 = 2` sub-excursions), yet the discovered core vertices
   form a triangle with root `Sum.inl 0` and hence only `1` connected component of `coreGraph g`. -/
theorem erratum_core_split_index_and_count {α : ℝ≥0} (hα : 0 < α) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (∃ E₁ : Set PoissonERGraph, MeasurableSet E₁ ∧ 0 < poissonErdosRenyi α p E₁ ∧
      ∀ g ∈ E₁,
        lukasiewiczWalk g 0 = 0 ∧ lukasiewiczWalk g 1 = -1 ∧
        (∀ j < 1, lukasiewiczWalk g 1 < lukasiewiczWalk g j) ∧
        stepDiscovery 2 g = 1 ∧
        firstHitBelow (lukasiewiczWalk g) 1 (lukasiewiczWalk g 1 - 1) = 3 ∧
        (traceVisitedCore 3 g \ traceVisitedCore 1 g).card = 1 ∧
        (lukasiewiczWalk g 1 - lukasiewiczWalk g 0) + 1 = 0 ∧
        (lukasiewiczWalk g 2 - lukasiewiczWalk g 1) + 1 = 1 ∧
        {C : (coreGraph g).ConnectedComponent |
          C.supp ⊆ ((traceVisitedCore 3 g \ traceVisitedCore 1 g :
            Finset (Fin g.1)) : Set (Fin g.1))}.ncard = 1) ∧
    (∃ E₂ : Set PoissonERGraph, MeasurableSet E₂ ∧ 0 < poissonErdosRenyi α p E₂ ∧
      ∀ g ∈ E₂,
        g.1 = 2 ∧
        (∀ j < 0, lukasiewiczWalk g 0 < lukasiewiczWalk g j) ∧
        stepDiscovery 1 g = 2 ∧
        (lukasiewiczWalk g 1 - lukasiewiczWalk g 0) + 1 = 2 ∧
        firstHitBelow (lukasiewiczWalk g) 0 (lukasiewiczWalk g 0 - 1) = 3 ∧
        (traceVisitedCore 3 g \ traceVisitedCore 0 g).card = 2 ∧
        (coreGraph g).Connected ∧
        {C : (coreGraph g).ConnectedComponent |
          C.supp ⊆ ((traceVisitedCore 3 g \ traceVisitedCore 0 g :
            Finset (Fin g.1)) : Set (Fin g.1))}.ncard = 1) := by
  have hp_nn : 0 < unitInterval.toNNReal p := by
    rw [← NNReal.coe_lt_coe]; simpa [unitInterval.coe_toNNReal] using hp0
  have hq_nn : 0 < unitInterval.toNNReal (unitInterval.symm p) := by
    rw [← NNReal.coe_lt_coe]
    simpa [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] using sub_pos.mpr hp1
  constructor
  · let v : Fin 3 → ℕ := ![0, 1, 0]
    let f : PoissonERGraph → Fin 3 → ℕ := fun g i ↦ stepDiscovery (i.1 + 1) g
    have hf_meas : Measurable f := measurable_pi_iff.mpr fun i ↦ measurable_stepDiscovery (i.1 + 1)
    have hE₁_pos : 0 < poissonErdosRenyi α p (f ⁻¹' {v}) := by
      have hm := Measure.map_apply hf_meas (measurableSet_singleton v) (μ := poissonErdosRenyi α p)
      rw [(hasLaw_stepDiscovery_prefix α p 3).map_eq] at hm
      rw [← hm, show ({v} : Set (Fin 3 → ℕ)) = Set.univ.pi fun i : Fin 3 ↦ {v i} by
        ext x; simp [funext_iff], Measure.pi_pi, Fin.prod_univ_three]
      refine ENNReal.mul_pos (ENNReal.mul_pos
        ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ _).mpr (Or.inr rfl))
        ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ _).mpr
          (Or.inl (mul_pos (mul_pos hα hp_nn) (pow_pos hq_nn _)).ne'))).ne'
        ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ _).mpr (Or.inr rfl))
    refine ⟨f ⁻¹' {v}, hf_meas (measurableSet_singleton v), hE₁_pos, fun g hg ↦ ?_⟩
    have hd1 : stepDiscovery 1 g = 0 := congrFun hg 0
    have hd2 : stepDiscovery 2 g = 1 := congrFun hg 1
    have hd3 : stepDiscovery 3 g = 0 := congrFun hg 2
    have hS0 : lukasiewiczWalk g 0 = 0 := lukasiewiczWalk_zero g
    have hS1 : lukasiewiczWalk g 1 = -1 := by rw [lukasiewiczWalk_succ, hS0, hd1]; norm_num
    have hS2 : lukasiewiczWalk g 2 = -1 := by rw [lukasiewiczWalk_succ, hS1, hd2]; norm_num
    have hS3 : lukasiewiczWalk g 3 = -2 := by rw [lukasiewiczWalk_succ, hS2, hd3]; norm_num
    have hmin1 : ∀ j < 1, lukasiewiczWalk g 1 < lukasiewiczWalk g j := fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      omega
    have hJ : firstHitBelow (lukasiewiczWalk g) 1 (lukasiewiczWalk g 1 - 1) = 3 := by
      refine le_antisymm (firstHitBelow_le (by omega) (by omega)) ?_
      by_contra! hlt
      have hge := firstHitBelow_ge (lukasiewiczWalk g) 1 (lukasiewiczWalk g 1 - 1)
      have heq := firstHitBelow_eq (S := lukasiewiczWalk g) (a := 1)
        (m := lukasiewiczWalk g 1 - 1) ⟨3, by omega, by omega⟩
      set k := firstHitBelow (lukasiewiczWalk g) 1 (lukasiewiczWalk g 1 - 1)
      have hk : k = 1 ∨ k = 2 := by omega
      rcases hk with hk | hk <;> rw [hk] at heq <;> omega
    obtain ⟨_, hcard, hcomp⟩ := excursion_visitedCore_sdiff_union_components g hmin1
    rw [hJ] at hcard hcomp
    have hcard1 : (traceVisitedCore 3 g \ traceVisitedCore 1 g).card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
    have hncard : {C : (coreGraph g).ConnectedComponent |
        C.supp ⊆ ((traceVisitedCore 3 g \ traceVisitedCore 1 g :
          Finset (Fin g.1)) : Set (Fin g.1))}.ncard = 1 := by
      have hset : {C : (coreGraph g).ConnectedComponent |
          C.supp ⊆ ((traceVisitedCore 3 g \ traceVisitedCore 1 g :
            Finset (Fin g.1)) : Set (Fin g.1))} = {(coreGraph g).connectedComponentMk u} := by
        ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hsub ↦ ?_, fun hC ↦ ?_⟩
        · obtain ⟨w, hw⟩ := C.nonempty_supp
          have hw_eq : w = u := by have := hsub hw; rw [hu] at this; simpa using this
          exact ((ConnectedComponent.mem_supp_iff _ _).mp (hw_eq ▸ hw)).symm
        · subst hC
          exact (hcomp ((coreGraph g).connectedComponentMk u)).resolve_right fun hdisj ↦
            Set.disjoint_left.mp hdisj ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)
              (by rw [hu]; simp)
      rw [hset, Set.ncard_singleton]
    exact ⟨hS0, hS1, hmin1, hd2, hJ, hcard1, by omega, by omega, hncard⟩
  · let Cg : Set (SimpleGraph (ℕ ⊕ Fin 2)) :=
      {G | G.Adj (Sum.inl 0) (Sum.inr 0) ∧ G.Adj (Sum.inl 0) (Sum.inr 1) ∧
        G.Adj (Sum.inr 0) (Sum.inr 1)}
    let E₂ : Set PoissonERGraph :=
      (fun G : SimpleGraph (ℕ ⊕ Fin 2) ↦ (⟨2, G⟩ : PoissonERGraph)) '' Cg
    have hCg_meas : MeasurableSet Cg :=
      (measurable_iff_adj.mp measurable_id (Sum.inl 0) (Sum.inr (0 : Fin 2))).setOf.inter
        ((measurable_iff_adj.mp measurable_id (Sum.inl 0) (Sum.inr (1 : Fin 2))).setOf.inter
        (measurable_iff_adj.mp measurable_id (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2))).setOf)
    have hpre2 : (fun G : SimpleGraph (ℕ ⊕ Fin 2) ↦ (⟨2, G⟩ : PoissonERGraph)) ⁻¹' E₂ = Cg :=
      Set.preimage_image_eq Cg fun _ _ h ↦ by simpa using h
    have hE₂_meas : MeasurableSet E₂ := by
      rw [MeasurableSpace.measurableSet_iInf]; intro M
      by_cases hM : M = 2
      · subst hM
        change MeasurableSet
          ((fun G : SimpleGraph (ℕ ⊕ Fin 2) ↦ (⟨2, G⟩ : PoissonERGraph)) ⁻¹' E₂)
        rw [hpre2]; exact hCg_meas
      · change MeasurableSet
          ((fun G : SimpleGraph (ℕ ⊕ Fin M) ↦ (⟨M, G⟩ : PoissonERGraph)) ⁻¹' E₂)
        have hemp : (fun G : SimpleGraph (ℕ ⊕ Fin M) ↦ (⟨M, G⟩ : PoissonERGraph)) ⁻¹' E₂ = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hmk⟩ ↦ hM (congrArg Sigma.fst hmk).symm
        rw [hemp]; exact MeasurableSet.empty
    have hE₂_pos : 0 < poissonErdosRenyi α p E₂ := by
      rw [poissonErdosRenyi_def,
        Measure.bind_apply hE₂_meas (measurable_of_countable _).aemeasurable]
      let φ : ℕ → ℝ≥0∞ := fun N ↦ ((poissonERCond N p).map
        (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph))) E₂
      have hterm : ProbabilityTheory.poissonMeasure α {2} * φ 2 ≤
          ∫⁻ N, φ N ∂ProbabilityTheory.poissonMeasure α := by
        have hmul := MeasureTheory.mul_meas_ge_le_lintegral₀
          (μ := ProbabilityTheory.poissonMeasure α) (measurable_of_countable φ).aemeasurable (φ 2)
        have hsub : ({2} : Set ℕ) ⊆ {N | φ 2 ≤ φ N} := fun N hN ↦ by
          simp only [Set.mem_singleton_iff] at hN; subst hN; exact (le_rfl : φ 2 ≤ φ 2)
        calc ProbabilityTheory.poissonMeasure α {2} * φ 2
            = φ 2 * ProbabilityTheory.poissonMeasure α {2} := mul_comm _ _
          _ ≤ φ 2 * ProbabilityTheory.poissonMeasure α {N | φ 2 ≤ φ N} := by
              gcongr
          _ ≤ ∫⁻ N, φ N ∂ProbabilityTheory.poissonMeasure α := hmul
      refine lt_of_lt_of_le ?_ hterm
      have hpoi_ne : ProbabilityTheory.poissonMeasure α {2} ≠ 0 :=
        (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff α 2).mpr (Or.inl hα.ne')
      have hcond_pos : 0 < φ 2 := by
        dsimp only [φ]
        rw [Measure.map_apply (measurable_sigmaMkER 2) hE₂_meas, hpre2, poissonERCond_def,
          Measure.map_apply measurable_fromEdgeSet hCg_meas]
        let B : Finset (Sym2 (ℕ ⊕ Fin 2)) :=
          {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 0, Sum.inr 1), s(Sum.inr 0, Sum.inr 1)}
        have hBu : (B : Set _) ⊆ nonStackEdges 2 := fun e he ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, B] at he
          rcases he with rfl | rfl | rfl <;> simp
        have hpreB : SimpleGraph.fromEdgeSet ⁻¹' Cg =
            {S : Set (Sym2 (ℕ ⊕ Fin 2)) |
              (B : Set _) ⊆ S ∧ Disjoint ((∅ : Finset (Sym2 (ℕ ⊕ Fin 2))) : Set _) S} := by
          ext S
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, fromEdgeSet_adj, Cg, B,
            Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
            Set.singleton_subset_iff, Finset.coe_empty, Set.empty_disjoint, and_true, ne_eq,
            Sum.inl_ne_inr, not_false_eq_true, Sum.inr.injEq, Fin.zero_ne_one]
        rw [hpreB, setBernoulli_subset_inter_disjoint_finset p hBu (by simp) (by simp)]
        simp only [Finset.card_empty, pow_zero, mul_one]
        exact ENNReal.pow_pos (ENNReal.coe_pos.mpr hp_nn) _
      exact ENNReal.mul_pos hpoi_ne hcond_pos.ne'
    refine ⟨E₂, hE₂_meas, hE₂_pos, ?_⟩
    rintro _ ⟨G, ⟨h0, h1, h01⟩, rfl⟩
    let g : PoissonERGraph := ⟨2, G⟩
    have hd1 : stepDiscovery 1 g = 2 := by
      have hN0 : stackCoreNeighbors 0 g = Finset.univ := by
        ext j; simp only [Finset.mem_univ, iff_true]
        rw [mem_stackCoreNeighbors]; fin_cases j
        · exact h0
        · exact h1
      rw [stepDiscovery_succ_eq_degree, stackCoreDegree_def, explorationState_zero, hN0]; simp [g]
    have hrem1 : (explorationState 1 g).1 = 0 := by
      have hcard := card_traceVisitedCore_add 1 g
      rw [card_traceVisitedCore_succ, traceVisitedCore_zero, Finset.card_empty, zero_add, hd1]
        at hcard
      have hg1 : g.1 = 2 := rfl
      omega
    have hrem2 : (explorationState 2 g).1 = 0 := by
      rw [explorationState_succ, exploreStep_def, exploreStepAt_snd_fst]; omega
    have hd2 : stepDiscovery 2 g = 0 := by
      rw [stepDiscovery_succ_eq_degree, stackCoreDegree_def]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j _ ↦ by
        have := j.isLt; omega)
    have hd3 : stepDiscovery 3 g = 0 := by
      rw [stepDiscovery_succ_eq_degree, stackCoreDegree_def]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j _ ↦ by
        have := j.isLt; omega)
    have hS0 : lukasiewiczWalk g 0 = 0 := lukasiewiczWalk_zero g
    have hS1 : lukasiewiczWalk g 1 = 1 := by rw [lukasiewiczWalk_succ, hS0, hd1]; norm_num
    have hS2 : lukasiewiczWalk g 2 = 0 := by rw [lukasiewiczWalk_succ, hS1, hd2]; norm_num
    have hS3 : lukasiewiczWalk g 3 = -1 := by rw [lukasiewiczWalk_succ, hS2, hd3]; norm_num
    have hJ : firstHitBelow (lukasiewiczWalk g) 0 (lukasiewiczWalk g 0 - 1) = 3 := by
      refine le_antisymm (firstHitBelow_le (by omega) (by omega)) ?_
      by_contra! hlt
      have heq := firstHitBelow_eq (S := lukasiewiczWalk g) (a := 0)
        (m := lukasiewiczWalk g 0 - 1) ⟨3, by omega, by omega⟩
      set k := firstHitBelow (lukasiewiczWalk g) 0 (lukasiewiczWalk g 0 - 1)
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with hk | hk | hk <;> rw [hk] at heq <;> omega
    have hmin0 : ∀ j < 0, lukasiewiczWalk g 0 < lukasiewiczWalk g j := fun _ hj ↦ by omega
    obtain ⟨_, hcard, _⟩ := excursion_visitedCore_sdiff_union_components g hmin0
    rw [hJ] at hcard
    have hcard2 : (traceVisitedCore 3 g \ traceVisitedCore 0 g).card = 2 := by omega
    have hconn : (coreGraph g).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨(0 : Fin 2), fun v ↦ ?_⟩
      fin_cases v
      · exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable h01
    have huniv : traceVisitedCore 3 g \ traceVisitedCore 0 g = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [g] using hcard2)
    have hncard : {C : (coreGraph g).ConnectedComponent |
        C.supp ⊆ ((traceVisitedCore 3 g \ traceVisitedCore 0 g :
          Finset (Fin g.1)) : Set (Fin g.1))}.ncard = 1 := by
      have hset : {C : (coreGraph g).ConnectedComponent |
          C.supp ⊆ ((traceVisitedCore 3 g \ traceVisitedCore 0 g :
            Finset (Fin g.1)) : Set (Fin g.1))} =
          {(coreGraph g).connectedComponentMk (0 : Fin 2)} := by
        ext C
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, huniv, Finset.coe_univ,
          Set.subset_univ, true_iff]
        obtain ⟨u, hu⟩ := C.nonempty_supp
        rw [ConnectedComponent.mem_supp_iff] at hu
        rw [← hu]; exact ConnectedComponent.eq.mpr (hconn u 0)
      rw [hset, Set.ncard_singleton]
    have hstep : (lukasiewiczWalk g 1 - lukasiewiczWalk g 0) + 1 = 2 := by omega
    exact ⟨rfl, hmin0, hd1, hstep, hJ, hcard2, hconn, hncard⟩

end Papers.arxiv_2211_01828
