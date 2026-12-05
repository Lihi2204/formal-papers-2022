module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Dijkstra, Andrei Gagarin, Vadim
   Zverovich, "Weighted domination models and randomized heuristics", arXiv:2203.00799v2,
   https://arxiv.org/abs/2203.00799. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Weighted

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Probabilistic Weighted Domination Bounds and Randomized Heuristics

Formalization of Section 3 (*Probabilistic constructions, upper bounds, and randomized heuristics*)
of Dijkstra–Gagarin–Zverovich, "Weighted domination models and randomized heuristics"
(`arXiv:2203.00799v2`), together with the concrete greedy extension and minimal dominating subset
completion primitives of Section 4 (Algorithm 2, *Minimal Dominating Subset*), under standard Lean
axioms.

## Main declarations

- **Uniform probabilistic bounds**: `weightedDominationNumber_uniform`,
  `weightedDominationNumber_uniform_signed`, `weightedDominationNumber_alonSpencer_cor`,
  `weightedDominationNumber_alonSpencer_cor_signed`.
- **Analytic inequality and Algorithm 1 probability profiles**: `one_sub_rpow_div_le_inv`,
  `one_sub_inv_rpow_le_div`, `zero_le_critical_poly_rpow`, `alg1ProbUniform`,
  `alg1ProbUniform_coe`, `alg1ProbNonUniform`, `alg1ProbNonUniform_coe`,
  `alg1ProbNonUniform_coe_eq_mul`, `alg1ProbInverse`, `alg1ProbInverse_coe`,
  `alg1ProbInverse_coe_eq_alpha`.
- **Inhomogeneous alteration expectations and non-uniform bounds**:
  `integrable_subsetWeight_domAlteration`, `integral_subsetWeight_domAlteration`,
  `weightedDominationNumber_le_integral_domAlteration`, `integral_domAlteration_alg1ProbUniform`,
  `integral_domAlteration_alg1ProbNonUniform`, `integral_domAlteration_alg1ProbInverse`,
  `weightedDominationNumber_nonUniform`, `weightedDominationNumber_inverse`.
- **Condition equivalence and mutual independence witnesses**: `nonUniform_cond_iff`,
  `witness_nonUniform_not_inverse`, `witness_inverse_not_nonUniform`.
- **Greedy extension and minimal dominating subset completion**: `IsMinimalDominatingSet`,
  `isMinimalDominatingSet_iff_not_sdiff`, `pruneAlongList`, `pruneAlongList_subset`,
  `isDominatingSet_pruneAlongList`, `isMinimalDominatingSet_pruneAlongList`,
  `subsetWeight_pruneAlongList_le`, `minimalDomSubset`, `minimalDomSubset_subset`,
  `isDominatingSet_minimalDomSubset`, `isMinimalDominatingSet_minimalDomSubset`,
  `subsetWeight_minimalDomSubset_le`, `greedyExtendStep`, `greedyExtendToDom`,
  `subset_greedyExtendToDom`, `isDominatingSet_greedyExtendToDom`, `alg1Complete`,
  `isMinimalDominatingSet_alg1Complete`,
  `integral_minimalDomSubset_domAlteration_alg1ProbUniform`,
  `integral_minimalDomSubset_domAlteration_alg1ProbNonUniform`,
  `integral_minimalDomSubset_domAlteration_alg1ProbInverse`.

## Source correspondence

Corresponds to `DGZ_weighted_dom_arxiv_v2.tex`, Section 3 (*Probabilistic constructions, upper
bounds, and randomized heuristics*, lines 340–678) and the completion interface in Section 4
(lines 690–716):
- Theorem 3 (uniform weighted Caro–Roditty bound): `weightedDominationNumber_uniform`,
  `weightedDominationNumber_uniform_signed`.
- Corollary 4 (weighted Alon–Spencer bound): `weightedDominationNumber_alonSpencer_cor`,
  `weightedDominationNumber_alonSpencer_cor_signed`.
- Theorem 5 (reciprocal-weight non-uniform bound): `weightedDominationNumber_nonUniform`.
- Theorem 6 (affine-inverse non-uniform bound): `weightedDominationNumber_inverse`, with key
  inequality `one_sub_rpow_div_le_inv`, `one_sub_inv_rpow_le_div`, `zero_le_critical_poly_rpow`.
- Condition rewriting and independence examples (lines 624–631): `nonUniform_cond_iff`,
  `witness_nonUniform_not_inverse`, `witness_inverse_not_nonUniform`.
- Algorithm 1 (*Randomized small-weight dominating set*, lines 634–670): `alg1ProbUniform`,
  `alg1ProbNonUniform`, `alg1ProbInverse`, `greedyExtendToDom`, `minimalDomSubset`,
  `pruneAlongList`, `alg1Complete`, and the `domAlteration` expectation bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace Papers.arxiv_2203_00799

/-! ### 1. Uniform Weighted Domination Bounds -/

section UniformBounds

/-- Uniform weighted Caro–Roditty upper bound: for any finite simple graph `G` with minimum
degree `1 ≤ G.minDegree` and nonnegative vertex weights `w : V → ℝ`,
$$\gamma_w(G) \le \left(1 - \frac{\delta}{(1+\delta)^{1+1/\delta}}\right) W(V).$$ -/
theorem weightedDominationNumber_uniform {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    G.weightedDominationNumber w ≤
      (1 - (G.minDegree : ℝ) /
        (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * SimpleGraph.univWeight w :=
  G.weightedDominationNumber_le_caroRoditty hδ w hw

/-- Signed uniform weighted Caro–Roditty upper bound without nonnegativity assumptions on
`w : V → ℝ`: for any finite simple graph `G` with minimum degree `1 ≤ G.minDegree` and arbitrary
real vertex weights `w : V → ℝ`,
$$\gamma_w(G) \le \left(1 - \frac{\delta}{(1+\delta)^{1+1/\delta}}\right) W(V).$$ -/
theorem weightedDominationNumber_uniform_signed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) (w : V → ℝ) :
    G.weightedDominationNumber w ≤
      (1 - (G.minDegree : ℝ) /
        (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * SimpleGraph.univWeight w := by
  classical
  set d : ℝ := (G.minDegree : ℝ)
  set c : ℝ := 1 - d / (1 + d) ^ (1 + 1 / d)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hδ
  have hc_le_one : c ≤ 1 := sub_le_self 1 (by positivity)
  let wPos : V → ℝ := fun v ↦ max (w v) 0
  have hwPos : ∀ v, 0 ≤ wPos v := fun v ↦ le_max_right _ _
  let N : Finset V := Finset.univ.filter fun v ↦ w v < 0
  obtain ⟨Dpos, hDpos, hEqPos⟩ := G.exists_isDominatingSet_weight_eq_weightedDominationNumber wPos
  let D : Finset V := Dpos ∪ N
  have hD : G.IsDominatingSet (D : Set V) :=
    hDpos.mono fun _ hu ↦ Finset.mem_coe.mpr (Finset.mem_union_left N hu)
  have hwD : SimpleGraph.subsetWeight w D =
      SimpleGraph.subsetWeight wPos Dpos + SimpleGraph.subsetWeight w N := by
    rw [SimpleGraph.subsetWeight_def, SimpleGraph.subsetWeight_def, SimpleGraph.subsetWeight_def]
    have hsplitD : D = (Dpos \ N) ∪ N := Finset.sdiff_union_self_eq_union.symm
    rw [hsplitD, Finset.sum_union Finset.sdiff_disjoint]
    have hsplitPos : ∑ v ∈ Dpos, wPos v = ∑ v ∈ Dpos \ N, w v := by
      conv_lhs => rw [← Finset.sdiff_union_inter Dpos N]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter Dpos N)]
      have h0 : ∑ v ∈ Dpos ∩ N, wPos v = 0 := Finset.sum_eq_zero fun v hv ↦
        max_eq_right (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2.le
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun v hv ↦ max_eq_left (le_of_not_gt fun hlt ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩))
    linarith
  have htot : SimpleGraph.univWeight w =
      SimpleGraph.univWeight wPos + SimpleGraph.subsetWeight w N := by
    rw [SimpleGraph.univWeight_def, SimpleGraph.univWeight_def, SimpleGraph.subsetWeight_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ w v < 0)]
    have hposUniv : ∑ v : V, wPos v = ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ w v < 0), w v := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ w v < 0)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v ↦ w v < 0), wPos v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ max_eq_right (Finset.mem_filter.mp hv).2.le
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun v hv ↦
        max_eq_left (not_lt.mp (Finset.mem_filter.mp hv).2)
    change ∑ v ∈ N, w v + ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ w v < 0), w v = _
    linarith
  have hN_nonpos : SimpleGraph.subsetWeight w N ≤ 0 :=
    Finset.sum_nonpos fun v hv ↦ (Finset.mem_filter.mp hv).2.le
  have hPos : G.weightedDominationNumber wPos ≤ c * SimpleGraph.univWeight wPos :=
    weightedDominationNumber_uniform G hδ wPos hwPos
  have hleD := G.weightedDominationNumber_le_of_isDominatingSet hD w
  have hmulN : (1 - c) * SimpleGraph.subsetWeight w N ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_le_one) hN_nonpos
  have hlin : c * SimpleGraph.univWeight w =
      c * SimpleGraph.univWeight wPos + c * SimpleGraph.subsetWeight w N := by
    rw [htot, mul_add]
  have hsub : (1 - c) * SimpleGraph.subsetWeight w N =
      SimpleGraph.subsetWeight w N - c * SimpleGraph.subsetWeight w N := by ring
  linarith

/-- Weighted Alon–Spencer upper bound for nonnegative weights `w : V → ℝ`:
$$\gamma_w(G) \le \frac{\ln(\delta + 1) + 1}{\delta + 1} W(V).$$ -/
theorem weightedDominationNumber_alonSpencer_cor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    G.weightedDominationNumber w ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) *
        SimpleGraph.univWeight w :=
  G.weightedDominationNumber_le_alonSpencer w hw

/-- Signed weighted Alon–Spencer upper bound without nonnegativity assumptions on `w : V → ℝ`. -/
theorem weightedDominationNumber_alonSpencer_cor_signed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    G.weightedDominationNumber w ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) *
        SimpleGraph.univWeight w :=
  G.weightedDominationNumber_le_alonSpencer_signed w

end UniformBounds

/-! ### 2. Analytic Inequality and Randomized Probability Profiles -/

section ProbabilityProfiles

private lemma minWeight_pos_of_pos {V : Type*} [Fintype V] [Nonempty V]
    {w : V → ℝ} (hw : ∀ v, 0 < w v) : 0 < SimpleGraph.minWeight w := by
  obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_minWeight w
  exact hv ▸ hw v

private lemma aveWeight_pos_of_pos {V : Type*} [Fintype V] [Nonempty V]
    {w : V → ℝ} (hw : ∀ v, 0 < w v) : 0 < SimpleGraph.aveWeight w :=
  (minWeight_pos_of_pos hw).trans_le (SimpleGraph.minWeight_le_aveWeight w)

private lemma maxWeight_pos_of_pos {V : Type*} [Fintype V] [Nonempty V]
    {w : V → ℝ} (hw : ∀ v, 0 < w v) : 0 < SimpleGraph.maxWeight w :=
  (aveWeight_pos_of_pos hw).trans_le (SimpleGraph.aveWeight_le_maxWeight w)

private lemma z_le_critical_term_add_one {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    z ≤ z ^ (1 + 1 / d) / (d + 1) ^ (1 / d) + 1 := by
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ (1 + 1 / d) / (d + 1) ^ (1 / d) := by positivity
    linarith
  · have hz_pos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    have hd1 : 0 < d + 1 := by linarith
    let w₁ : ℝ := d / (d + 1)
    let w₂ : ℝ := 1 / (d + 1)
    have hw₁ : 0 ≤ w₁ := by positivity
    have hw₂ : 0 ≤ w₂ := by positivity
    have hw : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      field_simp [hd1.ne']
    let X : ℝ := z ^ (1 + 1 / d) / (d + 1) ^ (1 / d)
    let A : ℝ := ((d + 1) / d) * X
    let B : ℝ := (d + 1) * (d / (d + 1)) ^ d
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hA hB hw
    have hmul_eq : A ^ w₁ * B ^ w₂ = z := by
      have hAr : A ^ w₁ = ((d + 1) / d) ^ w₁ * X ^ w₁ :=
        Real.mul_rpow (by positivity) (by positivity)
      have hBr : B ^ w₂ = (d + 1) ^ w₂ * ((d / (d + 1)) ^ d) ^ w₂ :=
        Real.mul_rpow (by positivity) (by positivity)
      have hB2 : ((d / (d + 1)) ^ d) ^ w₂ = (d / (d + 1)) ^ w₁ := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        dsimp only [w₁, w₂]
        ring
      have hinv : ((d + 1) / d) ^ w₁ * (d / (d + 1)) ^ w₁ = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have h1 : ((d + 1) / d) * (d / (d + 1)) = 1 := by field_simp [hd.ne', hd1.ne']
        rw [h1, Real.one_rpow]
      have hX : X ^ w₁ = z / (d + 1) ^ w₂ := by
        dsimp only [X]
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hz_pos.le,
          ← Real.rpow_mul hd1.le]
        have hexpz : (1 + 1 / d) * w₁ = 1 := by
          dsimp only [w₁]
          field_simp [hd.ne', hd1.ne']
        have hexpd : (1 / d) * w₁ = w₂ := by
          dsimp only [w₁, w₂]
          field_simp [hd.ne', hd1.ne']
        rw [hexpz, Real.rpow_one, hexpd]
      have hd1w₂_ne : (d + 1) ^ w₂ ≠ 0 := (Real.rpow_pos_of_pos hd1 w₂).ne'
      calc
        A ^ w₁ * B ^ w₂ =
            (((d + 1) / d) ^ w₁ * (d / (d + 1)) ^ w₁) * (X ^ w₁ * (d + 1) ^ w₂) := by
          rw [hAr, hBr, hB2]; ring
        _ = 1 * ((z / (d + 1) ^ w₂) * (d + 1) ^ w₂) := by rw [hinv, hX]
        _ = z := by field_simp [hd1w₂_ne]
    have hw₁A : w₁ * A = X := by
      dsimp only [w₁, A]
      field_simp [hd.ne', hd1.ne']
    have hw₂B : w₂ * B = (d / (d + 1)) ^ d := by
      dsimp only [w₂, B]
      field_simp [hd1.ne']
    have hB_le : (d / (d + 1)) ^ d ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hd1).mpr (by linarith)) hd.le
    rw [hmul_eq, hw₁A, hw₂B] at hgm
    linarith

/-- Nonnegativity of the critical auxiliary function
$f(z) = \frac{z^{1 + 1/d}}{(d + 1)^{1/d}} - z + 1$ for all $d > 0$ and $z \ge 0$. -/
theorem zero_le_critical_poly_rpow {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    0 ≤ z ^ (1 + 1 / d) / (d + 1) ^ (1 / d) - z + 1 := by
  linarith [z_le_critical_term_add_one hd hz]

/-- Key analytic inequality: for all $d > 0$ and $z > 0$,
$$1 - \left(\frac{z}{d + 1}\right)^{1/d} \le \frac{1}{z}.$$ -/
theorem one_sub_rpow_div_le_inv {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    1 - (z / (d + 1)) ^ (1 / d) ≤ 1 / z := by
  have hd1 : 0 < d + 1 := by linarith
  have hle := z_le_critical_term_add_one hd hz.le
  have hsplit : z ^ (1 + 1 / d) / (d + 1) ^ (1 / d) = z * (z / (d + 1)) ^ (1 / d) := by
    rw [Real.rpow_add hz, Real.rpow_one, mul_div_assoc, ← Real.div_rpow hz.le hd1.le]
  rw [hsplit] at hle
  refine le_of_mul_le_mul_right ?_ hz
  have h1 : (1 - (z / (d + 1)) ^ (1 / d)) * z = z - z * (z / (d + 1)) ^ (1 / d) := by ring
  have h2 : (1 / z) * z = 1 := one_div_mul_cancel hz.ne'
  linarith

/-- Equivalent power-form inequality: for $d > 0$ and $z \ge 1$,
$$(1 - 1/z)^d \le \frac{z}{d + 1}.$$ -/
theorem one_sub_inv_rpow_le_div {d z : ℝ} (hd : 0 < d) (hz : 1 ≤ z) :
    (1 - 1 / z) ^ d ≤ z / (d + 1) := by
  have hz_pos : 0 < z := by linarith
  have hd1 : 0 < d + 1 := by linarith
  have hstep : 1 - 1 / z ≤ (z / (d + 1)) ^ (1 / d) := by
    linarith [one_sub_rpow_div_le_inv hd hz_pos]
  have hnonneg : 0 ≤ 1 - 1 / z := sub_nonneg.mpr ((div_le_one hz_pos).mpr hz)
  calc
    (1 - 1 / z) ^ d ≤ ((z / (d + 1)) ^ (1 / d)) ^ d :=
      Real.rpow_le_rpow hnonneg hstep hd.le
    _ = z / (d + 1) := by
      rw [← Real.rpow_mul (by positivity)]
      have h1 : (1 / d) * d = 1 := one_div_mul_cancel hd.ne'
      rw [h1, Real.rpow_one]

/-- Uniform vertex selection probability profile
$p_v = 1 - (\delta + 1)^{-1/\delta}$ for `1 ≤ G.minDegree`. -/
noncomputable def alg1ProbUniform {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) : V → unitInterval :=
  let d : ℝ := (G.minDegree : ℝ)
  have hd : 0 < d := by positivity
  have hd1 : 1 ≤ d + 1 := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hδ
    linarith
  have hpow_ge : 1 ≤ (d + 1) ^ (1 / d) :=
    Real.one_le_rpow hd1 (div_nonneg zero_le_one hd.le)
  have hpow_pos : 0 < (d + 1) ^ (1 / d) := by linarith
  have hdiv_le : 1 / (d + 1) ^ (1 / d) ≤ 1 := (div_le_one hpow_pos).mpr hpow_ge
  have hdiv_pos : 0 ≤ 1 / (d + 1) ^ (1 / d) := by positivity
  fun _ ↦ ⟨1 - 1 / (d + 1) ^ (1 / d), sub_nonneg.mpr hdiv_le, by linarith⟩

/-- Definitional real coercion of `alg1ProbUniform`. -/
@[simp, grind =]
theorem alg1ProbUniform_coe {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) (v : V) :
    (alg1ProbUniform G hδ v : ℝ) =
      1 - 1 / ((G.minDegree : ℝ) + 1) ^ (1 / (G.minDegree : ℝ)) :=
  rfl

/-- Reciprocal-weight vertex selection probability profile
$p_v = \left(1 - \left(\frac{w_{\max}}{(\delta + 1) w_{\mathrm{ave}}}\right)^{1/\delta}\right)
\cdot \frac{w_{\max}}{w_v}$. -/
noncomputable def alg1ProbNonUniform {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hk : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1)
    (hp : 1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight w / SimpleGraph.maxWeight w) :
    V → unitInterval :=
  let d : ℝ := (G.minDegree : ℝ)
  let k : ℝ := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
  let p : ℝ := 1 - (k / (d + 1)) ^ (1 / d)
  have hd : 0 < d := by positivity
  have hd1 : 0 < d + 1 := by positivity
  have hmin_pos : 0 < SimpleGraph.minWeight w :=
    let ⟨v, hv⟩ := SimpleGraph.exists_eq_minWeight w; hv ▸ hw v
  have have_pos : 0 < SimpleGraph.aveWeight w :=
    hmin_pos.trans_le (SimpleGraph.minWeight_le_aveWeight w)
  have hmax_pos : 0 < SimpleGraph.maxWeight w :=
    have_pos.trans_le (SimpleGraph.aveWeight_le_maxWeight w)
  have hk_nonneg : 0 ≤ k := div_nonneg hmax_pos.le have_pos.le
  have hk_div_le : k / (d + 1) ≤ 1 := (div_le_one hd1).mpr hk
  have hp_nonneg : 0 ≤ p :=
    sub_nonneg.mpr (Real.rpow_le_one (div_nonneg hk_nonneg hd1.le) hk_div_le (by positivity))
  fun v ↦ ⟨p * (SimpleGraph.maxWeight w / w v),
    mul_nonneg hp_nonneg (div_nonneg hmax_pos.le (hw v).le), by
      have hvw : SimpleGraph.minWeight w ≤ w v := SimpleGraph.minWeight_le w v
      have hle : p ≤ w v / SimpleGraph.maxWeight w :=
        hp.trans (div_le_div_of_nonneg_right hvw hmax_pos.le)
      calc
        p * (SimpleGraph.maxWeight w / w v)
            ≤ (w v / SimpleGraph.maxWeight w) * (SimpleGraph.maxWeight w / w v) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hmax_pos.le (hw v).le)
        _ = 1 := by field_simp [hmax_pos.ne', (hw v).ne']⟩

/-- Definitional real coercion of `alg1ProbNonUniform` in `k / (δ + 1)` form. -/
@[simp, grind =]
theorem alg1ProbNonUniform_coe {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hk : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1)
    (hp : 1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight w / SimpleGraph.maxWeight w)
    (v : V) :
    (alg1ProbNonUniform G hδ w hw hk hp v : ℝ) =
      (1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
          ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))) *
        (SimpleGraph.maxWeight w / w v) :=
  rfl

/-- Alternative denominator form of `alg1ProbNonUniform` matching
$\left(1 - \left(\frac{w_{\max}}{(\delta + 1) w_{\mathrm{ave}}}\right)^{1/\delta}\right)
\frac{w_{\max}}{w_v}$. -/
theorem alg1ProbNonUniform_coe_eq_mul {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hk : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1)
    (hp : 1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight w / SimpleGraph.maxWeight w)
    (v : V) :
    (alg1ProbNonUniform G hδ w hw hk hp v : ℝ) =
      (1 - (SimpleGraph.maxWeight w /
          (((G.minDegree : ℝ) + 1) * SimpleGraph.aveWeight w)) ^ (1 / (G.minDegree : ℝ))) *
        (SimpleGraph.maxWeight w / w v) := by
  rw [alg1ProbNonUniform_coe, div_div, mul_comm (SimpleGraph.aveWeight w) _]

/-- Affine-inverse vertex selection probability profile
$p_v = \left(1 - \left(\frac{w_{\max}}{(\delta + 1) w_{\min}}\right)^{1/\delta}\right)
\left(1 + \frac{w_{\max} - w_v}{w_{\min}}\right)$. -/
noncomputable def alg1ProbInverse {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hz : SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) :
    V → unitInterval :=
  let d : ℝ := (G.minDegree : ℝ)
  let z : ℝ := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
  let q : ℝ := 1 - (z / (d + 1)) ^ (1 / d)
  have hd : 0 < d := by positivity
  have hd1 : 0 < d + 1 := by positivity
  have hmin_pos : 0 < SimpleGraph.minWeight w :=
    let ⟨v, hv⟩ := SimpleGraph.exists_eq_minWeight w; hv ▸ hw v
  have hmax_pos : 0 < SimpleGraph.maxWeight w :=
    hmin_pos.trans_le (SimpleGraph.minWeight_le_maxWeight w)
  have hz_pos : 0 < z := div_pos hmax_pos hmin_pos
  have hq_nonneg : 0 ≤ q :=
    sub_nonneg.mpr (Real.rpow_le_one (by positivity) ((div_le_one hd1).mpr hz) (by positivity))
  have hq_le_inv : q ≤ 1 / z := one_sub_rpow_div_le_inv hd hz_pos
  fun v ↦
    have hfactor_nonneg : 0 ≤ 1 + (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w := by
      have hvw : w v ≤ SimpleGraph.maxWeight w := SimpleGraph.le_maxWeight w v
      have : 0 ≤ (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w :=
        div_nonneg (sub_nonneg.mpr hvw) hmin_pos.le
      linarith
    ⟨q * (1 + (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w),
      mul_nonneg hq_nonneg hfactor_nonneg, by
        have hmin_le : SimpleGraph.minWeight w ≤ w v := SimpleGraph.minWeight_le w v
        have hfactor_le : 1 + (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w ≤ z := by
          have : 1 + (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w =
              (SimpleGraph.minWeight w + SimpleGraph.maxWeight w - w v) /
                SimpleGraph.minWeight w := by
            field_simp [hmin_pos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) hmin_pos.le
        calc
          q * (1 + (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w)
              ≤ (1 / z) * z := mul_le_mul hq_le_inv hfactor_le hfactor_nonneg (by positivity)
          _ = 1 := one_div_mul_cancel hz_pos.ne'⟩

/-- Definitional real coercion of `alg1ProbInverse` matching the affine-inverse formula. -/
@[simp, grind =]
theorem alg1ProbInverse_coe {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hz : SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) (v : V) :
    (alg1ProbInverse G hδ w hw hz v : ℝ) =
      (1 - (SimpleGraph.maxWeight w /
          (((G.minDegree : ℝ) + 1) * SimpleGraph.minWeight w)) ^ (1 / (G.minDegree : ℝ))) *
        (1 + (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w) := by
  change (1 - (SimpleGraph.maxWeight w / SimpleGraph.minWeight w /
      ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))) *
      (1 + (SimpleGraph.maxWeight w - w v) / SimpleGraph.minWeight w) = _
  rw [div_div, mul_comm (SimpleGraph.minWeight w) _]

/-- Equivalence between `alg1ProbInverse` and the parameterization
$p_v = (z + 1) q \left(1 - \frac{w_v}{w_{\min} + w_{\max}}\right)$. -/
theorem alg1ProbInverse_coe_eq_alpha {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hz : SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) (v : V) :
    (alg1ProbInverse G hδ w hw hz v : ℝ) =
      ((SimpleGraph.maxWeight w / SimpleGraph.minWeight w + 1) *
        (1 - (SimpleGraph.maxWeight w / SimpleGraph.minWeight w /
          ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)))) *
        (1 - w v / (SimpleGraph.minWeight w + SimpleGraph.maxWeight w)) := by
  have hmin_pos : 0 < SimpleGraph.minWeight w := minWeight_pos_of_pos hw
  have hmax_pos : 0 < SimpleGraph.maxWeight w := maxWeight_pos_of_pos hw
  have hα : SimpleGraph.minWeight w + SimpleGraph.maxWeight w ≠ 0 := by linarith
  rw [alg1ProbInverse_coe, div_div, mul_comm ((G.minDegree : ℝ) + 1) _]
  field_simp [hmin_pos.ne', hα]
  ring

end ProbabilityProfiles

/-! ### 3. Alteration Expectations and Non-Uniform Weighted Domination Bounds -/

section AlterationExpectations

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
  obtain ⟨hint, heq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
  have hi : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
  simp_rw [Finset.sum_insert hit]
  exact ⟨hi.add hint, by rw [integral_add hi hint, heq]⟩

private lemma measurableSet_toFinset_eq {V : Type*} [Finite V] (S : Finset V) :
    MeasurableSet {A : Set V | (Set.toFinite A).toFinset = S} := by
  classical
  cases nonempty_fintype V
  have heq : {A : Set V | (Set.toFinite A).toFinset = S} =
      (⋂ v ∈ S, {A : Set V | v ∈ A}) ∩
        (⋂ v ∈ (Finset.univ \ S), {A : Set V | v ∉ A}) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.ext_iff,
      Set.Finite.mem_toFinset]
    refine ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v hv ↦ ?_⟩, fun ⟨h1, h2⟩ v ↦ ?_⟩
    · have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      exact mt (h v).mp hvS
    · refine ⟨fun hvA ↦ by_contra fun hvS ↦ h2 v ?_ hvA, h1 v⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
  rw [heq]
  exact (S.measurableSet_biInter fun v _ ↦ measurableSet_mem v).inter
    ((Finset.univ \ S).measurableSet_biInter fun v _ ↦ measurableSet_notMem v)

private lemma integrable_comp_toFinset {V : Type*} [Finite V] (p : V → unitInterval)
    (f : Finset V → ℝ) :
    Integrable (fun A : Set V ↦ f (Set.toFinite A).toFinset)
      (ProbabilityTheory.inhomogeneousSetMeasure p) := by
  classical
  cases nonempty_fintype V
  have hsum : (fun A : Set V ↦ f (Set.toFinite A).toFinset) =
      fun A ↦ ∑ S : Finset V,
        ({B : Set V | (Set.toFinite B).toFinset = S}).indicator (fun _ ↦ f S) A := by
    ext A
    rw [Finset.sum_eq_single (Set.toFinite A).toFinset]
    · simp
    · intro S _ hne
      rw [Set.indicator_of_notMem]
      simpa using hne.symm
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  exact (integrable_and_integral_finset_sum (ProbabilityTheory.inhomogeneousSetMeasure p)
    Finset.univ _ fun S _ ↦ (integrable_const (f S)).indicator (measurableSet_toFinset_eq S)).1

/-- On a finite vertex type, the altered subset weight `subsetWeight w (G.domAlteration Af)` is
integrable with respect to `ProbabilityTheory.inhomogeneousSetMeasure p`. -/
theorem integrable_subsetWeight_domAlteration {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (p : V → unitInterval) :
    Integrable (fun A : Set V ↦
        SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset))
      (ProbabilityTheory.inhomogeneousSetMeasure p) :=
  integrable_comp_toFinset p fun Af ↦ SimpleGraph.subsetWeight w (G.domAlteration Af)

/-- Exact expectation formula for domination alteration under
`ProbabilityTheory.inhomogeneousSetMeasure p`:
$$\mathbb{E}[w(A \cup B)] = \sum_{v \in V} w(v)\Bigl(p(v) +
\prod_{u \in N_G[v]} (1 - p(u))\Bigr).$$ -/
theorem integral_subsetWeight_domAlteration {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (p : V → unitInterval) :
    ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) =
      ∑ v : V, w v * ((p v : ℝ) + ∏ u ∈ G.closedNeighborFinset v, (1 - (p u : ℝ))) := by
  let μ : Measure (Set V) := ProbabilityTheory.inhomogeneousSetMeasure p
  let E₁ : V → Set (Set V) := fun v ↦ {A : Set V | v ∈ A}
  let E₂ : V → Set (Set V) := fun v ↦
    {A : Set V | Disjoint (G.closedNeighborFinset v : Set V) A}
  have hmeas₁ : ∀ v : V, MeasurableSet (E₁ v) := fun v ↦ measurableSet_mem v
  have hmeas₂ : ∀ v : V, MeasurableSet (E₂ v) := fun v ↦ by
    have hInter : E₂ v = ⋂ u ∈ G.closedNeighborFinset v, {A : Set V | u ∉ A} := by
      ext A; simp [E₂, Set.disjoint_left]
    rw [hInter]
    exact (G.closedNeighborFinset v).measurableSet_biInter fun u _ ↦ measurableSet_notMem u
  let term : V → Set V → ℝ := fun v A ↦
    (E₁ v).indicator (fun _ ↦ w v) A + (E₂ v).indicator (fun _ ↦ w v) A
  have hint_term : ∀ v : V, Integrable (term v) μ := fun v ↦
    ((integrable_const (w v)).indicator (hmeas₁ v)).add
      ((integrable_const (w v)).indicator (hmeas₂ v))
  obtain ⟨_, hint_sum_eq⟩ :=
    integrable_and_integral_finset_sum μ Finset.univ term fun v _ ↦ hint_term v
  have hsum_ite : ∀ S : Finset V,
      SimpleGraph.subsetWeight w S = ∑ v : V, if v ∈ S then w v else 0 := by
    intro S
    rw [SimpleGraph.subsetWeight_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp
  have hfun_eq : (fun A : Set V ↦
      SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)) =
      fun A ↦ ∑ v : V, term v A := by
    ext A
    let Af : Finset V := (Set.toFinite A).toFinset
    have hmem_Af : ∀ u : V, u ∈ Af ↔ u ∈ A := fun u ↦ Set.Finite.mem_toFinset (Set.toFinite A)
    rw [G.subsetWeight_domAlteration w Af, hsum_ite Af,
      hsum_ite (Finset.univ \ G.finsetClosedNeighborFinset Af), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv1 : (v ∈ Af) ↔ A ∈ E₁ v := hmem_Af v
    have hv2 : (v ∈ Finset.univ \ G.finsetClosedNeighborFinset Af) ↔ A ∈ E₂ v := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
        SimpleGraph.mem_finsetClosedNeighborFinset, E₂, Set.mem_ofPred_eq, Set.disjoint_left,
        Finset.mem_coe, SimpleGraph.mem_closedNeighborFinset]
      refine ⟨fun hnot u huv huA ↦ hnot ?_, fun hdisj hv ↦ ?_⟩
      · rcases huv with rfl | hadj
        · exact Or.inl ((hmem_Af u).mpr huA)
        · exact Or.inr ⟨u, (hmem_Af u).mpr huA, hadj.symm⟩
      · rcases hv with hvA | ⟨u, huA, hadj⟩
        · exact hdisj (Or.inl rfl) ((hmem_Af v).mp hvA)
        · exact hdisj (Or.inr hadj.symm) ((hmem_Af u).mp huA)
    have heq1 : (if v ∈ Af then w v else 0) = (E₁ v).indicator (fun _ ↦ w v) A := by
      by_cases h1 : v ∈ Af
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Set.indicator_of_mem (hv1.mp h1)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, Set.indicator_of_notMem (mt hv1.mpr h1)]
    have heq2 : (if v ∈ Finset.univ \ G.finsetClosedNeighborFinset Af then w v else 0) =
        (E₂ v).indicator (fun _ ↦ w v) A := by
      by_cases h2 : v ∈ Finset.univ \ G.finsetClosedNeighborFinset Af
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, Set.indicator_of_mem (hv2.mp h2)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, Set.indicator_of_notMem (mt hv2.mpr h2)]
    dsimp only [term]
    rw [heq1, heq2]
  rw [hfun_eq, hint_sum_eq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hadd := integral_add (μ := μ)
    ((integrable_const (w v)).indicator (hmeas₁ v))
    ((integrable_const (w v)).indicator (hmeas₂ v))
  dsimp only [term]
  rw [hadd, integral_indicator_const _ (hmeas₁ v), integral_indicator_const _ (hmeas₂ v),
    smul_eq_mul, smul_eq_mul, ProbabilityTheory.inhomogeneousSetMeasure_real_mem p v,
    ProbabilityTheory.inhomogeneousSetMeasure_real_disjoint p (G.closedNeighborFinset v)]
  ring

/-- The weighted domination number never exceeds the expected weight of `G.domAlteration` under
any inhomogeneous Bernoulli profile `p : V → unitInterval`. -/
theorem weightedDominationNumber_le_integral_domAlteration {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (p : V → unitInterval) :
    G.weightedDominationNumber w ≤
      ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) := by
  calc
    G.weightedDominationNumber w = ∫ _ : Set V, G.weightedDominationNumber w
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) := by simp
    _ ≤ ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) :=
      integral_mono (integrable_const _) (integrable_subsetWeight_domAlteration G w p) fun A ↦
        G.weightedDominationNumber_le_of_isDominatingSet
          (G.isDominatingSet_domAlteration (Set.toFinite A).toFinset) w

private lemma sum_prob_tail_le_rpow_factor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ (G.minDegree : ℝ) + 1) :
    let d : ℝ := (G.minDegree : ℝ)
    let q : ℝ := 1 - (r / (d + 1)) ^ (1 / d)
    q * r * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ≤
      (1 - d * r ^ (1 / d) / (d + 1) ^ (1 + 1 / d)) * r * SimpleGraph.univWeight w := by
  dsimp only
  set d : ℝ := (G.minDegree : ℝ)
  set q : ℝ := 1 - (r / (d + 1)) ^ (1 / d)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hδ
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  have h1mq : 1 - q = (r / (d + 1)) ^ (1 / d) := by dsimp only [q]; ring
  have h0 : 0 ≤ 1 - q := by rw [h1mq]; positivity
  have h1 : 1 - q ≤ 1 := by
    rw [h1mq]
    exact Real.rpow_le_one (by positivity) ((div_le_one hd1_pos).mpr hr_le) (by positivity)
  have hdeg_sum : ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ≤
      (1 - q) ^ (G.minDegree + 1) * SimpleGraph.univWeight w := by
    calc
      ∑ v : V, w v * (1 - q) ^ (G.degree v + 1)
          ≤ ∑ v : V, w v * (1 - q) ^ (G.minDegree + 1) := by
        refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hw v)
        exact pow_le_pow_of_le_one h0 h1 (Nat.add_le_add_right (G.minDegree_le_degree v) 1)
      _ = (1 - q) ^ (G.minDegree + 1) * SimpleGraph.univWeight w := by
        rw [SimpleGraph.univWeight_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  have hpow_min : (1 - q) ^ (G.minDegree + 1) =
      (r ^ (1 / d) / ((d + 1) * (d + 1) ^ (1 / d))) * r := by
    rw [h1mq, ← Real.rpow_natCast ((r / (d + 1)) ^ (1 / d)) (G.minDegree + 1),
      ← Real.rpow_mul (by positivity)]
    have hcast : ((G.minDegree + 1 : ℕ) : ℝ) = d + 1 := by simp [d]
    have hexp : (1 / d) * ((G.minDegree + 1 : ℕ) : ℝ) = 1 + 1 / d := by
      rw [hcast]
      field_simp [hd_pos.ne']
    rw [hexp, Real.div_rpow hr_pos.le hd1_pos.le, Real.rpow_add hr_pos, Real.rpow_one,
      Real.rpow_add hd1_pos, Real.rpow_one]
    ring
  have hcoeff : q * r + (1 - q) ^ (G.minDegree + 1) =
      (1 - d * r ^ (1 / d) / (d + 1) ^ (1 + 1 / d)) * r := by
    rw [hpow_min, Real.rpow_add hd1_pos, Real.rpow_one]
    have hq_eq : q = 1 - r ^ (1 / d) / (d + 1) ^ (1 / d) := by
      dsimp only [q]
      rw [Real.div_rpow hr_pos.le hd1_pos.le]
    have hd1_rpow_ne : (d + 1) ^ (1 / d) ≠ 0 := (Real.rpow_pos_of_pos hd1_pos _).ne'
    rw [hq_eq]
    field_simp [hd1_pos.ne', hd1_rpow_ne]
    ring
  calc
    q * r * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1)
        ≤ q * r * SimpleGraph.univWeight w +
          (1 - q) ^ (G.minDegree + 1) * SimpleGraph.univWeight w :=
      add_le_add_right hdeg_sum _
    _ = (q * r + (1 - q) ^ (G.minDegree + 1)) * SimpleGraph.univWeight w := by ring
    _ = (1 - d * r ^ (1 / d) / (d + 1) ^ (1 + 1 / d)) * r * SimpleGraph.univWeight w := by
      rw [hcoeff]

/-- Expected weight bound of `G.domAlteration` under the uniform profile `alg1ProbUniform`. -/
theorem integral_domAlteration_alg1ProbUniform {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
        ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbUniform G hδ)) ≤
      (1 - (G.minDegree : ℝ) /
        (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * SimpleGraph.univWeight w := by
  rw [integral_subsetWeight_domAlteration]
  set d : ℝ := (G.minDegree : ℝ)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hδ
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  let q : ℝ := 1 - 1 / (d + 1) ^ (1 / d)
  have h1 : ∀ u : V, (alg1ProbUniform G hδ u : ℝ) = q := fun _ ↦ rfl
  have hcard : ∀ v : V, (G.closedNeighborFinset v).card = G.degree v + 1 := fun v ↦ by
    rw [G.closedNeighborFinset_def,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree]
  have hsum_deg : ∑ v : V, w v *
      ((alg1ProbUniform G hδ v : ℝ) +
        ∏ u ∈ G.closedNeighborFinset v, (1 - (alg1ProbUniform G hδ u : ℝ))) =
      q * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) := by
    simp_rw [h1, Finset.prod_const, hcard, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      SimpleGraph.univWeight_def]
    ring
  rw [hsum_deg]
  have hq_eq : q = 1 - (1 / (d + 1)) ^ (1 / d) := by
    dsimp only [q]
    rw [Real.div_rpow zero_le_one hd1_pos.le, Real.one_rpow]
  have hbound := sum_prob_tail_le_rpow_factor G hδ hw (r := 1) zero_lt_one (by linarith)
  dsimp only at hbound
  rw [hq_eq]
  simpa [d, Real.one_rpow, add_comm (1 : ℝ) d] using hbound

/-- Expected weight bounds of `G.domAlteration` under the non-uniform reciprocal-weight profile
`alg1ProbNonUniform`. -/
theorem integral_domAlteration_alg1ProbNonUniform {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hk : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1)
    (hp : 1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight w / SimpleGraph.maxWeight w) :
    let k := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
    let p := 1 - (k / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
          ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbNonUniform G hδ w hw hk hp)) ≤
        (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ∧
      (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * k ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          k * SimpleGraph.univWeight w := by
  dsimp only
  set d : ℝ := (G.minDegree : ℝ)
  set k : ℝ := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
  set p : ℝ := 1 - (k / (d + 1)) ^ (1 / d)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hδ
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  have have_pos : 0 < SimpleGraph.aveWeight w := aveWeight_pos_of_pos hw
  have hmax_pos : 0 < SimpleGraph.maxWeight w := maxWeight_pos_of_pos hw
  have hk_ge_one : 1 ≤ k := (one_le_div have_pos).mpr (SimpleGraph.aveWeight_le_maxWeight w)
  have hk_pos : 0 < k := by linarith
  have hp_nonneg : 0 ≤ p :=
    sub_nonneg.mpr (Real.rpow_le_one (by positivity) ((div_le_one hd1_pos).mpr hk) (by positivity))
  have hterm_le : ∀ v : V,
      w v * ((alg1ProbNonUniform G hδ w hw hk hp v : ℝ) +
          ∏ u ∈ G.closedNeighborFinset v,
            (1 - (alg1ProbNonUniform G hδ w hw hk hp u : ℝ))) ≤
        p * SimpleGraph.maxWeight w + w v * (1 - p) ^ (G.degree v + 1) := by
    intro v
    have hwv : w v * (alg1ProbNonUniform G hδ w hw hk hp v : ℝ) = p * SimpleGraph.maxWeight w := by
      change w v * (p * (SimpleGraph.maxWeight w / w v)) = p * SimpleGraph.maxWeight w
      field_simp [(hw v).ne']
    have hprod_le : ∏ u ∈ G.closedNeighborFinset v,
          (1 - (alg1ProbNonUniform G hδ w hw hk hp u : ℝ)) ≤
        (1 - p) ^ (G.degree v + 1) := by
      have hcard : (G.closedNeighborFinset v).card = G.degree v + 1 := by
        rw [G.closedNeighborFinset_def,
          Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
          G.card_neighborFinset_eq_degree]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun u _ ↦ unitInterval.one_sub_nonneg _) fun u _ ↦ ?_
      refine sub_le_sub_left ?_ 1
      change p ≤ p * (SimpleGraph.maxWeight w / w u)
      have h1 : 1 ≤ SimpleGraph.maxWeight w / w u :=
        (one_le_div (hw u)).mpr (SimpleGraph.le_maxWeight w u)
      simpa using mul_le_mul_of_nonneg_left h1 hp_nonneg
    rw [mul_add, hwv]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hprod_le (hw v).le) _
  refine ⟨?_, ?_⟩
  · rw [integral_subsetWeight_domAlteration]
    calc
      ∑ v : V, w v * ((alg1ProbNonUniform G hδ w hw hk hp v : ℝ) +
          ∏ u ∈ G.closedNeighborFinset v, (1 - (alg1ProbNonUniform G hδ w hw hk hp u : ℝ)))
          ≤ ∑ v : V, (p * SimpleGraph.maxWeight w + w v * (1 - p) ^ (G.degree v + 1)) :=
        Finset.sum_le_sum fun v _ ↦ hterm_le v
      _ = (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · have htot : SimpleGraph.univWeight w = (Fintype.card V : ℝ) * SimpleGraph.aveWeight w :=
      SimpleGraph.univWeight_eq_card_mul_aveWeight w
    have hcard_eq : (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w =
        p * k * SimpleGraph.univWeight w := by
      rw [htot]
      dsimp only [k]
      field_simp [have_pos.ne']
    rw [hcard_eq]
    exact sum_prob_tail_le_rpow_factor G hδ (fun v ↦ (hw v).le) hk_pos hk

/-- Expected weight bounds of `G.domAlteration` under the affine-inverse profile
`alg1ProbInverse`. -/
theorem integral_domAlteration_alg1ProbInverse {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hz : SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) :
    let z := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
    let q := 1 - (z / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
          ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbInverse G hδ w hw hz)) ≤
        q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ∧
      q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * z ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          z * SimpleGraph.univWeight w := by
  dsimp only
  set d : ℝ := (G.minDegree : ℝ)
  set z : ℝ := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
  set q : ℝ := 1 - (z / (d + 1)) ^ (1 / d)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hδ
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  have hmin_pos : 0 < SimpleGraph.minWeight w := minWeight_pos_of_pos hw
  have hmax_pos : 0 < SimpleGraph.maxWeight w := maxWeight_pos_of_pos hw
  have hz_ge_one : 1 ≤ z := (one_le_div hmin_pos).mpr (SimpleGraph.minWeight_le_maxWeight w)
  have hz_pos : 0 < z := by linarith
  have hq_nonneg : 0 ≤ q :=
    sub_nonneg.mpr (Real.rpow_le_one (by positivity) ((div_le_one hd1_pos).mpr hz) (by positivity))
  have hprob_bounds : ∀ u : V,
      q ≤ (alg1ProbInverse G hδ w hw hz u : ℝ) ∧
        (alg1ProbInverse G hδ w hw hz u : ℝ) ≤ q * z := by
    intro u
    rw [alg1ProbInverse_coe, mul_comm ((G.minDegree : ℝ) + 1) _, ← div_div]
    have hlo : 1 ≤ 1 + (SimpleGraph.maxWeight w - w u) / SimpleGraph.minWeight w := by
      have : 0 ≤ (SimpleGraph.maxWeight w - w u) / SimpleGraph.minWeight w :=
        div_nonneg (sub_nonneg.mpr (SimpleGraph.le_maxWeight w u)) hmin_pos.le
      linarith
    have hhi : 1 + (SimpleGraph.maxWeight w - w u) / SimpleGraph.minWeight w ≤ z := by
      have hu_ge : SimpleGraph.minWeight w ≤ w u := SimpleGraph.minWeight_le w u
      have heq : 1 + (SimpleGraph.maxWeight w - w u) / SimpleGraph.minWeight w =
          (SimpleGraph.minWeight w + SimpleGraph.maxWeight w - w u) /
            SimpleGraph.minWeight w := by
        field_simp [hmin_pos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hmin_pos.le
    refine ⟨?_, ?_⟩
    · simpa [q, z, d] using mul_le_mul_of_nonneg_left hlo hq_nonneg
    · simpa [q, z, d] using mul_le_mul_of_nonneg_left hhi hq_nonneg
  refine ⟨?_, ?_⟩
  · rw [integral_subsetWeight_domAlteration]
    have hterm_le : ∀ v : V,
        w v * ((alg1ProbInverse G hδ w hw hz v : ℝ) +
            ∏ u ∈ G.closedNeighborFinset v, (1 - (alg1ProbInverse G hδ w hw hz u : ℝ))) ≤
          w v * (q * z) + w v * (1 - q) ^ (G.degree v + 1) := by
      intro v
      have hcard : (G.closedNeighborFinset v).card = G.degree v + 1 := by
        rw [G.closedNeighborFinset_def,
          Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
          G.card_neighborFinset_eq_degree]
      have hprod_le : ∏ u ∈ G.closedNeighborFinset v,
            (1 - (alg1ProbInverse G hδ w hw hz u : ℝ)) ≤
          (1 - q) ^ (G.degree v + 1) := by
        rw [← hcard, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun u _ ↦ unitInterval.one_sub_nonneg _) fun u _ ↦ ?_
        exact sub_le_sub_left (hprob_bounds u).1 1
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hprob_bounds v).2 (hw v).le)
        (mul_le_mul_of_nonneg_left hprod_le (hw v).le)
    calc
      ∑ v : V, w v * ((alg1ProbInverse G hδ w hw hz v : ℝ) +
          ∏ u ∈ G.closedNeighborFinset v, (1 - (alg1ProbInverse G hδ w hw hz u : ℝ)))
          ≤ ∑ v : V, (w v * (q * z) + w v * (1 - q) ^ (G.degree v + 1)) :=
        Finset.sum_le_sum fun v _ ↦ hterm_le v
      _ = q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, SimpleGraph.univWeight_def]
        ring_nf
  · exact sum_prob_tail_le_rpow_factor G hδ (fun v ↦ (hw v).le) hz_pos hz

/-- Non-uniform reciprocal-weight upper bound on the weighted domination number:
when $\delta \ge 1$, $k = w_{\max} / w_{\mathrm{ave}} \le \delta + 1$, and
$p = 1 - (k / (\delta + 1))^{1/\delta} \le w_{\min} / w_{\max}$,
$$\gamma_w(G) \le n p w_{\max} + \sum_{v \in V} w_v (1 - p)^{d_v + 1} \le
\left(1 - \frac{\delta k^{1/\delta}}{(\delta + 1)^{1 + 1/\delta}}\right) k W(V).$$ -/
theorem weightedDominationNumber_nonUniform {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hk : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1)
    (hp : 1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight w / SimpleGraph.maxWeight w) :
    let k := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
    let p := 1 - (k / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w ≤
        (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ∧
      (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * k ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          k * SimpleGraph.univWeight w := by
  classical
  obtain ⟨hexp, htail⟩ := integral_domAlteration_alg1ProbNonUniform G hδ w hw hk hp
  exact ⟨(weightedDominationNumber_le_integral_domAlteration G w
    (alg1ProbNonUniform G hδ w hw hk hp)).trans hexp, htail⟩

/-- Affine-inverse upper bound on the weighted domination number:
when $\delta \ge 1$ and $z = w_{\max} / w_{\min} \le \delta + 1$, with
$q = 1 - (z / (\delta + 1))^{1/\delta}$,
$$\gamma_w(G) \le q z W(V) + \sum_{v \in V} w_v (1 - q)^{d_v + 1} \le
\left(1 - \frac{\delta z^{1/\delta}}{(\delta + 1)^{1 + 1/\delta}}\right) z W(V).$$ -/
theorem weightedDominationNumber_inverse {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hz : SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) :
    let z := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
    let q := 1 - (z / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w ≤
        q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ∧
      q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * z ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          z * SimpleGraph.univWeight w := by
  classical
  obtain ⟨hexp, htail⟩ := integral_domAlteration_alg1ProbInverse G hδ w hw hz
  exact ⟨(weightedDominationNumber_le_integral_domAlteration G w
    (alg1ProbInverse G hδ w hw hz)).trans hexp, htail⟩

end AlterationExpectations

/-! ### 4. Condition Rewriting and Mutual Independence Witnesses -/

section SeparationWitnesses

/-- Algebraic rewriting of the reciprocal-weight probability admissibility condition:
for any `1 ≤ G.minDegree` and strictly positive vertex weights `w`,
$1 - (k / (\delta + 1))^{1/\delta} \le w_{\min} / w_{\max}$ if and only if
$(1 - w_{\min} / w_{\max})^\delta (\delta + 1) \le k$, where $k = w_{\max} / w_{\mathrm{ave}}$. -/
theorem nonUniform_cond_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    (1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
        SimpleGraph.minWeight w / SimpleGraph.maxWeight w) ↔
      (1 - SimpleGraph.minWeight w / SimpleGraph.maxWeight w) ^ G.minDegree *
          ((G.minDegree : ℝ) + 1) ≤ SimpleGraph.maxWeight w / SimpleGraph.aveWeight w := by
  set d : ℝ := (G.minDegree : ℝ)
  set k : ℝ := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
  set r : ℝ := SimpleGraph.minWeight w / SimpleGraph.maxWeight w
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hδ
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  have hmin_pos : 0 < SimpleGraph.minWeight w := minWeight_pos_of_pos hw
  have have_pos : 0 < SimpleGraph.aveWeight w := aveWeight_pos_of_pos hw
  have hmax_pos : 0 < SimpleGraph.maxWeight w := maxWeight_pos_of_pos hw
  have hk_nonneg : 0 ≤ k := div_nonneg hmax_pos.le have_pos.le
  have hr_le : r ≤ 1 := (div_le_one hmax_pos).mpr (SimpleGraph.minWeight_le_maxWeight w)
  have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr_le
  have hrpow_nonneg : 0 ≤ (k / (d + 1)) ^ (1 / d) := by positivity
  calc
    (1 - (k / (d + 1)) ^ (1 / d) ≤ r)
        ↔ 1 - r ≤ (k / (d + 1)) ^ (1 / d) := by
          constructor <;> intro h <;> linarith
    _ ↔ (1 - r) ^ d ≤ ((k / (d + 1)) ^ (1 / d)) ^ d :=
          (Real.rpow_le_rpow_iff h1mr hrpow_nonneg hd_pos).symm
    _ ↔ (1 - r) ^ G.minDegree ≤ k / (d + 1) := by
          rw [Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h1 : (1 / d) * d = 1 := one_div_mul_cancel hd_pos.ne'
          rw [h1, Real.rpow_one]
    _ ↔ (1 - r) ^ G.minDegree * (d + 1) ≤ k := le_div_iff₀ hd1_pos

/-- Explicit separation witness: the complete graph $K_3$ (`δ = 2`) with vertex weights
`![1, 1, 8]` satisfies every hypothesis of the reciprocal-weight upper bound
($k = 12/5 \le 3$ and $(7/8)^2 \cdot 3 = 147/64 \le 12/5$), whereas it violates the
affine-inverse condition ($z = 8 > 3$). -/
theorem witness_nonUniform_not_inverse :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Fin 3 → ℝ := ![1, 1, 8]
    1 ≤ G.minDegree ∧
      (∀ v, 0 < w v) ∧
      SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1 ∧
      1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
          ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
        SimpleGraph.minWeight w / SimpleGraph.maxWeight w ∧
      ¬ (SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) := by
  dsimp only
  set G : SimpleGraph (Fin 3) := ⊤
  set w : Fin 3 → ℝ := ![1, 1, 8]
  have hminDeg : G.minDegree = 2 := by
    dsimp only [G]
    rw [SimpleGraph.minDegree_top]
    simp
  have hw_pos : ∀ v : Fin 3, 0 < w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have hminW : SimpleGraph.minWeight w = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [w] using SimpleGraph.minWeight_le w 0
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_minWeight w
      rw [← hv]
      fin_cases v <;> norm_num [w]
  have hmaxW : SimpleGraph.maxWeight w = 8 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_maxWeight w
      rw [← hv]
      fin_cases v <;> norm_num [w]
    · simpa [w] using SimpleGraph.le_maxWeight w 2
  have haveW : SimpleGraph.aveWeight w = 10 / 3 := by
    rw [SimpleGraph.aveWeight_def, Fin.sum_univ_three]
    norm_num [w]
  have hδ : 1 ≤ G.minDegree := by rw [hminDeg]; norm_num
  refine ⟨hδ, hw_pos, ?_, ?_, ?_⟩
  · rw [hminDeg, hmaxW, haveW]
    norm_num
  · rw [nonUniform_cond_iff G hδ w hw_pos, hminDeg, hminW, hmaxW, haveW]
    norm_num
  · rw [hminDeg, hminW, hmaxW]
    norm_num

/-- Explicit separation witness: the complete graph $K_{10}$ (`δ = 9`) with linear weights
$w(i) = i + 1$ ($1 \le i + 1 \le 10$, $w_{\mathrm{ave}} = 5.5$) satisfies every hypothesis of the
affine-inverse upper bound ($z = 10 \le 10$), whereas it violates the reciprocal-weight
probability admissibility condition ($k = 20/11 < (9/10)^9 \cdot 10$). -/
theorem witness_inverse_not_nonUniform :
    let G : SimpleGraph (Fin 10) := ⊤
    let w : Fin 10 → ℝ := fun i ↦ (i.1 : ℝ) + 1
    1 ≤ G.minDegree ∧
      (∀ v, 0 < w v) ∧
      SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1 ∧
      ¬ (1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
          ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
        SimpleGraph.minWeight w / SimpleGraph.maxWeight w) := by
  dsimp only
  set G : SimpleGraph (Fin 10) := ⊤
  set w : Fin 10 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hminDeg : G.minDegree = 9 := by
    dsimp only [G]
    rw [SimpleGraph.minDegree_top]
    simp
  have hw_pos : ∀ v : Fin 10, 0 < w v := fun v ↦ by positivity
  have hminW : SimpleGraph.minWeight w = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [w] using SimpleGraph.minWeight_le w 0
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_minWeight w
      rw [← hv]
      have : (0 : ℝ) ≤ (v.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [w]
      linarith
  have hmaxW : SimpleGraph.maxWeight w = 10 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_maxWeight w
      rw [← hv]
      have hv_le : (v.1 : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ v.2
      dsimp only [w]
      linarith
    · have h9 : w 9 = 10 := by dsimp only [w]; norm_num
      exact h9 ▸ SimpleGraph.le_maxWeight w 9
  have haveW : SimpleGraph.aveWeight w = 11 / 2 := by
    rw [SimpleGraph.aveWeight_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) + 1) 10]
    norm_num [Finset.sum_range_succ]
  have hδ : 1 ≤ G.minDegree := by rw [hminDeg]; norm_num
  refine ⟨hδ, hw_pos, ?_, ?_⟩
  · rw [hminDeg, hminW, hmaxW]
    norm_num
  · rw [nonUniform_cond_iff G hδ w hw_pos, hminDeg, hminW, hmaxW, haveW]
    norm_num

end SeparationWitnesses

/-! ### 5. Greedy Completion and Minimal Dominating Subset Stage -/

section DeterministicCompletion

/-- A vertex subset `S : Set V` is an inclusion-minimal dominating set of `G` if `S` dominates `G`
and no proper subset of `S` dominates `G`. -/
def IsMinimalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → G.IsDominatingSet T → T = S

/-- Definitional expansion of `IsMinimalDominatingSet`. -/
theorem isMinimalDominatingSet_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsMinimalDominatingSet G S =
      (G.IsDominatingSet S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → G.IsDominatingSet T → T = S) :=
  rfl

/-- A dominating set `S` is inclusion-minimal if and only if removing any single vertex `v ∈ S`
destroys domination. -/
theorem isMinimalDominatingSet_iff_not_sdiff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsMinimalDominatingSet G S ↔
      G.IsDominatingSet S ∧ ∀ v ∈ S, ¬ G.IsDominatingSet (S \ {v}) := by
  refine ⟨fun ⟨hD, hmin⟩ ↦ ⟨hD, fun v hv hdel ↦ ?_⟩,
    fun ⟨hD, hdel⟩ ↦ ⟨hD, fun T hTS hT ↦ ?_⟩⟩
  · have hEq : S \ {v} = S := hmin Set.sdiff_subset hdel
    have hmem : v ∈ S \ {v} := hEq.symm ▸ hv
    exact hmem.2 (Set.mem_singleton v)
  · refine Set.Subset.antisymm hTS fun v hvS ↦ ?_
    by_contra hvT
    have hsub : T ⊆ S \ {v} := fun u huT ↦
      ⟨hTS huT, fun hEq ↦ hvT (Set.mem_singleton_iff.mp hEq ▸ huT)⟩
    exact hdel v hvS (hT.mono hsub)

/-- Sequentially prune redundant vertices from a dominating set `D` along an ordered vertex
list `order`: at each vertex `v`, remove `v` from the current candidate `D'` whenever
`D'.erase v` remains a dominating set of `G`. -/
def pruneAlongList {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (order : List V) (D : Finset V) : Finset V :=
  order.foldl
    (fun D' v ↦ if G.IsDominatingSet ((D'.erase v : Finset V) : Set V) then D'.erase v else D') D

/-- Definitional expansion of `pruneAlongList`. -/
theorem pruneAlongList_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (order : List V) (D : Finset V) :
    pruneAlongList G order D = order.foldl
      (fun D' v ↦ if G.IsDominatingSet ((D'.erase v : Finset V) : Set V)
        then D'.erase v else D') D :=
  rfl

@[simp]
theorem pruneAlongList_nil {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    pruneAlongList G [] D = D :=
  rfl

@[simp]
theorem pruneAlongList_cons {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (order : List V) (D : Finset V) :
    pruneAlongList G (v :: order) D =
      pruneAlongList G order
        (if G.IsDominatingSet ((D.erase v : Finset V) : Set V) then D.erase v else D) :=
  rfl

/-- `pruneAlongList` always returns a subset of its input set `D`. -/
theorem pruneAlongList_subset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (order : List V) (D : Finset V) :
    pruneAlongList G order D ⊆ D := by
  induction order generalizing D with
  | nil => exact Finset.Subset.rfl
  | cons v rest ih =>
    rw [pruneAlongList_cons]
    refine (ih _).trans ?_
    split_ifs
    · exact Finset.erase_subset v D
    · exact Finset.Subset.rfl

/-- `pruneAlongList` preserves domination whenever `D` dominates `G`. -/
theorem isDominatingSet_pruneAlongList {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (order : List V) {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    G.IsDominatingSet ((pruneAlongList G order D : Finset V) : Set V) := by
  induction order generalizing D with
  | nil => simpa using hD
  | cons v rest ih =>
    rw [pruneAlongList_cons]
    refine ih ?_
    split_ifs with h
    · exact h
    · exact hD

/-- Whenever `D` dominates `G` and `order` visits every vertex of `D`, `pruneAlongList G order D`
produces an inclusion-minimal dominating set of `G`. -/
theorem isMinimalDominatingSet_pruneAlongList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : List V) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hcover : ∀ v ∈ D, v ∈ order) :
    IsMinimalDominatingSet G ((pruneAlongList G order D : Finset V) : Set V) := by
  rw [isMinimalDominatingSet_iff_not_sdiff]
  refine ⟨isDominatingSet_pruneAlongList G order hD, fun v hv hdel ↦ ?_⟩
  have hv_fin : v ∈ pruneAlongList G order D := by simpa using hv
  have hv_D : v ∈ D := pruneAlongList_subset G order D hv_fin
  have hv_order : v ∈ order := hcover v hv_D
  clear hD hcover hv_D
  induction order generalizing D with
  | nil => simp at hv_order
  | cons u rest ih =>
    rw [pruneAlongList_cons] at hv_fin hdel
    by_cases huv : v = u
    · subst huv
      split_ifs at hv_fin hdel with hcond
      · have hsub : pruneAlongList G rest (D.erase v) ⊆ D.erase v :=
          pruneAlongList_subset G rest (D.erase v)
        exact Finset.notMem_erase v D (hsub hv_fin)
      · have hsub : ((pruneAlongList G rest D).erase v : Finset V) ⊆ D.erase v :=
          Finset.erase_subset_erase v (pruneAlongList_subset G rest D)
        have hdel' : G.IsDominatingSet (((D.erase v : Finset V) : Set V)) := by
          refine SimpleGraph.IsDominatingSet.mono ?_ (Finset.coe_subset.mpr hsub)
          simpa [Finset.coe_erase] using hdel
        exact hcond hdel'
    · have hv_rest : v ∈ rest := by
        simp only [List.mem_cons] at hv_order
        exact hv_order.resolve_left huv
      exact ih (Finset.mem_coe.mpr hv_fin) hdel hv_fin hv_rest

/-- Under nonnegative weights, pruning along any list never increases total subset weight. -/
theorem subsetWeight_pruneAlongList_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : List V) (D : Finset V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    SimpleGraph.subsetWeight w (pruneAlongList G order D) ≤ SimpleGraph.subsetWeight w D :=
  SimpleGraph.subsetWeight_mono hw (pruneAlongList_subset G order D)

/-- Canonical minimal dominating subset reduction along the vertex order `D.sort (· ≤ ·)`. -/
def minimalDomSubset {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  pruneAlongList G (D.sort (· ≤ ·)) D

/-- Definitional expansion of `minimalDomSubset`. -/
theorem minimalDomSubset_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    minimalDomSubset G D = pruneAlongList G (D.sort (· ≤ ·)) D :=
  rfl

/-- `minimalDomSubset G D` is always a subset of `D`. -/
theorem minimalDomSubset_subset {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    minimalDomSubset G D ⊆ D :=
  pruneAlongList_subset G (D.sort (· ≤ ·)) D

/-- `minimalDomSubset G D` dominates `G` whenever `D` dominates `G`. -/
theorem isDominatingSet_minimalDomSubset {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    G.IsDominatingSet ((minimalDomSubset G D : Finset V) : Set V) :=
  isDominatingSet_pruneAlongList G (D.sort (· ≤ ·)) hD

/-- `minimalDomSubset G D` is an inclusion-minimal dominating set whenever `D` dominates `G`. -/
theorem isMinimalDominatingSet_minimalDomSubset {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    IsMinimalDominatingSet G ((minimalDomSubset G D : Finset V) : Set V) :=
  isMinimalDominatingSet_pruneAlongList G (D.sort (· ≤ ·)) hD fun _ hv ↦
    (Finset.mem_sort (r := (· ≤ ·))).mpr hv

/-- Under nonnegative weights, `minimalDomSubset G D` has weight at most `D`. -/
theorem subsetWeight_minimalDomSubset_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    SimpleGraph.subsetWeight w (minimalDomSubset G D) ≤ SimpleGraph.subsetWeight w D :=
  subsetWeight_pruneAlongList_le G (D.sort (· ≤ ·)) D hw

/-- Greedy extension selection step: given a vertex set `S` not yet dominating `G`, select the
least vertex outside `S` adjacent to the largest number of currently undominated vertices (or the
least undominated vertex if all remaining undominated vertices are isolated). -/
noncomputable def greedyExtendStep {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V)
    (hU : (Finset.univ \ G.finsetClosedNeighborFinset S).Nonempty) : V :=
  let U := Finset.univ \ G.finsetClosedNeighborFinset S
  let C := Finset.univ \ S
  have hC : C.Nonempty := by
    obtain ⟨u, hu⟩ := hU
    refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS ↦ ?_⟩⟩
    exact (Finset.mem_sdiff.mp hu).2 ((G.mem_finsetClosedNeighborFinset S u).mpr (Or.inl huS))
  let gain : V → ℕ := fun v ↦ (G.neighborFinset v ∩ U).card
  let m : ℕ := (C.image gain).max' (hC.image gain)
  if hm : 0 < m then
    have hbest : (C.filter fun v ↦ gain v = m).Nonempty := by
      obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hC.image gain))
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hfv⟩⟩
    (C.filter fun v ↦ gain v = m).min' hbest
  else
    U.min' hU

private lemma card_undom_insert_greedyExtendStep_lt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hU : (Finset.univ \ G.finsetClosedNeighborFinset S).Nonempty) :
    (Finset.univ \ G.finsetClosedNeighborFinset (insert (greedyExtendStep G S hU) S)).card <
      (Finset.univ \ G.finsetClosedNeighborFinset S).card := by
  set U := Finset.univ \ G.finsetClosedNeighborFinset S
  set C := Finset.univ \ S
  set gain : V → ℕ := fun v ↦ (G.neighborFinset v ∩ U).card
  have hC : C.Nonempty := by
    obtain ⟨u, hu⟩ := hU
    refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS ↦ ?_⟩⟩
    exact (Finset.mem_sdiff.mp hu).2 ((G.mem_finsetClosedNeighborFinset S u).mpr (Or.inl huS))
  set m : ℕ := (C.image gain).max' (hC.image gain)
  have hsub :
      Finset.univ \ G.finsetClosedNeighborFinset (insert (greedyExtendStep G S hU) S) ⊆ U := by
    refine Finset.sdiff_subset_sdiff Finset.Subset.rfl fun x hx ↦ ?_
    rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hx ⊢
    rcases hx with hxS | ⟨y, hyS, hadj⟩
    · exact Or.inl (Finset.mem_insert_of_mem hxS)
    · exact Or.inr ⟨y, Finset.mem_insert_of_mem hyS, hadj⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
  by_cases hm : 0 < m
  · have hstep : greedyExtendStep G S hU ∈ C.filter fun v ↦ gain v = m := by
      unfold greedyExtendStep
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      exact Finset.min'_mem _ _
    have hgain : (G.neighborFinset (greedyExtendStep G S hU) ∩ U).card = m :=
      (Finset.mem_filter.mp hstep).2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hgain ▸ hm)
    obtain ⟨huN, huU⟩ := Finset.mem_inter.mp hu
    have hu_cov : u ∈ G.finsetClosedNeighborFinset (insert (greedyExtendStep G S hU) S) :=
      (G.mem_finsetClosedNeighborFinset _ u).mpr
        (Or.inr ⟨greedyExtendStep G S hU, Finset.mem_insert_self _ _,
          (G.mem_neighborFinset _ _).mp huN⟩)
    have hu_left : u ∈ Finset.univ \
        G.finsetClosedNeighborFinset (insert (greedyExtendStep G S hU) S) := by
      rw [heq]; exact huU
    exact (Finset.mem_sdiff.mp hu_left).2 hu_cov
  · have hstep : greedyExtendStep G S hU = U.min' hU := by
      unfold greedyExtendStep
      rw [dite_eq_right_of_eq_false (eq_false hm)]
    have huU : U.min' hU ∈ U := Finset.min'_mem U hU
    have hu_cov : U.min' hU ∈ G.finsetClosedNeighborFinset (insert (greedyExtendStep G S hU) S) :=
      (G.mem_finsetClosedNeighborFinset _ _).mpr
        (Or.inl (hstep ▸ Finset.mem_insert_self _ _))
    have hu_left : U.min' hU ∈ Finset.univ \
        G.finsetClosedNeighborFinset (insert (greedyExtendStep G S hU) S) := by
      rw [heq]; exact huU
    exact (Finset.mem_sdiff.mp hu_left).2 hu_cov

/-- Greedy dominating set extension: starting from an initial seed `A : Finset V`, repeatedly
adjoin `greedyExtendStep` until the set dominates `G`. -/
noncomputable def greedyExtendToDom {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  if hU : (Finset.univ \ G.finsetClosedNeighborFinset A).Nonempty then
    greedyExtendToDom G (insert (greedyExtendStep G A hU) A)
  else
    A
termination_by (Finset.univ \ G.finsetClosedNeighborFinset A).card
decreasing_by exact card_undom_insert_greedyExtendStep_lt G A hU

/-- Every vertex in `A` remains in `greedyExtendToDom G A`. -/
theorem subset_greedyExtendToDom {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    A ⊆ greedyExtendToDom G A := by
  rw [greedyExtendToDom]
  split_ifs with hU
  · exact (Finset.subset_insert _ A).trans (subset_greedyExtendToDom G _)
  · exact Finset.Subset.rfl
termination_by (Finset.univ \ G.finsetClosedNeighborFinset A).card
decreasing_by exact card_undom_insert_greedyExtendStep_lt G A hU

/-- `greedyExtendToDom G A` is always a dominating set of `G`. -/
theorem isDominatingSet_greedyExtendToDom {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    G.IsDominatingSet ((greedyExtendToDom G A : Finset V) : Set V) := by
  rw [greedyExtendToDom]
  split_ifs with hU
  · exact isDominatingSet_greedyExtendToDom G _
  · rw [G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ]
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hU
    exact Finset.Subset.antisymm (Finset.subset_univ _) hU
termination_by (Finset.univ \ G.finsetClosedNeighborFinset A).card
decreasing_by exact card_undom_insert_greedyExtendStep_lt G A hU

/-- Full deterministic completion stage of the randomized heuristic: greedily extend an initial
subset `A` to a dominating set `D`, then extract an inclusion-minimal dominating subset
`D' ⊆ D`. -/
noncomputable def alg1Complete {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  minimalDomSubset G (greedyExtendToDom G A)

/-- Definitional expansion of `alg1Complete`. -/
theorem alg1Complete_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    alg1Complete G A = minimalDomSubset G (greedyExtendToDom G A) :=
  rfl

/-- `alg1Complete G A` is always a subset of `greedyExtendToDom G A`. -/
theorem alg1Complete_subset_greedyExtendToDom {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    alg1Complete G A ⊆ greedyExtendToDom G A :=
  minimalDomSubset_subset G (greedyExtendToDom G A)

/-- `alg1Complete G A` is always an inclusion-minimal dominating set of `G`. -/
theorem isMinimalDominatingSet_alg1Complete {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    IsMinimalDominatingSet G ((alg1Complete G A : Finset V) : Set V) :=
  isMinimalDominatingSet_minimalDomSubset G (isDominatingSet_greedyExtendToDom G A)

/-- Under nonnegative weights, `alg1Complete G A` never exceeds `greedyExtendToDom G A` in
weight. -/
theorem subsetWeight_alg1Complete_le_greedyExtendToDom {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    SimpleGraph.subsetWeight w (alg1Complete G A) ≤
      SimpleGraph.subsetWeight w (greedyExtendToDom G A) :=
  subsetWeight_minimalDomSubset_le G (greedyExtendToDom G A) hw

private theorem integral_minimalDomSubset_domAlteration_le {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (p : V → unitInterval) :
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (minimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) ≤
      ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) := by
  refine integral_mono
    (integrable_comp_toFinset p fun Af ↦
      SimpleGraph.subsetWeight w (minimalDomSubset G (G.domAlteration Af)))
    (integrable_subsetWeight_domAlteration G w p) fun A ↦
    subsetWeight_minimalDomSubset_le G _ hw

/-- Expected weight bound after pruning `G.domAlteration` to a minimal dominating subset under
`alg1ProbUniform`. -/
theorem integral_minimalDomSubset_domAlteration_alg1ProbUniform {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (minimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbUniform G hδ)) ≤
      (1 - (G.minDegree : ℝ) /
        (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * SimpleGraph.univWeight w :=
  (integral_minimalDomSubset_domAlteration_le G hw (alg1ProbUniform G hδ)).trans
    (integral_domAlteration_alg1ProbUniform G hδ w hw)

/-- Expected weight bound after pruning `G.domAlteration` to a minimal dominating subset under
`alg1ProbNonUniform`. -/
theorem integral_minimalDomSubset_domAlteration_alg1ProbNonUniform {V : Type*} [Fintype V]
    [Nonempty V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hk : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1)
    (hp : 1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight w / SimpleGraph.maxWeight w) :
    let k := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (minimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbNonUniform G hδ w hw hk hp)) ≤
      (1 - (G.minDegree : ℝ) * k ^ (1 / (G.minDegree : ℝ)) /
        ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
        k * SimpleGraph.univWeight w := by
  dsimp only
  obtain ⟨hexp, htail⟩ := integral_domAlteration_alg1ProbNonUniform G hδ w hw hk hp
  exact (integral_minimalDomSubset_domAlteration_le G (fun v ↦ (hw v).le) _).trans
    (hexp.trans htail)

/-- Expected weight bound after pruning `G.domAlteration` to a minimal dominating subset under
`alg1ProbInverse`. -/
theorem integral_minimalDomSubset_domAlteration_alg1ProbInverse {V : Type*} [Fintype V]
    [Nonempty V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hz : SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) :
    let z := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (minimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbInverse G hδ w hw hz)) ≤
      (1 - (G.minDegree : ℝ) * z ^ (1 / (G.minDegree : ℝ)) /
        ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
        z * SimpleGraph.univWeight w := by
  dsimp only
  obtain ⟨hexp, htail⟩ := integral_domAlteration_alg1ProbInverse G hδ w hw hz
  exact (integral_minimalDomSubset_domAlteration_le G (fun v ↦ (hw v).le) _).trans
    (hexp.trans htail)

end DeterministicCompletion

end Papers.arxiv_2203_00799
