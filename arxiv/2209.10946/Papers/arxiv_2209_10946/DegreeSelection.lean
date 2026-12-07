module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v2),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10946.InverseMomentMatching
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.Data.Nat.Dist

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Approximation Degree Selection and NMSE Tail Bounds

Formalizes §III-B (Eqs. (43)–(50)) of `arXiv:2209.10946v2` under standard Lean axioms:

1. **Euler function product bounds**: positivity `0 < eulerFunction q` for `0 ≤ q < 1`, partial
   product upper bounds, and the two-sided product lower bound `(eulerFunction q)^2` for
   `∏_{t ≠ k} (1 - q^{|t - k|})`.
2. **Coordinate decay bound (Eq. (43))**: exponential decay `|η_N| ≤ A (N + 1) exp(-σ² N / 2)` for
   the orthonormal coordinates `η_N` of any bounded inverse-moment sequence `|α_k| ≤ 1` (in
   particular `invMoment m Ω lam K`) in the lognormal Hankel Gram–Schmidt basis, implying `η_N → 0`.
3. **NMSE Parseval identity (Eqs. (44)–(45))**: square-summability of `η_l`, `L²(F_b)` convergence
   of orthogonal series `∑' l, c_l • p_l`, and the exact tail Parseval identity
   `‖g - ∑_{l ≤ N} c_l • p_l‖² = ∑_{l = N + 1}^∞ c_l²`.
4. **Geometric tail bound and repaired constant `B` (Eq. (46))**: exact shifted geometric series
   identities and the upper bound `tailNMSE μ σ α N ≤ B (N + 1)² exp(-σ² N)`, repairing the
   missing `q⁻¹` factor in the middle term `2 q / (1 - q)` → `2 / (1 - q)` of line 484.
5. **Lambert `W_{-1}` degree threshold `N̄` (Eqs. (47)–(50))**: branch-domain membership on
   `[-e⁻¹, 0)`, sufficiency of `N ≥ N̄` to ensure `B (N + 1)² exp(-σ² N) ≤ ε` and `tailNMSE ≤ ε`,
   and anti-monotonicity of `N̄` with respect to the allowable NMSE threshold `ε`.

## Source correspondence (`TVT_round2.tex`, `arXiv:2209.10946v2`)
* §III-B Eq. (43) (`\label{eqn:eta_N_upper}`): `eulerFunction_pos`, `eulerFunction_le_finset_prod`,
  `eulerFunction_sq_le_prod_sub_abs`, `etaPeakIndex`, `etaBoundConst`, `etaBoundConst_pos`,
  `abs_orthoCoord_logNormal_le`, `abs_orthoCoord_invMoment_le`, `tendsto_orthoCoord_logNormal_zero`.
* §III-B Eqs. (44)–(45) (`\label{eqn:error_pdf}`, `\label{eqn:epsilon_sq_der}`):
  `summable_sq_orthoCoord_logNormal`, `logNormalOrthoLp`, `orthonormal_logNormalOrthoLp`,
  `tailNMSE`, `l2_orthoSeries_parseval`, `l2_dist_sq_eq_tailNMSE_of_mem_span`.
* §III-B Eq. (46) (`\label{eqn:epsilon_sq_der_upp}`): `tsum_geom_succ`, `tsum_mul_geom_succ`,
  `tsum_sq_mul_geom_succ`, `tsum_shift_sq_mul_geom_succ`, `nmseBoundConst`, `nmseBoundConstPaper`,
  `nmseBoundConst_pos`, `tailNMSE_le_nmseBound`, `tailNMSE_invMoment_le_nmseBound`.
* §III-B Eqs. (47)–(50) (`\label{eqn:trun_order_obt}`–`\label{eqn:N_upp}`): `lambertArg`,
  `approxDegreeThreshold`, `lambertArg_mem_Ico_of_le`, `nmse_bound_le_of_ge_threshold`,
  `tailNMSE_le_of_ge_threshold`, `tailNMSE_invMoment_le_of_ge_threshold`,
  `approxDegreeThreshold_antitone`.

## Formalization notes
* §III-B (`TVT_round2.tex:484`, following Eq. (46) `\label{eqn:epsilon_sq_der_upp}`): the inline
  definition of `B` writes `(1 + ς⁻¹)/(1 - ς⁻¹)² + 2 ς⁻¹/(1 - ς⁻¹) + 1`, omitting a factor of `ς`
  in the middle term (the true upper bound from line 481 uses `2/(1 - ς⁻¹)`, captured in
  `nmseBoundConst`, while the literal text formula is recorded in `nmseBoundConstPaper`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10946

open Filter Function MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal BigOperators InnerProductSpace NNReal Topology

/-! ### Private Helpers -/

private lemma exp_neg_sq_pos (σ : ℝ) : 0 < Real.exp (-(σ ^ 2)) :=
  Real.exp_pos _

private lemma exp_neg_sq_lt_one {σ : ℝ} (hσ : σ ≠ 0) : Real.exp (-(σ ^ 2)) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_ne_zero hσ))

private lemma one_sub_exp_neg_sq_pos {σ : ℝ} (hσ : σ ≠ 0) : 0 < 1 - Real.exp (-(σ ^ 2)) :=
  sub_pos.mpr (exp_neg_sq_lt_one hσ)

/-- Square-integrability of `x ↦ x⁻¹ ^ k` under `logNormalMeasure μ σ²`. -/
theorem memLp_inv_pow_logNormal (μ σ : ℝ) (k : ℕ) :
    MemLp (fun x : ℝ ↦ x⁻¹ ^ k) 2 (logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) := by
  refine (memLp_two_iff_integrable_sq
    (measurable_inv.pow_const k).aestronglyMeasurable).mpr ?_
  rw [show (fun x : ℝ ↦ (x⁻¹ ^ k) ^ 2) = fun x : ℝ ↦ x⁻¹ ^ (2 * k) by
    ext x; rw [← pow_mul, mul_comm]]
  exact integrable_inv_pow_logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) (2 * k)

private lemma abs_log_one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ‖Real.log (1 - q ^ (n + 1))‖ ≤ q ^ (n + 1) / (1 - q) := by
  have hqn0 : 0 ≤ q ^ (n + 1) := pow_nonneg hq0 _
  have hqn_le : q ^ (n + 1) ≤ q := by
    simpa using pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos n)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpos : 0 < 1 - q ^ (n + 1) := by linarith
  have hle1 : 1 - q ^ (n + 1) ≤ 1 := by linarith
  have hlog_nonpos : Real.log (1 - q ^ (n + 1)) ≤ 0 := Real.log_nonpos hpos.le hle1
  have hlog_ge : -(q ^ (n + 1) / (1 - q ^ (n + 1))) ≤ Real.log (1 - q ^ (n + 1)) := by
    have hinv := Real.one_sub_inv_le_log_of_pos hpos
    have heq : 1 - (1 - q ^ (n + 1))⁻¹ = -(q ^ (n + 1) / (1 - q ^ (n + 1))) := by
      field_simp [hpos.ne']; ring
    linarith
  rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
  refine (neg_le.mp hlog_ge).trans ?_
  exact div_le_div_of_nonneg_left hqn0 h1q (by linarith)

private lemma summable_log_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ Real.log (1 - q ^ (n + 1)) := by
  have hgeom : Summable fun n : ℕ ↦ q ^ (n + 1) / (1 - q) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (q / (1 - q))).congr fun n ↦ by
      rw [pow_succ']; ring
  exact hgeom.of_norm_bounded (abs_log_one_sub_pow_le hq0 hq1)

private lemma eulerFunction_le_finset_prod_general {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℕ) : eulerFunction q ≤ ∏ k ∈ s, (1 - q ^ (k + 1)) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hprod : HasProd (fun k : ℕ ↦ 1 - q ^ (k + 1)) (eulerFunction q) :=
    hasProd_eulerFunction hnorm
  have hf_pos : ∀ k : ℕ, 0 < 1 - q ^ (k + 1) := fun k ↦
    sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k))
  have hf_le1 : ∀ k : ℕ, 1 - q ^ (k + 1) ≤ 1 := fun k ↦
    sub_le_self 1 (pow_nonneg hq0 _)
  refine le_of_tendsto hprod.tendsto_prod_nat
    (Filter.eventually_atTop.mpr ⟨s.sup id + 1, fun n hn ↦ ?_⟩)
  have hsn : s ⊆ Finset.range n :=
    s.subset_range_sup_succ.trans (Finset.range_mono hn)
  rw [← Finset.prod_sdiff hsn]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ (hf_pos k).le)
    (Finset.prod_le_one₀ (fun k _ ↦ (hf_pos k).le) (fun k _ ↦ hf_le1 k))

private lemma quad_peak_le (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    let k₀ : ℝ := μ / (2 * σ ^ 2) + 1 / 4
    σ ^ 2 * x * ((μ / σ ^ 2 + 1 / 2) - x) ≤ σ ^ 2 * k₀ * ((μ / σ ^ 2 + 1 / 2) - k₀) := by
  intro k₀
  have hdiff : σ ^ 2 * k₀ * ((μ / σ ^ 2 + 1 / 2) - k₀) -
      σ ^ 2 * x * ((μ / σ ^ 2 + 1 / 2) - x) = (σ * (x - k₀)) ^ 2 := by
    dsimp only [k₀]
    field_simp [hσ]
    ring
  linarith [sq_nonneg (σ * (x - k₀))]

private lemma logNormal_ortho_exp_factor (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (N k : ℕ) :
    Real.exp ((k : ℝ) * μ) *
        Real.exp (σ ^ 2) ^ (((k : ℝ) - (N : ℝ) - 2 * (k : ℝ) ^ 2) / 2) =
      Real.exp (-(σ ^ 2) * (N : ℝ) / 2) *
        Real.exp (σ ^ 2 * (k : ℝ) * ((μ / σ ^ 2 + 1 / 2) - (k : ℝ))) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [hσ]
  ring

private lemma summable_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun l : ℕ ↦ q ^ (l + 1) := by
  simpa [pow_succ'] using (summable_geometric_of_lt_one hq0 hq1).mul_left q

private lemma summable_mul_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun l : ℕ ↦ ((l : ℝ) + 1) * q ^ (l + 1) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h1 : Summable fun l : ℕ ↦ (l : ℝ) * q ^ l :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun l ↦ by simp
  have h2 : Summable fun l : ℕ ↦ ((l : ℝ) + 1) * q ^ l :=
    (h1.add (summable_geometric_of_lt_one hq0 hq1)).congr fun l ↦ by ring
  simpa [pow_succ', mul_left_comm, mul_assoc] using h2.mul_left q

private lemma summable_sq_mul_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun l : ℕ ↦ ((l : ℝ) + 1) ^ 2 * q ^ (l + 1) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h2 : Summable fun l : ℕ ↦ (l : ℝ) ^ 2 * q ^ l :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have h1 : Summable fun l : ℕ ↦ (l : ℝ) * q ^ l :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun l ↦ by simp
  have h0 : Summable fun l : ℕ ↦ q ^ l := summable_geometric_of_lt_one hq0 hq1
  have hsum : Summable fun l : ℕ ↦ ((l : ℝ) + 1) ^ 2 * q ^ l :=
    ((h2.add (h1.mul_left 2)).add h0).congr fun l ↦ by ring
  simpa [pow_succ', mul_left_comm, mul_assoc] using hsum.mul_left q

private lemma exp_neg_self_bound (a : ℝ) : a * Real.exp (-a) ≤ Real.exp (-1) := by
  have h1 : a ≤ Real.exp (a - 1) := by linarith [Real.add_one_le_exp (a - 1)]
  calc a * Real.exp (-a)
    _ ≤ Real.exp (a - 1) * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

private lemma antitoneOn_mul_exp_Iic :
    AntitoneOn (fun w : ℝ ↦ w * Real.exp w) (Set.Iic (-1)) := by
  refine (strictAntiOn_of_deriv_neg (convex_Iic (-1))
    (continuous_id.mul Real.continuous_exp).continuousOn fun w hw ↦ ?_).antitoneOn
  rw [interior_Iic] at hw
  have hd : HasDerivAt (id * Real.exp) (Real.exp w * (w + 1)) w := by
    convert (hasDerivAt_id w).mul (Real.hasDerivAt_exp w) using 1
    simp only [id_eq]; ring
  rw [hd.deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos w) (by linarith [Set.mem_Iio.mp hw])

private lemma nmse_geom_bracket_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (q ^ 2 + q) / (1 - q) ^ 3 + ((N : ℝ) + 1) ^ 2 * (q / (1 - q)) +
      2 * ((N : ℝ) + 1) * (q / (1 - q) ^ 2) ≤
    ((N : ℝ) + 1) ^ 2 * (q / (1 - q)) *
      ((1 + q) / (1 - q) ^ 2 + 2 / (1 - q) + 1) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hN1_sq : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  have hN1_le_sq : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  have ht1 : (q ^ 2 + q) / (1 - q) ^ 3 ≤ ((N : ℝ) + 1) ^ 2 * ((q ^ 2 + q) / (1 - q) ^ 3) :=
    le_mul_of_one_le_left (div_nonneg (by positivity) (pow_nonneg h1q.le 3)) hN1_sq
  have ht2 : 2 * ((N : ℝ) + 1) * (q / (1 - q) ^ 2) ≤
      ((N : ℝ) + 1) ^ 2 * (2 * (q / (1 - q) ^ 2)) := by
    calc 2 * ((N : ℝ) + 1) * (q / (1 - q) ^ 2)
      _ = ((N : ℝ) + 1) * (2 * (q / (1 - q) ^ 2)) := by ring
      _ ≤ ((N : ℝ) + 1) ^ 2 * (2 * (q / (1 - q) ^ 2)) :=
          mul_le_mul_of_nonneg_right hN1_le_sq
            (mul_nonneg two_pos.le (div_nonneg hq0 (sq_nonneg _)))
  have hid : ((N : ℝ) + 1) ^ 2 * ((q ^ 2 + q) / (1 - q) ^ 3) +
      ((N : ℝ) + 1) ^ 2 * (q / (1 - q)) +
      ((N : ℝ) + 1) ^ 2 * (2 * (q / (1 - q) ^ 2)) =
      ((N : ℝ) + 1) ^ 2 * (q / (1 - q)) *
        ((1 + q) / (1 - q) ^ 2 + 2 / (1 - q) + 1) := by
    field_simp [h1q.ne']; ring
  linarith

/-! ### Section 1: Euler Function Lower Bounds -/

/-- Positivity of the Euler function `ϕ(q) = ∏_{k=1}^∞ (1 - q^k)` on `[0, 1)`. -/
theorem eulerFunction_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < eulerFunction q := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hlog := Real.hasProd_of_hasSum_log
    (fun n : ℕ ↦ sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n)))
    (summable_log_one_sub_pow hq0 hq1).hasSum
  rw [(hasProd_eulerFunction hnorm).unique hlog]
  exact Real.exp_pos _

/-- Partial products bound the Euler function from above on `[0, 1)`. -/
theorem eulerFunction_le_finset_prod {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    eulerFunction q ≤ ∏ k ∈ Finset.range n, (1 - q ^ (k + 1)) :=
  eulerFunction_le_finset_prod_general hq0 hq1 (Finset.range n)

/-- Two-sided finite product lower bound `ϕ(q)² ≤ ∏_{t ≠ k} (1 - q^{|t - k|})` (Eq. (43)). -/
theorem eulerFunction_sq_le_prod_sub_abs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ)
    (k : Fin (N + 1)) :
    (eulerFunction q) ^ 2 ≤
      ∏ t ∈ Finset.univ.filter (fun t : Fin (N + 1) ↦ t ≠ k),
        (1 - q ^ (Nat.dist t.1 k.1)) := by
  have hk := k.isLt
  let sLt : Finset (Fin (N + 1)) := Finset.univ.filter fun t : Fin (N + 1) ↦ t.1 < k.1
  let sGt : Finset (Fin (N + 1)) := Finset.univ.filter fun t : Fin (N + 1) ↦ k.1 < t.1
  have hdisj : Disjoint sLt sGt := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    simp only [sLt, sGt, Finset.mem_filter] at h1 h2; omega
  have hunion : Finset.univ.filter (fun t : Fin (N + 1) ↦ t ≠ k) = sLt ∪ sGt := by
    ext t; simp only [sLt, sGt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff]; omega
  have hleft : eulerFunction q ≤ ∏ t ∈ sLt, (1 - q ^ (Nat.dist t.1 k.1)) := by
    refine (eulerFunction_le_finset_prod hq0 hq1 k.1).trans_eq ?_
    refine (Finset.prod_nbij (fun t : Fin (N + 1) ↦ k.1 - t.1 - 1)
      (fun t ht ↦ by
        simp only [sLt, Finset.mem_filter] at ht
        simp only [Finset.mem_range]; omega)
      (fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have ha_lt := a.isLt; have hb_lt := b.isLt
        dsimp only at hab
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨⟨k.1 - j - 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · dsimp only; omega)
      (fun t ht ↦ by
        simp only [sLt, Finset.mem_filter] at ht
        congr 2; rw [Nat.dist]; omega)).symm
  have hright : eulerFunction q ≤ ∏ t ∈ sGt, (1 - q ^ (Nat.dist t.1 k.1)) := by
    refine (eulerFunction_le_finset_prod hq0 hq1 (N - k.1)).trans_eq ?_
    refine (Finset.prod_nbij (fun t : Fin (N + 1) ↦ t.1 - k.1 - 1)
      (fun t ht ↦ by
        simp only [sGt, Finset.mem_filter] at ht
        have ht_lt := t.isLt
        simp only [Finset.mem_range]; omega)
      (fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have ha_lt := a.isLt; have hb_lt := b.isLt
        dsimp only at hab
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨⟨k.1 + j + 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · dsimp only; omega)
      (fun t ht ↦ by
        simp only [sGt, Finset.mem_filter] at ht
        congr 2; rw [Nat.dist]; omega)).symm
  rw [hunion, Finset.prod_union hdisj, sq]
  exact mul_le_mul hleft hright (eulerFunction_pos hq0 hq1).le
    (Finset.prod_nonneg fun t _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le))

/-! ### Section 2: Upper Bound on Orthonormal Coordinates `η_N` (Eq. (43)) -/

/-- Peak exponent index `k₀ = μ / (2 σ²) + 1 / 4` in Eq. (43). -/
def etaPeakIndex (μ σ : ℝ) : ℝ := μ / (2 * σ ^ 2) + 1 / 4

/-- Definitional unfolding for `etaPeakIndex`. -/
theorem etaPeakIndex_def (μ σ : ℝ) : etaPeakIndex μ σ = μ / (2 * σ ^ 2) + 1 / 4 := (rfl)

/-- Constant prefactor `A = exp(σ² k₀ ((μ/σ² + 1/2) - k₀)) / ϕ(exp(-σ²))²` in Eq. (43). -/
def etaBoundConst (μ σ : ℝ) : ℝ :=
  let k₀ := etaPeakIndex μ σ
  Real.exp (σ ^ 2 * k₀ * ((μ / σ ^ 2 + 1 / 2) - k₀)) /
    (eulerFunction (Real.exp (-(σ ^ 2)))) ^ 2

/-- Definitional unfolding for `etaBoundConst`. -/
theorem etaBoundConst_def (μ σ : ℝ) :
    etaBoundConst μ σ =
      let k₀ := etaPeakIndex μ σ
      Real.exp (σ ^ 2 * k₀ * ((μ / σ ^ 2 + 1 / 2) - k₀)) /
        (eulerFunction (Real.exp (-(σ ^ 2)))) ^ 2 := (rfl)

attribute [local irreducible] etaBoundConst

/-- Positivity of `etaBoundConst μ σ` whenever `σ ≠ 0`. -/
theorem etaBoundConst_pos (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : 0 < etaBoundConst μ σ := by
  rw [etaBoundConst_def]
  exact div_pos (Real.exp_pos _)
    (sq_pos_of_pos (eulerFunction_pos (exp_neg_sq_pos σ).le (exp_neg_sq_lt_one hσ)))

private lemma abs_hankelOrthoVec_logNormal_le (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (N : ℕ)
    (k : Fin (N + 1)) :
    |hankelOrthoVec (logNormalInvMoment μ σ) N k| ≤
      etaBoundConst μ σ * Real.exp (-(σ ^ 2) * (N : ℝ) / 2) := by
  let q : ℝ := Real.exp (-(σ ^ 2))
  have hq0 : 0 ≤ q := (exp_neg_sq_pos σ).le
  have hq1 : q < 1 := exp_neg_sq_lt_one hσ
  have hphi_sq : 0 < (eulerFunction q) ^ 2 := sq_pos_of_pos (eulerFunction_pos hq0 hq1)
  have hterm_nn : ∀ t ∈ Finset.range N,
      0 ≤ 1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (N : ℝ)) := fun t ht ↦ by
    have hlt := Finset.mem_range.mp ht
    have hnonpos : (t : ℝ) - (N : ℝ) ≤ 0 := by exact_mod_cast (by omega : (t : ℤ) - N ≤ 0)
    exact sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_exp (sq_nonneg σ)) hnonpos)
  have hterm_le1 : ∀ t ∈ Finset.range N,
      1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (N : ℝ)) ≤ 1 := fun t _ ↦
    sub_le_self 1 (Real.rpow_nonneg (Real.exp_pos _).le _)
  have hprod_le :
      ∏ t ∈ Finset.range N, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (N : ℝ))) ≤ 1 :=
    Finset.prod_le_one₀ hterm_nn hterm_le1
  have hsqrt_le :
      Real.sqrt (∏ t ∈ Finset.range N, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (N : ℝ)))) ≤ 1 :=
    (Real.sqrt_le_sqrt hprod_le).trans_eq Real.sqrt_one
  have hden_eq :
      ∏ t ∈ (Finset.range (N + 1)).erase (k : ℕ),
        (1 - Real.exp (σ ^ 2) ^ (-|(t : ℝ) - (k : ℝ)|)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin (N + 1) ↦ t ≠ k),
        (1 - q ^ (Nat.dist t.1 k.1)) := by
    refine (Finset.prod_nbij (fun t : Fin (N + 1) ↦ t.1)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_erase.mpr ⟨Fin.val_ne_of_ne ht, Finset.mem_range.mpr t.2⟩)
      (fun _ _ _ _ hab ↦ Fin.ext hab)
      (fun t ht ↦ by
        rcases Finset.mem_erase.mp ht with ⟨hne, hlt⟩
        exact ⟨⟨t, Finset.mem_range.mp hlt⟩,
          by
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, fun h ↦ hne (congrArg Fin.val h)⟩,
          rfl⟩)
      (fun t _ ↦ by
        have hdist : |(t.1 : ℝ) - (k.1 : ℝ)| = (Nat.dist t.1 k.1 : ℝ) := by
          rw [Nat.dist]
          rcases le_total t.1 k.1 with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),
              Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, neg_sub]
          · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
              Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
        dsimp only [q]
        rw [hdist, Real.rpow_neg (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos (σ ^ 2)),
          Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 2; ring)).symm
  have hden_ge : (eulerFunction q) ^ 2 ≤
      ∏ t ∈ (Finset.range (N + 1)).erase (k : ℕ),
        (1 - Real.exp (σ ^ 2) ^ (-|(t : ℝ) - (k : ℝ)|)) := by
    rw [hden_eq]; exact eulerFunction_sq_le_prod_sub_abs hq0 hq1 N k
  rw [hankelOrthoVec_logNormalInvMoment_apply μ hσ N k, abs_div, abs_mul, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _),
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (hphi_sq.trans_le hden_ge),
    logNormal_ortho_exp_factor μ hσ N k.1]
  refine (div_le_div_of_nonneg_left (by positivity) hphi_sq hden_ge).trans ?_
  rw [etaBoundConst_def]; dsimp only
  have hexp_le := Real.exp_le_exp.mpr (quad_peak_le μ hσ (k.1 : ℝ))
  have hnum1 : Real.exp (-(σ ^ 2) * (N : ℝ) / 2) *
      Real.exp (σ ^ 2 * (k.1 : ℝ) * ((μ / σ ^ 2 + 1 / 2) - (k.1 : ℝ))) *
      Real.sqrt (∏ t ∈ Finset.range N, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (N : ℝ)))) ≤
      Real.exp (-(σ ^ 2) * (N : ℝ) / 2) *
        Real.exp (σ ^ 2 * etaPeakIndex μ σ * ((μ / σ ^ 2 + 1 / 2) - etaPeakIndex μ σ)) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le) hsqrt_le
      (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hnum : Real.exp (-(σ ^ 2) * (N : ℝ) / 2) *
      Real.exp (σ ^ 2 * (k.1 : ℝ) * ((μ / σ ^ 2 + 1 / 2) - (k.1 : ℝ))) *
      Real.sqrt (∏ t ∈ Finset.range N, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (N : ℝ)))) ≤
      Real.exp (σ ^ 2 * etaPeakIndex μ σ * ((μ / σ ^ 2 + 1 / 2) - etaPeakIndex μ σ)) *
        Real.exp (-(σ ^ 2) * (N : ℝ) / 2) :=
    hnum1.trans_eq (by ring)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum hphi_sq.le

/-- **Eq. (43) coordinate upper bound**: `|η_N| ≤ A (N + 1) exp(-σ² N / 2)` for any sequence `α`
with `|α_k| ≤ 1`. -/
theorem abs_orthoCoord_logNormal_le (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, |α k| ≤ 1) (N : ℕ) :
    |orthoCoord (logNormalInvMoment μ σ) α N| ≤
      etaBoundConst μ σ * ((N : ℝ) + 1) * Real.exp (-(σ ^ 2) * (N : ℝ) / 2) := by
  rw [orthoCoord_def, dotProduct]
  calc |∑ k : Fin (N + 1), hankelOrthoVec (logNormalInvMoment μ σ) N k * α k|
    _ ≤ ∑ k : Fin (N + 1), |hankelOrthoVec (logNormalInvMoment μ σ) N k * α k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (N + 1), etaBoundConst μ σ * Real.exp (-(σ ^ 2) * (N : ℝ) / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        calc |hankelOrthoVec (logNormalInvMoment μ σ) N k| * |α k|
          _ ≤ |hankelOrthoVec (logNormalInvMoment μ σ) N k| * 1 :=
              mul_le_mul_of_nonneg_left (hα k.1) (abs_nonneg _)
          _ ≤ etaBoundConst μ σ * Real.exp (-(σ ^ 2) * (N : ℝ) / 2) := by
              simpa using abs_hankelOrthoVec_logNormal_le μ hσ N k
    _ = etaBoundConst μ σ * ((N : ℝ) + 1) * Real.exp (-(σ ^ 2) * (N : ℝ) / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        ring

/-- Specialization of Eq. (43) to the shifted-SNR product inverse moments `invMoment m Ω lam K`. -/
theorem abs_orthoCoord_invMoment_le {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (N : ℕ) :
    |orthoCoord (logNormalInvMoment μ σ) (invMoment m Ω lam K) N| ≤
      etaBoundConst μ σ * ((N : ℝ) + 1) * Real.exp (-(σ ^ 2) * (N : ℝ) / 2) :=
  abs_orthoCoord_logNormal_le μ hσ
    (fun k ↦ by
      rw [abs_of_nonneg (invMoment_nonneg m Ω lam K k)]
      exact invMoment_le_one hm hΩ hlam K k) N

/-- Decay `η_N → 0` as `N → ∞` for any bounded sequence `|α_k| ≤ 1` when `σ ≠ 0`. -/
theorem tendsto_orthoCoord_logNormal_zero (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, |α k| ≤ 1) :
    Tendsto (orthoCoord (logNormalInvMoment μ σ) α) atTop (𝓝 0) := by
  let r : ℝ := Real.exp (-(σ ^ 2 / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos (sq_pos_of_ne_zero hσ)))
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * r ^ N) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have h2 : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hbound : Tendsto (fun N : ℕ ↦
      etaBoundConst μ σ * ((N : ℝ) + 1) * Real.exp (-(σ ^ 2) * (N : ℝ) / 2)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ etaBoundConst μ σ * ((N : ℝ) + 1) * Real.exp (-(σ ^ 2) * (N : ℝ) / 2)) =
        fun N : ℕ ↦ etaBoundConst μ σ * ((N : ℝ) * r ^ N + r ^ N) := by
      ext N
      have hexp : Real.exp (-(σ ^ 2) * (N : ℝ) / 2) = r ^ N := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp]; ring
    rw [heq, ← mul_zero (etaBoundConst μ σ), ← add_zero (0 : ℝ)]
    exact (h1.add h2).const_mul (etaBoundConst μ σ)
  exact squeeze_zero_norm (fun N ↦ by
    rw [Real.norm_eq_abs]; exact abs_orthoCoord_logNormal_le μ hσ hα N) hbound

/-! ### Section 3: NMSE and Orthogonal-Series Parseval Identity (Eqs. (44)–(45)) -/

/-- Square-summability of the orthonormal coordinates `η_l` when `σ ≠ 0` and `|α_k| ≤ 1`. -/
theorem summable_sq_orthoCoord_logNormal (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, |α k| ≤ 1) :
    Summable fun l : ℕ ↦ (orthoCoord (logNormalInvMoment μ σ) α l) ^ 2 := by
  let q : ℝ := Real.exp (-(σ ^ 2))
  have hq0 : 0 ≤ q := (exp_neg_sq_pos σ).le
  have hq1 : q < 1 := exp_neg_sq_lt_one hσ
  have hmaj : Summable fun l : ℕ ↦
      (etaBoundConst μ σ) ^ 2 * (((l : ℝ) + 1) ^ 2 * q ^ (l + 1) * q⁻¹) :=
    ((summable_sq_mul_geom_succ hq0 hq1).mul_right q⁻¹).mul_left ((etaBoundConst μ σ) ^ 2)
  refine hmaj.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun l ↦ ?_
  have habs := abs_orthoCoord_logNormal_le μ hσ hα l
  have hsq : (orthoCoord (logNormalInvMoment μ σ) α l) ^ 2 ≤
      (etaBoundConst μ σ * ((l : ℝ) + 1) * Real.exp (-(σ ^ 2) * (l : ℝ) / 2)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine hsq.trans_eq ?_
  have hexp : (Real.exp (-(σ ^ 2) * (l : ℝ) / 2)) ^ 2 = q ^ (l + 1) * q⁻¹ := by
    dsimp only [q]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [mul_pow, mul_pow, hexp]; ring

/-- Degree-`l` orthonormal polynomial element in `L²(logNormalMeasure μ σ²)`. -/
def logNormalOrthoLp (μ σ : ℝ) (l : ℕ) :
    Lp ℝ 2 (logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) :=
  hankelOrthoLp (g := fun x : ℝ ↦ x⁻¹) (logNormalInvMoment μ σ) l
    (fun i ↦ memLp_inv_pow_logNormal μ σ i.1)

/-- Definitional unfolding for `logNormalOrthoLp`. -/
theorem logNormalOrthoLp_def (μ σ : ℝ) (l : ℕ) :
    logNormalOrthoLp μ σ l = hankelOrthoLp (g := fun x : ℝ ↦ x⁻¹) (logNormalInvMoment μ σ) l
      (fun i ↦ memLp_inv_pow_logNormal μ σ i.1) := (rfl)

/-- Orthonormality of `logNormalOrthoLp μ σ` in `L²(logNormalMeasure μ σ²)` for `σ ≠ 0`. -/
theorem orthonormal_logNormalOrthoLp (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Orthonormal ℝ (logNormalOrthoLp μ σ) := by
  rw [orthonormal_iff_ite]
  intro l k
  let N : ℕ := max l k
  let hmem : ∀ i : Fin (N + 1),
      MemLp (fun x : ℝ ↦ x⁻¹ ^ (i : ℕ)) 2 (logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) :=
    fun i ↦ memLp_inv_pow_logNormal μ σ i.1
  have hpos : (hankelMatrix
      (fun n ↦ ∫ x : ℝ, x⁻¹ ^ n ∂(logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))) (N +
        1)).PosDef := by
    rw [show (fun n ↦ ∫ x : ℝ, x⁻¹ ^ n ∂(logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))) =
      logNormalInvMoment μ σ from funext (integral_inv_pow_logNormalMeasure_sq μ σ)]
    exact posDef_hankelMatrix_logNormalInvMoment μ hσ (N + 1)
  have horth := orthonormal_iff_ite.mp
    (MeasureTheory.orthonormal_hankelOrthoFun hmem hpos)
    ⟨l, Nat.lt_succ_of_le (le_max_left l k)⟩ ⟨k, Nat.lt_succ_of_le (le_max_right l k)⟩
  simp only [Fin.ext_iff] at horth
  simpa only [logNormalOrthoLp_def, integral_inv_pow_logNormalMeasure_sq] using horth

/-- Tail normalized mean square error `∑_{l = N + 1}^∞ η_l²` (Eq. (45)). -/
def tailNMSE (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑' l : ℕ, (orthoCoord (logNormalInvMoment μ σ) α (N + 1 + l)) ^ 2

/-- Definitional unfolding for `tailNMSE`. -/
theorem tailNMSE_def (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) :
    tailNMSE μ σ α N = ∑' l : ℕ, (orthoCoord (logNormalInvMoment μ σ) α (N + 1 + l)) ^ 2 := (rfl)

attribute [local irreducible] tailNMSE

private lemma summable_orthonormal_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : ℕ → E} (hp : Orthonormal ℝ p) {c : ℕ → ℝ}
    (hc : Summable fun l : ℕ ↦ c l ^ 2) : Summable fun l : ℕ ↦ c l • p l := by
  have hV := hp.orthogonalFamily
  change Summable fun l : ℕ ↦ @LinearIsometry.toSpanSingleton ℝ E _ _ _ (p l) (hp.1 l) (c l)
  rw [hV.summable_iff_norm_sq_summable]
  simpa [LinearIsometry.norm_map, Real.norm_eq_abs, sq_abs] using hc

private lemma norm_sq_sum_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ → E} (hp : Orthonormal ℝ p) (c : ℕ → ℝ) (s : Finset ℕ) :
    ‖∑ l ∈ s, c l • p l‖ ^ 2 = ∑ l ∈ s, c l ^ 2 := by
  have hns := hp.orthogonalFamily.norm_sum c s
  simpa [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs] using hns

private lemma norm_sq_tsum_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {q : ℕ → E} (hq : Orthonormal ℝ q) {a : ℕ → ℝ}
    (ha : Summable fun l : ℕ ↦ a l ^ 2) :
    ‖∑' l : ℕ, a l • q l‖ ^ 2 = ∑' l : ℕ, a l ^ 2 := by
  have hsum := summable_orthonormal_smul hq ha
  have ht1 : Tendsto (fun m : ℕ ↦ ‖∑ l ∈ Finset.range m, a l • q l‖ ^ 2) atTop
      (𝓝 (‖∑' l : ℕ, a l • q l‖ ^ 2)) :=
    hsum.hasSum.tendsto_sum_nat.norm.pow 2
  have ht2 : Tendsto (fun m : ℕ ↦ ∑ l ∈ Finset.range m, a l ^ 2) atTop
      (𝓝 (∑' l : ℕ, a l ^ 2)) :=
    ha.hasSum.tendsto_sum_nat
  have heq : (fun m : ℕ ↦ ‖∑ l ∈ Finset.range m, a l • q l‖ ^ 2) =
      fun m : ℕ ↦ ∑ l ∈ Finset.range m, a l ^ 2 :=
    funext fun m ↦ norm_sq_sum_of_orthonormal hq a (Finset.range m)
  exact tendsto_nhds_unique (heq ▸ ht1) ht2

private lemma orthonormal_series_parseval_tail {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : ℕ → E} (hp : Orthonormal ℝ p) {c : ℕ → ℝ}
    (hc : Summable fun l : ℕ ↦ c l ^ 2) (N : ℕ) :
    Summable (fun l : ℕ ↦ c l • p l) ∧
      ‖(∑' l : ℕ, c l • p l) - ∑ l ∈ Finset.range (N + 1), c l • p l‖ ^ 2 =
        ∑' l : ℕ, (c (N + 1 + l)) ^ 2 := by
  have hsum := summable_orthonormal_smul hp hc
  refine ⟨hsum, ?_⟩
  have htsum_shift : ∑' i : ℕ, c (i + (N + 1)) • p (i + (N + 1)) =
      ∑' l : ℕ, c (N + 1 + l) • p (N + 1 + l) :=
    tsum_congr fun l ↦ by rw [Nat.add_comm l (N + 1)]
  have hsplit : (∑' l : ℕ, c l • p l) =
      (∑' l : ℕ, c (N + 1 + l) • p (N + 1 + l)) + ∑ l ∈ Finset.range (N + 1), c l • p l := by
    rw [← htsum_shift, ← hsum.sum_add_tsum_nat_add (N + 1)]
    exact add_comm _ _
  have htail_eq : (∑' l : ℕ, c l • p l) - ∑ l ∈ Finset.range (N + 1), c l • p l =
      ∑' l : ℕ, c (N + 1 + l) • p (N + 1 + l) :=
    sub_eq_of_eq_add hsplit
  have hp_shift : Orthonormal ℝ (fun l : ℕ ↦ p (N + 1 + l)) :=
    hp.comp (fun l : ℕ ↦ N + 1 + l) fun _ _ h ↦ Nat.add_left_cancel h
  have hc_shift : Summable fun l : ℕ ↦ (c (N + 1 + l)) ^ 2 :=
    ((summable_nat_add_iff (N + 1)).mpr hc).congr fun l ↦ by rw [Nat.add_comm l (N + 1)]
  have hnorm_sq : ‖(∑' l : ℕ, c l • p l) - ∑ l ∈ Finset.range (N + 1), c l • p l‖ ^ 2 =
      ‖∑' l : ℕ, c (N + 1 + l) • p (N + 1 + l)‖ ^ 2 :=
    congrArg (fun x : E ↦ ‖x‖ ^ 2) htail_eq
  exact hnorm_sq.trans (norm_sq_tsum_of_orthonormal hp_shift hc_shift)

attribute [local irreducible] logNormalOrthoLp

/-- **Eqs. (44)–(45) `L²` Parseval tail identity**: for any square-summable coefficient sequence
`c`, the orthogonal series `∑' l, c l • logNormalOrthoLp μ σ l` converges in `L²(F_b)` and its
degree-`N` truncation squared error equals `∑' l, (c (N + 1 + l)) ^ 2`. -/
theorem l2_orthoSeries_parseval (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {c : ℕ → ℝ}
    (hc : Summable fun l : ℕ ↦ c l ^ 2) (N : ℕ) :
    Summable (fun l : ℕ ↦ c l • logNormalOrthoLp μ σ l) ∧
      ‖(∑' l : ℕ, c l • logNormalOrthoLp μ σ l) -
          ∑ l ∈ Finset.range (N + 1), c l • logNormalOrthoLp μ σ l‖ ^ 2 =
        ∑' l : ℕ, (c (N + 1 + l)) ^ 2 :=
  orthonormal_series_parseval_tail (orthonormal_logNormalOrthoLp μ hσ) hc N

/-- Squared `L²(F_b)` truncation error for any element `g = ∑' l, c l • logNormalOrthoLp μ σ l`. -/
theorem l2_dist_sq_eq_tailNMSE_of_mem_span (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {c : ℕ → ℝ}
    (hc : Summable fun l : ℕ ↦ c l ^ 2)
    {g : Lp ℝ 2 (logNormalMeasure μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))}
    (hg : g = ∑' l : ℕ, c l • logNormalOrthoLp μ σ l) (N : ℕ) :
    ‖g - ∑ l ∈ Finset.range (N + 1), c l • logNormalOrthoLp μ σ l‖ ^ 2 =
      ∑' l : ℕ, (c (N + 1 + l)) ^ 2 := by
  rw [hg]; exact (l2_orthoSeries_parseval μ hσ hc N).2

/-! ### Section 4: Geometric-Series Tail Bound and Repaired Constant `B` (Eq. (46)) -/

/-- Shifted geometric series `∑_{l = 0}^∞ q^{l + 1} = q / (1 - q)` for `0 ≤ q < 1`. -/
theorem tsum_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' l : ℕ, q ^ (l + 1) = q / (1 - q) := by
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Linearly weighted geometric series `∑_{l = 0}^∞ (l + 1) q^{l + 1} = q / (1 - q)²`. -/
theorem tsum_mul_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1) = q / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hs := summable_mul_geom_succ hq0 hq1
  have hsplit := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add, one_mul, pow_one, Nat.cast_add, Nat.cast_one] at hsplit
  have hsub : (1 - q) * ∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1) = q / (1 - q) := by
    calc (1 - q) * ∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1)
      _ = (∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1)) -
            ∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 2) := by
          rw [sub_mul, one_mul, ← tsum_mul_left]
          congr 1; refine tsum_congr fun l ↦ ?_; rw [pow_succ']; ring
      _ = (q + ∑' l : ℕ, ((l : ℝ) + 1 + 1) * q ^ (l + 2)) -
            ∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 2) := by rw [hsplit]
      _ = q + ∑' l : ℕ, q ^ (l + 2) := by
          rw [add_sub_assoc]
          congr 1
          have hs1 : Summable fun l : ℕ ↦ ((l : ℝ) + 1 + 1) * q ^ (l + 2) :=
            ((summable_nat_add_iff 1).mpr hs).congr fun l ↦ by push_cast; ring
          have hs2 : Summable fun l : ℕ ↦ ((l : ℝ) + 1) * q ^ (l + 2) :=
            (hs.mul_left q).congr fun l ↦ by rw [pow_succ']; ring
          rw [← hs1.tsum_sub hs2]
          refine tsum_congr fun l ↦ by ring
      _ = q + q * ∑' l : ℕ, q ^ (l + 1) := by
          rw [← tsum_mul_left]; congr 1; refine tsum_congr fun l ↦ by rw [pow_succ']
      _ = q + q * (q / (1 - q)) := by rw [tsum_geom_succ hq0 hq1]
      _ = q / (1 - q) := by field_simp [h1q.ne']; ring
  refine (eq_div_iff (pow_ne_zero 2 h1q.ne')).mpr ?_
  calc (∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1)) * (1 - q) ^ 2
    _ = ((1 - q) * ∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1)) * (1 - q) := by ring
    _ = (q / (1 - q)) * (1 - q) := by rw [hsub]
    _ = q := div_mul_cancel₀ q h1q.ne'

/-- Quadratically weighted geometric series
`∑_{l = 0}^∞ (l + 1)² q^{l + 1} = (q² + q) / (1 - q)³`. -/
theorem tsum_sq_mul_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 1) = (q ^ 2 + q) / (1 - q) ^ 3 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hs := summable_sq_mul_geom_succ hq0 hq1
  have hsplit := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add, one_pow, one_mul, pow_one, Nat.cast_add,
    Nat.cast_one] at hsplit
  have hsub : (1 - q) * ∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 1) = (q ^ 2 + q) / (1 - q) ^ 2 := by
    calc (1 - q) * ∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 1)
      _ = (∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 1)) -
            ∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 2) := by
          rw [sub_mul, one_mul, ← tsum_mul_left]
          congr 1; refine tsum_congr fun l ↦ ?_; rw [pow_succ']; ring
      _ = (q + ∑' l : ℕ, ((l : ℝ) + 1 + 1) ^ 2 * q ^ (l + 2)) -
            ∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 2) := by rw [hsplit]
      _ = q + ∑' l : ℕ, (2 * ((l : ℝ) + 1) + 1) * q ^ (l + 2) := by
          rw [add_sub_assoc]
          congr 1
          have hs1 : Summable fun l : ℕ ↦ ((l : ℝ) + 1 + 1) ^ 2 * q ^ (l + 2) :=
            ((summable_nat_add_iff 1).mpr hs).congr fun l ↦ by push_cast; ring
          have hs2 : Summable fun l : ℕ ↦ ((l : ℝ) + 1) ^ 2 * q ^ (l + 2) :=
            (hs.mul_left q).congr fun l ↦ by rw [pow_succ']; ring
          rw [← hs1.tsum_sub hs2]
          refine tsum_congr fun l ↦ by ring
      _ = q + q * (2 * ∑' l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1) + ∑' l : ℕ, q ^ (l + 1)) := by
          have hm1 := (summable_mul_geom_succ hq0 hq1).mul_left 2
          have hm2 := summable_geom_succ hq0 hq1
          rw [← tsum_mul_left, ← hm1.tsum_add hm2, ← tsum_mul_left]
          congr 1; refine tsum_congr fun l ↦ by rw [pow_succ']; ring
      _ = q + q * (2 * (q / (1 - q) ^ 2) + q / (1 - q)) := by
          rw [tsum_mul_geom_succ hq0 hq1, tsum_geom_succ hq0 hq1]
      _ = (q ^ 2 + q) / (1 - q) ^ 2 := by field_simp [h1q.ne']; ring
  refine (eq_div_iff (pow_ne_zero 3 h1q.ne')).mpr ?_
  calc (∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 1)) * (1 - q) ^ 3
    _ = ((1 - q) * ∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * q ^ (l + 1)) * (1 - q) ^ 2 := by ring
    _ = ((q ^ 2 + q) / (1 - q) ^ 2) * (1 - q) ^ 2 := by rw [hsub]
    _ = q ^ 2 + q := div_mul_cancel₀ _ (pow_ne_zero 2 h1q.ne')

/-- Shifted quadratic geometric series identity in Eq. (46). -/
theorem tsum_shift_sq_mul_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑' l : ℕ, ((l : ℝ) + 1 + (N : ℝ) + 1) ^ 2 * q ^ (l + 1) =
      (q ^ 2 + q) / (1 - q) ^ 3 + ((N : ℝ) + 1) ^ 2 * (q / (1 - q)) +
        2 * ((N : ℝ) + 1) * (q / (1 - q) ^ 2) := by
  have hs2 := summable_sq_mul_geom_succ hq0 hq1
  have hs0 := (summable_geom_succ hq0 hq1).mul_left (((N : ℝ) + 1) ^ 2)
  have hs1 := (summable_mul_geom_succ hq0 hq1).mul_left (2 * ((N : ℝ) + 1))
  have hexp : (fun l : ℕ ↦ ((l : ℝ) + 1 + (N : ℝ) + 1) ^ 2 * q ^ (l + 1)) =
      fun l : ℕ ↦ ((l : ℝ) + 1) ^ 2 * q ^ (l + 1) +
        ((N : ℝ) + 1) ^ 2 * q ^ (l + 1) + 2 * ((N : ℝ) + 1) * (((l : ℝ) + 1) * q ^ (l + 1)) := by
    ext l; ring
  rw [hexp, (hs2.add hs0).tsum_add hs1, hs2.tsum_add hs0, tsum_mul_left, tsum_mul_left,
    tsum_sq_mul_geom_succ hq0 hq1, tsum_geom_succ hq0 hq1, tsum_mul_geom_succ hq0 hq1]

/-- Repaired NMSE bound prefactor `B` from Eq. (46) (`TVT_round2.tex:479-482`). -/
def nmseBoundConst (μ σ : ℝ) : ℝ :=
  let q := Real.exp (-(σ ^ 2))
  (etaBoundConst μ σ) ^ 2 * (q / (1 - q)) *
    ((1 + q) / (1 - q) ^ 2 + 2 / (1 - q) + 1)

/-- Definitional unfolding for `nmseBoundConst`. -/
theorem nmseBoundConst_def (μ σ : ℝ) :
    nmseBoundConst μ σ =
      (etaBoundConst μ σ) ^ 2 * (Real.exp (-(σ ^ 2)) / (1 - Real.exp (-(σ ^ 2)))) *
        ((1 + Real.exp (-(σ ^ 2))) / (1 - Real.exp (-(σ ^ 2))) ^ 2 +
          2 / (1 - Real.exp (-(σ ^ 2))) + 1) := (rfl)

/-- Literal inline formula for `B` in `TVT_round2.tex:484` (containing the `2 q / (1 - q)` typo). -/
def nmseBoundConstPaper (μ σ : ℝ) : ℝ :=
  let q := Real.exp (-(σ ^ 2))
  (etaBoundConst μ σ) ^ 2 * (q / (1 - q)) *
    ((1 + q) / (1 - q) ^ 2 + 2 * q / (1 - q) + 1)

/-- Definitional unfolding for `nmseBoundConstPaper`. -/
theorem nmseBoundConstPaper_def (μ σ : ℝ) :
    nmseBoundConstPaper μ σ =
      let q := Real.exp (-(σ ^ 2))
      (etaBoundConst μ σ) ^ 2 * (q / (1 - q)) *
        ((1 + q) / (1 - q) ^ 2 + 2 * q / (1 - q) + 1) := (rfl)

/-- Positivity of `nmseBoundConst μ σ` whenever `σ ≠ 0`. -/
theorem nmseBoundConst_pos (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : 0 < nmseBoundConst μ σ := by
  rw [nmseBoundConst_def]
  have hA := etaBoundConst_pos μ hσ
  have hq0 := exp_neg_sq_pos σ
  have h1q := one_sub_exp_neg_sq_pos hσ
  positivity

attribute [local irreducible] nmseBoundConst

private lemma orthoCoord_shift_sq_le (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, |α k| ≤ 1) (N l : ℕ) :
    (orthoCoord (logNormalInvMoment μ σ) α (N + 1 + l)) ^ 2 ≤
      ((etaBoundConst μ σ) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ))) *
        (((l : ℝ) + 1 + (N : ℝ) + 1) ^ 2 * (Real.exp (-(σ ^ 2))) ^ (l + 1)) := by
  have habs := abs_orthoCoord_logNormal_le μ hσ hα (N + 1 + l)
  have hsq : (orthoCoord (logNormalInvMoment μ σ) α (N + 1 + l)) ^ 2 ≤
      (etaBoundConst μ σ * (((N + 1 + l : ℕ) : ℝ) + 1) *
        Real.exp (-(σ ^ 2) * ((N + 1 + l : ℕ) : ℝ) / 2)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine hsq.trans_eq ?_
  have hexp : (Real.exp (-(σ ^ 2) * ((N + 1 + l : ℕ) : ℝ) / 2)) ^ 2 =
      Real.exp (-(σ ^ 2) * (N : ℝ)) * (Real.exp (-(σ ^ 2))) ^ (l + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hcast : (((N + 1 + l : ℕ) : ℝ) + 1) = (l : ℝ) + 1 + (N : ℝ) + 1 := by
    push_cast; ring
  rw [hcast, mul_pow, mul_pow, hexp]
  ring

private lemma tsum_sq_shift_le_nmseBound {A q E : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hE : 0 ≤ E)
    (N : ℕ) {f : ℕ → ℝ} (hf_sum : Summable f)
    (hf_le : ∀ l : ℕ, f l ≤ (A ^ 2 * E) * (((l : ℝ) + 1 + (N : ℝ) + 1) ^ 2 * q ^ (l + 1))) :
    ∑' l : ℕ, f l ≤
      A ^ 2 * (q / (1 - q)) * ((1 + q) / (1 - q) ^ 2 + 2 / (1 - q) + 1) *
        ((N : ℝ) + 1) ^ 2 * E := by
  have hC : 0 ≤ A ^ 2 * E := mul_nonneg (sq_nonneg A) hE
  have hs_maj : Summable fun l : ℕ ↦
      (A ^ 2 * E) * (((l : ℝ) + 1 + (N : ℝ) + 1) ^ 2 * q ^ (l + 1)) := by
    have h1 := summable_sq_mul_geom_succ hq0 hq1
    have h2 := (summable_geom_succ hq0 hq1).mul_left (((N : ℝ) + 1) ^ 2)
    have h3 := (summable_mul_geom_succ hq0 hq1).mul_left (2 * ((N : ℝ) + 1))
    exact (((h1.add h2).add h3).congr fun l ↦ by ring).mul_left (A ^ 2 * E)
  calc ∑' l : ℕ, f l
    _ ≤ ∑' l : ℕ, (A ^ 2 * E) * (((l : ℝ) + 1 + (N : ℝ) + 1) ^ 2 * q ^ (l + 1)) :=
        hf_sum.tsum_le_tsum hf_le hs_maj
    _ = (A ^ 2 * E) * ((q ^ 2 + q) / (1 - q) ^ 3 + ((N : ℝ) + 1) ^ 2 * (q / (1 - q)) +
          2 * ((N : ℝ) + 1) * (q / (1 - q) ^ 2)) := by
        rw [tsum_mul_left, tsum_shift_sq_mul_geom_succ hq0 hq1 N]
    _ ≤ (A ^ 2 * E) * (((N : ℝ) + 1) ^ 2 * (q / (1 - q)) *
          ((1 + q) / (1 - q) ^ 2 + 2 / (1 - q) + 1)) :=
        mul_le_mul_of_nonneg_left (nmse_geom_bracket_le hq0 hq1 N) hC
    _ = A ^ 2 * (q / (1 - q)) * ((1 + q) / (1 - q) ^ 2 + 2 / (1 - q) + 1) *
          ((N : ℝ) + 1) ^ 2 * E := by ring

/-- **Eq. (46) NMSE tail upper bound**: `tailNMSE μ σ α N ≤ B (N + 1)² exp(-σ² N)`. -/
theorem tailNMSE_le_nmseBound (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, |α k| ≤ 1) (N : ℕ) :
    tailNMSE μ σ α N ≤
      nmseBoundConst μ σ * ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) := by
  have hs_lhs : Summable fun l : ℕ ↦ (orthoCoord (logNormalInvMoment μ σ) α (N + 1 + l)) ^ 2 :=
    ((summable_nat_add_iff (N + 1)).mpr (summable_sq_orthoCoord_logNormal μ hσ hα)).congr
      fun l ↦ by rw [Nat.add_comm l (N + 1)]
  have hres := tsum_sq_shift_le_nmseBound
    (A := etaBoundConst μ σ) (q := Real.exp (-(σ ^ 2))) (E := Real.exp (-(σ ^ 2) * (N : ℝ)))
    (f := fun l : ℕ ↦ (orthoCoord (logNormalInvMoment μ σ) α (N + 1 + l)) ^ 2)
    (exp_neg_sq_pos σ).le (exp_neg_sq_lt_one hσ) (Real.exp_pos _).le N
    hs_lhs (orthoCoord_shift_sq_le μ hσ hα N)
  have hrhs : (etaBoundConst μ σ) ^ 2 * (Real.exp (-(σ ^ 2)) / (1 - Real.exp (-(σ ^ 2)))) *
      ((1 + Real.exp (-(σ ^ 2))) / (1 - Real.exp (-(σ ^ 2))) ^ 2 +
        2 / (1 - Real.exp (-(σ ^ 2))) + 1) *
      ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) =
      nmseBoundConst μ σ * ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) :=
    congrArg (fun x : ℝ ↦ x * ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)))
      (nmseBoundConst_def μ σ).symm
  exact (tailNMSE_def μ σ α N).trans_le (hres.trans_eq hrhs)

/-- Specialization of Eq. (46) to `invMoment m Ω lam K`. -/
theorem tailNMSE_invMoment_le_nmseBound {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (N : ℕ) :
    tailNMSE μ σ (invMoment m Ω lam K) N ≤
      nmseBoundConst μ σ * ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) :=
  tailNMSE_le_nmseBound μ hσ
    (fun k ↦ by
      rw [abs_of_nonneg (invMoment_nonneg m Ω lam K k)]
      exact invMoment_le_one hm hΩ hlam K k) N

/-! ### Section 5: Lambert `W_{-1}` Degree Threshold `N̄` (Eqs. (47)–(50)) -/

/-- Argument `-(σ² / 2) √(ε / B) exp(-σ² / 2)` passed to `Real.lambertWNeg` in Eq. (50). -/
def lambertArg (B σ ε : ℝ) : ℝ :=
  -(σ ^ 2 / 2) * Real.sqrt (ε / B) * Real.exp (-(σ ^ 2 / 2))

/-- Definitional unfolding for `lambertArg`. -/
theorem lambertArg_def (B σ ε : ℝ) :
    lambertArg B σ ε = -(σ ^ 2 / 2) * Real.sqrt (ε / B) * Real.exp (-(σ ^ 2 / 2)) := (rfl)

/-- Sufficient approximation degree threshold `N̄` from Eq. (50) (`\label{eqn:N_upp}`). -/
def approxDegreeThreshold (B σ ε : ℝ) : ℝ :=
  Real.lambertWNeg (lambertArg B σ ε) / (-(σ ^ 2 / 2)) - 1

/-- Definitional unfolding for `approxDegreeThreshold`. -/
theorem approxDegreeThreshold_def (B σ ε : ℝ) :
    approxDegreeThreshold B σ ε =
      Real.lambertWNeg (lambertArg B σ ε) / (-(σ ^ 2 / 2)) - 1 := (rfl)

/-- Whenever `0 < ε ≤ B` and `σ ≠ 0`, `lambertArg B σ ε` lies in the `W_{-1}` branch domain
`[-e⁻¹, 0)`. -/
theorem lambertArg_mem_Ico_of_le {B σ ε : ℝ} (hσ : σ ≠ 0) (hB : 0 < B) (hε : 0 < ε)
    (hεB : ε ≤ B) :
    -Real.exp (-1) ≤ lambertArg B σ ε ∧ lambertArg B σ ε < 0 := by
  let a : ℝ := σ ^ 2 / 2
  have ha : 0 < a := half_pos (sq_pos_of_ne_zero hσ)
  have hsqrt_pos : 0 < Real.sqrt (ε / B) := Real.sqrt_pos.mpr (div_pos hε hB)
  have hsqrt_le : Real.sqrt (ε / B) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hB).mpr hεB)
  rw [lambertArg_def]
  change -Real.exp (-1) ≤ -a * Real.sqrt (ε / B) * Real.exp (-a) ∧
    -a * Real.sqrt (ε / B) * Real.exp (-a) < 0
  refine ⟨?_, ?_⟩
  · have hle : a * Real.sqrt (ε / B) * Real.exp (-a) ≤ Real.exp (-1) := by
      calc a * Real.sqrt (ε / B) * Real.exp (-a)
        _ ≤ a * 1 * Real.exp (-a) := by gcongr
        _ = a * Real.exp (-a) := by ring
        _ ≤ Real.exp (-1) := exp_neg_self_bound a
    linarith
  · have hpos : 0 < a * Real.sqrt (ε / B) * Real.exp (-a) :=
      mul_pos (mul_pos ha hsqrt_pos) (Real.exp_pos (-a))
    linarith

/-- **Eqs. (47)–(50) sufficiency**: any `N : ℕ` with `N ≥ N̄` satisfies
`B (N + 1)² exp(-σ² N) ≤ ε`. -/
theorem nmse_bound_le_of_ge_threshold {B σ ε : ℝ} (hσ : σ ≠ 0) (hB : 0 < B) (hε : 0 < ε)
    (hlarg : -Real.exp (-1) ≤ lambertArg B σ ε) {N : ℕ}
    (hN : approxDegreeThreshold B σ ε ≤ (N : ℝ)) :
    B * ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) ≤ ε := by
  let a : ℝ := σ ^ 2 / 2
  have ha : 0 < a := half_pos (sq_pos_of_ne_zero hσ)
  let z : ℝ := lambertArg B σ ε
  have hz_neg : z < 0 := by
    dsimp only [z]; rw [lambertArg_def]
    have hsp : 0 < Real.sqrt (ε / B) := Real.sqrt_pos.mpr (div_pos hε hB)
    have hpos : 0 < (σ ^ 2 / 2) * Real.sqrt (ε / B) * Real.exp (-(σ ^ 2 / 2)) :=
      mul_pos (mul_pos ha hsp) (Real.exp_pos _)
    linarith
  have hw_le1 : Real.lambertWNeg z ≤ -1 := Real.lambertWNeg_le_neg_one hlarg hz_neg
  have hw_ge : -((N : ℝ) + 1) * a ≤ Real.lambertWNeg z := by
    rw [approxDegreeThreshold_def] at hN
    have hdiv : Real.lambertWNeg z / (-a) ≤ (N : ℝ) + 1 := by
      change Real.lambertWNeg (lambertArg B σ ε) / (-(σ ^ 2 / 2)) - 1 ≤ (N : ℝ) at hN
      dsimp only [z, a]; linarith
    have hmul := mul_le_mul_of_nonpos_right hdiv (neg_nonpos.mpr ha.le)
    rw [div_mul_cancel₀ _ (neg_ne_zero.mpr ha.ne')] at hmul
    linarith
  have hw1_mem : -((N : ℝ) + 1) * a ∈ Set.Iic (-1 : ℝ) := hw_ge.trans hw_le1
  have hw2_mem : Real.lambertWNeg z ∈ Set.Iic (-1 : ℝ) := hw_le1
  have hanti := antitoneOn_mul_exp_Iic hw1_mem hw2_mem hw_ge
  dsimp only at hanti
  rw [Real.lambertWNeg_mul_exp hlarg hz_neg] at hanti
  have hz_eq : lambertArg B σ ε = -(a * Real.sqrt (ε / B) * Real.exp (-a)) := by
    dsimp only [a]; rw [lambertArg_def]; ring
  rw [hz_eq] at hanti
  have hstep1 : ((N : ℝ) + 1) * Real.exp (-((N : ℝ) + 1) * a) ≤
      Real.sqrt (ε / B) * Real.exp (-a) := by
    have hcancel : a * (((N : ℝ) + 1) * Real.exp (-((N : ℝ) + 1) * a)) ≤
        a * (Real.sqrt (ε / B) * Real.exp (-a)) := by linarith
    exact le_of_mul_le_mul_left hcancel ha
  have hstep2 : ((N : ℝ) + 1) * Real.exp (-(N : ℝ) * a) ≤ Real.sqrt (ε / B) := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos a).le
    have hl : ((N : ℝ) + 1) * Real.exp (-((N : ℝ) + 1) * a) * Real.exp a =
        ((N : ℝ) + 1) * Real.exp (-(N : ℝ) * a) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr : Real.sqrt (ε / B) * Real.exp (-a) * Real.exp a = Real.sqrt (ε / B) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rwa [hl, hr] at hmul
  have hsq : (((N : ℝ) + 1) * Real.exp (-(N : ℝ) * a)) ^ 2 ≤ ε / B := by
    calc (((N : ℝ) + 1) * Real.exp (-(N : ℝ) * a)) ^ 2
      _ ≤ (Real.sqrt (ε / B)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hstep2 2
      _ = ε / B := Real.sq_sqrt (div_nonneg hε.le hB.le)
  have hexp_sq : (((N : ℝ) + 1) * Real.exp (-(N : ℝ) * a)) ^ 2 =
      ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; dsimp only [a]; push_cast; ring
  have hsq' : ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) ≤ ε / B := hexp_sq ▸ hsq
  rw [le_div_iff₀ hB] at hsq'
  calc B * ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ))
    _ = ((N : ℝ) + 1) ^ 2 * Real.exp (-(σ ^ 2) * (N : ℝ)) * B := by ring
    _ ≤ ε := hsq'

/-- **NMSE guarantee for `N ≥ N̄`**: any truncation order `N ≥ N̄` achieves
`tailNMSE μ σ α N ≤ ε`. -/
theorem tailNMSE_le_of_ge_threshold (μ : ℝ) {σ ε : ℝ} (hσ : σ ≠ 0) (hε : 0 < ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, |α k| ≤ 1)
    (hlarg : -Real.exp (-1) ≤ lambertArg (nmseBoundConst μ σ) σ ε) {N : ℕ}
    (hN : approxDegreeThreshold (nmseBoundConst μ σ) σ ε ≤ (N : ℝ)) :
    tailNMSE μ σ α N ≤ ε :=
  (tailNMSE_le_nmseBound μ hσ hα N).trans
    (nmse_bound_le_of_ge_threshold hσ (nmseBoundConst_pos μ hσ) hε hlarg hN)

/-- Specialization of the degree threshold guarantee to `invMoment m Ω lam K`. -/
theorem tailNMSE_invMoment_le_of_ge_threshold {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ)
    (μ : ℝ) {σ ε : ℝ} (hσ : σ ≠ 0) (hε : 0 < ε)
    (hlarg : -Real.exp (-1) ≤ lambertArg (nmseBoundConst μ σ) σ ε) {N : ℕ}
    (hN : approxDegreeThreshold (nmseBoundConst μ σ) σ ε ≤ (N : ℝ)) :
    tailNMSE μ σ (invMoment m Ω lam K) N ≤ ε :=
  (tailNMSE_invMoment_le_nmseBound hm hΩ hlam K μ hσ N).trans
    (nmse_bound_le_of_ge_threshold hσ (nmseBoundConst_pos μ hσ) hε hlarg hN)

/-- **Monotonicity of `N̄` in `ε` (`TVT_round2.tex:502`)**: larger allowable NMSE `ε₂ ≥ ε₁` yields a
smaller required approximation degree threshold `N̄(ε₂) ≤ N̄(ε₁)`. -/
theorem approxDegreeThreshold_antitone {B σ ε₁ ε₂ : ℝ} (hσ : σ ≠ 0) (hB : 0 < B)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hlarg₂ : -Real.exp (-1) ≤ lambertArg B σ ε₂) :
    approxDegreeThreshold B σ ε₂ ≤ approxDegreeThreshold B σ ε₁ := by
  let a : ℝ := σ ^ 2 / 2
  have ha : 0 < a := half_pos (sq_pos_of_ne_zero hσ)
  have hsqrt : Real.sqrt (ε₁ / B) ≤ Real.sqrt (ε₂ / B) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hε₁₂ hB.le)
  have harg_le : lambertArg B σ ε₂ ≤ lambertArg B σ ε₁ := by
    rw [lambertArg_def, lambertArg_def]
    have hc : 0 ≤ a * Real.exp (-a) := mul_nonneg ha.le (Real.exp_pos _).le
    have hmul : a * Real.exp (-a) * Real.sqrt (ε₁ / B) ≤
        a * Real.exp (-a) * Real.sqrt (ε₂ / B) := mul_le_mul_of_nonneg_left hsqrt hc
    dsimp only [a] at hmul
    linarith
  have harg₁_neg : lambertArg B σ ε₁ < 0 := by
    rw [lambertArg_def]
    have hsp : 0 < Real.sqrt (ε₁ / B) := Real.sqrt_pos.mpr (div_pos hε₁ hB)
    have hpos : 0 < (σ ^ 2 / 2) * Real.sqrt (ε₁ / B) * Real.exp (-(σ ^ 2 / 2)) :=
      mul_pos (mul_pos ha hsp) (Real.exp_pos _)
    linarith
  have harg₂_neg : lambertArg B σ ε₂ < 0 := harg_le.trans_lt harg₁_neg
  have hW : Real.lambertWNeg (lambertArg B σ ε₁) ≤ Real.lambertWNeg (lambertArg B σ ε₂) :=
    Real.lambertWNeg_antiOn ⟨hlarg₂, harg₂_neg⟩ ⟨hlarg₂.trans harg_le, harg₁_neg⟩ harg_le
  rw [approxDegreeThreshold_def, approxDegreeThreshold_def]
  have hinv_nonpos : (-(σ ^ 2 / 2))⁻¹ ≤ 0 :=
    inv_nonpos.mpr (neg_nonpos.mpr ha.le)
  have hdiv : Real.lambertWNeg (lambertArg B σ ε₂) / (-(σ ^ 2 / 2)) ≤
      Real.lambertWNeg (lambertArg B σ ε₁) / (-(σ ^ 2 / 2)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hW hinv_nonpos
  linarith

end Papers.arxiv_2209_10946

end
