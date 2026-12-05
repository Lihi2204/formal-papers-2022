module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, "On Lipschitz functions on
   groups equipped with conjugation-invariant norms", arXiv:2204.09373,
   https://arxiv.org/abs/2204.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2204_09373.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogenisation, Examples, Refutation of Ultralimit Homogeneity, and Logarithmic Cesàro Averages

Formalization of Section 1 and Section 3 homogenisation results from Jarek Kędra,
*On Lipschitz functions on groups equipped with conjugation-invariant norms* (`arXiv:2204.09373`),
under standard Lean axioms.

## Main declarations

* Proposition  (L228–237, L628–658): `deBruijn_erdos_almost_additive`,
  `homogenisation`, `proposition_fekete_homogenisation`,
  `proposition_fekete_homogenisation_of_biInvariantMetric`.
* Example  (L248–254): `biInvariantNorm_isPartialQuasimorphism`,
  `translationLength`, `tendsto_translationLength`, `translationLength_isSemiHomogeneous`,
  `translationLength_isPartialQuasimorphism`.
* Example  (L239–246): `IsStandardWalk`, `standardWalk_isPartialQuasimorphism`,
  `exists_standardWalk_infinitely_many_subseq_limits`.
* Proposition  (L256–267, L663–686): `ultraHomogenisation`,
  `tendsto_ultraHomogenisation`, `ultraHomogenisation_isPartialQuasimorphism`,
  `ultraHomogenisation_isAntisymmetric`, together with the formal refutation of homogeneity in
  `not_exists_mul_two_invariant_free_ultrafilter`, `oscLipschitz`,
  `refutation_proposition_homo_pqm_homogeneity`, and `refutation_proposition_homo_pqm_linear`.
* Logarithmic Cesàro ultralimit homogenisation: `harmonicSum`, `logCesaroAvg`,
  `logCesaroHomogenisation`, `tendsto_logCesaroHomogenisation`,
  `logCesaroHomogenisation_isPartialQuasimorphism`, `logCesaroHomogenisation_isSemiHomogeneous`,
  `logCesaroHomogenisation_isAntisymmetric`, `logCesaroHomogenisation_eq_of_pow_linear`,
  `logCesaroHomogenisation_abs_le`.

## Formalization Notes

* Proposition  (`2023-08-03-lqm-lipschitz.tex:256-267, 678-685`) claims that
  for a linear ultrafilter `ω` on `ℕ`, `f_ω(g) = lim_ω f(g^n)/n` is homogeneous. The proof step
  `lim_ω f(g^{kn})/(kn) = lim_ω f(g^n)/n` confuses `kℕ ∈ ω` with invariance of `ω` under
  multiplication by `k`, which fails for every free ultrafilter
  (`not_exists_mul_two_invariant_free_ultrafilter`). The antisymmetric Lipschitz function
  `oscLipschitz` on `Multiplicative ℤ` refutes homogeneity of `f_ω` for every free ultrafilter
  (`refutation_proposition_homo_pqm_homogeneity`, `refutation_proposition_homo_pqm_linear`).
  `logCesaroHomogenisation` provides a valid homogeneous partial quasimorphism replacement.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2204_09373

/-! ### 1. de Bruijn–Erdős Theorem 23 and Proposition  -/

section DeBruijnErdos

private theorem sum_shift_le_tsum {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hsumm : Summable f)
    (k L : ℕ) : ∑ i ∈ Finset.range L, f (i + k) ≤ ∑' i, f i := by
  rw [(Finset.sum_image (f := f) (g := (· + k)) fun _ _ _ _ h ↦ add_right_cancel h).symm]
  exact hsumm.sum_le_tsum _ fun i _ ↦ hf0 i

private theorem dyadic_block_le_integral {φ : ℝ → ℝ} (hφ0 : ∀ t ≥ 0, 0 ≤ φ t)
    (hφm : MonotoneOn φ (Ici 0)) (hφi : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1))
    {x : ℝ} (hx : 1 ≤ x) :
    φ x / x ≤ 4 * ∫ t in Ioc x (2 * x), φ t / t ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hint_le := setIntegral_mono_on
    (integrableOn_const (s := Ioc x (2 * x)) (C := φ x / (4 * x ^ 2)) (hs := measure_Ioc_lt_top.ne))
    (hφi.mono_set fun t ht ↦ lt_of_le_of_lt hx ht.1) measurableSet_Ioc fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hx0 ht.1
      exact (div_le_div_of_nonneg_left (hφ0 x hx0.le) (sq_pos_of_pos ht0)
        (by nlinarith [ht.2, ht0])).trans
        (div_le_div_of_nonneg_right (hφm hx0.le ht0.le ht.1.le) (sq_nonneg t))
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at hint_le
  have : (2 * x - x) * (φ x / (4 * x ^ 2)) = (φ x / x) / 4 := by field_simp; ring
  linarith

private theorem sum_dyadic_integral {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 1)) {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k,
        ∫ t in Ioc ((2 ^ i : ℝ) * m) ((2 ^ (i + 1) : ℝ) * m), g t =
      ∫ t in Ioc (m : ℝ) ((2 ^ k : ℝ) * m), g t
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_dyadic_integral hg hm k]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hle1 : (m : ℝ) ≤ (2 ^ k : ℝ) * m := by
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    have hle2 : (2 ^ k : ℝ) * m ≤ (2 ^ (k + 1) : ℝ) * m := by
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg.mono_set fun t ht ↦ lt_of_le_of_lt hm1 ht.1)
      (hg.mono_set fun t ht ↦ lt_of_le_of_lt (hm1.trans hle1) ht.1),
      Ioc_union_Ioc_eq_Ioc hle1 hle2]

private theorem dyadic_sum_le_tail_integral {φ : ℝ → ℝ} (hφ0 : ∀ t ≥ 0, 0 ≤ φ t)
    (hφm : MonotoneOn φ (Ici 0)) (hφi : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1))
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ i ∈ Finset.range k, φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m) ≤
      4 * ∫ t in Ioi (m : ℝ), φ t / t ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc ∑ i ∈ Finset.range k, φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)
      ≤ ∑ i ∈ Finset.range k,
          4 * ∫ t in Ioc ((2 ^ i : ℝ) * m) ((2 ^ (i + 1) : ℝ) * m), φ t / t ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hx : 1 ≤ (2 ^ i : ℝ) * m := by
            nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i)]
          simpa [show 2 * ((2 ^ i : ℝ) * m) = (2 ^ (i + 1) : ℝ) * m by rw [pow_succ]; ring] using
            dyadic_block_le_integral hφ0 hφm hφi hx
    _ = 4 * ∫ t in Ioc (m : ℝ) ((2 ^ k : ℝ) * m), φ t / t ^ 2 := by
        rw [← Finset.mul_sum, sum_dyadic_integral hφi hm k]
    _ ≤ 4 * ∫ t in Ioi (m : ℝ), φ t / t ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (hφi.mono_set fun t ht ↦ lt_of_le_of_lt hm1 ht)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
              div_nonneg (hφ0 t (by linarith [ht.out])) (sq_nonneg t))
            (Eventually.of_forall fun t ht ↦ ht.1)) (by norm_num)

private theorem tendsto_tail_integral_zero {φ : ℝ → ℝ} (hφ0 : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1)) :
    Tendsto (fun m : ℕ ↦ ∫ t in Ioi (m : ℝ), φ t / t ^ 2) atTop (nhds 0) := by
  let g : ℝ → ℝ := fun t ↦ φ t / t ^ 2
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let F : ℕ → ℝ → ℝ := fun m ↦ (Ioi (m : ℝ)).indicator g
  have hlim : Tendsto (fun m : ℕ ↦ ∫ t, F m t ∂μ) atTop (nhds (∫ _ : ℝ, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence g
      (fun m ↦ hφi.aestronglyMeasurable.indicator measurableSet_Ioi) hφi
      (fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have hgt : 0 ≤ g t := div_nonneg (hφ0 t (by linarith [ht.out])) (sq_nonneg t)
        by_cases htm : t ∈ Ioi (m : ℝ) <;>
          simp [F, htm, Real.norm_of_nonneg hgt, hgt])
      (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop (Nat.ceil t)] with m hm
        have hnot : t ∉ Ioi (m : ℝ) := by
          simp only [mem_Ioi, not_lt]; exact (Nat.le_ceil t).trans (by exact_mod_cast hm)
        simp [F, Set.indicator_of_notMem hnot])
  simp only [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  change ∫ t in Ioi (1 : ℝ), (Ioi (m : ℝ)).indicator g t = ∫ t in Ioi (m : ℝ), g t
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr fun t ht ↦ lt_of_le_of_lt hm1 ht]

private theorem dyadic_doubling_bound {φ : ℝ → ℝ} {b : ℕ → ℝ}
    (hb : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → b (u + v) ≤ b u + b v + φ ((u + v : ℕ) : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ j : ℕ, b (2 ^ j * m) / ((2 ^ j * m : ℕ) : ℝ) ≤
      b m / (m : ℝ) + ∑ i ∈ Finset.range j,
        φ ((2 ^ (i + 1) : ℝ) * m) / ((2 ^ (i + 1) : ℝ) * m)
  | 0 => by simp
  | j + 1 => by
    have ih := dyadic_doubling_bound hb hm j
    have hpos_j : 1 ≤ 2 ^ j * m := Nat.mul_pos (Nat.pow_pos (by norm_num)) hm
    have hstep := hb (2 ^ j * m) (2 ^ j * m) hpos_j hpos_j
    rw [show 2 ^ j * m + 2 ^ j * m = 2 ^ (j + 1) * m by ring] at hstep
    have h1 := div_le_div_of_nonneg_right hstep (Nat.cast_nonneg (2 ^ (j + 1) * m))
    have h2 : (b (2 ^ j * m) + b (2 ^ j * m) + φ ((2 ^ (j + 1) * m : ℕ) : ℝ)) /
        ((2 ^ (j + 1) * m : ℕ) : ℝ) = b (2 ^ j * m) / ((2 ^ j * m : ℕ) : ℝ) +
          φ ((2 ^ (j + 1) : ℝ) * m) / ((2 ^ (j + 1) : ℝ) * m) := by
      rw [show ((2 ^ (j + 1) * m : ℕ) : ℝ) = (2 ^ (j + 1) : ℝ) * m by push_cast; ring,
        show ((2 ^ j * m : ℕ) : ℝ) = (2 ^ j : ℝ) * m by push_cast; ring]
      have : (2 ^ j : ℝ) * m ≠ 0 := by positivity
      field_simp; ring
    rw [Finset.sum_range_succ]; linarith

private theorem binary_decomp_bound {φ : ℝ → ℝ} (hφ0 : ∀ t ≥ 0, 0 ≤ φ t)
    (hφm : MonotoneOn φ (Ici 0)) {b : ℕ → ℝ}
    (hb : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → b (u + v) ≤ b u + b v + φ ((u + v : ℕ) : ℝ))
    {m : ℕ} (hm : 1 ≤ m)
    (hsumm : Summable (fun i : ℕ ↦ φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m))) :
    ∀ L q r : ℕ, q < 2 ^ L → m ≤ r → r < 2 * m →
      b (q * m + r) ≤ (q : ℝ) * b m + b r +
        (q * m : ℝ) * (∑' i : ℕ, φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)) +
        ∑ i ∈ Finset.range L, φ ((2 ^ (i + 2) : ℝ) * m)
  | 0, q, r, hq, _, _ => by rw [Nat.lt_one_iff.mp hq]; simp
  | L + 1, q, r, hq, hrm, hr2m => by
    set S : ℝ := ∑' i : ℕ, φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)
    by_cases hqL : q < 2 ^ L
    · have ih := binary_decomp_bound hφ0 hφm hb hm hsumm L q r hqL hrm hr2m
      rw [Finset.sum_range_succ]; linarith [hφ0 ((2 ^ (L + 2) : ℝ) * m) (by positivity)]
    · set q₀ : ℕ := q - 2 ^ L
      have hq_eq : q = q₀ + 2 ^ L := by omega
      have hq₀ : q₀ < 2 ^ L := by rw [pow_succ'] at hq; omega
      have ih := binary_decomp_bound hφ0 hφm hb hm hsumm L q₀ r hq₀ hrm hr2m
      have hv1 : 1 ≤ 2 ^ L * m := Nat.mul_pos (Nat.pow_pos (by norm_num)) hm
      have hsub := hb (q₀ * m + r) (2 ^ L * m) (by omega) hv1
      rw [show q₀ * m + r + 2 ^ L * m = q * m + r by rw [hq_eq]; ring] at hsub
      have harg : ((q * m + r : ℕ) : ℝ) ≤ (2 ^ (L + 2) : ℝ) * m := by
        have h1 := Nat.mul_le_mul_right m hq.le
        have h2 := Nat.mul_le_mul_right m ((by norm_num : 2 = 2 ^ 1).le.trans
          (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ L + 1 by omega)))
        have : 2 ^ (L + 1) * m + 2 ^ (L + 1) * m = 2 ^ (L + 2) * m := by ring
        exact_mod_cast (by omega : q * m + r ≤ 2 ^ (L + 2) * m)
      have hφ_le := hφm (Nat.cast_nonneg _) (mem_Ici.mpr (by positivity)) harg
      have hsum_le_S := sum_shift_le_tsum
        (fun i ↦ div_nonneg (hφ0 _ (by positivity)) (by positivity)) hsumm 1 L
      have hdyad_mul : b (2 ^ L * m) ≤ (2 ^ L : ℝ) * b m + (2 ^ L * m : ℝ) * S := by
        have h1 : b (2 ^ L * m) / ((2 ^ L * m : ℕ) : ℝ) ≤ b m / (m : ℝ) + S := by
          linarith [dyadic_doubling_bound hb hm L]
        have h2 := (div_le_iff₀ (by exact_mod_cast hv1 : (0 : ℝ) < ((2 ^ L * m : ℕ) : ℝ))).mp h1
        refine h2.trans_eq ?_
        rw [show ((2 ^ L * m : ℕ) : ℝ) = (2 ^ L : ℝ) * m by push_cast; ring]
        have : (m : ℝ) ≠ 0 := by positivity
        field_simp
      rw [Finset.sum_range_succ, show (q : ℝ) = (q₀ : ℝ) + (2 ^ L : ℝ) by exact_mod_cast hq_eq]
      linarith

private theorem subadditive_error_upper_bound {φ : ℝ → ℝ} (hφ0 : ∀ t ≥ 0, 0 ≤ φ t)
    (hφm : MonotoneOn φ (Ici 0)) (hφi : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1))
    {b : ℕ → ℝ} (hb : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → b (u + v) ≤ b u + b v + φ ((u + v : ℕ) : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ n : ℕ, 2 * m ≤ n →
      b n / (n : ℝ) ≤ b m / (m : ℝ) +
        (2 * (m : ℝ) * |b m / (m : ℝ)| + ∑ k ∈ Finset.Ico m (2 * m), |b k|) / (n : ℝ) +
        5 * (∑' i : ℕ, φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)) := by
  have hterm0 : ∀ i : ℕ, 0 ≤ φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m) :=
    fun i ↦ div_nonneg (hφ0 _ (by positivity)) (by positivity)
  have hsumm : Summable (fun i : ℕ ↦ φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)) :=
    summable_of_sum_range_le hterm0 (dyadic_sum_le_tail_integral hφ0 hφm hφi hm)
  set S : ℝ := ∑' i : ℕ, φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)
  have hS0 : 0 ≤ S := tsum_nonneg hterm0
  intro n hn
  set q : ℕ := (n - m) / m; set r : ℕ := (n - m) % m + m
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hrm : m ≤ r := Nat.le_add_left m _
  have hr2m : r < 2 * m := by have := Nat.mod_lt (n - m) hm; omega
  have hn_eq : q * m + r = n := by
    have := Nat.div_add_mod (n - m) m; have : q * m = m * ((n - m) / m) := Nat.mul_comm _ _; omega
  set L : ℕ := Nat.log 2 q + 1
  have hbd := binary_decomp_bound hφ0 hφm hb hm hsumm L q r
    (Nat.lt_pow_succ_log_self (by norm_num) q) hrm hr2m
  rw [hn_eq] at hbd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_le_q : 2 ^ (L - 1) ≤ q := Nat.pow_log_le_self 2 (by omega)
  have htail_div : (∑ i ∈ Finset.range L, φ ((2 ^ (i + 2) : ℝ) * m)) / (n : ℝ) ≤ 4 * S := by
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans <| by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_shift_le_tsum hterm0 hsumm 2 L) (by norm_num)
    have h2i : 2 ^ i ≤ q :=
      (Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hi; omega)).trans
        hpow_le_q
    have h4n : (2 ^ (i + 2) : ℝ) * m ≤ 4 * (n : ℝ) := by
      have := Nat.mul_le_mul_right m h2i; have : 2 ^ (i + 2) * m = 4 * (2 ^ i * m) := by ring
      exact_mod_cast (by omega : 2 ^ (i + 2) * m ≤ 4 * n)
    rw [div_le_iff₀ hn_pos,
      show 4 * (φ ((2 ^ (i + 2) : ℝ) * m) / ((2 ^ (i + 2) : ℝ) * m)) * (n : ℝ) =
        φ ((2 ^ (i + 2) : ℝ) * m) * (4 * (n : ℝ) / ((2 ^ (i + 2) : ℝ) * m)) by ring]
    exact le_mul_of_one_le_right (hφ0 _ (by positivity)) ((one_le_div (by positivity)).mpr h4n)
  have hdiv := div_le_div_of_nonneg_right hbd hn_pos.le
  rw [show ((q : ℝ) * b m + b r + (q * m : ℝ) * S +
        ∑ i ∈ Finset.range L, φ ((2 ^ (i + 2) : ℝ) * m)) / (n : ℝ) =
      ((q * m : ℝ) / (n : ℝ)) * (b m / (m : ℝ)) + b r / (n : ℝ) + ((q * m : ℝ) / (n : ℝ)) * S +
        (∑ i ∈ Finset.range L, φ ((2 ^ (i + 2) : ℝ) * m)) / (n : ℝ) by
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp] at hdiv
  have hqm_le_n : (q * m : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : q * m ≤ n))
  have hqm_bm : ((q * m : ℝ) / (n : ℝ)) * (b m / (m : ℝ)) ≤
      b m / (m : ℝ) + (2 * (m : ℝ) * |b m / (m : ℝ)|) / (n : ℝ) := by
    have hdiff : ((q * m : ℝ) / (n : ℝ)) * (b m / (m : ℝ)) - b m / (m : ℝ) =
        -((r : ℝ) / (n : ℝ)) * (b m / (m : ℝ)) := by
      have hcast : (q : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp; rw [← hcast]; ring
    have h2 : ((r : ℝ) / (n : ℝ)) * |b m / (m : ℝ)| ≤
        (2 * (m : ℝ) * |b m / (m : ℝ)|) / (n : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr2m.le) (abs_nonneg _)) hn_pos.le
    nlinarith [neg_le_abs (b m / (m : ℝ)), div_nonneg (Nat.cast_nonneg r) hn_pos.le]
  have hbr_le : b r / (n : ℝ) ≤ (∑ k ∈ Finset.Ico m (2 * m), |b k|) / (n : ℝ) :=
    div_le_div_of_nonneg_right ((le_abs_self (b r)).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_Ico.mpr ⟨hrm, hr2m⟩)))
      hn_pos.le
  rw [add_div]; nlinarith

/-- de Bruijn–Erdős (1952) Theorem 23 for two-sided almost-additive sequences: if
`φ : ℝ → ℝ` is nonnegative and monotone on `[0, ∞)` with `∫₁^∞ φ(t) / t² dt < ∞`, and
`|a(m + n) - a(m) - a(n)| ≤ φ(m + n)` for all `m, n ≥ 1`, then `a(n) / n` converges to a finite
limit in `ℝ`. -/
theorem deBruijn_erdos_almost_additive {φ : ℝ → ℝ} {a : ℕ → ℝ}
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : MonotoneOn φ (Ici 0))
    (hφ_int : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1))
    (ha : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → |a (m + n) - a m - a n| ≤ φ ((m + n : ℝ))) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (nhds L) := by
  have ha_sub : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → a (u + v) ≤ a u + a v + φ ((u + v : ℕ) : ℝ) :=
    fun u v hu hv ↦ by rw [Nat.cast_add]; linarith [(abs_le.mp (ha u v hu hv)).2]
  have hna_sub : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      (-a) (u + v) ≤ (-a) u + (-a) v + φ ((u + v : ℕ) : ℝ) := fun u v hu hv ↦ by
    simp only [Pi.neg_apply, Nat.cast_add]; linarith [(abs_le.mp (ha u v hu hv)).1]
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp <|
    (Metric.tendsto_nhds.mp (tendsto_tail_integral_zero hφ_nonneg hφ_int) (ε / 80)
      (by positivity)).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero] at hm; exact (le_abs_self _).trans_lt hm
  let m : ℕ := max m₀ 1; have hm1 : 1 ≤ m := le_max_right m₀ 1
  have hsumm : Summable (fun i : ℕ ↦ φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)) :=
    summable_of_sum_range_le (fun i ↦ div_nonneg (hφ_nonneg _ (by positivity)) (by positivity))
      (dyadic_sum_le_tail_integral hφ_nonneg hφ_mono hφ_int hm1)
  have h5S : 5 * (∑' i : ℕ, φ ((2 ^ i : ℝ) * m) / ((2 ^ i : ℝ) * m)) < ε / 4 := by
    have := hsumm.tsum_le_of_sum_range_le (dyadic_sum_le_tail_integral hφ_nonneg hφ_mono hφ_int hm1)
    linarith [hm₀ m (le_max_left m₀ 1)]
  set C : ℝ := 2 * (m : ℝ) * |a m / (m : ℝ)| + ∑ k ∈ Finset.Ico m (2 * m), |a k|
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / (ε / 4))
  refine ⟨max (2 * m) (max N₁ 1), fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  have hclose : ∀ n : ℕ, max (2 * m) (max N₁ 1) ≤ n → |a n / (n : ℝ) - a m / (m : ℝ)| < ε / 2 :=
    fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hup := subadditive_error_upper_bound hφ_nonneg hφ_mono hφ_int ha_sub hm1 n
        ((le_max_left _ _).trans hn)
      have hlo := subadditive_error_upper_bound hφ_nonneg hφ_mono hφ_int hna_sub hm1 n
        ((le_max_left _ _).trans hn)
      simp only [Pi.neg_apply, neg_div, abs_neg] at hlo
      have hCn : C / (n : ℝ) < ε / 4 := by
        have hlt : C / (ε / 4) < (n : ℝ) :=
          hN₁.trans_le (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
        rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp hlt]
      rw [abs_lt]; constructor <;> linarith
  rw [Real.dist_eq]
  have htri := abs_sub (a n₁ / (n₁ : ℝ) - a m / (m : ℝ)) (a n₂ / (n₂ : ℝ) - a m / (m : ℝ))
  rw [sub_sub_sub_cancel_right] at htri; linarith [hclose n₁ hn₁, hclose n₂ hn₂]

/-- The homogenisation `f̄(g) = lim_{n → ∞} f(g^n) / n` of a real-valued function on a group `G`. -/
noncomputable def homogenisation {G : Type*} [Group G] (f : G → ℝ) (g : G) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ f (g ^ n) / (n : ℝ))

/-- Definitional unfolding of `homogenisation`. -/
theorem homogenisation_def {G : Type*} [Group G] (f : G → ℝ) (g : G) :
    homogenisation f g = Filter.limUnder Filter.atTop (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) := by rfl

private theorem groupNorm_pow_le {G : Type*} [Group G] (ν : GroupNorm G) (g : G) :
    ∀ n : ℕ, ν (g ^ n) ≤ (n : ℝ) * ν g
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith [map_mul_le_add ν (g ^ n) g, groupNorm_pow_le ν g n]

private theorem integrableOn_scaled_div_sq {φ : ℝ → ℝ} (hφ0 : ∀ t ≥ 0, 0 ≤ φ t)
    (hφm : MonotoneOn φ (Ici 0)) (hφi : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1))
    {c : ℝ} (hc : 0 < c) : IntegrableOn (fun t ↦ φ (c * t) / t ^ 2) (Ioi 1) := by
  have hcomp : IntegrableOn (fun t ↦ φ (c * t) / (c * t) ^ 2) (Ioi (1 / c)) := by
    rwa [integrableOn_Ioi_comp_mul_left_iff (fun u ↦ φ u / u ^ 2) (1 / c) hc,
      mul_one_div_cancel hc.ne']
  have htail : IntegrableOn (fun t ↦ φ (c * t) / t ^ 2) (Ioi (1 / c)) := by
    rw [show (fun t : ℝ ↦ φ (c * t) / t ^ 2) = fun t ↦ c ^ 2 * (φ (c * t) / (c * t) ^ 2) by
      ext t; by_cases ht : t = 0 <;> [simp [ht]; field_simp [hc.ne', ht]]]
    exact hcomp.const_mul (c ^ 2)
  by_cases hc1 : 1 ≤ c
  · exact htail.mono_set fun t ht ↦ lt_of_le_of_lt ((div_le_one hc).mpr hc1) ht
  · push Not at hc1
    rw [← Ioc_union_Ioi_eq_Ioi ((one_lt_div hc).mpr hc1).le]
    refine IntegrableOn.union ?_ htail
    let φ' : ℝ → ℝ := fun t ↦ if 0 ≤ t then φ t else φ 0
    have hφ'm : Monotone φ' := fun x y hxy ↦ by
      dsimp only [φ']; split_ifs with hx hy hy
      · exact hφm hx hy hxy
      · linarith
      · exact hφm le_rfl hy (by linarith)
      · exact le_rfl
    have hmeas : Measurable (fun t : ℝ ↦ φ' (c * t) / t ^ 2) :=
      (hφ'm.measurable.comp (measurable_const_mul c)).div (measurable_id.pow_const 2)
    refine (integrableOn_const (C := φ 1) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        simp [φ', show 0 ≤ c * t by nlinarith [ht.1]]))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have hct0 : 0 ≤ c * t := by nlinarith [ht.1]
    have hct1 : c * t ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left ht.2 hc.le; rwa [mul_one_div_cancel hc.ne'] at h
    rw [Real.norm_of_nonneg (div_nonneg (hφ0 _ hct0) (sq_nonneg t))]
    exact (div_le_div_of_nonneg_right (hφm hct0 zero_le_one hct1) (sq_nonneg t)).trans
      ((div_le_div_of_nonneg_left (hφ0 1 zero_le_one) zero_lt_one (by nlinarith [ht.1])).trans
        (div_one _).le)

/-- Proposition : if `ν` is a group norm on `G`, `φ : ℝ → ℝ` is nonnegative
and increasing on `[0, ∞)` with `∫₁^∞ φ(t) / t² dt < ∞`, and
`|f(g) - f(g * h) + f(h)| ≤ φ(ν(g) + ν(h))` for all `g, h : G`, then `f(g^n) / n` converges to
`homogenisation f g` for every `g : G`. -/
theorem proposition_fekete_homogenisation {G : Type*} [Group G] (ν : GroupNorm G)
    {φ : ℝ → ℝ} (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : MonotoneOn φ (Ici 0))
    (hφ_int : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1))
    {f : G → ℝ} (hf : ∀ g h : G, |f g - f (g * h) + f h| ≤ φ (ν g + ν h)) (g : G) :
    Tendsto (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) atTop (nhds (homogenisation f g)) := by
  suffices h : ∃ L : ℝ, Tendsto (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) atTop (nhds L) by
    obtain ⟨L, hL⟩ := h; rw [homogenisation_def, hL.limUnder_eq]; exact hL
  by_cases hg : g = 1
  · subst hg; exact ⟨0, by simpa using tendsto_const_div_atTop_nhds_zero_nat (f 1)⟩
  · have hc : 0 < ν g := map_pos_of_ne_one ν hg
    refine deBruijn_erdos_almost_additive (φ := fun t ↦ φ (ν g * t)) (a := fun n ↦ f (g ^ n))
      (fun t ht ↦ hφ_nonneg _ (mul_nonneg hc.le ht))
      (fun s hs t ht hst ↦
        hφ_mono (mul_nonneg hc.le hs) (mul_nonneg hc.le ht) (mul_le_mul_of_nonneg_left hst hc.le))
      (integrableOn_scaled_div_sq hφ_nonneg hφ_mono hφ_int hc) fun m n _ _ ↦ ?_
    have h1 := hf (g ^ m) (g ^ n); rw [← pow_add] at h1
    rw [show |f (g ^ (m + n)) - f (g ^ m) - f (g ^ n)| =
      |f (g ^ m) - f (g ^ (m + n)) + f (g ^ n)| by rw [← abs_neg]; congr 1; ring]
    exact h1.trans (hφ_mono (add_nonneg (apply_nonneg ν _) (apply_nonneg ν _))
      (mem_Ici.mpr (by positivity)) (by linarith [groupNorm_pow_le ν g m, groupNorm_pow_le ν g n]))

/-- Corollary of Proposition  for a bi-invariant metric group. -/
theorem proposition_fekete_homogenisation_of_biInvariantMetric {G : Type*} [Group G]
    [MetricSpace G] (hbi : IsBiInvariantMetric G)
    {φ : ℝ → ℝ} (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : MonotoneOn φ (Ici 0))
    (hφ_int : IntegrableOn (fun t ↦ φ t / t ^ 2) (Ioi 1))
    {f : G → ℝ}
    (hf : ∀ g h : G, |f g - f (g * h) + f h| ≤ φ (biInvariantNorm g + biInvariantNorm h))
    (g : G) :
    Tendsto (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) atTop (nhds (homogenisation f g)) :=
  proposition_fekete_homogenisation (biInvariantConjNorm hbi).toGroupNorm hφ_nonneg hφ_mono hφ_int
    (fun x y ↦ by simpa [PaperLib.GroupNorm.ConjInvariant.coe_toGroupNorm] using hf x y) g

end DeBruijnErdos

/-! ### 2. Example : Norm and Translation Length -/

section ExampleNormQM

variable {G : Type*} [Group G] [MetricSpace G]

/-- Example  (part 1): the norm associated to a bi-invariant metric is a
partial quasimorphism relative to itself. -/
theorem biInvariantNorm_isPartialQuasimorphism (hbi : IsBiInvariantMetric G) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) (biInvariantNorm (G := G)) := by
  refine ⟨2, by norm_num, fun g h ↦ ?_⟩
  have htri := hbi.norm_mul_le g h
  have hg : biInvariantNorm g ≤ biInvariantNorm (g * h) + biInvariantNorm h := by
    simpa [mul_inv_cancel_right, hbi.norm_inv] using hbi.norm_mul_le (g * h) h⁻¹
  have hh : biInvariantNorm h ≤ biInvariantNorm g + biInvariantNorm (g * h) := by
    simpa [inv_mul_cancel_left, hbi.norm_inv] using hbi.norm_mul_le g⁻¹ (g * h)
  have hmin : -(biInvariantNorm (g * h) - biInvariantNorm g - biInvariantNorm h) ≤
      2 * min (biInvariantNorm g) (biInvariantNorm h) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]; exact le_min (by linarith) (by linarith)
  have hmin0 := le_min (biInvariantNorm_nonneg g) (biInvariantNorm_nonneg h)
  rw [abs_le]; constructor <;> linarith

/-- The translation length `τ(g) = lim_{n → ∞} ‖g^n‖ / n` of an element `g : G`. -/
noncomputable def translationLength (g : G) : ℝ := homogenisation (biInvariantNorm (G := G)) g

/-- Definitional unfolding of `translationLength`. -/
theorem translationLength_def (g : G) :
    translationLength g = homogenisation (biInvariantNorm (G := G)) g := by rfl

/-- Convergence of `‖g^n‖ / n` to `translationLength g` via Fekete's subadditive lemma. -/
theorem tendsto_translationLength (hbi : IsBiInvariantMetric G) (g : G) :
    Tendsto (fun n : ℕ ↦ biInvariantNorm (g ^ n) / (n : ℝ)) atTop
      (nhds (translationLength g)) := by
  have hsub : Subadditive (fun n : ℕ ↦ biInvariantNorm (g ^ n)) := fun m n ↦ by
    dsimp only; rw [pow_add]; exact hbi.norm_mul_le (g ^ m) (g ^ n)
  have hlim := hsub.tendsto_lim
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (biInvariantNorm_nonneg _) (Nat.cast_nonneg n)⟩
  rw [translationLength_def, homogenisation_def, hlim.limUnder_eq]; exact hlim

/-- Example  (part 2a): translation length is homogeneous (`IsSemiHomogeneous`).
-/
theorem translationLength_isSemiHomogeneous (hbi : IsBiInvariantMetric G) :
    Group.IsSemiHomogeneous (translationLength (G := G)) := by
  intro g k
  rcases eq_or_ne k 0 with rfl | hk
  · simpa [pow_zero] using tendsto_nhds_unique (tendsto_translationLength hbi 1)
      (by simp [biInvariantNorm_one] :
        Tendsto (fun n : ℕ ↦ biInvariantNorm ((1 : G) ^ n) / (n : ℝ)) atTop (nhds 0))
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hmul : Tendsto (fun n : ℕ ↦ k * n) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk))⟩
    refine tendsto_nhds_unique (tendsto_translationLength hbi (g ^ k))
      ((((tendsto_translationLength hbi g).comp hmul).const_mul (k : ℝ)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [Function.comp_apply]; rw [← pow_mul, Nat.cast_mul]; field_simp [hk_pos.ne', hn0]

/-- Example  (part 2b): translation length is a partial quasimorphism relative
to the norm. -/
theorem translationLength_isPartialQuasimorphism (hbi : IsBiInvariantMetric G) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) (translationLength (G := G)) := by
  obtain ⟨D, hD0, hD⟩ := biInvariantNorm_isPartialQuasimorphism hbi
  refine ⟨D + 2, by linarith, fun g h ↦ ?_⟩
  refine le_of_tendsto (((tendsto_translationLength hbi (g * h)).sub
    (tendsto_translationLength hbi g)).sub (tendsto_translationLength hbi h)).abs ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmin0 := le_min (biInvariantNorm_nonneg g) (biInvariantNorm_nonneg h)
  have hcomm : |biInvariantNorm ((g * h) ^ n) - biInvariantNorm (g ^ n * h ^ n)| ≤
      2 * (n : ℝ) * min (biInvariantNorm g) (biInvariantNorm h) := by
    have h1 := abs_biInvariantNorm_sub_le ((g * h) ^ n) (g ^ n * h ^ n); rw [dist_comm] at h1
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith [h1, commutator_trick_dist_le hbi g h n]
  have hpqm : |biInvariantNorm (g ^ n * h ^ n) - biInvariantNorm (g ^ n) -
      biInvariantNorm (h ^ n)| ≤ D * (n : ℝ) * min (biInvariantNorm g) (biInvariantNorm h) := by
    have : min (biInvariantNorm (g ^ n)) (biInvariantNorm (h ^ n)) ≤
        (n : ℝ) * min (biInvariantNorm g) (biInvariantNorm h) := by
      rw [mul_min_of_nonneg _ _ hn_pos.le]
      exact min_le_min (hbi.norm_pow_le g n) (hbi.norm_pow_le h n)
    nlinarith [hD (g ^ n) (h ^ n)]
  have htri := abs_add_le (biInvariantNorm ((g * h) ^ n) - biInvariantNorm (g ^ n * h ^ n))
    (biInvariantNorm (g ^ n * h ^ n) - biInvariantNorm (g ^ n) - biInvariantNorm (h ^ n))
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  rw [show (biInvariantNorm ((g * h) ^ n) - biInvariantNorm (g ^ n * h ^ n)) +
      (biInvariantNorm (g ^ n * h ^ n) - biInvariantNorm (g ^ n) - biInvariantNorm (h ^ n)) =
      biInvariantNorm ((g * h) ^ n) - biInvariantNorm (g ^ n) - biInvariantNorm (h ^ n)
      by ring] at htri
  linarith

end ExampleNormQM

/-! ### 3. Example : Standard Walks on `ℤ` -/

section ExampleWalk

/-- A standard walk is a function `w : ℤ → ℤ` with `w 0 = 0` and `|w n - w (n + 1)| = 1` for all
`n : ℤ`. -/
def IsStandardWalk (w : ℤ → ℤ) : Prop :=
  w 0 = 0 ∧ ∀ n : ℤ, |w n - w (n + 1)| = 1

/-- Definitional unfolding of `IsStandardWalk`. -/
theorem isStandardWalk_def (w : ℤ → ℤ) :
    IsStandardWalk w = (w 0 = 0 ∧ ∀ n : ℤ, |w n - w (n + 1)| = 1) := by rfl

@[simp]
theorem isStandardWalk_iff {w : ℤ → ℤ} :
    IsStandardWalk w ↔ w 0 = 0 ∧ ∀ n : ℤ, |w n - w (n + 1)| = 1 := by rfl

private theorem standardWalk_lipschitz_int {w : ℤ → ℤ} (hw : IsStandardWalk w) :
    ∀ a b : ℤ, |w a - w b| ≤ |a - b| := by
  have hstep : ∀ (a : ℤ) (k : ℕ), |w (a + k) - w a| ≤ (k : ℤ) := fun a k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : |w (a + (k + 1 : ℕ)) - w (a + k)| = 1 := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, abs_sub_comm]; exact hw.2 (a + k)
      have htri := abs_add_le (w (a + (k + 1 : ℕ)) - w (a + k)) (w (a + k) - w a)
      rw [sub_add_sub_cancel] at htri; push_cast at h1 htri ⊢; linarith
  intro a b; by_cases hab : b ≤ a
  · have h := hstep b (a - b).toNat
    rw [show b + ((a - b).toNat : ℤ) = a by omega] at h
    rw [abs_of_nonneg (a := a - b) (by omega)]; omega
  · have h := hstep a (b - a).toNat
    rw [show a + ((b - a).toNat : ℤ) = b by omega, abs_sub_comm] at h
    rw [abs_of_neg (a := a - b) (by omega)]; omega

/-- Example  (part 1): every standard walk `w : ℤ → ℤ` is a partial quasimorphism
on `Multiplicative ℤ` relative to `biInvariantNorm`. -/
theorem standardWalk_isPartialQuasimorphism {w : ℤ → ℤ} (hw : IsStandardWalk w) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := Multiplicative ℤ))
      (fun x : Multiplicative ℤ ↦ (w (Multiplicative.toAdd x) : ℝ)) := by
  refine ⟨2, by norm_num, fun x y ↦ ?_⟩
  dsimp only; set a := Multiplicative.toAdd x; set b := Multiplicative.toAdd y
  rw [toAdd_mul, biInvariantNorm_multiplicative_int, biInvariantNorm_multiplicative_int,
    mul_min_of_nonneg _ _ (by norm_num)]
  have hlip : ∀ u v : ℤ, |(w u : ℝ) - (w v : ℝ)| ≤ |(u : ℝ) - (v : ℝ)| := fun u v ↦ by
    exact_mod_cast standardWalk_lipschitz_int hw u v
  refine le_min ?_ ?_
  · have hb1 : |(w (a + b) : ℝ) - (w b : ℝ)| ≤ |(a : ℝ)| := by
      simpa [Int.cast_add] using hlip (a + b) b
    have ha1 : |(w a : ℝ)| ≤ |(a : ℝ)| := by simpa [hw.1] using hlip a 0
    have htri := abs_sub ((w (a + b) : ℝ) - (w b : ℝ)) (w a : ℝ)
    rw [sub_right_comm] at htri; linarith
  · have ha1 : |(w (a + b) : ℝ) - (w a : ℝ)| ≤ |(b : ℝ)| := by
      simpa [Int.cast_add] using hlip (a + b) a
    have hb1 : |(w b : ℝ)| ≤ |(b : ℝ)| := by simpa [hw.1] using hlip b 0
    linarith [abs_sub ((w (a + b) : ℝ) - (w a : ℝ)) (w b : ℝ)]

private def oscWalkStep (n : ℕ) : ℤ :=
  if n = 0 then 1 else if Nat.log 4 n % 2 = 0 then 1 else -1

private def oscWalkNat : ℕ → ℤ
  | 0 => 0
  | n + 1 => oscWalkNat n + oscWalkStep n

private def oscWalk (z : ℤ) : ℤ := oscWalkNat z.natAbs

private theorem oscWalkStep_abs (n : ℕ) : |oscWalkStep n| = 1 := by
  unfold oscWalkStep; split_ifs <;> norm_num

private theorem oscWalk_isStandardWalk : IsStandardWalk oscWalk := by
  refine ⟨rfl, fun z ↦ ?_⟩; unfold oscWalk
  by_cases hz : 0 ≤ z
  · rw [show (z + 1).natAbs = z.natAbs + 1 by omega, oscWalkNat, sub_add_cancel_left, abs_neg]
    exact oscWalkStep_abs z.natAbs
  · rw [show z.natAbs = (z + 1).natAbs + 1 by omega, oscWalkNat, add_sub_cancel_left]
    exact oscWalkStep_abs (z + 1).natAbs

private theorem oscWalkNat_abs_le : ∀ n : ℕ, |oscWalkNat n| ≤ (n : ℤ)
  | 0 => by simp [oscWalkNat]
  | n + 1 => by
    rw [oscWalkNat]; push_cast
    linarith [abs_add_le (oscWalkNat n) (oscWalkStep n), oscWalkNat_abs_le n, oscWalkStep_abs n]

private theorem oscWalkNat_sub_eq_sum :
    ∀ a d : ℕ, oscWalkNat (a + d) - oscWalkNat a = ∑ i ∈ Finset.Ico a (a + d), oscWalkStep i
  | a, 0 => by simp
  | a, d + 1 => by
    have hico : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), ← add_assoc, oscWalkNat]
    linarith [oscWalkNat_sub_eq_sum a d]

private theorem oscWalkNat_block_diff (k : ℕ) :
    oscWalkNat (4 ^ (k + 1)) - oscWalkNat (4 ^ k) =
      (3 * (4 ^ k : ℕ) : ℤ) * (if k % 2 = 0 then 1 else -1) := by
  have hdiff := oscWalkNat_sub_eq_sum (4 ^ k) (3 * 4 ^ k)
  rw [show 4 ^ k + 3 * 4 ^ k = 4 ^ (k + 1) by ring] at hdiff
  have hsub : 4 ^ (k + 1) - 4 ^ k = 3 * 4 ^ k := by rw [pow_succ']; omega
  have hcongr : ∀ i ∈ Finset.Ico (4 ^ k) (4 ^ (k + 1)),
      oscWalkStep i = if k % 2 = 0 then 1 else -1 := fun i hi ↦ by
    have hn0 : i ≠ 0 := by
      have := (Finset.mem_Ico.mp hi).1; have := Nat.one_le_pow k 4 (by norm_num); omega
    simp [oscWalkStep, hn0, (Nat.log_eq_iff (Or.inr ⟨by norm_num, hn0⟩)).mpr (Finset.mem_Ico.mp hi)]
  rw [hdiff, Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, hsub, nsmul_eq_mul]
  push_cast; rfl

private theorem oscWalkNat_high (j : ℕ) :
    (1 / 2 : ℝ) ≤ (oscWalkNat (4 ^ (2 * j + 1)) : ℝ) / ((4 ^ (2 * j + 1) : ℕ) : ℝ) := by
  have hd : oscWalkNat (4 ^ (2 * j + 1)) - oscWalkNat (4 ^ (2 * j)) = 3 * (4 : ℤ) ^ (2 * j) := by
    simpa using oscWalkNat_block_diff (2 * j)
  have hbd := (abs_le.mp (oscWalkNat_abs_le (4 ^ (2 * j)))).1; push_cast at hbd
  have : (2 * (4 : ℝ) ^ (2 * j)) ≤ (oscWalkNat (4 ^ (2 * j + 1)) : ℝ) := by
    exact_mod_cast (by linarith : (2 * (4 : ℤ) ^ (2 * j)) ≤ oscWalkNat (4 ^ (2 * j + 1)))
  rw [le_div_iff₀ (by positivity),
    show ((4 ^ (2 * j + 1) : ℕ) : ℝ) = 4 * (4 : ℝ) ^ (2 * j) by push_cast; ring]; linarith

private theorem oscWalkNat_low (j : ℕ) :
    (oscWalkNat (4 ^ (2 * j + 2)) : ℝ) / ((4 ^ (2 * j + 2) : ℕ) : ℝ) ≤ -(1 / 2 : ℝ) := by
  have hd : oscWalkNat (4 ^ (2 * j + 2)) - oscWalkNat (4 ^ (2 * j + 1)) =
      -(3 * (4 : ℤ) ^ (2 * j + 1)) := by simpa using oscWalkNat_block_diff (2 * j + 1)
  have hbd := (abs_le.mp (oscWalkNat_abs_le (4 ^ (2 * j + 1)))).2; push_cast at hbd
  have : (oscWalkNat (4 ^ (2 * j + 2)) : ℝ) ≤ -(2 * (4 : ℝ) ^ (2 * j + 1)) := by
    exact_mod_cast (by linarith : oscWalkNat (4 ^ (2 * j + 2)) ≤ -(2 * (4 : ℤ) ^ (2 * j + 1)))
  rw [div_le_iff₀ (by positivity),
    show ((4 ^ (2 * j + 2) : ℕ) : ℝ) = 4 * (4 : ℝ) ^ (2 * j + 1) by push_cast; ring]; linarith

private theorem discrete_ivt {f : ℕ → ℝ} {r δ : ℝ} (hδ : 0 ≤ δ) (a : ℕ) :
    ∀ d : ℕ, r ≤ f a → f (a + d) ≤ r →
      (∀ n : ℕ, a ≤ n → n < a + d → |f (n + 1) - f n| ≤ δ) →
      ∃ m : ℕ, a ≤ m ∧ m ≤ a + d ∧ |f m - r| ≤ δ
  | 0, hhi, hlo, _ => by
    rw [add_zero] at hlo
    exact ⟨a, le_rfl, le_rfl, by rw [le_antisymm hlo hhi, sub_self, abs_zero]; exact hδ⟩
  | d + 1, hhi, hlo, hstep => by
    by_cases hmid : f (a + d) ≤ r
    · obtain ⟨m, hm1, hm2, hm3⟩ :=
        discrete_ivt hδ a d hhi hmid fun n hn1 hn2 ↦ hstep n hn1 (by omega)
      exact ⟨m, hm1, by omega, hm3⟩
    · push Not at hmid; rw [← add_assoc] at hlo
      have hs := abs_le.mp (hstep (a + d) (by omega) (by omega))
      exact ⟨a + d + 1, by omega, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem oscWalkNat_ratio_step {n : ℕ} (hn : 1 ≤ n) :
    |(oscWalkNat (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) - (oscWalkNat n : ℝ) / (n : ℝ)| ≤
      2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [show (oscWalkNat (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) - (oscWalkNat n : ℝ) / (n : ℝ) =
      ((oscWalkStep n : ℝ) * (n : ℝ) - (oscWalkNat n : ℝ)) / (((n + 1 : ℕ) : ℝ) * (n : ℝ)) by
      rw [oscWalkNat, Int.cast_add]; field_simp; push_cast; ring,
    abs_div, abs_of_pos (mul_pos hn1_pos hn_pos)]
  have h1 : |(oscWalkStep n : ℝ)| = 1 := by exact_mod_cast oscWalkStep_abs n
  have h2 : |(oscWalkNat n : ℝ)| ≤ (n : ℝ) := by exact_mod_cast oscWalkNat_abs_le n
  have hnum : |(oscWalkStep n : ℝ) * (n : ℝ) - (oscWalkNat n : ℝ)| ≤ 2 * (n : ℝ) := by
    have htri := abs_sub ((oscWalkStep n : ℝ) * (n : ℝ)) (oscWalkNat n : ℝ)
    rw [abs_mul, h1, one_mul, abs_of_pos hn_pos] at htri; linarith
  exact ((div_le_div_of_nonneg_right hnum (mul_pos hn1_pos hn_pos).le).trans
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hn_pos hn_pos)
      (by nlinarith [show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n]))).trans_eq
    (by field_simp)

/-- Example  (part 2): there exists a standard walk `w : ℤ → ℤ` such that
`w(n) / n` admits infinitely many convergent subsequences with pairwise distinct limits. -/
theorem exists_standardWalk_infinitely_many_subseq_limits :
    ∃ (w : ℤ → ℤ) (φ : ℕ → ℕ → ℕ) (L : ℕ → ℝ),
      IsStandardWalk w ∧ (∀ k : ℕ, StrictMono (φ k)) ∧ Function.Injective L ∧
      ∀ k : ℕ, Tendsto (fun j : ℕ ↦ (w (φ k j : ℤ) : ℝ) / (φ k j : ℝ)) atTop (nhds (L k)) := by
  let L : ℕ → ℝ := fun k ↦ 1 / ((k + 2 : ℕ) : ℝ)
  have hpick : ∀ k j : ℕ, ∃ m : ℕ, 4 ^ (2 * j + 1) ≤ m ∧ m ≤ 4 ^ (2 * j + 2) ∧
      |(oscWalk (m : ℤ) : ℝ) / (m : ℝ) - L k| ≤ 2 / ((4 ^ (2 * j + 1) : ℕ) : ℝ) := fun k j ↦ by
    have hL_hi : L k ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 2))
    have hL_lo : -(1 / 2 : ℝ) ≤ L k := by linarith [show 0 ≤ L k by dsimp only [L]; positivity]
    have hsp : 4 ^ (2 * j + 1) + 3 * 4 ^ (2 * j + 1) = 4 ^ (2 * j + 2) := by ring
    obtain ⟨m, hm1, hm2, hm3⟩ := discrete_ivt
      (f := fun n : ℕ ↦ (oscWalkNat n : ℝ) / (n : ℝ)) (r := L k)
      (δ := 2 / ((4 ^ (2 * j + 1) : ℕ) : ℝ)) (by positivity)
      (4 ^ (2 * j + 1)) (3 * 4 ^ (2 * j + 1)) (hL_hi.trans (oscWalkNat_high j))
      (by rw [hsp]; exact (oscWalkNat_low j).trans hL_lo)
      fun n hn1 _ ↦ (oscWalkNat_ratio_step
        ((Nat.one_le_pow (2 * j + 1) 4 (by norm_num)).trans hn1)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn1))
    exact ⟨m, hm1, by omega, by simpa [oscWalk] using hm3⟩
  let φ : ℕ → ℕ → ℕ := fun k j ↦ Classical.choose (hpick k j)
  refine ⟨oscWalk, φ, L, oscWalk_isStandardWalk, ?_, ?_, ?_⟩
  · intro k; refine strictMono_nat_of_lt_succ fun j ↦ ?_; dsimp only [φ]
    have := (Classical.choose_spec (hpick k j)).2.1
    have := (Classical.choose_spec (hpick k (j + 1))).1
    have := Nat.pow_lt_pow_right (a := 4) (by norm_num) (show 2 * j + 2 < 2 * (j + 1) + 1 by omega)
    omega
  · intro k₁ k₂ hEq; dsimp only [L] at hEq
    have h1 : ((k₁ + 2 : ℕ) : ℝ) = ((k₂ + 2 : ℕ) : ℝ) := by field_simp at hEq; linarith
    exact_mod_cast Nat.add_right_cancel (by exact_mod_cast h1 : k₁ + 2 = k₂ + 2)
  · intro k; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun j ↦ 2 / ((4 ^ (2 * j + 1) : ℕ) : ℝ))
      (Eventually.of_forall fun j ↦ by
        dsimp only [φ]; simpa [Real.norm_eq_abs] using (Classical.choose_spec (hpick k j)).2.2) ?_
    have hgrow : Tendsto (fun j : ℕ ↦ ((4 ^ (2 * j + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ by
        exact_mod_cast (by omega : j ≤ 2 * j + 1).trans (Nat.lt_pow_self (by norm_num)).le)
        tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hgrow

end ExampleWalk

/-! ### 4. Proposition  and Refutation of Homogeneity -/

section UltraHomogenisation

section Defs

variable {G : Type*} [Group G]

/-- The ultrafilter homogenisation `f_ω(g) = lim_ω f(g^n) / n` along an ultrafilter `ω` on `ℕ`. -/
noncomputable def ultraHomogenisation (ω : Ultrafilter ℕ) (f : G → ℝ) (g : G) : ℝ :=
  (ω : Filter ℕ).limUnder (fun n : ℕ ↦ f (g ^ n) / (n : ℝ))

/-- Definitional unfolding of `ultraHomogenisation`. -/
theorem ultraHomogenisation_def (ω : Ultrafilter ℕ) (f : G → ℝ) (g : G) :
    ultraHomogenisation ω f g = (ω : Filter ℕ).limUnder (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) := by rfl

end Defs

variable {G : Type*} [Group G] [MetricSpace G]

private theorem isLipschitzOnGroup_pow_bound (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ g h : G, |f g - f h| ≤ C * dist g h) (g : G) (n : ℕ) :
    |f (g ^ n)| ≤ C * (n : ℝ) * biInvariantNorm g + |f 1| := by
  have h1 := hf (g ^ n) 1; rw [← biInvariantNorm_def] at h1
  have h3 : |f (g ^ n)| ≤ |f (g ^ n) - f 1| + |f 1| := by
    simpa [sub_add_cancel] using abs_add_le (f (g ^ n) - f 1) (f 1)
  nlinarith [hbi.norm_pow_le g n]

/-- Every Lipschitz function on a bi-invariant metric group has a convergent ultralimit
`f(g^n) / n → ultraHomogenisation ω f g` along any ultrafilter `ω` on `ℕ`. -/
theorem tendsto_ultraHomogenisation (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) (ω : Ultrafilter ℕ) (g : G) :
    Tendsto (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) (ω : Filter ℕ)
      (nhds (ultraHomogenisation ω f g)) := by
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  refine (Bornology.isBounded_range_of_forall_norm_le_of_ge (N := 1)
    (M := C * biInvariantNorm g + |f 1|) fun n hn ↦ ?_).tendsto_limUnder_ultrafilter ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  nlinarith [isLipschitzOnGroup_pow_bound hbi hC.le hflip g n, abs_nonneg (f 1)]

private theorem lipschitz_pow_defect_le (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y : G, |f x - f y| ≤ C * dist x y) (g h : G) (n : ℕ) :
    |f ((g * h) ^ n) - f (g ^ n) - f (h ^ n)| ≤
      4 * C * (n : ℝ) * min (biInvariantNorm g) (biInvariantNorm h) + |f 1| := by
  have hmin0 := le_min (biInvariantNorm_nonneg g) (biInvariantNorm_nonneg h)
  have hcomm : |f ((g * h) ^ n) - f (g ^ n * h ^ n)| ≤
      2 * C * (n : ℝ) * min (biInvariantNorm g) (biInvariantNorm h) := by
    have h1 := hf ((g * h) ^ n) (g ^ n * h ^ n); rw [dist_comm] at h1
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have := mul_le_mul_of_nonneg_left (commutator_trick_dist_le hbi g h n) hC
    nlinarith [mul_nonneg hC hmin0]
  have hmid : |f (g ^ n * h ^ n) - f (g ^ n) - f (h ^ n)| ≤
      2 * C * (n : ℝ) * min (biInvariantNorm g) (biInvariantNorm h) + |f 1| := by
    rw [mul_min_of_nonneg _ _ (by positivity), min_add]; refine le_min ?_ ?_
    · have h1 := hf (g ^ n * h ^ n) (h ^ n)
      rw [show dist (g ^ n * h ^ n) (h ^ n) = biInvariantNorm (g ^ n) by
        simpa [biInvariantNorm_def] using hbi.dist_mul_right (h ^ n) (g ^ n) 1] at h1
      have htri := abs_sub (f (g ^ n * h ^ n) - f (h ^ n)) (f (g ^ n))
      rw [sub_right_comm] at htri
      nlinarith [hbi.norm_pow_le g n, isLipschitzOnGroup_pow_bound hbi hC hf g n]
    · have h1 := hf (g ^ n * h ^ n) (g ^ n)
      rw [show dist (g ^ n * h ^ n) (g ^ n) = biInvariantNorm (h ^ n) by
        simpa [biInvariantNorm_def] using hbi.dist_mul_left (g ^ n) (h ^ n) 1] at h1
      nlinarith [abs_sub (f (g ^ n * h ^ n) - f (g ^ n)) (f (h ^ n)),
        hbi.norm_pow_le h n, isLipschitzOnGroup_pow_bound hbi hC hf h n]
  have htri := abs_add_le (f ((g * h) ^ n) - f (g ^ n * h ^ n))
    (f (g ^ n * h ^ n) - f (g ^ n) - f (h ^ n))
  rw [show (f ((g * h) ^ n) - f (g ^ n * h ^ n)) + (f (g ^ n * h ^ n) - f (g ^ n) - f (h ^ n)) =
    f ((g * h) ^ n) - f (g ^ n) - f (h ^ n) by ring] at htri
  linarith

/-- Proposition  (sound part 1): for any Lipschitz function `f` on a
bi-invariant metric group and any free ultrafilter `ω` on `ℕ`, `ultraHomogenisation ω f` is a
partial quasimorphism relative to `biInvariantNorm`. -/
theorem ultraHomogenisation_isPartialQuasimorphism (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) (ultraHomogenisation ω f) := by
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  refine ⟨4 * C, by linarith, fun g h ↦ ?_⟩
  have hrhs : Tendsto
      (fun n : ℕ ↦ 4 * C * min (biInvariantNorm g) (biInvariantNorm h) + |f 1| / (n : ℝ))
      (ω : Filter ℕ) (nhds (4 * C * min (biInvariantNorm g) (biInvariantNorm h))) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat |f 1|).mono_left hω.le_atTop)
  refine le_of_tendsto_of_tendsto
    (((tendsto_ultraHomogenisation hbi hf ω (g * h)).sub
      (tendsto_ultraHomogenisation hbi hf ω g)).sub (tendsto_ultraHomogenisation hbi hf ω h)).abs
    hrhs ?_
  filter_upwards [hω.le_atTop (eventually_ge_atTop 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hn_pos]
  exact (div_le_div_of_nonneg_right (lipschitz_pow_defect_le hbi hC.le hflip g h n)
    hn_pos.le).trans_eq (by rw [add_div]; congr 1; field_simp [hn_pos.ne'])

/-- Proposition  (sound part 2): if `f` is antisymmetric and Lipschitz on a
bi-invariant metric group, then `ultraHomogenisation ω f` is antisymmetric. -/
theorem ultraHomogenisation_isAntisymmetric (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) (hanti : IsAntisymmetric f) (ω : Ultrafilter ℕ) :
    IsAntisymmetric (ultraHomogenisation ω f) := by
  rw [isAntisymmetric_iff]; intro g
  exact tendsto_nhds_unique (tendsto_ultraHomogenisation hbi hf ω g⁻¹)
    ((tendsto_ultraHomogenisation hbi hf ω g).neg.congr fun n ↦ by
      rw [inv_pow, isAntisymmetric_iff.mp hanti (g ^ n), neg_div])

/-- Every Lipschitz function `f` on a bi-invariant metric group satisfying `f 1 = 0` is a partial
quasimorphism relative to `biInvariantNorm`. -/
theorem IsLipschitzOnGroup.isPartialQuasimorphism (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) (hf1 : f 1 = 0) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f := by
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  refine ⟨2 * C, by linarith, fun g h ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ (by linarith)]; refine le_min ?_ ?_
  · have ha := hflip (g * h) h
    rw [show dist (g * h) h = biInvariantNorm g by
      simpa [biInvariantNorm_def] using hbi.dist_mul_right h g 1] at ha
    have hb : |f g| ≤ C * biInvariantNorm g := by simpa [hf1, biInvariantNorm_def] using hflip g 1
    have htri := abs_sub (f (g * h) - f h) (f g); rw [sub_right_comm] at htri; linarith
  · have ha := hflip (g * h) g
    rw [show dist (g * h) g = biInvariantNorm h by
      simpa [biInvariantNorm_def] using hbi.dist_mul_left g h 1] at ha
    have hb : |f h| ≤ C * biInvariantNorm h := by simpa [hf1, biInvariantNorm_def] using hflip h 1
    linarith [abs_sub (f (g * h) - f g) (f h)]

/-- No free ultrafilter on `ℕ` is invariant under multiplication by `2`. -/
theorem not_exists_mul_two_invariant_free_ultrafilter :
    ¬ ∃ ω : Ultrafilter ℕ, ω.IsFree ∧
      ∀ A : Set ℕ, A ∈ (ω : Filter ℕ) ↔ (fun n ↦ 2 * n) '' A ∈ (ω : Filter ℕ) := by
  rintro ⟨ω, hω, hinv⟩
  let E : Set ℕ := {n : ℕ | 0 < n ∧ n.factorization 2 % 2 = 0}
  let O : Set ℕ := {n : ℕ | 0 < n ∧ n.factorization 2 % 2 = 1}
  have hdisj : E ∩ O = ∅ := by
    ext n; simp only [E, O, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    omega
  have hmul2 : ∀ n : ℕ, 0 < n → (2 * n).factorization 2 = n.factorization 2 + 1 := fun n hn ↦ by
    rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]; omega
  have hbot : E ∈ (ω : Filter ℕ) → O ∈ (ω : Filter ℕ) → False := fun hE hO ↦
    ω.neBot.ne (Filter.empty_mem_iff_bot.mp (hdisj ▸ Filter.inter_mem hE hO))
  rcases ω.mem_or_compl_mem E with hE | hEc
  · refine hbot hE (Filter.mem_of_superset ((hinv E).mp hE) ?_)
    rintro _ ⟨n, ⟨hn0, hne⟩, rfl⟩; change 0 < 2 * n ∧ (2 * n).factorization 2 % 2 = 1
    rw [hmul2 n hn0]; omega
  · have hO : O ∈ (ω : Filter ℕ) :=
      Filter.mem_of_superset (Filter.inter_mem (hω.le_atTop (eventually_ge_atTop 1)) hEc)
        fun n ⟨hn0, hnE⟩ ↦
          ⟨hn0, by have : n.factorization 2 % 2 ≠ 0 := fun h0 ↦ hnE ⟨hn0, h0⟩; omega⟩
    refine hbot (Filter.mem_of_superset ((hinv O).mp hO) ?_) hO
    rintro _ ⟨n, ⟨hn0, hno⟩, rfl⟩; change 0 < 2 * n ∧ (2 * n).factorization 2 % 2 = 0
    rw [hmul2 n hn0]; omega

/-- Counterexample function on `Multiplicative ℤ` refuting the homogeneity claim in
Proposition : `k ↦ k * sin(π * log |k| / log 2)` for `k ≠ 0` and `0` at `0`.
-/
noncomputable def oscLipschitz (x : Multiplicative ℤ) : ℝ :=
  let k := Multiplicative.toAdd x
  if k = 0 then 0 else (k : ℝ) * Real.sin (Real.pi * Real.log |(k : ℝ)| / Real.log 2)

/-- Definitional unfolding of `oscLipschitz`. -/
theorem oscLipschitz_def (x : Multiplicative ℤ) :
    oscLipschitz x = (let k := Multiplicative.toAdd x
      if k = 0 then 0 else (k : ℝ) * Real.sin (Real.pi * Real.log |(k : ℝ)| / Real.log 2)) := by
  rfl

@[simp]
theorem oscLipschitz_one : oscLipschitz 1 = 0 := by simp [oscLipschitz_def]

theorem oscLipschitz_isAntisymmetric : IsAntisymmetric oscLipschitz := by
  rw [isAntisymmetric_iff]; intro x
  rw [oscLipschitz_def, oscLipschitz_def, toAdd_inv]
  by_cases hx : Multiplicative.toAdd x = 0 <;> simp [hx]

private noncomputable def oscReal (t : ℝ) : ℝ := t * Real.sin (Real.pi * Real.log t / Real.log 2)

private theorem oscReal_lipschitz_Ici_one :
    ∀ x ∈ Ici (1 : ℝ), ∀ y ∈ Ici (1 : ℝ),
      |oscReal x - oscReal y| ≤ (1 + Real.pi / Real.log 2) * |x - y| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt oscReal
      (Real.sin (Real.pi * Real.log t / Real.log 2) +
        (Real.pi / Real.log 2) * Real.cos (Real.pi * Real.log t / Real.log 2)) (Ici 1) t :=
    fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hsin := (((Real.hasDerivAt_log ht0.ne').const_mul Real.pi).div_const (Real.log 2)).sin
      exact (((hasDerivAt_id' t).mul hsin).congr_deriv (by field_simp [ht0.ne'])).hasDerivWithinAt
  have hbound : ∀ t ∈ Ici (1 : ℝ),
      ‖Real.sin (Real.pi * Real.log t / Real.log 2) +
        (Real.pi / Real.log 2) * Real.cos (Real.pi * Real.log t / Real.log 2)‖ ≤
        1 + Real.pi / Real.log 2 := fun t _ ↦ by
    rw [Real.norm_eq_abs]
    have htri := abs_add_le (Real.sin (Real.pi * Real.log t / Real.log 2))
      ((Real.pi / Real.log 2) * Real.cos (Real.pi * Real.log t / Real.log 2))
    rw [abs_mul, abs_of_nonneg (div_nonneg Real.pi_pos.le hlog2.le)] at htri
    nlinarith [Real.abs_sin_le_one (Real.pi * Real.log t / Real.log 2),
      Real.abs_cos_le_one (Real.pi * Real.log t / Real.log 2),
      div_nonneg Real.pi_pos.le hlog2.le]
  intro x hx y hy
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici 1) hy hx

theorem oscLipschitz_isLipschitzOnGroup : IsLipschitzOnGroup oscLipschitz := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 1 + Real.pi / Real.log 2
  have hC1 : 1 ≤ C := by linarith [div_nonneg Real.pi_pos.le hlog2.le]
  rw [isLipschitzOnGroup_iff]; refine ⟨C, by linarith, fun x y ↦ ?_⟩
  rw [dist_multiplicative_int]
  set a := Multiplicative.toAdd x; set b := Multiplicative.toAdd y
  have hval_abs : ∀ z : Multiplicative ℤ,
      |oscLipschitz z| ≤ |((Multiplicative.toAdd z : ℤ) : ℝ)| := fun z ↦ by
    rw [oscLipschitz_def]; by_cases hz : Multiplicative.toAdd z = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hopp : (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) →
      |oscLipschitz x - oscLipschitz y| ≤ C * |(a : ℝ) - (b : ℝ)| := fun hsign ↦ by
    have habs : |(a : ℝ) - (b : ℝ)| = |(a : ℝ)| + |(b : ℝ)| := by
      rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ a - b)),
          abs_of_nonneg (by exact_mod_cast ha), abs_of_nonpos (by exact_mod_cast hb)]; ring
      · rw [abs_of_nonpos (by exact_mod_cast (by omega : a - b ≤ 0)),
          abs_of_nonpos (by exact_mod_cast ha), abs_of_nonneg (by exact_mod_cast hb)]; ring
    exact (abs_sub _ _).trans <| (add_le_add (hval_abs x) (hval_abs y)).trans <|
      habs ▸ le_mul_of_one_le_left (abs_nonneg _) hC1
  have hpos : ∀ z : Multiplicative ℤ, 1 ≤ Multiplicative.toAdd z →
      oscLipschitz z = oscReal ((Multiplicative.toAdd z : ℤ) : ℝ) := fun z hz ↦ by
    have hz0 : (0 : ℝ) < ((Multiplicative.toAdd z : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < Multiplicative.toAdd z)
    rw [oscLipschitz_def]; simp [show Multiplicative.toAdd z ≠ 0 by omega, abs_of_pos hz0, oscReal]
  by_cases hap : 1 ≤ a
  · by_cases hbp : 1 ≤ b
    · rw [hpos x hap, hpos y hbp]
      exact oscReal_lipschitz_Ici_one a (mem_Ici.mpr (by exact_mod_cast hap)) b
        (mem_Ici.mpr (by exact_mod_cast hbp))
    · exact hopp (Or.inl ⟨by omega, by omega⟩)
  · by_cases han : a ≤ -1
    · by_cases hbn : b ≤ -1
      · have hx1 : 1 ≤ Multiplicative.toAdd x⁻¹ := by rw [toAdd_inv]; omega
        have hy1 : 1 ≤ Multiplicative.toAdd y⁻¹ := by rw [toAdd_inv]; omega
        have hanti := isAntisymmetric_iff.mp oscLipschitz_isAntisymmetric
        rw [show oscLipschitz x - oscLipschitz y = oscLipschitz y⁻¹ - oscLipschitz x⁻¹ by
          linarith [hanti x, hanti y], hpos y⁻¹ hy1, hpos x⁻¹ hx1, toAdd_inv, toAdd_inv]
        simpa [Int.cast_neg, sub_neg_eq_add, neg_add_eq_sub] using
          oscReal_lipschitz_Ici_one (-(b : ℝ)) (mem_Ici.mpr (by exact_mod_cast (by omega : 1 ≤ -b)))
            (-(a : ℝ)) (mem_Ici.mpr (by exact_mod_cast (by omega : 1 ≤ -a)))
      · exact hopp (Or.inr ⟨by omega, by omega⟩)
    · exact hopp (if hb : 0 ≤ b then Or.inr ⟨by omega, hb⟩ else Or.inl ⟨by omega, by omega⟩)

theorem oscLipschitz_isPartialQuasimorphism :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := Multiplicative ℤ)) oscLipschitz :=
  oscLipschitz_isLipschitzOnGroup.isPartialQuasimorphism
    isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric oscLipschitz_one

private theorem oscLipschitz_pow_div_eq (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    oscLipschitz ((Multiplicative.ofAdd (k : ℤ)) ^ n) / (n : ℝ) =
      (k : ℝ) * Real.sin (Real.pi * Real.log ((k : ℝ) * (n : ℝ)) / Real.log 2) := by
  have hpow : Multiplicative.toAdd ((Multiplicative.ofAdd (k : ℤ)) ^ n) = (n : ℤ) * (k : ℤ) := by
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
  rw [oscLipschitz_def, hpow]
  simp only [show (n : ℤ) * (k : ℤ) ≠ 0 by positivity, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
  rw [mul_comm (n : ℝ) (k : ℝ), abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) * (n : ℝ))]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

private theorem ultraHomogenisation_oscLipschitz_double (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    (k : ℕ) (hk : 1 ≤ k) :
    ultraHomogenisation ω oscLipschitz (Multiplicative.ofAdd ((2 * k : ℕ) : ℤ)) =
      -2 * ultraHomogenisation ω oscLipschitz (Multiplicative.ofAdd (k : ℤ)) := by
  have hbi := isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine tendsto_nhds_unique
    (tendsto_ultraHomogenisation hbi oscLipschitz_isLipschitzOnGroup ω
      (Multiplicative.ofAdd ((2 * k : ℕ) : ℤ)))
    (((tendsto_ultraHomogenisation hbi oscLipschitz_isLipschitzOnGroup ω
      (Multiplicative.ofAdd (k : ℤ))).const_mul (-2)).congr' ?_)
  filter_upwards [hω.le_atTop (eventually_ge_atTop 1)] with n hn
  rw [oscLipschitz_pow_div_eq k hk hn, oscLipschitz_pow_div_eq (2 * k) (by omega) hn]
  have hkn : (0 : ℝ) < (k : ℝ) * (n : ℝ) := by positivity
  rw [show ((2 * k : ℕ) : ℝ) * (n : ℝ) = 2 * ((k : ℝ) * (n : ℝ)) by push_cast; ring,
    Real.log_mul (by norm_num) hkn.ne',
    show Real.pi * (Real.log 2 + Real.log ((k : ℝ) * (n : ℝ))) / Real.log 2 =
      Real.pi * Real.log ((k : ℝ) * (n : ℝ)) / Real.log 2 + Real.pi by field_simp [hlog2]; ring,
    Real.sin_add_pi]
  push_cast; ring

/-- Refutation of Proposition  (homogeneity claim): for every free ultrafilter
`ω` on `ℕ`, `ultraHomogenisation ω oscLipschitz` is not homogeneous (`IsSemiHomogeneous`). -/
theorem refutation_proposition_homo_pqm_homogeneity (ω : Ultrafilter ℕ) (hω : ω.IsFree) :
    ¬ Group.IsSemiHomogeneous (ultraHomogenisation ω oscLipschitz) := by
  intro hhom
  have hbi := isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric
  have hsin : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ ↦ Real.sin (Real.pi * Real.log ((k : ℝ) * (n : ℝ)) / Real.log 2))
        (ω : Filter ℕ) (nhds 0) := fun k hk ↦ by
    have hzero : ultraHomogenisation ω oscLipschitz (Multiplicative.ofAdd (k : ℤ)) = 0 := by
      have hdbl := ultraHomogenisation_oscLipschitz_double ω hω k hk
      have hpow2 : Multiplicative.ofAdd ((2 * k : ℕ) : ℤ) =
          (Multiplicative.ofAdd (k : ℤ)) ^ (2 : ℕ) := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul]; push_cast; rfl
      rw [hpow2, hhom _ 2] at hdbl; norm_num at hdbl; linarith
    have h := tendsto_ultraHomogenisation hbi oscLipschitz_isLipschitzOnGroup ω
      (Multiplicative.ofAdd (k : ℤ))
    rw [hzero] at h
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h' := h.const_mul ((k : ℝ)⁻¹); rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [hω.le_atTop (eventually_ge_atTop 1)] with n hn
    rw [oscLipschitz_pow_div_eq k hk hn, inv_mul_cancel_left₀ hk0]
  have hs1 : Tendsto (fun n : ℕ ↦ Real.sin (Real.pi * Real.log (n : ℝ) / Real.log 2))
      (ω : Filter ℕ) (nhds 0) := by simpa using hsin 1 le_rfl
  have hs3 : Tendsto (fun n : ℕ ↦ Real.sin (Real.pi * Real.log (3 * (n : ℝ)) / Real.log 2))
      (ω : Filter ℕ) (nhds 0) := by simpa using hsin 3 (by norm_num)
  let cseq : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * Real.log (n : ℝ) / Real.log 2)
  set C₀ : ℝ := (ω : Filter ℕ).limUnder cseq
  have hc : Tendsto cseq (ω : Filter ℕ) (nhds C₀) :=
    (Bornology.isBounded_range_of_forall_norm_le_of_ge (N := 0) (M := 1) fun n _ ↦ by
      simpa [cseq, Real.norm_eq_abs] using Real.abs_cos_le_one _).tendsto_limUnder_ultrafilter ω
  have hC0_ne : C₀ ≠ 0 := by
    have h := tendsto_nhds_unique ((hs1.pow 2).add (hc.pow 2))
      (tendsto_const_nhds.congr fun n ↦ (Real.sin_sq_add_cos_sq _).symm)
    intro h0; rw [h0] at h; norm_num at h
  have hadd : Tendsto (fun n : ℕ ↦ Real.sin (Real.pi * Real.log (3 * (n : ℝ)) / Real.log 2))
      (ω : Filter ℕ) (nhds (C₀ * Real.sin (Real.pi * Real.log 3 / Real.log 2))) := by
    have hcomb := (hs1.mul_const (Real.cos (Real.pi * Real.log 3 / Real.log 2))).add
      (hc.mul_const (Real.sin (Real.pi * Real.log 3 / Real.log 2)))
    rw [zero_mul, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hω.le_atTop (eventually_ge_atTop 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.log_mul (by norm_num) hn0,
      show Real.pi * (Real.log 3 + Real.log (n : ℝ)) / Real.log 2 =
        Real.pi * Real.log (n : ℝ) / Real.log 2 + Real.pi * Real.log 3 / Real.log 2 by
        field_simp [hlog2]; ring, Real.sin_add]
  have hsin3_eq : Real.sin (Real.pi * Real.log 3 / Real.log 2) = 0 :=
    (mul_eq_zero.mp (tendsto_nhds_unique hadd hs3)).resolve_left hC0_ne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ_lo : Real.pi < Real.pi * Real.log 3 / Real.log 2 := by
    simpa [mul_div_assoc] using mul_lt_mul_of_pos_left
      ((one_lt_div hlog2_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3)))
      Real.pi_pos
  have hθ_hi : Real.pi * Real.log 3 / Real.log 2 < 2 * Real.pi := by
    have hlt2 : Real.log 3 < 2 * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)
    linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ hlog2_pos).mpr hlt2) Real.pi_pos,
      mul_div_assoc Real.pi (Real.log 3) (Real.log 2)]
  rw [show Real.pi * Real.log 3 / Real.log 2 =
      (Real.pi * Real.log 3 / Real.log 2 - Real.pi) + Real.pi by ring, Real.sin_add_pi] at hsin3_eq
  linarith [Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * Real.log 3 / Real.log 2 - Real.pi)
    (by linarith) (by linarith)]

/-- Direct refutation of Proposition  under its stated hypothesis
`IsLinearUltrafilter ω`. -/
theorem refutation_proposition_homo_pqm_linear (ω : Ultrafilter ℕ) (hω : IsLinearUltrafilter ω) :
    ¬ Group.IsSemiHomogeneous (ultraHomogenisation ω oscLipschitz) :=
  refutation_proposition_homo_pqm_homogeneity ω (isLinearUltrafilter_iff.mp hω).1

end UltraHomogenisation

/-! ### 5. Valid Homogenisation via Logarithmic Cesàro Ultralimit -/

section LogCesaroHomogenisation

/-- The `N`-th harmonic sum `H_N = ∑_{m = 1}^N 1 / m`. -/
noncomputable def harmonicSum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)

/-- Definitional unfolding of `harmonicSum`. -/
theorem harmonicSum_def (N : ℕ) :
    harmonicSum N = ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by rfl

private theorem icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem harmonicSum_eq_range (N : ℕ) :
    harmonicSum N = ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) := by
  rw [harmonicSum_def]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [icc_one_succ, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]
    push_cast; rfl

private theorem harmonicSum_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicSum N := by
  rw [harmonicSum_def]
  exact Finset.sum_pos (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; positivity)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩

private theorem tendsto_harmonicSum_atTop : Tendsto harmonicSum atTop atTop := by
  rw [show harmonicSum = fun n ↦ ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) from
    funext harmonicSum_eq_range]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

private theorem sum_Icc_sub_Icc_eq_Ioc {a b : ℕ} (hab : a ≤ b) (F : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 b, F m - ∑ m ∈ Finset.Icc 1 a, F m = ∑ m ∈ Finset.Ioc a b, F m := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [Finset.mem_Icc] at hm1; simp only [Finset.mem_Ioc] at hm2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private theorem harmonicSum_mul_sub_le {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    harmonicSum (k * N) - harmonicSum N ≤ (k : ℝ) := by
  rw [harmonicSum_def, harmonicSum_def, sum_Icc_sub_Icc_eq_Ioc (Nat.le_mul_of_pos_left N hk)]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ) / (N : ℝ)) fun m hm ↦
    one_div_le_one_div_of_le (by exact_mod_cast hN)
      (by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le)).trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (show ((k * N - N : ℕ) : ℝ) ≤ ((k * N : ℕ) : ℝ) by exact_mod_cast Nat.sub_le (k * N) N)
    (by positivity)).trans_eq ?_
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [Nat.cast_mul]; field_simp [hN0]

private theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _; rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [icc_one_succ, Finset.sum_insert (by simp)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [show (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) by
            have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            field_simp [hn_pos.ne', this.ne']; push_cast; ring]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        linarith [ih hn1]
  rcases eq_or_ne N 0 with rfl | hN0
  · norm_num
  · linarith [htele N (Nat.pos_of_ne_zero hN0), show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

section Defs

variable {G : Type*} [Group G]

/-- The `N`-th logarithmic Cesàro average `(∑_{m = 1}^N f(g^m) / m^2) / H_N`. -/
noncomputable def logCesaroAvg (f : G → ℝ) (g : G) (N : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 N, f (g ^ m) / ((m : ℝ) ^ 2)) / harmonicSum N

/-- Definitional unfolding of `logCesaroAvg`. -/
theorem logCesaroAvg_def (f : G → ℝ) (g : G) (N : ℕ) :
    logCesaroAvg f g N =
      (∑ m ∈ Finset.Icc 1 N, f (g ^ m) / ((m : ℝ) ^ 2)) / harmonicSum N := by rfl

/-- The logarithmic Cesàro ultralimit homogenisation `lim_ω (∑_{m = 1}^N f(g^m) / m^2) / H_N`. -/
noncomputable def logCesaroHomogenisation (ω : Ultrafilter ℕ) (f : G → ℝ) (g : G) : ℝ :=
  (ω : Filter ℕ).limUnder (logCesaroAvg f g)

/-- Definitional unfolding of `logCesaroHomogenisation`. -/
theorem logCesaroHomogenisation_def (ω : Ultrafilter ℕ) (f : G → ℝ) (g : G) :
    logCesaroHomogenisation ω f g = (ω : Filter ℕ).limUnder (logCesaroAvg f g) := by rfl

/-- If `f(g^m) = c * m` for all `m ≥ 1`, then `logCesaroHomogenisation ω f g = c` for every free
ultrafilter `ω` on `ℕ`. -/
theorem logCesaroHomogenisation_eq_of_pow_linear {ω : Ultrafilter ℕ} (hω : ω.IsFree) {f : G → ℝ}
    {g : G} {c : ℝ} (hlin : ∀ m : ℕ, 1 ≤ m → f (g ^ m) = c * (m : ℝ)) :
    logCesaroHomogenisation ω f g = c := by
  refine hω.limUnder_eq_of_tendsto_atTop (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [logCesaroAvg_def]
  have hsum : ∑ m ∈ Finset.Icc 1 N, f (g ^ m) / ((m : ℝ) ^ 2) = c * harmonicSum N := by
    rw [harmonicSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [hlin m hm1]; field_simp [hm0]
  rw [hsum, mul_div_cancel_right₀ _ (harmonicSum_pos hN).ne']

end Defs

variable {G : Type*} [Group G] [MetricSpace G]

private theorem abs_pow_div_sq_le (hbi : IsBiInvariantMetric G) {f : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y : G, |f x - f y| ≤ C * dist x y) (g : G) {m : ℕ} (hm : 1 ≤ m) :
    |f (g ^ m) / ((m : ℝ) ^ 2)| ≤ (C * biInvariantNorm g + |f 1|) * ((1 : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [abs_div, abs_of_pos (sq_pos_of_pos hm_pos),
    show (C * biInvariantNorm g + |f 1|) * ((1 : ℝ) / (m : ℝ)) =
      (C * (m : ℝ) * biInvariantNorm g + |f 1| * (m : ℝ)) / ((m : ℝ) ^ 2) by
      field_simp [hm_pos.ne']]
  exact div_le_div_of_nonneg_right
    (by nlinarith [isLipschitzOnGroup_pow_bound hbi hC hf g m, abs_nonneg (f 1)]) (sq_nonneg _)

/-- For a Lipschitz function on a bi-invariant metric group, `logCesaroAvg f g` converges along
every ultrafilter `ω` on `ℕ` to `logCesaroHomogenisation ω f g`. -/
theorem tendsto_logCesaroHomogenisation (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) (ω : Ultrafilter ℕ) (g : G) :
    Tendsto (logCesaroAvg f g) (ω : Filter ℕ) (nhds (logCesaroHomogenisation ω f g)) := by
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  refine (Bornology.isBounded_range_of_forall_norm_le_of_ge (N := 1)
    (M := C * biInvariantNorm g + |f 1|) fun N hN ↦ ?_).tendsto_limUnder_ultrafilter ω
  have hH := harmonicSum_pos hN
  rw [Real.norm_eq_abs, logCesaroAvg_def, abs_div, abs_of_pos hH, div_le_iff₀ hH]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun m hm ↦
    abs_pow_div_sq_le hbi hC.le hflip g (Finset.mem_Icc.mp hm).1).trans_eq
    (by rw [← Finset.mul_sum, harmonicSum_def])

/-- For a Lipschitz function on a bi-invariant metric group and a free ultrafilter `ω`,
`logCesaroHomogenisation ω f` is a partial quasimorphism relative to `biInvariantNorm`. -/
theorem logCesaroHomogenisation_isPartialQuasimorphism (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) (logCesaroHomogenisation ω f) := by
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  refine ⟨4 * C, by linarith, fun g h ↦ ?_⟩
  have hrhs : Tendsto (fun N : ℕ ↦ 4 * C * min (biInvariantNorm g) (biInvariantNorm h) +
        (2 * |f 1|) / harmonicSum N)
      (ω : Filter ℕ) (nhds (4 * C * min (biInvariantNorm g) (biInvariantNorm h))) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds.div_atTop tendsto_harmonicSum_atTop).mono_left hω.le_atTop)
  refine le_of_tendsto_of_tendsto (((tendsto_logCesaroHomogenisation hbi hf ω (g * h)).sub
    (tendsto_logCesaroHomogenisation hbi hf ω g)).sub
    (tendsto_logCesaroHomogenisation hbi hf ω h)).abs hrhs ?_
  filter_upwards [hω.le_atTop (eventually_ge_atTop 1)] with N hN
  have hH := harmonicSum_pos hN
  rw [logCesaroAvg_def, logCesaroAvg_def, logCesaroAvg_def, ← sub_div, ← sub_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hH]
  have hsum : |∑ m ∈ Finset.Icc 1 N, (f ((g * h) ^ m) / ((m : ℝ) ^ 2) -
      f (g ^ m) / ((m : ℝ) ^ 2) - f (h ^ m) / ((m : ℝ) ^ 2))| ≤
      4 * C * min (biInvariantNorm g) (biInvariantNorm h) * harmonicSum N + 2 * |f 1| := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum (g := fun m : ℕ ↦ 4 * C * min (biInvariantNorm g) (biInvariantNorm h) *
        ((1 : ℝ) / (m : ℝ)) + |f 1| * ((1 : ℝ) / ((m : ℝ) ^ 2))) fun m hm ↦ ?_).trans ?_
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [← sub_div, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hm_pos)]
      exact (div_le_div_of_nonneg_right (lipschitz_pow_defect_le hbi hC.le hflip g h m)
        (sq_nonneg _)).trans_eq (by field_simp [hm_pos.ne'])
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, harmonicSum_def]
      nlinarith [sum_inv_sq_le_two N, abs_nonneg (f 1)]
  exact (div_le_div_of_nonneg_right hsum hH.le).trans_eq
    (by rw [add_div, mul_div_cancel_right₀ _ hH.ne'])

private theorem sum_Icc_mul_eq_double_sum {k N : ℕ} (hk : 1 ≤ k) (F : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 (k * N), F r =
      ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range k, F (k * (m - 1) + (j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmul : k * (N + 1) = k * N + k := by ring
    have hsub := sum_Icc_sub_Icc_eq_Ioc (show k * N ≤ k * (N + 1) by omega) F
    rw [icc_one_succ, Finset.sum_insert (by simp), ← ih]
    have hbij : ∑ r ∈ Finset.Ioc (k * N) (k * (N + 1)), F r =
        ∑ j ∈ Finset.range k, F (k * (N + 1 - 1) + (j + 1)) :=
      Finset.sum_bij (fun r _ ↦ r - k * N - 1)
        (fun r hr ↦ by simp only [Finset.mem_Ioc] at hr; simp only [Finset.mem_range]; omega)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ by simp only [Finset.mem_Ioc] at hr₁ hr₂; omega)
        (fun j hj ↦ ⟨k * N + (j + 1), Finset.mem_Ioc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun r hr ↦ by simp only [Finset.mem_Ioc] at hr; rw [Nat.add_sub_cancel]; congr 1; omega)
    linarith

private theorem block_term_diff_le (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y : G, |f x - f y| ≤ C * dist x y) (g : G)
    {k m j : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hjk : j < k) :
    |f (g ^ (k * m)) / (((k * m : ℕ) : ℝ) ^ 2) -
      f (g ^ (k * (m - 1) + (j + 1))) / (((k * (m - 1) + (j + 1) : ℕ) : ℝ) ^ 2)| ≤
      (3 * C * biInvariantNorm g + 2 * |f 1|) * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
  set r : ℕ := k * (m - 1) + (j + 1)
  have hkm_eq : k * (m - 1) + k = k * m := by rw [← mul_add_one, Nat.sub_add_cancel hm]
  have hmr : m ≤ r := by have := Nat.le_mul_of_pos_left (m - 1) hk; omega
  have hr_le : r ≤ k * m := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hkm_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := by positivity
  have ht1 : |f (g ^ (k * m)) - f (g ^ r)| / (((k * m : ℕ) : ℝ) ^ 2) ≤
      C * biInvariantNorm g * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
    have h1 := hf (g ^ (k * m)) (g ^ r)
    rw [show dist (g ^ (k * m)) (g ^ r) = biInvariantNorm (g ^ (k * m - r)) by
      rw [show g ^ (k * m) = g ^ r * g ^ (k * m - r) by rw [← pow_add, Nat.add_sub_of_le hr_le]]
      simpa [biInvariantNorm_def] using hbi.dist_mul_left (g ^ r) (g ^ (k * m - r)) 1] at h1
    have hlip : |f (g ^ (k * m)) - f (g ^ r)| ≤ C * (k : ℝ) * biInvariantNorm g := by
      have : ((k * m - r : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k * m - r ≤ k)
      nlinarith [hbi.norm_pow_le g (k * m - r), mul_nonneg hC (biInvariantNorm_nonneg g)]
    refine ((div_le_div_of_nonneg_right hlip (sq_nonneg _)).trans_eq
      (by rw [Nat.cast_mul]; field_simp [hk_pos.ne', hm_pos.ne'] :
        C * (k : ℝ) * biInvariantNorm g / ((k * m : ℕ) : ℝ) ^ 2 =
          (C * biInvariantNorm g / (k : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2))).trans
      (mul_le_mul_of_nonneg_right
        (div_le_self (mul_nonneg hC (biInvariantNorm_nonneg g)) (by exact_mod_cast hk))
        (by positivity))
  have ht2 : |f (g ^ r)| * |1 / (((k * m : ℕ) : ℝ) ^ 2) - 1 / ((r : ℝ) ^ 2)| ≤
      (2 * C * biInvariantNorm g + 2 * |f 1|) * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
    have hr_leR : (r : ℝ) ≤ (k : ℝ) * m := by exact_mod_cast hr_le
    have hmrR : (m : ℝ) ≤ r := by exact_mod_cast hmr
    have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hdiff_inv : |1 / (((k * m : ℕ) : ℝ) ^ 2) - 1 / ((r : ℝ) ^ 2)| ≤
        2 / ((r : ℝ) ^ 2 * (m : ℝ)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hr_pos)
          (by rw [Nat.cast_mul]; nlinarith))), neg_sub,
        show 1 / ((r : ℝ) ^ 2) - 1 / (((k * m : ℕ) : ℝ) ^ 2) =
          ((((k * m : ℕ) : ℝ) - (r : ℝ)) * (((k * m : ℕ) : ℝ) + (r : ℝ))) /
            ((r : ℝ) ^ 2 * ((k * m : ℕ) : ℝ) ^ 2) by field_simp [hr_pos.ne', hkm_pos.ne']; ring]
      have hsub_le : ((k * m : ℕ) : ℝ) - (r : ℝ) ≤ k := by
        linarith [show ((k * m : ℕ) : ℝ) ≤ (r : ℝ) + k by exact_mod_cast (by omega : k * m ≤ r + k)]
      exact (div_le_div_of_nonneg_right (mul_le_mul hsub_le
        (by rw [Nat.cast_mul]; linarith : ((k * m : ℕ) : ℝ) + (r : ℝ) ≤ 2 * (k : ℝ) * m)
        (add_nonneg hkm_pos.le hr_pos.le) hk_pos.le) (by positivity)).trans_eq
        (by rw [Nat.cast_mul]; field_simp [hk_pos.ne', hm_pos.ne', hr_pos.ne'])
    refine ((mul_le_mul (isLipschitzOnGroup_pow_bound hbi hC hf g r) hdiff_inv (abs_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg hC hr_pos.le) (biInvariantNorm_nonneg g))
        (abs_nonneg _))).trans_eq
      (by field_simp [hr_pos.ne', hm_pos.ne'] :
        (C * (r : ℝ) * biInvariantNorm g + |f 1|) * (2 / ((r : ℝ) ^ 2 * (m : ℝ))) =
          2 * C * biInvariantNorm g / ((r : ℝ) * (m : ℝ)) +
            2 * |f 1| / ((r : ℝ) ^ 2 * (m : ℝ)))).trans <|
      (add_le_add
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hC)
          (biInvariantNorm_nonneg g)) (sq_pos_of_pos hm_pos) (by nlinarith))
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos)
          (by nlinarith))).trans_eq (by ring)
  rw [show f (g ^ (k * m)) / (((k * m : ℕ) : ℝ) ^ 2) - f (g ^ r) / ((r : ℝ) ^ 2) =
      (f (g ^ (k * m)) - f (g ^ r)) / (((k * m : ℕ) : ℝ) ^ 2) +
        f (g ^ r) * (1 / (((k * m : ℕ) : ℝ) ^ 2) - 1 / ((r : ℝ) ^ 2)) by ring]
  have htri := abs_add_le ((f (g ^ (k * m)) - f (g ^ r)) / (((k * m : ℕ) : ℝ) ^ 2))
    (f (g ^ r) * (1 / (((k * m : ℕ) : ℝ) ^ 2) - 1 / ((r : ℝ) ^ 2)))
  rw [abs_div, abs_of_pos (sq_pos_of_pos hkm_pos), abs_mul] at htri; linarith

/-- For a Lipschitz function on a bi-invariant metric group and any free ultrafilter `ω` on `ℕ`,
`logCesaroHomogenisation ω f` is homogeneous (`IsSemiHomogeneous`). -/
theorem logCesaroHomogenisation_isSemiHomogeneous (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    Group.IsSemiHomogeneous (logCesaroHomogenisation ω f) := by
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  intro g k
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, Nat.cast_zero, zero_mul]
    refine hω.limUnder_eq_of_tendsto_atTop
      (squeeze_zero_norm' (a := fun N ↦ (2 * |f 1|) / harmonicSum N) ?_
        (tendsto_const_nhds.div_atTop tendsto_harmonicSum_atTop))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hH := harmonicSum_pos hN
    rw [Real.norm_eq_abs, logCesaroAvg_def, abs_div, abs_of_pos hH]
    refine div_le_div_of_nonneg_right ?_ hH.le
    rw [show ∑ m ∈ Finset.Icc 1 N, f ((1 : G) ^ m) / ((m : ℝ) ^ 2) =
        f 1 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) by
      simp only [one_pow]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      abs_mul, abs_of_nonneg (a := ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    nlinarith [sum_inv_sq_le_two N, abs_nonneg (f 1)]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    set B : ℝ := 2 * (k : ℝ) ^ 2 * (3 * C * biInvariantNorm g + 2 * |f 1|) +
      (k : ℝ) ^ 2 * (C * biInvariantNorm g + |f 1|)
    have hB : ∀ N : ℕ, 1 ≤ N →
        |logCesaroAvg f (g ^ k) N - (k : ℝ) * logCesaroAvg f g N| ≤ B / harmonicSum N := by
      intro N hN; have hH := harmonicSum_pos hN
      rw [logCesaroAvg_def, logCesaroAvg_def, mul_div_assoc', ← sub_div, abs_div, abs_of_pos hH]
      refine div_le_div_of_nonneg_right ?_ hH.le
      set S_kN := ∑ r ∈ Finset.Icc 1 (k * N), f (g ^ r) / ((r : ℝ) ^ 2)
      set S_N := ∑ m ∈ Finset.Icc 1 N, f (g ^ m) / ((m : ℝ) ^ 2)
      set S_pow := ∑ m ∈ Finset.Icc 1 N, f ((g ^ k) ^ m) / ((m : ℝ) ^ 2)
      have hpart1 : |S_pow - (k : ℝ) * S_kN| ≤
          2 * (k : ℝ) ^ 2 * (3 * C * biInvariantNorm g + 2 * |f 1|) := by
        have hSpow : S_pow = (k : ℝ) * ∑ m ∈ Finset.Icc 1 N,
            ∑ _j ∈ Finset.range k, f (g ^ (k * m)) / (((k * m : ℕ) : ℝ) ^ 2) := by
          dsimp only [S_pow]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm0 : (m : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; positivity
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← pow_mul, Nat.cast_mul]
          field_simp [hk_pos.ne', hm0]
        rw [hSpow]; dsimp only [S_kN]
        rw [sum_Icc_mul_eq_double_sum hk (fun r ↦ f (g ^ r) / ((r : ℝ) ^ 2)),
          ← mul_sub, abs_mul, abs_of_pos hk_pos, ← Finset.sum_sub_distrib]
        have hstep : |∑ m ∈ Finset.Icc 1 N, ((∑ _j ∈ Finset.range k,
            f (g ^ (k * m)) / (((k * m : ℕ) : ℝ) ^ 2)) - ∑ j ∈ Finset.range k,
              f (g ^ (k * (m - 1) + (j + 1))) / (((k * (m - 1) + (j + 1) : ℕ) : ℝ) ^ 2))| ≤
            (k : ℝ) * (3 * C * biInvariantNorm g + 2 * |f 1|) *
              ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun m hm ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦
            block_term_diff_le hbi hC.le hflip g hk (Finset.mem_Icc.mp hm).1
              (Finset.mem_range.mp hj)).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
        have := mul_le_mul_of_nonneg_left hstep hk_pos.le
        have hnn : 0 ≤ (k : ℝ) ^ 2 * (3 * C * biInvariantNorm g + 2 * |f 1|) :=
          mul_nonneg (sq_nonneg _)
            (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
              (biInvariantNorm_nonneg g)) (by positivity))
        nlinarith [sum_inv_sq_le_two N]
      have hpart2 : |S_kN - S_N| ≤ (k : ℝ) * (C * biInvariantNorm g + |f 1|) := by
        have hle := Nat.le_mul_of_pos_left N hk
        rw [show S_kN - S_N = ∑ r ∈ Finset.Ioc N (k * N), f (g ^ r) / ((r : ℝ) ^ 2) from
          sum_Icc_sub_Icc_eq_Ioc hle _]
        have hsum : |∑ r ∈ Finset.Ioc N (k * N), f (g ^ r) / ((r : ℝ) ^ 2)| ≤
            (C * biInvariantNorm g + |f 1|) * (harmonicSum (k * N) - harmonicSum N) :=
          ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun r hr ↦
            abs_pow_div_sq_le hbi hC.le hflip g (hN.trans (Finset.mem_Ioc.mp hr).1.le)).trans_eq
            (by rw [← Finset.mul_sum, harmonicSum_def, harmonicSum_def,
              sum_Icc_sub_Icc_eq_Ioc hle (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ))])
        nlinarith [harmonicSum_mul_sub_le hk hN,
          add_nonneg (mul_nonneg hC.le (biInvariantNorm_nonneg g)) (abs_nonneg (f 1))]
      have htri := abs_add_le (S_pow - (k : ℝ) * S_kN) ((k : ℝ) * (S_kN - S_N))
      rw [show (S_pow - (k : ℝ) * S_kN) + (k : ℝ) * (S_kN - S_N) = S_pow - (k : ℝ) * S_N by ring,
        abs_mul, abs_of_pos hk_pos] at htri
      dsimp only [B]; nlinarith
    have hdiff0 : Tendsto (fun N : ℕ ↦ logCesaroAvg f (g ^ k) N - (k : ℝ) * logCesaroAvg f g N)
        (ω : Filter ℕ) (nhds 0) :=
      (squeeze_zero_norm' (a := fun N ↦ B / harmonicSum N)
        (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hB N hN)
        (tendsto_const_nhds.div_atTop tendsto_harmonicSum_atTop)).mono_left hω.le_atTop
    linarith [tendsto_nhds_unique ((tendsto_logCesaroHomogenisation hbi hf ω (g ^ k)).sub
      ((tendsto_logCesaroHomogenisation hbi hf ω g).const_mul (k : ℝ))) hdiff0]

/-- If `f` is antisymmetric and Lipschitz on a bi-invariant metric group, then
`logCesaroHomogenisation ω f` is antisymmetric. -/
theorem logCesaroHomogenisation_isAntisymmetric (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) (hanti : IsAntisymmetric f) (ω : Ultrafilter ℕ) :
    IsAntisymmetric (logCesaroHomogenisation ω f) := by
  rw [isAntisymmetric_iff]; intro g
  refine tendsto_nhds_unique (tendsto_logCesaroHomogenisation hbi hf ω g⁻¹)
    ((tendsto_logCesaroHomogenisation hbi hf ω g).neg.congr fun N ↦ ?_)
  rw [logCesaroAvg_def, logCesaroAvg_def, ← neg_div, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [inv_pow, isAntisymmetric_iff.mp hanti (g ^ m), neg_div]

/-- Norm bound for `logCesaroHomogenisation`: if `|f x - f y| ≤ C * dist x y` and `f 1 = 0`, then
`|logCesaroHomogenisation ω f g| ≤ C * biInvariantNorm g` for every free ultrafilter `ω` on `ℕ`.
-/
theorem logCesaroHomogenisation_abs_le (hbi : IsBiInvariantMetric G) {ω : Ultrafilter ℕ}
    (hω : ω.IsFree) {f : G → ℝ} {C : ℝ} (hf : ∀ x y : G, |f x - f y| ≤ C * dist x y)
    (hf1 : f 1 = 0) (g : G) :
    |logCesaroHomogenisation ω f g| ≤ C * biInvariantNorm g := by
  by_cases hg : g = 1
  · subst hg
    simp [logCesaroHomogenisation_eq_of_pow_linear hω (f := f) (g := 1) (c := 0)
      fun m _ ↦ by simp [hf1]]
  · have hC0 : 0 ≤ C := by
      have h := hf g 1; rw [← biInvariantNorm_def] at h
      nlinarith [abs_nonneg (f g - f 1), biInvariantNorm_pos_of_ne_one hg]
    rw [logCesaroHomogenisation_def, ← Real.norm_eq_abs]
    refine Ultrafilter.norm_limUnder_le ω ?_
    filter_upwards [hω.le_atTop (eventually_ge_atTop 1)] with N hN
    have hH := harmonicSum_pos hN
    rw [Real.norm_eq_abs, logCesaroAvg_def, abs_div, abs_of_pos hH, div_le_iff₀ hH]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum (g := fun m : ℕ ↦ (C * biInvariantNorm g) * ((1 : ℝ) / (m : ℝ)))
        fun m hm ↦ by
          have h := abs_pow_div_sq_le hbi hC0 hf g (Finset.mem_Icc.mp hm).1
          rwa [hf1, abs_zero, add_zero] at h).trans_eq
      (by rw [← Finset.mul_sum, harmonicSum_def])

end LogCesaroHomogenisation

end Papers.arxiv_2204_09373
