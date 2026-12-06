module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Do algebraic numbers follow Khinchin's Law?", arXiv:2208.14359 (v1),
   https://arxiv.org/abs/2208.14359v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.Equidistribution
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Explicit `0.7 ^ n` Gauss–Kuzmin–Lévy CDF Contraction Bound

Proves Lévy's classical geometric contraction base `0.7` for the Gauss map cumulative
distribution function by establishing `0.7`-contraction of `GenContFract.gaussMarkovOp` in the
weighted logarithmic seminorm `|u x - u y| ≤ K * |Real.log (1 + x) - Real.log (1 + y)|` on
`[0, 1]`.

## Main declarations

- `Papers.arxiv_2208_14359.levy_gaussMap_Iic_sub_logb_le`: explicit `(0.7 : ℝ) ^ n`
  Gauss–Kuzmin–Lévy CDF error bound on `s ∈ [0, 1]`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2208_14359

private lemma sum_range_abel_zero_head_aux (δ v : ℕ → ℝ) (hδ0 : δ 0 = 0) :
    ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), (δ j - δ (j + 1)) * v j) =
      (∑ k ∈ Finset.range m, δ (k + 1) * (v (k + 1) - v k)) - δ (m + 1) * v m
  | 0 => by simp [hδ0]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_abel_zero_head_aux δ v hδ0 m, Finset.sum_range_succ]
    ring

private lemma sum_Ico_inv_mul_succ_le {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    (∑ j ∈ Finset.Ico m n, 1 / ((a + j) * (a + j + 1))) ≤ 1 / (a + m) := by
  have hterm : ∀ j : ℕ,
      1 / ((a + (j : ℝ)) * (a + (j : ℝ) + 1)) =
        1 / (a + (j : ℝ)) - 1 / (a + ((j + 1 : ℕ) : ℝ)) := by
    intro j
    have h1 : a + (j : ℝ) ≠ 0 := by positivity
    have h2 : a + ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  by_cases hmn : m ≤ n
  · rw [Finset.sum_Ico_eq_sub _ hmn, Finset.sum_range_sub' (fun k ↦ 1 / (a + k)) n,
      Finset.sum_range_sub' (fun k ↦ 1 / (a + k)) m]
    have hpos : (0 : ℝ) ≤ 1 / (a + n) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private def LogLipOn (K : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |u x - u y| ≤ K * |Real.log (1 + x) - Real.log (1 + y)|

private lemma logLipOn_unit_linear : LogLipOn 2 (fun y : ℝ ↦ 1 + y) := by
  intro x hx y hy
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (Real.log (1 + x))]
    exact this y hy x hx (le_of_not_ge hxy)
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hlog_ge : (x - y) / (1 + x) ≤ Real.log (1 + x) - Real.log (1 + y) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hy1)
    rw [Real.log_div hx1.ne' hy1.ne', inv_div] at h1
    have heq : 1 - (1 + y) / (1 + x) = (x - y) / (1 + x) := by
      field_simp [hx1.ne']
      ring
    linarith
  have hdiff_nn : 0 ≤ x - y := sub_nonneg.mpr hxy
  have hlog_nn : 0 ≤ Real.log (1 + x) - Real.log (1 + y) :=
    sub_nonneg.mpr (Real.log_le_log hy1 (by linarith))
  rw [show (1 + x) - (1 + y) = x - y by ring, abs_of_nonneg hdiff_nn, abs_of_nonneg hlog_nn]
  calc
    x - y = (1 + x) * ((x - y) / (1 + x)) := by field_simp [hx1.ne']
    _ ≤ 2 * (Real.log (1 + x) - Real.log (1 + y)) :=
        mul_le_mul (by linarith [hx.2]) hlog_ge (by positivity) (by norm_num)

private lemma continuousOn_of_logLipOn {K : ℝ} (hK : 0 ≤ K) {u : ℝ → ℝ} (hu : LogLipOn K u) :
    ContinuousOn u (Icc 0 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Icc 0 1) :=
    ContinuousOn.comp Real.continuousOn_log (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  by_cases hK0 : K = 0
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    rw [Real.dist_eq]
    have h0 := hu y hy x hx
    simp only [hK0, zero_mul] at h0
    exact h0.trans_lt hε
  · have hKp : 0 < K := hK.lt_of_ne' hK0
    obtain ⟨δ, hδ, hδ_spec⟩ := (Metric.continuousOn_iff.mp hcont) x hx (ε / K) (div_pos hε hKp)
    refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |u y - u x| ≤ K * |Real.log (1 + y) - Real.log (1 + x)| := hu y hy x hx
      _ < K * (ε / K) :=
        mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hδ_spec y hy hxy) hKp
      _ = ε := mul_div_cancel₀ ε hK0

private lemma log_one_add_branch_sub_le {c : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t) / (((k : ℝ) + t) * ((k : ℝ) + 1 + t)) ≤ c)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hyx : y ≤ x) :
    Real.log (1 + 1 / ((k : ℝ) + y)) - Real.log (1 + 1 / ((k : ℝ) + x)) ≤
      c * (Real.log (1 + x) - Real.log (1 + y)) := by
  let h : ℝ → ℝ := fun t ↦
    c * Real.log (1 + t) + Real.log ((k : ℝ) + 1 + t) - Real.log ((k : ℝ) + t)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt h (c / (1 + t) + 1 / ((k : ℝ) + 1 + t) - 1 / ((k : ℝ) + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hkt1 : (k : ℝ) + 1 + t ≠ 0 := by linarith [ht.1, hk_pos]
    have hkt : (k : ℝ) + t ≠ 0 := by linarith [ht.1, hk_pos]
    have hd1 : HasDerivAt (fun s : ℝ ↦ c * Real.log (1 + s)) (c / (1 + t)) t := by
      have hlog := (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).const_add 1)
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hlog.const_mul c
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log ((k : ℝ) + 1 + s)) (1 / ((k : ℝ) + 1 + t)) t := by
      have hlog := (Real.hasDerivAt_log hkt1).comp t ((hasDerivAt_id t).const_add ((k : ℝ) + 1))
      simpa [Function.comp_def, one_div] using hlog
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.log ((k : ℝ) + s)) (1 / ((k : ℝ) + t)) t := by
      have hlog := (Real.hasDerivAt_log hkt).comp t ((hasDerivAt_id t).const_add (k : ℝ))
      simpa [Function.comp_def, one_div] using hlog
    exact (hd1.add hd2).sub hd3
  have hmono : MonotoneOn h (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv t ht_mem).deriv]
      have ht1 : 0 < 1 + t := by linarith [ht_mem.1]
      have hkt1 : 0 < (k : ℝ) + 1 + t := by linarith [ht_mem.1, hk_pos]
      have hkt : 0 < (k : ℝ) + t := by linarith [ht_mem.1, hk_pos]
      have hbd := hc t ht_mem
      have hbd' : (1 + t) ≤ c * (((k : ℝ) + t) * ((k : ℝ) + 1 + t)) :=
        (div_le_iff₀ (mul_pos hkt hkt1)).mp hbd
      have heq : c / (1 + t) + 1 / ((k : ℝ) + 1 + t) - 1 / ((k : ℝ) + t) =
          (c * (((k : ℝ) + t) * ((k : ℝ) + 1 + t)) - (1 + t)) /
            ((1 + t) * ((k : ℝ) + t) * ((k : ℝ) + 1 + t)) := by
        field_simp [ht1.ne', hkt.ne', hkt1.ne']
        ring
      rw [heq]
      exact div_nonneg (sub_nonneg.mpr hbd') (by positivity)
  have hle : h y ≤ h x := hmono hy hx hyx
  have hlog_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.log (1 + 1 / ((k : ℝ) + t)) = Real.log ((k : ℝ) + 1 + t) - Real.log ((k : ℝ) + t) := by
    intro t ht
    have hkt : 0 < (k : ℝ) + t := by linarith [ht.1, hk_pos]
    have hkt1 : 0 < (k : ℝ) + 1 + t := by linarith [ht.1, hk_pos]
    rw [show 1 + 1 / ((k : ℝ) + t) = ((k : ℝ) + 1 + t) / ((k : ℝ) + t) by
      field_simp [hkt.ne']; ring]
    exact Real.log_div hkt1.ne' hkt.ne'
  rw [hlog_eq y hy, hlog_eq x hx]
  dsimp only [h] at hle
  linarith

private lemma logLipOn_gaussMarkovOp {K : ℝ} (hK : 0 ≤ K) {u : ℝ → ℝ} (hu : LogLipOn K u) :
    LogLipOn ((0.7 : ℝ) * K) (GenContFract.gaussMarkovOp u) := by
  intro x hx y hy
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (Real.log (1 + x))]
    exact this y hy x hx (le_of_not_ge hyx)
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hy0 : 0 ≤ y := hy.1
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ |u 0| + K * Real.log 2 := fun t ht ↦ by
    have h0 := hu t ht 0 ⟨le_rfl, zero_le_one⟩
    have hlog : |Real.log (1 + t) - Real.log (1 + 0)| ≤ Real.log 2 := by
      rw [add_zero, Real.log_one, sub_zero,
        abs_of_nonneg (Real.log_nonneg (by linarith [ht.1]))]
      exact Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hKlog : K * |Real.log (1 + t) - Real.log (1 + 0)| ≤ K * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog hK
    linarith [abs_sub_abs_le_abs_sub (u t) (u 0)]
  set B : ℝ := |u 0| + K * Real.log 2
  let d : ℝ := Real.log (1 + x) - Real.log (1 + y)
  have hd_pos : 0 < d := sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  have hd_eq : |Real.log (1 + x) - Real.log (1 + y)| = d := abs_of_pos hd_pos
  rw [hd_eq]
  let z : ℕ → ℝ → ℝ := fun j t ↦ 1 / (1 + (j : ℝ) + t)
  let R : ℕ → ℝ → ℝ := fun j t ↦ (1 + t) / (1 + (j : ℝ) + t)
  let w : ℕ → ℝ → ℝ := fun j t ↦ (1 + t) / ((1 + (j : ℝ) + t) * (1 + (j : ℝ) + 1 + t))
  let δ : ℕ → ℝ := fun j ↦ R j x - R j y
  have hz_mem : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, z j t ∈ Icc (0 : ℝ) 1 := fun j t ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hw_eq : ∀ (j : ℕ) {t : ℝ}, t ∈ Icc 0 1 → w j t = R j t - R (j + 1) t := fun j {t} ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : 1 + (j : ℝ) + t ≠ 0 := by positivity
    have h2 : 1 + ((j + 1 : ℕ) : ℝ) + t ≠ 0 := by positivity
    dsimp only [w, R]
    rw [Nat.cast_add, Nat.cast_one] at h2 ⊢
    rw [show 1 + ((j : ℝ) + 1) + t = 1 + (j : ℝ) + 1 + t by ring] at h2 ⊢
    field_simp [h1, h2]
    ring
  have hδ0 : δ 0 = 0 := by
    have hx1' : 1 + x ≠ 0 := by linarith
    have hy1' : 1 + y ≠ 0 := by linarith
    dsimp only [δ, R]; simp [div_self hx1', div_self hy1']
  let c : ℕ → ℝ := fun j ↦
    if j = 0 then 1 / 2 else if j = 1 then 2 / 9 else 2 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))
  have hc_bd : ∀ (j : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      (1 + t) / ((1 + (j : ℝ) + t) * (1 + (j : ℝ) + 1 + t)) ≤ c j := by
    intro j t ht
    have ht0 : 0 ≤ t := ht.1
    rcases j with _ | _ | j
    · dsimp [c]
      have ht1 : 0 < 1 + t := by linarith
      have ht2 : 0 < 2 + t := by linarith
      rw [show (1 : ℝ) + (0 : ℕ) + t = 1 + t by simp,
        show (1 : ℝ) + (0 : ℕ) + 1 + t = 2 + t by ring,
        div_le_div_iff₀ (mul_pos ht1 ht2) (by norm_num)]
      nlinarith
    · dsimp [c]
      have ht2 : 0 < 2 + t := by linarith
      have ht3 : 0 < 3 + t := by linarith
      rw [show (1 : ℝ) + (1 : ℕ) + t = 2 + t by norm_num,
        show (1 : ℝ) + (1 : ℕ) + 1 + t = 3 + t by norm_num,
        div_le_div_iff₀ (mul_pos ht2 ht3) (by norm_num)]
      nlinarith [ht.2]
    · dsimp [c]
      have hj0 : (0 : ℝ) ≤ (j + 2 : ℕ) := Nat.cast_nonneg _
      have h1 : 1 + ((j + 2 : ℕ) : ℝ) ≤ 1 + ((j + 2 : ℕ) : ℝ) + t := by linarith
      have h2 : 2 + ((j + 2 : ℕ) : ℝ) ≤ 1 + ((j + 2 : ℕ) : ℝ) + 1 + t := by linarith
      have hd1 : 0 < (1 + ((j + 2 : ℕ) : ℝ)) * (2 + ((j + 2 : ℕ) : ℝ)) := by positivity
      exact div_le_div₀ (by norm_num) (by linarith [ht.2]) hd1
        (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hc_nn : ∀ j : ℕ, 0 ≤ c j := fun j ↦ by
    dsimp [c]; split_ifs <;> positivity
  have hw_le_c : ∀ j : ℕ, w j x ≤ c j := fun j ↦ hc_bd j hx
  have hw_nn : ∀ j : ℕ, 0 ≤ w j x := fun j ↦ by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    dsimp [w]; positivity
  have hlog_z_le : ∀ j : ℕ,
      Real.log (1 + z j y) - Real.log (1 + z j x) ≤ c j * d := fun j ↦ by
    have hhc : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 + t) / ((((j + 1 : ℕ) : ℝ) + t) * (((j + 1 : ℕ) : ℝ) + 1 + t)) ≤ c j := by
      intro t ht
      have := hc_bd j ht
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (j : ℝ) 1, add_assoc] using this
    have hlog := log_one_add_branch_sub_le (j + 1) (by omega) hhc hx hy hyx
    simpa only [z, Nat.cast_add, Nat.cast_one, add_comm (j : ℝ) 1, add_assoc] using hlog
  have hsum1 : ∀ L : ℕ,
      |∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y))| ≤
        (133 / 324 : ℝ) * K * d := fun L ↦ by
    have hterm : ∀ j : ℕ, |w j x * (u (z j x) - u (z j y))| ≤ c j ^ 2 * (K * d) := fun j ↦ by
      rw [abs_mul, abs_of_nonneg (hw_nn j)]
      have huxy := hu (z j x) (hz_mem j x hx) (z j y) (hz_mem j y hy)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hz_le : z j x ≤ z j y := by
        dsimp [z]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have hlog_nn : 0 ≤ Real.log (1 + z j y) - Real.log (1 + z j x) :=
        sub_nonneg.mpr (Real.log_le_log (by linarith [(hz_mem j x hx).1]) (by linarith))
      rw [abs_sub_comm (Real.log (1 + z j x)), abs_of_nonneg hlog_nn] at huxy
      calc
        w j x * |u (z j x) - u (z j y)|
            ≤ c j * (K * (Real.log (1 + z j y) - Real.log (1 + z j x))) :=
          mul_le_mul (hw_le_c j) huxy (abs_nonneg _) (hc_nn j)
        _ ≤ c j * (K * (c j * d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlog_z_le j) hK) (hc_nn j)
        _ = c j ^ 2 * (K * d) := by ring
    have hsum_c : ∑ j ∈ Finset.range (L + 2), c j ^ 2 ≤ 133 / 324 := by
      have hsplit : ∑ j ∈ Finset.range (L + 2), c j ^ 2 =
          c 0 ^ 2 + c 1 ^ 2 + ∑ j ∈ Finset.Ico 2 (L + 2), c j ^ 2 := by
        have h2 : 2 ≤ L + 2 := by omega
        rw [← Finset.sum_range_add_sum_Ico _ h2, Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : c 0 ^ 2 = 1 / 4 := by dsimp [c]; norm_num
      have hc1 : c 1 ^ 2 = 4 / 81 := by dsimp [c]; norm_num
      have htail : ∑ j ∈ Finset.Ico 2 (L + 2), c j ^ 2 ≤ 1 / 9 := by
        have hle_term : ∀ j ∈ Finset.Ico 2 (L + 2),
            c j ^ 2 ≤ (1 / 3 : ℝ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj.1
          have hj_ne0 : j ≠ 0 := by omega
          have hj_ne1 : j ≠ 1 := by omega
          dsimp [c]
          rw [ite_eq_right hj_ne0, ite_eq_right hj_ne1]
          have h12 : (12 : ℝ) ≤ (1 + (j : ℝ)) * (2 + (j : ℝ)) := by nlinarith
          calc
            (2 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))) ^ 2
                = 4 / ((1 + (j : ℝ)) * (2 + (j : ℝ))) *
                    (1 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))) := by ring
            _ ≤ (4 / 12) * (1 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))) := by gcongr
            _ = (1 / 3 : ℝ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) := by ring
        calc
          ∑ j ∈ Finset.Ico 2 (L + 2), c j ^ 2
              ≤ ∑ j ∈ Finset.Ico 2 (L + 2),
                  (1 / 3 : ℝ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) :=
            Finset.sum_le_sum hle_term
          _ = (1 / 3 : ℝ) * ∑ j ∈ Finset.Ico 2 (L + 2),
                1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1)) := by rw [← Finset.mul_sum]
          _ ≤ (1 / 3 : ℝ) * (1 / ((1 : ℝ) + (2 : ℕ))) :=
            mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_succ_le zero_lt_one 2 (L + 2))
              (by norm_num)
          _ = 1 / 9 := by norm_num
      linarith
    calc
      |∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y))|
          ≤ ∑ j ∈ Finset.range (L + 2), |w j x * (u (z j x) - u (z j y))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (L + 2), c j ^ 2 * (K * d) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j ∈ Finset.range (L + 2), c j ^ 2) * (K * d) := (Finset.sum_mul _ _ _).symm
      _ ≤ (133 / 324 : ℝ) * (K * d) :=
        mul_le_mul_of_nonneg_right hsum_c (mul_nonneg hK hd_pos.le)
      _ = (133 / 324 : ℝ) * K * d := by ring
  have hxy_log : x - y ≤ (1 + x) * d := by
    have hx1' : 0 < 1 + x := by linarith
    have hy1' : 0 < 1 + y := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx1' hy1')
    rw [Real.log_div hx1'.ne' hy1'.ne', inv_div] at h1
    have heq : 1 - (1 + y) / (1 + x) = (x - y) / (1 + x) := by
      field_simp [hx1'.ne']; ring
    rw [heq] at h1
    exact (div_le_iff₀' hx1').mp h1
  let b : ℕ → ℝ := fun r ↦
    if r = 1 then 1 / 9 else if r = 2 then 1 / 24
    else (2 / 5 : ℝ) * (1 / ((1 + (r : ℝ)) * (1 + (r : ℝ) + 1)))
  have hsum2 : ∀ L : ℕ,
      |∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y))| ≤
        (91 / 360 : ℝ) * K * d := fun L ↦ by
    have hterm : ∀ k : ℕ,
        |δ (k + 1) * (u (z (k + 1) y) - u (z k y))| ≤ b (k + 1) * (K * d) := fun k ↦ by
      set r : ℕ := k + 1
      have hr1 : 1 ≤ r := Nat.succ_pos k
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hδ_eq : δ r =
          (r : ℝ) * (x - y) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y)) := by
        dsimp only [δ, R]
        have h1 : 1 + (r : ℝ) + x ≠ 0 := by positivity
        have h2 : 1 + (r : ℝ) + y ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      have hδ_nn : 0 ≤ δ r := by
        rw [hδ_eq]
        exact div_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hyx))
          (mul_nonneg (by positivity) (by positivity))
      have hδ_le : δ r ≤ (r : ℝ) * (1 + x) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y)) * d := by
        rw [hδ_eq]
        have hmul := mul_le_mul_of_nonneg_left hxy_log hr_pos.le
        have hden : 0 < (1 + (r : ℝ) + x) * (1 + (r : ℝ) + y) := by positivity
        calc
          (r : ℝ) * (x - y) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y))
              ≤ (r : ℝ) * ((1 + x) * d) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y)) :=
            div_le_div_of_nonneg_right hmul hden.le
          _ = (r : ℝ) * (1 + x) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y)) * d := by ring
      have huz : |u (z r y) - u (z k y)| ≤
          K * (1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y))) := by
        have huxy := hu (z r y) (hz_mem r y hy) (z k y) (hz_mem k y hy)
        have hz_lt : z r y ≤ z k y := by
          dsimp only [z]
          have hr_cast : (r : ℝ) = (k : ℝ) + 1 := by dsimp only [r]; push_cast; ring
          rw [hr_cast]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hlog_nn : 0 ≤ Real.log (1 + z k y) - Real.log (1 + z r y) :=
          sub_nonneg.mpr (Real.log_le_log (by linarith [(hz_mem r y hy).1]) (by linarith))
        rw [abs_sub_comm (Real.log (1 + z r y)), abs_of_nonneg hlog_nn] at huxy
        have hlog_le : Real.log (1 + z k y) - Real.log (1 + z r y) ≤
            1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y)) := by
          have hk_eq : 1 + (k : ℝ) + y = (r : ℝ) + y := by
            dsimp only [r]; push_cast; ring
          have ha1 : 0 < 1 + z k y := by linarith [(hz_mem k y hy).1]
          have ha2 : 0 < 1 + z r y := by linarith [(hz_mem r y hy).1]
          have hrat :
              (1 + z k y) / (1 + z r y) = 1 + 1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y)) := by
            dsimp only [z]
            rw [hk_eq, show 1 + (r : ℝ) + y = (r : ℝ) + 1 + y by ring]
            have hry : (r : ℝ) + y ≠ 0 := by positivity
            have hry1 : (r : ℝ) + 1 + y ≠ 0 := by positivity
            have hry2 : (r : ℝ) + 2 + y ≠ 0 := by positivity
            field_simp [hry, hry1, hry2]
            ring
          rw [← Real.log_div ha1.ne' ha2.ne', hrat]
          have hle1 := Real.log_le_sub_one_of_pos
            (by positivity : 0 < 1 + 1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y)))
          linarith
        exact huxy.trans (mul_le_mul_of_nonneg_left hlog_le hK)
      have hb_le :
          ((r : ℝ) * (1 + x) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y))) *
            (1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y))) ≤ b r := by
        rcases eq_or_ne r 1 with hr_eq1 | hr_ne1
        · rw [hr_eq1]
          dsimp [b]
          have h1 : (1 + x) / (2 + x) ≤ 2 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have h2 : (1 : ℝ) / ((2 + y) * (1 + y) * (3 + y)) ≤ 1 / 6 := by
            rw [one_div_le_one_div (by positivity) (by norm_num)]
            calc
              (6 : ℝ) = 2 * 1 * 3 := by norm_num
              _ ≤ (2 + y) * (1 + y) * (3 + y) := by gcongr <;> linarith
          calc
            (1 : ℕ) * (1 + x) / ((1 + (1 : ℕ) + x) * (1 + (1 : ℕ) + y)) *
                (1 / (((1 : ℕ) + y) * ((1 : ℕ) + 2 + y)))
                = ((1 + x) / (2 + x)) * (1 / ((2 + y) * (1 + y) * (3 + y))) := by
                  have h2x : 2 + x ≠ 0 := by positivity
                  have h1y : 1 + y ≠ 0 := by positivity
                  have h2y : 2 + y ≠ 0 := by positivity
                  have h3y : 3 + y ≠ 0 := by positivity
                  norm_num; field_simp
            _ ≤ (2 / 3) * (1 / 6) := mul_le_mul h1 h2 (by positivity) (by norm_num)
            _ = 1 / 9 := by norm_num
        · rcases eq_or_ne r 2 with hr_eq2 | hr_ne2
          · rw [hr_eq2]
            dsimp [b]
            have h1 : (2 : ℝ) * (1 + x) / (3 + x) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            have h2 : (1 : ℝ) / ((3 + y) * (2 + y) * (4 + y)) ≤ 1 / 24 := by
              rw [one_div_le_one_div (by positivity) (by norm_num)]
              calc
                (24 : ℝ) = 3 * 2 * 4 := by norm_num
                _ ≤ (3 + y) * (2 + y) * (4 + y) := by gcongr <;> linarith
            calc
              (2 : ℕ) * (1 + x) / ((1 + (2 : ℕ) + x) * (1 + (2 : ℕ) + y)) *
                  (1 / (((2 : ℕ) + y) * ((2 : ℕ) + 2 + y)))
                  = (2 * (1 + x) / (3 + x)) * (1 / ((3 + y) * (2 + y) * (4 + y))) := by
                    have h3x : 3 + x ≠ 0 := by positivity
                    have h2y : 2 + y ≠ 0 := by positivity
                    have h3y : 3 + y ≠ 0 := by positivity
                    have h4y : 4 + y ≠ 0 := by positivity
                    norm_num; field_simp
              _ ≤ 1 * (1 / 24) := mul_le_mul h1 h2 (by positivity) (by norm_num)
              _ = 1 / 24 := one_mul _
          · have hr3 : 3 ≤ r := by omega
            have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
            dsimp [b]
            rw [ite_eq_right hr_ne1, ite_eq_right hr_ne2]
            have hfrac : (1 + x) / (1 + (r : ℝ) + x) ≤ 2 / ((r : ℝ) + 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hden : ((r : ℝ) + 1) * (r : ℝ) * ((r : ℝ) + 2) ≤
                (1 + (r : ℝ) + y) * ((r : ℝ) + y) * ((r : ℝ) + 2 + y) := by
              have ha : (r : ℝ) + 1 ≤ 1 + (r : ℝ) + y := by linarith
              have hb' : (r : ℝ) ≤ (r : ℝ) + y := by linarith
              have hc' : (r : ℝ) + 2 ≤ (r : ℝ) + 2 + y := by linarith
              exact mul_le_mul (mul_le_mul ha hb' hr_pos.le (by positivity)) hc' (by positivity)
                (by positivity)
            have hinv : 1 / ((1 + (r : ℝ) + y) * ((r : ℝ) + y) * ((r : ℝ) + 2 + y)) ≤
                1 / (((r : ℝ) + 1) * (r : ℝ) * ((r : ℝ) + 2)) :=
              one_div_le_one_div_of_le (by positivity) hden
            have hr5 : (5 : ℝ) ≤ (r : ℝ) + 2 := by linarith
            calc
              (r : ℝ) * (1 + x) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y)) *
                  (1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y)))
                  = ((r : ℝ) * ((1 + x) / (1 + (r : ℝ) + x))) *
                      (1 / ((1 + (r : ℝ) + y) * ((r : ℝ) + y) * ((r : ℝ) + 2 + y))) := by
                    have ha : 1 + (r : ℝ) + x ≠ 0 := by positivity
                    have hb1 : 1 + (r : ℝ) + y ≠ 0 := by positivity
                    have hc1 : (r : ℝ) + y ≠ 0 := by positivity
                    have hd1 : (r : ℝ) + 2 + y ≠ 0 := by positivity
                    field_simp
              _ ≤ ((r : ℝ) * (2 / ((r : ℝ) + 2))) *
                    (1 / (((r : ℝ) + 1) * (r : ℝ) * ((r : ℝ) + 2))) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac hr_pos.le) hinv
                    (by positivity) (by positivity)
              _ = 2 / ((r : ℝ) + 2) * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))) := by
                  field_simp [hr_pos.ne']
              _ ≤ (2 / 5 : ℝ) * (1 / ((1 + (r : ℝ)) * (1 + (r : ℝ) + 1))) := by
                  have h25 : 2 / ((r : ℝ) + 2) ≤ 2 / 5 :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr5
                  have heq2 : ((r : ℝ) + 1) * ((r : ℝ) + 2) =
                      (1 + (r : ℝ)) * (1 + (r : ℝ) + 1) := by ring
                  rw [heq2]
                  exact mul_le_mul_of_nonneg_right h25 (by positivity)
      rw [abs_mul, abs_of_nonneg hδ_nn]
      calc
        δ r * |u (z r y) - u (z k y)|
            ≤ ((r : ℝ) * (1 + x) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y)) * d) *
                (K * (1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y)))) :=
          mul_le_mul hδ_le huz (abs_nonneg _) (by positivity)
        _ = ((r : ℝ) * (1 + x) / ((1 + (r : ℝ) + x) * (1 + (r : ℝ) + y)) *
              (1 / (((r : ℝ) + y) * ((r : ℝ) + 2 + y)))) * (K * d) := by ring
        _ ≤ b r * (K * d) := mul_le_mul_of_nonneg_right hb_le (mul_nonneg hK hd_pos.le)
    have hsum_b : ∑ k ∈ Finset.range (L + 1), b (k + 1) ≤ 91 / 360 := by
      have hshift : ∑ k ∈ Finset.range (L + 1), b (k + 1) = ∑ r ∈ Finset.Ico 1 (L + 2), b r := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm 1]
      rw [hshift]
      rcases eq_or_ne L 0 with rfl | hL
      · norm_num [b]
      · have h3 : 3 ≤ L + 2 := by omega
        have h13 : (1 : ℕ) ≤ 3 := by omega
        rw [← Finset.sum_Ico_consecutive b h13 h3]
        have hhead : ∑ r ∈ Finset.Ico 1 3, b r = 1 / 9 + 1 / 24 := by
          rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
            Finset.Ico_self, Finset.sum_empty, zero_add]
          norm_num [b]
        have htail : ∑ r ∈ Finset.Ico 3 (L + 2), b r ≤ 1 / 10 := by
          have hcongr : ∑ r ∈ Finset.Ico 3 (L + 2), b r =
              (2 / 5 : ℝ) * ∑ r ∈ Finset.Ico 3 (L + 2),
                1 / ((1 + (r : ℝ)) * (1 + (r : ℝ) + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_Ico] at hr
            dsimp [b]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hcongr]
          calc
            (2 / 5 : ℝ) * ∑ r ∈ Finset.Ico 3 (L + 2),
                  1 / ((1 + (r : ℝ)) * (1 + (r : ℝ) + 1))
                ≤ (2 / 5 : ℝ) * (1 / ((1 : ℝ) + (3 : ℕ))) :=
              mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_succ_le (by norm_num) 3 (L + 2))
                (by norm_num)
            _ = 1 / 10 := by norm_num
        linarith
    calc
      |∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y))|
          ≤ ∑ k ∈ Finset.range (L + 1), |δ (k + 1) * (u (z (k + 1) y) - u (z k y))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (L + 1), b (k + 1) * (K * d) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k ∈ Finset.range (L + 1), b (k + 1)) * (K * d) := (Finset.sum_mul _ _ _).symm
      _ ≤ (91 / 360 : ℝ) * (K * d) :=
        mul_le_mul_of_nonneg_right hsum_b (mul_nonneg hK hd_pos.le)
      _ = (91 / 360 : ℝ) * K * d := by ring
  have hpart : ∀ L : ℕ,
      |∑ j ∈ Finset.range (L + 2), (w j x * u (z j x) - w j y * u (z j y))| ≤
        (0.7 : ℝ) * K * d + ((x - y) * B) / ((L : ℝ) + 2) := fun L ↦ by
    have hsplit :
        (∑ j ∈ Finset.range (L + 2), (w j x * u (z j x) - w j y * u (z j y))) =
          (∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y))) +
            ∑ j ∈ Finset.range (L + 2), (w j x - w j y) * u (z j y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hw_diff : ∀ j : ℕ, w j x - w j y = δ j - δ (j + 1) := fun j ↦ by
      rw [hw_eq j hx, hw_eq j hy]; dsimp only [δ]; ring
    have habel : (∑ j ∈ Finset.range (L + 2), (w j x - w j y) * u (z j y)) =
        (∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y))) -
          δ (L + 2) * u (z (L + 1) y) := by
      simp_rw [hw_diff]
      exact sum_range_abel_zero_head_aux δ (fun j ↦ u (z j y)) hδ0 (L + 1)
    have hbnd_rem : |δ (L + 2) * u (z (L + 1) y)| ≤ ((x - y) * B) / ((L : ℝ) + 2) := by
      have h1 : 0 < 1 + ((L + 2 : ℕ) : ℝ) + x := by positivity
      have h2 : 0 < 1 + ((L + 2 : ℕ) : ℝ) + y := by positivity
      have hδL : |δ (L + 2)| ≤ (x - y) / ((L : ℝ) + 2) := by
        have hδ_eq : δ (L + 2) =
            ((L + 2 : ℕ) : ℝ) * (x - y) /
              ((1 + ((L + 2 : ℕ) : ℝ) + x) * (1 + ((L + 2 : ℕ) : ℝ) + y)) := by
          dsimp only [δ, R]; field_simp [h1.ne', h2.ne']; ring
        have hL2 : 0 < (L : ℝ) + 2 := by positivity
        rw [hδ_eq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_pos (mul_pos h1 h2),
          div_le_div_iff₀ (mul_pos h1 h2) hL2]
        push_cast
        have hp : ((L : ℝ) + 2) * ((L : ℝ) + 2) ≤
            (1 + ((L : ℝ) + 2) + x) * (1 + ((L : ℝ) + 2) + y) :=
          mul_le_mul (by linarith) (by linarith) hL2.le (by positivity)
        linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hyx)]
      calc
        |δ (L + 2) * u (z (L + 1) y)|
            = |δ (L + 2)| * |u (z (L + 1) y)| := abs_mul _ _
        _ ≤ ((x - y) / ((L : ℝ) + 2)) * B :=
          mul_le_mul hδL (hB _ (hz_mem (L + 1) y hy)) (abs_nonneg _)
            (div_nonneg (sub_nonneg.mpr hyx) (by positivity))
        _ = ((x - y) * B) / ((L : ℝ) + 2) := by ring
    rw [hsplit, habel, ← add_sub_assoc]
    have htri1 := abs_sub
      ((∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y))) +
        ∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y)))
      (δ (L + 2) * u (z (L + 1) y))
    have htri2 := abs_add_le
      (∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y)))
      (∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y)))
    have hrate : (133 / 324 : ℝ) * K * d + (91 / 360 : ℝ) * K * d ≤ (0.7 : ℝ) * K * d := by
      have hKd : 0 ≤ K * d := mul_nonneg hK hd_pos.le
      nlinarith
    linarith [hsum1 L, hsum2 L]
  have hconv_lhs :
      Tendsto (fun L : ℕ ↦ |∑ j ∈ Finset.range (L + 2), (w j x * u (z j x) - w j y * u (z j y))|)
        atTop (𝓝 |GenContFract.gaussMarkovOp u x - GenContFract.gaussMarkovOp u y|) := by
    rw [GenContFract.gaussMarkovOp_apply, GenContFract.gaussMarkovOp_apply]
    have hsx := (GenContFract.summable_genGaussMarkovOp_term (N := 1) le_rfl hB hx)
    have hsy := (GenContFract.summable_genGaussMarkovOp_term (N := 1) le_rfl hB hy)
    have hsub := ((hsx.hasSum.sub hsy.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).abs
    simpa only [Nat.cast_one, Function.comp_def] using hsub
  have hconv_rhs :
      Tendsto (fun L : ℕ ↦ (0.7 : ℝ) * K * d + ((x - y) * B) / ((L : ℝ) + 2))
        atTop (𝓝 ((0.7 : ℝ) * K * d)) := by
    have hrem0 : Tendsto (fun L : ℕ ↦ ((x - y) * B) / ((L : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (0.7 : ℝ) * K * d)).add hrem0
  exact (le_of_tendsto_of_tendsto hconv_lhs hconv_rhs (Eventually.of_forall hpart)).trans_eq
    (by ring)

private lemma logLipOn_iterate_gaussMarkovOp_unit (n : ℕ) :
    LogLipOn ((0.7 : ℝ) ^ n * 2) (GenContFract.gaussMarkovOp^[n] (fun y : ℝ ↦ 1 + y)) := by
  induction n with
  | zero =>
    simpa using logLipOn_unit_linear
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := logLipOn_gaussMarkovOp (by positivity) ih
    simpa [pow_succ', mul_assoc] using h

private lemma abs_iterate_gaussMarkovOp_unit_sub_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(GenContFract.gaussMarkovOp^[n] (fun y : ℝ ↦ 1 + y)) x - (Real.log 2)⁻¹| ≤
      (0.7 : ℝ) ^ n * (2 * Real.log 2) := by
  let u₀ : ℝ → ℝ := fun y ↦ 1 + y
  have hcont_it : ∀ m : ℕ, ContinuousOn (GenContFract.gaussMarkovOp^[m] u₀) (Icc 0 1) := fun m ↦
    continuousOn_of_logLipOn (by positivity) (logLipOn_iterate_gaussMarkovOp_unit m)
  have hcont_dens : ContinuousOn GenContFract.gaussDensity (Icc 0 1) := by
    have hd : GenContFract.gaussDensity = GenContFract.genGaussDensity 1 :=
      funext GenContFract.gaussDensity_def
    rw [hd]
    exact GenContFract.continuousOn_genGaussDensity_unit zero_lt_one
  have hint_dens : IntegrableOn GenContFract.gaussDensity (Icc 0 1) volume :=
    hcont_dens.integrableOn_Icc
  have hint_const : ∀ m : ℕ,
      (∫ y in Icc (0 : ℝ) 1, (GenContFract.gaussMarkovOp^[m] u₀) y * GenContFract.gaussDensity y) =
        (Real.log 2)⁻¹ := by
    intro m
    induction m with
    | zero =>
      have hcongr : EqOn (fun y : ℝ ↦ u₀ y * GenContFract.gaussDensity y)
          (fun _ ↦ (Real.log 2)⁻¹) (Icc 0 1) := fun y hy ↦ by
        have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
        dsimp only [u₀]
        rw [GenContFract.gaussDensity_eq, mul_inv, mul_comm (Real.log 2)⁻¹ (1 + y)⁻¹,
          ← mul_assoc, mul_inv_cancel₀ hy1, one_mul]
      rw [Function.iterate_zero_apply, setIntegral_congr_fun measurableSet_Icc hcongr,
        setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
    | succ m ih =>
      rw [Function.iterate_succ_apply', GenContFract.gaussMarkovOp_def]
      have hd : ∀ y, GenContFract.gaussDensity y = GenContFract.genGaussDensity (1 : ℕ) y := by
        intro y; rw [GenContFract.gaussDensity_def, Nat.cast_one]
      simp_rw [hd] at ih ⊢
      have hinv := GenContFract.setIntegral_genGaussMarkovOp_mul_density_of_continuousOn
        (N := 1) le_rfl (hcont_it m)
      simpa only [GenContFract.gaussMarkovOp_def] using hinv.trans ih
  have hd_int : (∫ y in Icc (0 : ℝ) 1, GenContFract.gaussDensity y) = 1 := by
    have hcongr : EqOn GenContFract.gaussDensity (fun y ↦ (Real.log 2)⁻¹ * (1 + y)⁻¹) (Icc 0 1) :=
      fun y _ ↦ by rw [GenContFract.gaussDensity_eq, mul_inv]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul,
      GenContFract.setIntegral_inv_add_Icc zero_lt_one le_rfl zero_le_one, add_zero, Real.log_one,
      sub_zero, one_add_one_eq_two, inv_mul_cancel₀ (Real.log_pos one_lt_two).ne']
  have hdiff : (GenContFract.gaussMarkovOp^[n] u₀) x - (Real.log 2)⁻¹ =
      ∫ y in Icc (0 : ℝ) 1,
        ((GenContFract.gaussMarkovOp^[n] u₀) x - (GenContFract.gaussMarkovOp^[n] u₀) y) *
          GenContFract.gaussDensity y := by
    have h1 : IntegrableOn (fun y : ℝ ↦ (GenContFract.gaussMarkovOp^[n] u₀) x *
        GenContFract.gaussDensity y) (Icc 0 1) volume :=
      hint_dens.const_mul _
    have h2 : IntegrableOn (fun y : ℝ ↦ (GenContFract.gaussMarkovOp^[n] u₀) y *
        GenContFract.gaussDensity y) (Icc 0 1) volume :=
      ((hcont_it n).mul hcont_dens).integrableOn_Icc
    have hsub_int :
        (∫ y in Icc (0 : ℝ) 1,
            ((GenContFract.gaussMarkovOp^[n] u₀) x - (GenContFract.gaussMarkovOp^[n] u₀) y) *
              GenContFract.gaussDensity y) =
          (∫ y in Icc (0 : ℝ) 1, (GenContFract.gaussMarkovOp^[n] u₀) x *
              GenContFract.gaussDensity y) -
            ∫ y in Icc (0 : ℝ) 1, (GenContFract.gaussMarkovOp^[n] u₀) y *
              GenContFract.gaussDensity y := by
      simpa only [sub_mul] using integral_sub h1 h2
    rw [hsub_int, integral_const_mul, hd_int, mul_one, hint_const n]
  have hlip := logLipOn_iterate_gaussMarkovOp_unit n
  have hintegrand_int : IntegrableOn (fun y : ℝ ↦
      ((GenContFract.gaussMarkovOp^[n] u₀) x - (GenContFract.gaussMarkovOp^[n] u₀) y) *
        GenContFract.gaussDensity y) (Icc 0 1) volume :=
    ((continuousOn_const.sub (hcont_it n)).mul hcont_dens).integrableOn_Icc
  have hbound_int : IntegrableOn (fun y : ℝ ↦
      ((0.7 : ℝ) ^ n * (2 * Real.log 2)) * GenContFract.gaussDensity y) (Icc 0 1) volume :=
    hint_dens.const_mul _
  rw [hdiff]
  calc
    |∫ y in Icc (0 : ℝ) 1,
        ((GenContFract.gaussMarkovOp^[n] u₀) x - (GenContFract.gaussMarkovOp^[n] u₀) y) *
          GenContFract.gaussDensity y|
        ≤ ∫ y in Icc (0 : ℝ) 1,
            |((GenContFract.gaussMarkovOp^[n] u₀) x - (GenContFract.gaussMarkovOp^[n] u₀) y) *
              GenContFract.gaussDensity y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Icc (0 : ℝ) 1, ((0.7 : ℝ) ^ n * (2 * Real.log 2)) * GenContFract.gaussDensity y := by
        refine setIntegral_mono_on hintegrand_int.abs hbound_int measurableSet_Icc fun y hy ↦ ?_
        rw [abs_mul, abs_of_nonneg (GenContFract.gaussDensity_nonneg hy.1)]
        have hlog : |Real.log (1 + x) - Real.log (1 + y)| ≤ Real.log 2 := by
          have hx_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
          have hy_nn : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith [hy.1])
          have hx_le : Real.log (1 + x) ≤ Real.log 2 :=
            Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
          have hy_le : Real.log (1 + y) ≤ Real.log 2 :=
            Real.log_le_log (by linarith [hy.1]) (by linarith [hy.2])
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hpt := hlip x hx y hy
        have hpt2 :
            |(GenContFract.gaussMarkovOp^[n] u₀) x - (GenContFract.gaussMarkovOp^[n] u₀) y| ≤
              (0.7 : ℝ) ^ n * (2 * Real.log 2) := by
          calc
            |(GenContFract.gaussMarkovOp^[n] u₀) x - (GenContFract.gaussMarkovOp^[n] u₀) y|
                ≤ (0.7 : ℝ) ^ n * 2 * |Real.log (1 + x) - Real.log (1 + y)| := hpt
            _ ≤ (0.7 : ℝ) ^ n * 2 * Real.log 2 :=
                mul_le_mul_of_nonneg_left hlog (by positivity)
            _ = (0.7 : ℝ) ^ n * (2 * Real.log 2) := by ring
        exact mul_le_mul_of_nonneg_right hpt2 (GenContFract.gaussDensity_nonneg hy.1)
    _ = (0.7 : ℝ) ^ n * (2 * Real.log 2) := by
        rw [integral_const_mul, hd_int, mul_one]

/-- Lévy's `0.7 ^ n` Gauss–Kuzmin–Lévy CDF error bound for the Gauss map iterates on `[0, 1]`. -/
theorem levy_gaussMap_Iic_sub_logb_le (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic s) -
        Real.logb 2 (1 + s)| ≤
      (0.7 : ℝ) ^ n * (2 * Real.log 2 * Real.log (1 + s)) := by
  have hmap : (GenContFract.gaussMap : ℝ → ℝ) = GenContFract.genGaussMap ((1 : ℕ) : ℝ) := by
    ext y; rw [GenContFract.gaussMap_def, Nat.cast_one]
  have hinter : (volume.restrict (Icc (0 : ℝ) 1)).real
        ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic s) =
      (volume.restrict (Icc (0 : ℝ) 1)).real
        ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Icc 0 s) := by
    have hpre := GenContFract.preimage_iterate_genGaussMap_Iic_inter_Icc (1 : ℝ) s n
    rw [hmap]
    simp only [measureReal_def, Measure.restrict_apply' measurableSet_Icc, Nat.cast_one, hpre]
  rw [hinter]
  have hvol_eq : (volume.restrict (Icc 0 1)).real
        ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Icc 0 s) =
      ∫ _ in ((GenContFract.genGaussMap ((1 : ℕ) : ℝ))^[n] ⁻¹' Icc 0 s) ∩ Icc 0 1,
        (1 : ℝ) := by
    rw [hmap, measureReal_def, Measure.restrict_apply' measurableSet_Icc, ← measureReal_def,
      setIntegral_one_eq_measureReal]
  have hf_cont : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) := continuousOn_const
  have htrans := GenContFract.setIntegral_preimage_iterate_genGaussMap_of_continuousOn
    (N := 1) le_rfl n measurableSet_Icc (f := fun _ ↦ (1 : ℝ)) (A := Icc 0 s) hf_cont
  rw [hvol_eq, htrans]
  have hlog_eq : Real.logb 2 (1 + s) = ∫ x in Icc (0 : ℝ) s, GenContFract.gaussDensity x := by
    have hcongr : EqOn GenContFract.gaussDensity (fun x ↦ (Real.log 2)⁻¹ * (1 + x)⁻¹) (Icc 0 s) :=
      fun x _ ↦ by rw [GenContFract.gaussDensity_eq, mul_inv]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul,
      GenContFract.setIntegral_inv_add_Icc zero_lt_one le_rfl hs.1, add_zero, Real.log_one,
      sub_zero, Real.logb, div_eq_inv_mul]
  have hsub_inter : Icc (0 : ℝ) s ∩ Icc 0 1 = Icc 0 s :=
    inter_eq_left.mpr (Icc_subset_Icc le_rfl hs.2)
  rw [hsub_inter, hlog_eq]
  have hLn_int : IntegrableOn ((GenContFract.genGaussTransferOp 1)^[n] (fun _ : ℝ ↦ (1 : ℝ)))
      (Icc 0 s) volume :=
    ((GenContFract.continuousOn_iterate_genGaussTransferOp le_rfl n hf_cont).mono
      (Icc_subset_Icc le_rfl hs.2)).integrableOn_Icc
  have hρ_int : IntegrableOn GenContFract.gaussDensity (Icc 0 s) volume := by
    have hd : GenContFract.gaussDensity = GenContFract.genGaussDensity 1 :=
      funext GenContFract.gaussDensity_def
    rw [hd]
    exact ((GenContFract.continuousOn_genGaussDensity_unit zero_lt_one).mono
      (Icc_subset_Icc le_rfl hs.2)).integrableOn_Icc
  have hinv_int : IntegrableOn (fun x : ℝ ↦ (1 + x)⁻¹) (Icc 0 s) volume :=
    ((continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦
      (by linarith [hx.1] : (1 : ℝ) + x ≠ 0)).integrableOn_Icc
  rw [← integral_sub hLn_int hρ_int]
  calc
    |∫ x in Icc (0 : ℝ) s,
        (((GenContFract.genGaussTransferOp 1)^[n] (fun _ : ℝ ↦ (1 : ℝ))) x -
          GenContFract.gaussDensity x)|
        ≤ ∫ x in Icc (0 : ℝ) s,
            |((GenContFract.genGaussTransferOp 1)^[n] (fun _ : ℝ ↦ (1 : ℝ))) x -
              GenContFract.gaussDensity x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Icc (0 : ℝ) s,
          ((0.7 : ℝ) ^ n * (2 * Real.log 2)) * (1 + x)⁻¹ := by
        refine setIntegral_mono_on (hLn_int.sub' hρ_int).abs
          (hinv_int.const_mul _) measurableSet_Icc fun x hx ↦ ?_
        have hx01 : x ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs.2 hx
        have hconj := GenContFract.iterate_genGaussTransferOp_eq (N := 1) le_rfl n
          (fun _ : ℝ ↦ (1 : ℝ)) hx01
        simp only [Nat.cast_one, mul_one, ← GenContFract.gaussMarkovOp_def,
          ← GenContFract.gaussKernel_def] at hconj
        have hd_eq : GenContFract.gaussDensity x = (Real.log 2)⁻¹ * GenContFract.gaussKernel x := by
          rw [GenContFract.gaussDensity_eq, GenContFract.gaussKernel_eq_inv, mul_inv]
        rw [hconj, hd_eq, ← sub_mul, abs_mul, GenContFract.gaussKernel_eq_inv]
        rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hx01.1] : (0 : ℝ) ≤ 1 + x))]
        exact mul_le_mul_of_nonneg_right (abs_iterate_gaussMarkovOp_unit_sub_le n hx01)
          (inv_nonneg.mpr (by linarith [hx01.1]))
    _ = ((0.7 : ℝ) ^ n * (2 * Real.log 2)) * ∫ x in Icc (0 : ℝ) s, (1 + x)⁻¹ :=
        integral_const_mul _ _
    _ = (0.7 : ℝ) ^ n * (2 * Real.log 2 * Real.log (1 + s)) := by
        rw [GenContFract.setIntegral_inv_add_Icc zero_lt_one le_rfl hs.1, add_zero, Real.log_one,
          sub_zero]
        ring

end Papers.arxiv_2208_14359
