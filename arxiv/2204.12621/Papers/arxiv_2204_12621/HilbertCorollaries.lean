module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12621.MainTheorem
public import Papers.arxiv_2204_12621.DyadicIntervals
public import Papers.arxiv_2204_12621.GeneralClassesBase

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hilbert Space Polynomial-Decay Corollaries and Walsh Sharpness Witnesses

Formalization of Corollary `\ref{cor:Hilbert}` (`main.tex` L333--358, proved Section 5.1
L1312--1325) of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v1`), plus an unconditional
Walsh-system RKHS witness establishing sharpness of `\eqref{eq:UBg}` in both parameter regimes
($\alpha > 1/2$, $\beta \in \mathbb{R}$, and $\alpha = 1/2$, $\beta > 1/2$), under standard Lean
axioms.

## Main declarations

* `tail_rpow_log_bound`: dyadic-shell tail bound for $m^{-1} \sum_{k \ge m} k^{-a} (\log k)^{-b}$.
* `cor_Hilbert`: Corollary `\ref{cor:Hilbert}` (`\eqref{eq:UBg}`).
* `rademacherSign`, `walshFunc`, `orthonormal_walshFunc`, `walsh_kernel_sum`: Walsh orthonormal
  system on `[0, 1)` and its dyadic kernel sum identity.
* `walshRKHS`, `isAssumptionA_rkhsUnitBall`, `cor_Hilbert_sharp`: weighted Walsh RKHS witness
  showing sharpness in both branches of `cor_Hilbert`.

## Source correspondence

* `main.tex` (`arXiv:2204.12621v1`): Section 5.1 (L1312--1323) for
  `tail_rpow_log_bound`; Corollary `\ref{cor:Hilbert}` (L333--358, L1312--1325) for `cor_Hilbert`
  and `cor_Hilbert_sharp`. (`main.tex` L339 prints $\alpha \ge 1/2, \beta \in \mathbb{R}, c > 0$;
  `\eqref{eq:UBg}` restricts to $\alpha > 1/2$ or $\alpha = 1/2, \beta > 1/2$.)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Dyadic-Shell Tail Sum Bound for `k^(-a) * (log k)^(-b)` -/

section TailBound

private lemma fin_heq {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a₁ : Fin n₁} {a₂ : Fin n₂}
    (hval : a₁.1 = a₂.1) : a₁ ≍ a₂ := by subst hn; exact heq_of_eq (Fin.ext hval)

private lemma rpow_neg_sq {x : ℝ} (hx : 0 < x) (γ : ℝ) : (x ^ (-γ)) ^ 2 = x ^ (-(2 * γ)) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

private def dyadicShellEquiv {m : ℕ} (hm : 1 ≤ m) :
    {k : ℕ // m ≤ k} ≃ Σ ℓ : ℕ, Fin (m * 2 ^ ℓ) where
  toFun k := ⟨Nat.log 2 (k.1 / m), ⟨k.1 - m * 2 ^ Nat.log 2 (k.1 / m), by
    have hq : 1 ≤ k.1 / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using k.2)
    have h2 : m * (k.1 / m + 1) ≤ m * (2 * 2 ^ Nat.log 2 (k.1 / m)) := by
      rw [← pow_succ']; exact Nat.mul_le_mul_left m (Nat.lt_pow_succ_log_self one_lt_two _)
    exact Nat.sub_lt_left_of_lt_add
      ((Nat.mul_le_mul_left m (Nat.pow_log_le_self 2 (by omega))).trans (Nat.mul_div_le k.1 m))
      ((Nat.lt_mul_div_succ k.1 hm).trans_le (h2.trans_eq (by ring)))⟩⟩
  invFun p := ⟨m * 2 ^ p.1 + p.2.1, by have := Nat.one_le_pow p.1 2 (by decide); nlinarith⟩
  left_inv k := by
    ext; dsimp only
    have hq : 1 ≤ k.1 / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using k.2)
    have := (Nat.mul_le_mul_left m (Nat.pow_log_le_self 2 (by omega : k.1 / m ≠ 0))).trans
      (Nat.mul_div_le k.1 m); omega
  right_inv p := by
    rcases p with ⟨ℓ, ⟨j, hj⟩⟩
    have hdiv : j / m < 2 ^ ℓ := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact hj)
    have hlog : Nat.log 2 ((m * 2 ^ ℓ + j) / m) = ℓ := by
      rw [Nat.mul_add_div hm]
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity)
        (by rw [pow_succ']; omega))) (Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _))
    exact Sigma.ext hlog (fin_heq (congrArg (m * 2 ^ ·) hlog) (by dsimp only; rw [hlog]; omega))

private lemma summable_rpow_add_mul_geom {p r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun ℓ : ℕ ↦ ((ℓ : ℝ) + 2) ^ p * r ^ ℓ := by
  let k : ℕ := Nat.ceil (max p 0)
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ k) * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_of_nonneg hr0.le] using hr1)
  have hmul := (hbase.comp_injective (add_left_injective 2)).mul_left (r⁻¹ ^ 2)
  refine Summable.of_nonneg_of_le (fun ℓ ↦ by positivity) (fun ℓ ↦ ?_) hmul
  have h1 : ((ℓ : ℝ) + 2) ^ p ≤ ((ℓ : ℝ) + 2) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_left p 0).trans (Nat.le_ceil _))
  dsimp only [Function.comp_apply]
  rw [show r⁻¹ ^ 2 * ((((ℓ + 2 : ℕ) : ℝ) ^ k) * r ^ (ℓ + 2)) = ((ℓ : ℝ) + 2) ^ k * r ^ ℓ by
    push_cast; rw [pow_add]; have : r ≠ 0 := hr0.ne'; field_simp]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le ℓ)

private lemma rpow_log_le_shell_caseA {a b : ℝ} (ha : 1 < a) {m : ℕ} (hm : 2 ≤ m)
    (ℓ : ℕ) (j : Fin (m * 2 ^ ℓ)) :
    let k : ℕ := m * 2 ^ ℓ + j.1
    (m : ℝ)⁻¹ * ((k : ℝ) ^ (-a) * (Real.log k) ^ (-b)) ≤ ((m : ℝ) ^ (-a) * (Real.log m) ^ (-b) *
      (((ℓ : ℝ) + 2) ^ |b| * ((2 : ℝ) ^ (1 - a)) ^ ℓ)) / ((m : ℝ) * (2 : ℝ) ^ ℓ) := by
  intro k
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hm2ℓ_le : (m : ℝ) * (2 : ℝ) ^ ℓ ≤ k := by
    dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j.1]
  have hk_pos : (0 : ℝ) < k := (mul_pos hm_pos h2ℓ_pos).trans_le hm2ℓ_le
  have hk_rpow : (k : ℝ) ^ (-a) ≤ (m : ℝ) ^ (-a) * ((2 : ℝ) ^ (-a)) ^ ℓ := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hm_pos h2ℓ_pos) hm2ℓ_le (by linarith : -a ≤ 0)
    rwa [Real.mul_rpow hm_pos.le h2ℓ_pos.le, ← Real.rpow_natCast (2 : ℝ) ℓ,
      ← Real.rpow_mul zero_le_two, mul_comm (ℓ : ℝ) (-a), Real.rpow_mul zero_le_two,
      Real.rpow_natCast] at h1
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log hm_pos (by have : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two; nlinarith)
  have hlogk_le : Real.log (k : ℝ) ≤ ((ℓ : ℝ) + 2) * Real.log (m : ℝ) := by
    have hk_lt : k ≤ m ^ (ℓ + 2) := (show k < m * 2 ^ (ℓ + 1) by
      dsimp [k]; rw [pow_succ']; linarith [j.2]).le.trans (by
        rw [pow_succ' m (ℓ + 1)]
        exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left hm (ℓ + 1)))
    have h1 := Real.log_le_log hk_pos (by exact_mod_cast hk_lt : (k : ℝ) ≤ (m : ℝ) ^ (ℓ + 2))
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hlog_rpow :
      (Real.log (k : ℝ)) ^ (-b) ≤ ((ℓ : ℝ) + 2) ^ |b| * (Real.log (m : ℝ)) ^ (-b) := by
    by_cases hb : 0 ≤ b
    · exact (Real.rpow_le_rpow_of_nonpos hlogm_pos hlogm_le (by linarith)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hlogm_pos.le _)
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) (abs_nonneg b)))
    · have h1 := Real.rpow_le_rpow (hlogm_pos.trans_le hlogm_le).le hlogk_le (by linarith : 0 ≤ -b)
      rw [Real.mul_rpow (by positivity) hlogm_pos.le] at h1; simpa only [abs_of_neg (not_le.mp hb)]
  have hpow2 : (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ (-a)) ^ ℓ = ((2 : ℝ) ^ (1 - a)) ^ ℓ := by
    rw [← mul_pow]; congr 1; nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]
  refine (by gcongr : _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) ^ (-a) * ((2 : ℝ) ^ (-a)) ^ ℓ *
    (((ℓ : ℝ) + 2) ^ |b| * (Real.log m) ^ (-b)))).trans_eq ?_
  rw [← hpow2]; have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'; have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := h2ℓ_pos.ne'
  field_simp

private def blockSigmaEquiv {K : ℕ} (hK : 1 ≤ K) : ℕ ≃ Σ _r : ℕ, Fin K where
  toFun ℓ := ⟨ℓ / K, ⟨ℓ % K, Nat.mod_lt ℓ hK⟩⟩
  invFun p := p.1 * K + p.2.1
  left_inv ℓ := Nat.div_add_mod' ℓ K
  right_inv p := by
    rcases p with ⟨r, ⟨s, hs⟩⟩
    exact Sigma.ext (by dsimp only; rw [mul_comm r K, Nat.mul_add_div hK, Nat.div_eq_of_lt hs,
      add_zero]) (fin_heq rfl (by
        dsimp only; rw [mul_comm r K, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]))

private lemma rpow_log_le_shell_caseB {b : ℝ} (hb : 1 < b) {m : ℕ} (hm : 2 ≤ m)
    (ℓ : ℕ) (j : Fin (m * 2 ^ ℓ)) :
    let k : ℕ := m * 2 ^ ℓ + j.1
    (m : ℝ)⁻¹ * ((k : ℝ) ^ (-1 : ℝ) * (Real.log k) ^ (-b)) ≤
      ((m : ℝ) ^ (-1 : ℝ) * (Real.log m + (ℓ : ℝ) * Real.log 2) ^ (-b)) /
        ((m : ℝ) * (2 : ℝ) ^ ℓ) := by
  intro k
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hm2ℓ_le : (m : ℝ) * (2 : ℝ) ^ ℓ ≤ k := by
    dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j.1]
  have hk_inv : (k : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ)⁻¹ * ((2 : ℝ) ^ ℓ)⁻¹ := by
    rw [Real.rpow_neg_one, ← mul_inv]; exact inv_anti₀ (mul_pos hm_pos h2ℓ_pos) hm2ℓ_le
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_ge : Real.log (m : ℝ) + (ℓ : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (mul_pos hm_pos h2ℓ_pos) hm2ℓ_le
    rwa [Real.log_mul hm_pos.ne' h2ℓ_pos.ne', Real.log_pow] at h1
  have hlog_rpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Real.log m + ℓ * Real.log 2)
    hlog_ge (by linarith : -b ≤ 0)
  refine (by gcongr : _ ≤ (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ((2 : ℝ) ^ ℓ)⁻¹ *
    (Real.log m + (ℓ : ℝ) * Real.log 2) ^ (-b))).trans_eq ?_
  rw [Real.rpow_neg_one]
  have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'; have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := h2ℓ_pos.ne'; field_simp

private lemma summable_tsum_dyadicShell {m : ℕ} (hm : 2 ≤ m) (f : {k : ℕ // m ≤ k} → ℝ)
    (hf_nn : ∀ k, 0 ≤ f k) {g : ℕ → ℝ} (hg_sum : Summable g)
    (hshell : ∀ ℓ (j : Fin (m * 2 ^ ℓ)), (m : ℝ)⁻¹ * f ((dyadicShellEquiv (by omega)).symm ⟨ℓ, j⟩)
      ≤ g ℓ / ((m : ℝ) * (2 : ℝ) ^ ℓ)) :
    Summable f ∧ (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k}, f k ≤ ∑' ℓ : ℕ, g ℓ := by
  let e := dyadicShellEquiv (by omega : 1 ≤ m)
  let h : (Σ ℓ : ℕ, Fin (m * 2 ^ ℓ)) → ℝ := fun p ↦ (m : ℝ)⁻¹ * f (e.symm p)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hh_nn : ∀ p, 0 ≤ h p := fun p ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le) (hf_nn _)
  have hsum_ℓ (ℓ : ℕ) : ∑ j : Fin (m * 2 ^ ℓ), h ⟨ℓ, j⟩ ≤ g ℓ :=
    (Finset.sum_le_sum fun j _ ↦ hshell ℓ j).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast
      exact mul_div_cancel₀ _ (by positivity))
  have hshell_sum : Summable fun ℓ ↦ ∑ j : Fin (m * 2 ^ ℓ), h ⟨ℓ, j⟩ :=
    Summable.of_nonneg_of_le (fun ℓ ↦ Finset.sum_nonneg fun j _ ↦ hh_nn ⟨ℓ, j⟩) hsum_ℓ hg_sum
  have hh_sum : Summable h := (summable_sigma_of_nonneg hh_nn).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hshell_sum⟩
  refine ⟨(funext fun k ↦ by dsimp [h]; rw [Equiv.symm_apply_apply, mul_inv_cancel_left₀ hm_pos.ne']
    : (fun k : {k : ℕ // m ≤ k} ↦ (m : ℝ) * h (e k)) = f) ▸
      (hh_sum.mul_left (m : ℝ)).comp_injective e.injective, ?_⟩
  rw [← tsum_mul_left, ← e.symm.tsum_eq,
    (hh_sum.hasSum.sigma (fun _ ↦ hasSum_fintype _)).tsum_eq.symm]
  exact Summable.tsum_le_tsum hsum_ℓ hshell_sum hg_sum

private lemma tail_rpow_log_bound_caseA {a b : ℝ} (ha : 1 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 2 ≤ m →
      Summable (fun k : {k : ℕ // m ≤ k} ↦ (k.1 : ℝ) ^ (-a) * (Real.log k.1) ^ (-b)) ∧
      (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k}, (k.1 : ℝ) ^ (-a) * (Real.log k.1) ^ (-b) ≤
        K * ((m : ℝ) ^ (-a) * (Real.log m) ^ (-b)) := by
  let g : ℕ → ℝ := fun ℓ ↦ ((ℓ : ℝ) + 2) ^ |b| * ((2 : ℝ) ^ (1 - a)) ^ ℓ
  have hg_sum : Summable g := summable_rpow_add_mul_geom (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine ⟨∑' ℓ : ℕ, g ℓ, lt_of_lt_of_le (by
      dsimp [g]; simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one]; positivity)
    (hg_sum.le_tsum 0 fun _ _ ↦ by dsimp [g]; positivity), fun m hm ↦ ?_⟩
  have ⟨hsum, hle⟩ := summable_tsum_dyadicShell hm
    (fun k : {k : ℕ // m ≤ k} ↦ (k.1 : ℝ) ^ (-a) * (Real.log k.1) ^ (-b))
    (fun k ↦ mul_nonneg (by positivity) (Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.1))) _))
    (hg_sum.mul_left ((m : ℝ) ^ (-a) * (Real.log (m : ℝ)) ^ (-b)))
    (fun ℓ j ↦ rpow_log_le_shell_caseA ha hm ℓ j)
  exact ⟨hsum, hle.trans_eq (by rw [tsum_mul_left, mul_comm])⟩

private lemma tail_rpow_log_bound_caseB {b : ℝ} (hb : 1 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 2 ≤ m →
      Summable (fun k : {k : ℕ // m ≤ k} ↦ (k.1 : ℝ) ^ (-1 : ℝ) * (Real.log k.1) ^ (-b)) ∧
      (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k}, (k.1 : ℝ) ^ (-1 : ℝ) * (Real.log k.1) ^ (-b) ≤
        K * ((m : ℝ) ^ (-1 : ℝ) * (Real.log m) ^ (-b + 1)) := by
  have hr_sum : Summable fun r : ℕ ↦ ((r : ℝ) + 1) ^ (-b) :=
    ((Real.summable_one_div_nat_add_rpow 1 b).mpr hb).congr fun r ↦ by
      rw [abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1), one_div,
        ← Real.rpow_neg (by positivity)]
  let S : ℝ := ∑' r : ℕ, ((r : ℝ) + 1) ^ (-b)
  have hS_pos : 0 < S := lt_of_lt_of_le (by simp) (hr_sum.le_tsum 0 fun _ _ ↦ by positivity)
  refine ⟨4 * S, by positivity, fun m hm ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  let Kstep : ℕ := Nat.ceil (Real.log (m : ℝ) / Real.log 2)
  have hKstep_ge1 : 1 ≤ Kstep := Nat.ceil_pos.mpr (div_pos hlogm_pos hlog2_pos)
  have hKstep_le : (Kstep : ℝ) ≤ 4 * Real.log (m : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg hlogm_pos.le hlog2_pos.le)
    have h2 : Real.log (m : ℝ) / Real.log 2 ≤ 2 * Real.log (m : ℝ) :=
      (div_le_iff₀ hlog2_pos).mpr (by nlinarith [half_lt_log_two])
    have h3 := half_lt_log_two.trans_le
      (Real.log_le_log zero_lt_two (by exact_mod_cast hm : (2 : ℝ) ≤ m))
    linarith
  have hKstep_mul : Real.log (m : ℝ) ≤ (Kstep : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
  let eb := blockSigmaEquiv hKstep_ge1
  let g : ℕ → ℝ := fun ℓ ↦ (m : ℝ) ^ (-1 : ℝ) * (Real.log m + (ℓ : ℝ) * Real.log 2) ^ (-b)
  let gb : (Σ _r : ℕ, Fin Kstep) → ℝ := fun p ↦ g (eb.symm p)
  have hgb_block (r : ℕ) : ∑ s : Fin Kstep, gb ⟨r, s⟩ ≤
      (Kstep : ℝ) * ((m : ℝ) ^ (-1 : ℝ) * (Real.log m) ^ (-b)) * ((r : ℝ) + 1) ^ (-b) := by
    have hpt (s : Fin Kstep) : gb ⟨r, s⟩ ≤
        (m : ℝ) ^ (-1 : ℝ) * (Real.log m) ^ (-b) * ((r : ℝ) + 1) ^ (-b) := by
      dsimp [gb, g, eb, blockSigmaEquiv]
      have harg : ((r : ℝ) + 1) * Real.log m ≤
          Real.log m + ((r * Kstep + s.1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast
        have h1 : (r : ℝ) * Real.log m ≤ (r : ℝ) * (Kstep : ℝ) * Real.log 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKstep_mul (Nat.cast_nonneg r)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.1) hlog2_pos.le]
      have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) harg (by linarith : -b ≤ 0)
      rw [Real.mul_rpow (by positivity) hlogm_pos.le] at hrp
      exact (mul_le_mul_of_nonneg_left hrp (by positivity)).trans_eq (by ring)
    exact (Finset.sum_le_sum fun s _ ↦ hpt s).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
  have hgb_r_sum : Summable fun r : ℕ ↦ ∑ s : Fin Kstep, gb ⟨r, s⟩ :=
    Summable.of_nonneg_of_le (fun r ↦ Finset.sum_nonneg fun s _ ↦ by dsimp [gb, g]; positivity)
      hgb_block (hr_sum.mul_left _)
  have hgb_sum : Summable gb :=
    (summable_sigma_of_nonneg fun p ↦ by dsimp [gb, g]; positivity).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hgb_r_sum⟩
  have hg_sum : Summable g := (funext fun ℓ ↦ by dsimp [gb]; rw [Equiv.symm_apply_apply] :
    (fun ℓ ↦ gb (eb ℓ)) = g) ▸ hgb_sum.comp_injective eb.injective
  have ⟨hsum, hle⟩ := summable_tsum_dyadicShell hm
    (fun k : {k : ℕ // m ≤ k} ↦ (k.1 : ℝ) ^ (-1 : ℝ) * (Real.log k.1) ^ (-b))
    (fun k ↦ mul_nonneg (by positivity) (Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.1))) _))
    hg_sum (fun ℓ j ↦ rpow_log_le_shell_caseB hb hm ℓ j)
  refine ⟨hsum, hle.trans ?_⟩
  have hrpow_log : Real.log m * (Real.log m) ^ (-b) = (Real.log m) ^ (-b + 1) := by
    nth_rw 1 [← Real.rpow_one (Real.log m)]; rw [← Real.rpow_add hlogm_pos]; congr 1; ring
  calc ∑' ℓ : ℕ, g ℓ
      = ∑' r : ℕ, ∑ s : Fin Kstep, gb ⟨r, s⟩ := by
          rw [← eb.symm.tsum_eq g, (hgb_sum.hasSum.sigma (fun _ ↦ hasSum_fintype _)).tsum_eq]
    _ ≤ (Kstep : ℝ) * ((m : ℝ) ^ (-1 : ℝ) * (Real.log m) ^ (-b)) * S :=
        (Summable.tsum_le_tsum hgb_block hgb_r_sum (hr_sum.mul_left _)).trans_eq
          (by rw [tsum_mul_left])
    _ ≤ (4 * S) * ((m : ℝ) ^ (-1 : ℝ) * (Real.log m) ^ (-b + 1)) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKstep_le (by positivity))
          hS_pos.le).trans_eq (by rw [← hrpow_log]; ring)

/-- Elementary dyadic-shell tail bound (`main.tex` L1315--1323): for `1 < a ∨ (a = 1 ∧ 1 < b)`,
there is `K > 0` depending only on `a, b` such that for all `m ≥ 2`, `∑' k ≥ m, k⁻ᵃ (log k)⁻ᵇ`
converges and `m⁻¹` times it is bounded by `K * (m⁻ᵃ (log m)⁻ᵇ)` if `1 < a`, or
`K * (m⁻¹ (log m)^{-b + 1})` if `a = 1`. -/
theorem tail_rpow_log_bound (a b : ℝ) (hab : 1 < a ∨ (a = 1 ∧ 1 < b)) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 2 ≤ m →
      Summable (fun k : {k : ℕ // m ≤ k} ↦ (k.1 : ℝ) ^ (-a) * (Real.log k.1) ^ (-b)) ∧
      (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k}, (k.1 : ℝ) ^ (-a) * (Real.log k.1) ^ (-b) ≤
        K * (if 1 < a then (m : ℝ) ^ (-a) * (Real.log m) ^ (-b)
          else (m : ℝ) ^ (-1 : ℝ) * (Real.log m) ^ (-b + 1)) := by
  rcases hab with ha | ⟨rfl, hb⟩
  · obtain ⟨K, hK, hbd⟩ := tail_rpow_log_bound_caseA (b := b) ha
    exact ⟨K, hK, fun m hm ↦ by simpa [ite_eq_left_iff.mpr fun h ↦ absurd ha h] using hbd m hm⟩
  · obtain ⟨K, hK, hbd⟩ := tail_rpow_log_bound_caseB hb
    exact ⟨K, hK, fun m hm ↦ by
      simpa [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1)] using hbd m hm⟩

end TailBound

/-! ### 2. Polynomial-Decay Sampling Corollary (, `\eqref{eq:UBg}`) -/

section CorHilbert

/-- **Polynomial-decay sampling bound for RKHS (`main.tex`, , `\eqref{eq:UBg}`,
L333--358, L1312--1325).** If the Kolmogorov widths of the unit ball of a separable RKHS satisfy
$d_n(F) \le C_0 n^{-\alpha} (\log n)^{-\beta}$ for $n \ge N_0$ with $\alpha > 1/2$ or
$\alpha = 1/2 < \beta$, then $g_n(F) \le C_0 K n^{-\alpha} (\log n)^{-\beta + 1_{\alpha = 1/2}/2}$
for all large $n$. *(Note: `main.tex` L339 prints $\alpha \ge 1/2, \beta \in \mathbb{R}, c > 0$;
`\eqref{eq:UBg}` restricts to `hcase`.)* -/
theorem cor_Hilbert (α β : ℝ) (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H] [RKHS ℂ H D ℂ]
        {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ} {C₀ : ℝ}, 0 ≤ C₀ → ∀ {N₀ : ℕ},
        (∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ≤
            ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β))) →
        ∃ N₁ : ℕ, ∀ n ≥ N₁,
          MeasureTheory.samplingNumberE ℂ μ (rkhsUnitBall H) n ≤
            ENNReal.ofReal (C₀ * K * (if 1 / 2 < α then (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)
              else (n : ℝ) ^ (-α) * (Real.log n) ^ (-β + 1 / 2))) := by
  have hab : 1 < 2 * α ∨ (2 * α = 1 ∧ 1 < 2 * β) := by
    rcases hcase with hα | ⟨rfl, hβ⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by norm_num, by linarith⟩
  obtain ⟨K_tail, hK_tail, htail⟩ := tail_rpow_log_bound (2 * α) (2 * β) hab
  obtain ⟨c, hc_pos, hmain⟩ := main_theorem
  have hα_pos : 0 < α := by rcases hcase with hα | ⟨rfl, _⟩ <;> linarith
  let K : ℝ := Real.sqrt (K_tail * (2 * (c : ℝ)) ^ (2 * α) * (2 : ℝ) ^ (2 * |β|))
  refine ⟨K, Real.sqrt_pos.mpr (by positivity),
    fun {D _mD μ _ H _ _ _ _ _ hmem C₀} hC₀ {N₀} hd ↦ ?_⟩
  let S_ball := Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1
  have hd_sq_le : ∀ k ≥ max N₀ 2, (Metric.kolmogorovWidthE ℂ S_ball k).toReal ^ 2 ≤
      C₀ ^ 2 * ((k : ℝ) ^ (-(2 * α)) * (Real.log k) ^ (-(2 * β))) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hdk : (Metric.kolmogorovWidthE ℂ S_ball k).toReal ≤
        C₀ * (k : ℝ) ^ (-α) * (Real.log k) ^ (-β) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd k (le_trans (le_max_left _ _) hk))).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hdk 2).trans_eq ?_
    rw [mul_pow, mul_pow, rpow_neg_sq hk_pos, rpow_neg_sq hlogk_pos]; ring
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = max N₀ 2 := ⟨max N₀ 2, rfl⟩
  have hM2 : 2 ≤ M := hM_eq ▸ le_max_right _ _
  have htrace : rkhsFiniteTrace H μ := by
    rw [rkhsFiniteTrace_iff_summable_kolmogorovWidthE_sq hmem, ← summable_nat_add_iff M]
    have htail_sum := (htail M hM2).1
    let emb : ℕ → {k : ℕ // M ≤ k} := fun j ↦ ⟨j + M, Nat.le_add_left M j⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ by simpa [emb] using congrArg Subtype.val h
    have hshift := htail_sum.comp_injective hemb
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun j ↦ hd_sq_le (j + M) (hM_eq ▸ Nat.le_add_left M j)) (hshift.mul_left (C₀ ^ 2))
  refine ⟨max (c * M) (4 * c ^ 2), fun n hn ↦ ?_⟩
  let m : ℕ := n / c
  have hm_ge_M : M ≤ m :=
    (Nat.le_div_iff_mul_le hc_pos).mpr (by simpa [mul_comm] using le_trans (le_max_left _ _) hn)
  have hm2 : 2 ≤ m := hM2.trans hm_ge_M
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_4c2 : 4 * c ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := hc_pos; nlinarith : 0 < n)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := hc_pos; nlinarith : 1 < n))
  refine ((MeasureTheory.samplingNumberE_antitone ℂ μ (rkhsUnitBall H) (Nat.mul_div_le n c)).trans
    (hmain (hmem := hmem) htrace m hm1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have htail_m := htail m hm2
  have hsum_d : ∑' k : {k : ℕ // m ≤ k}, (Metric.kolmogorovWidthE ℂ S_ball k.1).toReal ^ 2 ≤
      C₀ ^ 2 * ∑' k : {k : ℕ // m ≤ k}, (k.1 : ℝ) ^ (-(2 * α)) * (Real.log k.1) ^ (-(2 * β)) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k ↦ hd_sq_le k.1 (hM_eq ▸ hm_ge_M.trans k.2))
      (((rkhsFiniteTrace_iff_summable_kolmogorovWidthE_sq hmem).mp htrace).comp_injective
        Subtype.val_injective) (htail_m.1.mul_left (C₀ ^ 2))
  have havg_le : (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
        (Metric.kolmogorovWidthE ℂ S_ball k.1).toReal ^ 2 ≤
      C₀ ^ 2 * (K_tail * (if 1 < 2 * α then (m : ℝ) ^ (-(2 * α)) * (Real.log m) ^ (-(2 * β))
        else (m : ℝ) ^ (-1 : ℝ) * (Real.log m) ^ (-(2 * β) + 1))) :=
    ((by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hsum_d (inv_nonneg.mpr hm_pos.le) :
      _ ≤ C₀ ^ 2 * _)).trans (mul_le_mul_of_nonneg_left htail_m.2 (sq_nonneg C₀))
  have hm_ge_div : (n : ℝ) / (2 * (c : ℝ)) ≤ (m : ℝ) := by
    have hlt : n < c * (m + 1) := Nat.lt_mul_div_succ n hc_pos
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (by nlinarith : n ≤ m * (2 * c)))
  have hlogm_half : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
    have h2c_le : 2 * (c : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : (2 * c) ^ 2 ≤ n))
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (m : ℝ) :=
      ((le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left h2c_le
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos.le))).trans hm_ge_div
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_le
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hn_pos] at h1
  have hm_rpow : (m : ℝ) ^ (-(2 * α)) ≤ (2 * (c : ℝ)) ^ (2 * α) * (n : ℝ) ^ (-(2 * α)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hn_pos (by positivity)) hm_ge_div
      (by linarith : -(2 * α) ≤ 0)
    rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * c), neg_neg] at h1
    exact h1.trans_eq (mul_comm _ _)
  have hlog_rpow_gen (γ : ℝ) :
      (Real.log (m : ℝ)) ^ γ ≤ (2 : ℝ) ^ |γ| * (Real.log (n : ℝ)) ^ γ := by
    by_cases hγ : 0 ≤ γ
    · exact (Real.rpow_le_rpow hlogm_pos.le
        (Real.log_le_log hm_pos (by exact_mod_cast Nat.div_le_self n c)) hγ).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hlogn_pos.le _)
          (Real.one_le_rpow one_le_two (abs_nonneg γ)))
    · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hlogm_half (by linarith : γ ≤ 0)
      rw [Real.mul_rpow (by positivity) hlogn_pos.le, one_div, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two] at h1; rwa [abs_of_neg (not_le.mp hγ)]
  have hK_sq : K ^ 2 = K_tail * (2 * (c : ℝ)) ^ (2 * α) * (2 : ℝ) ^ (2 * |β|) :=
    Real.sq_sqrt (by positivity)
  rcases hcase with hα | ⟨rfl, hβ⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : 1 < 2 * α) h)] at havg_le
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h)]
    have hlog_bd := hlog_rpow_gen (-(2 * β))
    rw [abs_neg, abs_mul, abs_of_pos zero_lt_two] at hlog_bd
    refine Real.sqrt_le_iff.mpr ⟨by positivity, havg_le.trans ((by gcongr : _ ≤ C₀ ^ 2 *
      (K_tail * (((2 * (c : ℝ)) ^ (2 * α) * (n : ℝ) ^ (-(2 * α))) *
        ((2 : ℝ) ^ (2 * |β|) * (Real.log n) ^ (-(2 * β)))))).trans_eq (by
      rw [mul_pow, mul_pow, mul_pow, hK_sq, rpow_neg_sq hn_pos, rpow_neg_sq hlogn_pos]; ring))⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))] at havg_le
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))]
    have hm_rpow1 : (m : ℝ) ^ (-1 : ℝ) ≤
        (2 * (c : ℝ)) ^ (2 * (1 / 2 : ℝ)) * (n : ℝ) ^ (-(2 * (1 / 2 : ℝ))) := by
      simpa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hm_rpow
    have h2pow_le : (2 : ℝ) ^ |-(2 * β) + 1| ≤ (2 : ℝ) ^ (2 * |β|) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by
        rw [abs_of_neg (by linarith : -(2 * β) + 1 < 0), abs_of_pos (by linarith)]; linarith)
    have hlog_bd : (Real.log (m : ℝ)) ^ (-(2 * β) + 1) ≤
        (2 : ℝ) ^ (2 * |β|) * (Real.log (n : ℝ)) ^ (-(2 * β) + 1) :=
      (hlog_rpow_gen (-(2 * β) + 1)).trans
        (mul_le_mul_of_nonneg_right h2pow_le (Real.rpow_nonneg hlogn_pos.le _))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, havg_le.trans ((by gcongr : _ ≤ C₀ ^ 2 *
      (K_tail * (((2 * (c : ℝ)) ^ (2 * (1 / 2 : ℝ)) * (n : ℝ) ^ (-(2 * (1 / 2 : ℝ)))) *
        ((2 : ℝ) ^ (2 * |β|) * (Real.log n) ^ (-(2 * β) + 1))))).trans_eq (by
      rw [mul_pow, mul_pow, mul_pow, hK_sq, rpow_neg_sq hn_pos, show
        ((Real.log (n : ℝ)) ^ (-β + 1 / 2)) ^ 2 = (Real.log (n : ℝ)) ^ (-(2 * β) + 1) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogn_pos.le]; congr 1; push_cast; ring]
      ring))⟩

end CorHilbert

/-! ### 3. Rademacher and Walsh Orthonormal System on `[0, 1)` -/

section WalshSystem

/-- The `j`-th Rademacher sign function `r_j(x) = (-1)^{⌊2^{j+1} x⌋}` on `[0, 1)`. -/
@[expose] noncomputable def rademacherSign (j : ℕ) (x : unitHalfOpen) : ℝ :=
  if (dyadicIndex (j + 1) x).1 % 2 = 0 then 1 else -1

/-- The `k`-th Walsh function `w_k(x) = ∏_{j : bit_j(k)=1} r_j(x)` on `[0, 1)`. -/
noncomputable def walshFunc (k : ℕ) (x : unitHalfOpen) : ℂ :=
  ((Finset.range (Nat.clog 2 (k + 1))).prod
    (fun j ↦ if Nat.testBit k j then rademacherSign j x else 1) : ℝ)

theorem walshFunc_def (k : ℕ) (x : unitHalfOpen) :
    walshFunc k x = ((Finset.range (Nat.clog 2 (k + 1))).prod
      (fun j ↦ if Nat.testBit k j then rademacherSign j x else 1) : ℝ) := by rw [walshFunc]

@[simp]
theorem walshFunc_zero (x : unitHalfOpen) : walshFunc 0 x = 1 := by simp [walshFunc_def]

private lemma lt_two_pow_clog (k : ℕ) : k < 2 ^ Nat.clog 2 (k + 1) :=
  lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_pow_clog one_lt_two _)

private lemma prod_testBit_range_eq {α : Type*} [CommMonoid α] {k T : ℕ} (hk : k < 2 ^ T)
    (f : ℕ → α) :
    ∏ j ∈ Finset.range (Nat.clog 2 (k + 1)), (if Nat.testBit k j then f j else 1) =
      ∏ j ∈ Finset.range T, (if Nat.testBit k j then f j else 1) := by
  refine Finset.prod_subset (M := α)
    (Finset.range_mono ((Nat.clog_le_iff_le_pow one_lt_two).mpr hk)) fun j _ hjc ↦ ?_
  simp [Nat.testBit_eq_false_of_lt ((lt_two_pow_clog k).trans_le
    (Nat.pow_le_pow_right (by decide) (not_lt.mp (by simpa using hjc))))]

private lemma testBit_eq_decide_div_mod (n i : ℕ) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private lemma testBit_two_pow_add_lt {T k j : ℕ} (hj : j < T) :
    Nat.testBit (2 ^ T + k) j = Nat.testBit k j := by
  have hT : 2 ^ T = 2 ^ j * (2 * 2 ^ (T - 1 - j)) := by
    conv_lhs => rw [show T = j + (1 + (T - 1 - j)) by omega, pow_add, pow_add, pow_one]
  rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod, hT,
    Nat.mul_add_div (Nat.two_pow_pos j), Nat.mul_add_mod]

private lemma testBit_two_pow_add_eq {T k : ℕ} (hk : k < 2 ^ T) :
    Nat.testBit (2 ^ T + k) T = true := by
  rw [testBit_eq_decide_div_mod, show (2 ^ T + k) / 2 ^ T = 1 by
    rw [show 2 ^ T + k = 2 ^ T * 1 + k by ring, Nat.mul_add_div (Nat.two_pow_pos T),
      Nat.div_eq_of_lt hk, add_zero]]; decide

private lemma dyadicIndex_succ_div_pow {j T : ℕ} (hj : j < T) (x : unitHalfOpen) :
    (dyadicIndex (j + 1) x).1 = (dyadicIndex T x).1 / 2 ^ (T - 1 - j) := by
  change ⌊(x : ℝ) * (2 : ℝ) ^ (j + 1)⌋₊ = ⌊(x : ℝ) * (2 : ℝ) ^ T⌋₊ / 2 ^ (T - 1 - j)
  have hmul : (x : ℝ) * (2 : ℝ) ^ T =
      (x : ℝ) * (2 : ℝ) ^ (j + 1) * ((2 ^ (T - 1 - j) : ℕ) : ℝ) := by
    push_cast; conv_lhs => rw [show T = (j + 1) + (T - 1 - j) by omega, pow_add]
    ring
  rw [show (x : ℝ) * (2 : ℝ) ^ (j + 1) = ((x : ℝ) * (2 : ℝ) ^ T) / ((2 ^ (T - 1 - j) : ℕ) : ℝ) by
    rw [hmul, mul_div_cancel_right₀ _ (by positivity)], Nat.floor_div_natCast]

private lemma rademacherSign_eq_ite_testBit {j T : ℕ} (hj : j < T) (x : unitHalfOpen) :
    rademacherSign j x = if Nat.testBit (dyadicIndex T x).1 (T - 1 - j) then -1 else 1 := by
  rw [rademacherSign, dyadicIndex_succ_div_pow hj x, testBit_eq_decide_div_mod]
  rcases Nat.mod_two_eq_zero_or_one ((dyadicIndex T x).1 / 2 ^ (T - 1 - j)) with h | h <;>
    simp [h]

private def walshCoeff (k T m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range T,
    if Nat.testBit k j then (if Nat.testBit m (T - 1 - j) then -1 else 1) else 1

private lemma walshFunc_eq_walshCoeff {k T : ℕ} (hk : k < 2 ^ T) (x : unitHalfOpen) :
    walshFunc k x = ((walshCoeff k T (dyadicIndex T x).1 : ℝ) : ℂ) := by
  rw [walshFunc_def, prod_testBit_range_eq hk]
  exact congrArg Complex.ofReal (Finset.prod_congr rfl fun j hj ↦ by
    rw [rademacherSign_eq_ite_testBit (Finset.mem_range.mp hj)])

private lemma walshFunc_eq_sum_dyadicChi {k T : ℕ} (hk : k < 2 ^ T) (x : unitHalfOpen) :
    walshFunc k x = ∑ m : Fin (2 ^ T), ((walshCoeff k T m.1 : ℝ) : ℂ) * dyadicChi T m x := by
  rw [walshFunc_eq_walshCoeff hk]; simp [dyadicChi_eq_ite_dyadicIndex]

theorem norm_walshFunc (k : ℕ) (x : unitHalfOpen) : ‖walshFunc k x‖ = 1 := by
  let T := Nat.clog 2 (k + 1)
  have hsq : walshCoeff k T (dyadicIndex T x).1 ^ 2 = 1 := by
    rw [walshCoeff, ← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ ↦ by split_ifs <;> norm_num
  rw [walshFunc_eq_walshCoeff (lt_two_pow_clog k) x, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg (walshCoeff k T (dyadicIndex T x).1),
    sq_abs (walshCoeff k T (dyadicIndex T x).1)]

@[fun_prop]
theorem measurable_walshFunc (k : ℕ) : Measurable (walshFunc k) := by
  rw [show walshFunc k = fun x ↦ ∑ m : Fin (2 ^ Nat.clog 2 (k + 1)),
      ((walshCoeff k _ m.1 : ℝ) : ℂ) * dyadicChi _ m x from
    funext (walshFunc_eq_sum_dyadicChi (lt_two_pow_clog k))]
  exact Finset.measurable_fun_sum Finset.univ fun m _ ↦
    measurable_const.mul (measurable_dyadicChi _ m)

theorem memLp_walshFunc (k : ℕ) : MemLp (walshFunc k) 2 unitHalfOpenVolume :=
  MemLp.of_bound (measurable_walshFunc k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (norm_walshFunc k x).le)

private lemma sum_range_pow_two_prod_testBit (T : ℕ) (s : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 ^ T), ∏ j ∈ Finset.range T, (if Nat.testBit k j then s j else 1) =
      ∏ j ∈ Finset.range T, (1 + s j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range (2 ^ T), ∏ j ∈ Finset.range (T + 1),
          (if Nat.testBit k j then s j else 1) =
        ∑ k ∈ Finset.range (2 ^ T), ∏ j ∈ Finset.range T, (if Nat.testBit k j then s j else 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.prod_range_succ, Nat.testBit_eq_false_of_lt (Finset.mem_range.mp hk)]; simp
    have h2 : ∑ k ∈ Finset.range (2 ^ T), ∏ j ∈ Finset.range (T + 1),
          (if Nat.testBit (2 ^ T + k) j then s j else 1) =
        (∑ k ∈ Finset.range (2 ^ T), ∏ j ∈ Finset.range T,
          (if Nat.testBit k j then s j else 1)) * s T := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_range_succ, testBit_two_pow_add_eq (Finset.mem_range.mp hk)]
      simp only [↓reduceIte]
      exact congrArg (· * s T) (Finset.prod_congr rfl fun j hj ↦ by
        rw [testBit_two_pow_add_lt (Finset.mem_range.mp hj)])
    rw [h1, h2, ih, Finset.prod_range_succ]; ring

private lemma integral_walshFunc_of_ne_zero {k T : ℕ} (hk0 : k ≠ 0) (hk : k < 2 ^ T) :
    ∫ x, walshFunc k x ∂unitHalfOpenVolume = 0 := by
  have hint_chi (m : Fin (2 ^ T)) :
      ∫ x, dyadicChi T m x ∂unitHalfOpenVolume = (((2⁻¹ : ℝ) ^ T : ℝ) : ℂ) := by
    rw [dyadicChi_def, integral_indicator (measurableSet_dyadicInterval T m), setIntegral_const,
      unitHalfOpenVolume_real_dyadicInterval, Complex.real_smul, mul_one]
  rw [show walshFunc k = fun x ↦ ∑ m : Fin (2 ^ T),
      ((walshCoeff k T m.1 : ℝ) : ℂ) * dyadicChi T m x from funext (walshFunc_eq_sum_dyadicChi hk),
    integral_finsetSum _ fun m _ ↦ ((memLp_dyadicChi T m).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul, hint_chi, ← Finset.sum_mul, ← Complex.ofReal_sum,
    Fin.sum_univ_eq_sum_range (f := fun m : ℕ ↦ walshCoeff k T m)]
  have hcoeff (m : ℕ) : walshCoeff k T m = ∏ j ∈ Finset.range T,
      (if Nat.testBit m j then (if Nat.testBit k (T - 1 - j) then (-1 : ℝ) else 1) else 1) :=
    Finset.prod_bij (fun j _ ↦ T - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun _ hj₁ _ hj₂ _ ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun j hj ↦ ⟨T - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun j hj ↦ by
        have := Finset.mem_range.mp hj; rw [show T - 1 - (T - 1 - j) = j by omega]
        cases Nat.testBit k j <;> cases Nat.testBit m (T - 1 - j) <;> rfl)
  have hsum : ∑ m ∈ Finset.range (2 ^ T), walshCoeff k T m = 0 := by
    simp_rw [hcoeff, sum_range_pow_two_prod_testBit]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, Nat.testBit k j₀ = true := by
      by_contra! hno; exact hk0 (Nat.zero_of_testBit_eq_false fun j ↦ Bool.eq_false_iff.mpr (hno j))
    have hj₀_lt : j₀ < T := by
      by_contra! hle
      rw [Nat.testBit_eq_false_of_lt (hk.trans_le (Nat.pow_le_pow_right (by decide) hle))] at hj₀
      exact Bool.false_ne_true hj₀
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : T - 1 - j₀ < T)) ?_
    rw [show T - 1 - (T - 1 - j₀) = j₀ by omega, hj₀]; norm_num
  rw [hsum]; simp

private lemma star_walshFunc_mul_walshFunc (k₁ k₂ : ℕ) (x : unitHalfOpen) :
    star (walshFunc k₁ x) * walshFunc k₂ x = walshFunc (k₁ ^^^ k₂) x := by
  let T := max (Nat.clog 2 (k₁ + 1)) (Nat.clog 2 (k₂ + 1))
  have hk₁ : k₁ < 2 ^ T :=
    (lt_two_pow_clog k₁).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hk₂ : k₂ < 2 ^ T :=
    (lt_two_pow_clog k₂).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [walshFunc_eq_walshCoeff hk₁, walshFunc_eq_walshCoeff hk₂,
    walshFunc_eq_walshCoeff (Nat.xor_lt_two_pow hk₁ hk₂), Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1; simp only [walshCoeff, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ by
    rw [Nat.testBit_xor]
    cases Nat.testBit k₁ j <;> cases Nat.testBit k₂ j <;>
      cases Nat.testBit (dyadicIndex T x).1 (T - 1 - j) <;> norm_num

/-- The Walsh system `(walshFunc k)` is orthonormal in `Lp ℂ 2 unitHalfOpenVolume`. -/
theorem orthonormal_walshFunc :
    Orthonormal ℂ (fun k : ℕ ↦ (memLp_walshFunc k).toLp (walshFunc k)) := by
  rw [orthonormal_toLp_iff]
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [show (fun x : unitHalfOpen ↦ ‖walshFunc k x‖ ^ 2) = fun _ ↦ 1 from funext fun x ↦ by
      rw [norm_walshFunc, one_pow], integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one]
  · simp_rw [RCLike.inner_apply, mul_comm (walshFunc k _), ← RCLike.star_def,
      star_walshFunc_mul_walshFunc]
    exact integral_walshFunc_of_ne_zero (fun h ↦ hjk (Nat.eq_of_testBit_eq fun i ↦ by
        have := congrArg (·.testBit i) h; simpa [Nat.testBit_xor] using this))
      (Nat.xor_lt_two_pow
        ((lt_two_pow_clog j).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
        ((lt_two_pow_clog k).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))))

/-- Dyadic Walsh kernel sum identity: for every level `T` and `x, y ∈ [0, 1)`,
`∑_{k < 2^T} conj(w_k(x)) w_k(y) = 2^T` if `x, y` share the same level-`T` dyadic interval,
and `0` otherwise. -/
theorem walsh_kernel_sum (T : ℕ) (x y : unitHalfOpen) :
    ∑ k ∈ Finset.range (2 ^ T), star (walshFunc k x) * walshFunc k y =
      if dyadicIndex T x = dyadicIndex T y then ((2 ^ T : ℕ) : ℂ) else 0 := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ T)) :
      star (walshFunc k x) * walshFunc k y = ((∏ j ∈ Finset.range T,
        (if Nat.testBit k j then rademacherSign j x * rademacherSign j y else 1) : ℝ) : ℂ) := by
    have hkT := Finset.mem_range.mp hk
    rw [walshFunc_def, walshFunc_def, prod_testBit_range_eq hkT, prod_testBit_range_eq hkT,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum,
    sum_range_pow_two_prod_testBit T (fun j ↦ rademacherSign j x * rademacherSign j y)]
  split_ifs with hxy
  · have hprod : ∏ j ∈ Finset.range T, (1 + rademacherSign j x * rademacherSign j y) =
        ((2 ^ T : ℕ) : ℝ) := (Finset.prod_congr rfl fun j hj ↦ by
      rw [rademacherSign_eq_ite_testBit (Finset.mem_range.mp hj) x,
        rademacherSign_eq_ite_testBit (Finset.mem_range.mp hj) y, hxy]
      split_ifs <;> norm_num : _ = ∏ _j ∈ Finset.range T, (2 : ℝ)).trans
        (by simp [Finset.prod_const])
    rw [hprod]; norm_cast
  · obtain ⟨i, hi⟩ : ∃ i, Nat.testBit (dyadicIndex T x).1 i ≠
        Nat.testBit (dyadicIndex T y).1 i := by
      by_contra! hall; exact hxy (Fin.ext (Nat.eq_of_testBit_eq hall))
    have hiT : i < T := by
      by_contra! hle
      exact hi ((Nat.testBit_eq_false_of_lt ((dyadicIndex T x).2.trans_le
        (Nat.pow_le_pow_right (by decide) hle))).trans (Nat.testBit_eq_false_of_lt
          ((dyadicIndex T y).2.trans_le (Nat.pow_le_pow_right (by decide) hle))).symm)
    have hzero : ∏ j ∈ Finset.range T, (1 + rademacherSign j x * rademacherSign j y) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : T - 1 - i < T)) ?_
      rw [rademacherSign_eq_ite_testBit (T := T) (by omega) x,
        rademacherSign_eq_ite_testBit (T := T) (by omega) y, show T - 1 - (T - 1 - i) = i by omega]
      cases hx : Nat.testBit (dyadicIndex T x).1 i <;>
        cases hy : Nat.testBit (dyadicIndex T y).1 i
      · exact absurd (hx.trans hy.symm) hi
      · norm_num
      · norm_num
      · exact absurd (hx.trans hy.symm) hi
    rw [hzero, Complex.ofReal_zero]

end WalshSystem

/-! ### 4. Walsh RKHS Sharpness Witness (`cor_Hilbert_sharp`) -/

section HilbertSharpness

/-- Canonical domain subtype `(Set.univ : Set unitHalfOpen)` for `walshRKHS`. -/
@[expose] def walshDom : Set unitHalfOpen := Set.univ

theorem walshDom_compl_null : unitHalfOpenVolume walshDomᶜ = 0 := by simp [walshDom]

/-- Canonical Lebesgue probability measure on `walshDom`. -/
@[expose] noncomputable def walshMeasure : Measure walshDom := unitHalfOpenVolume.comap Subtype.val

theorem isProbabilityMeasure_walshMeasure : IsProbabilityMeasure walshMeasure := by
  have hmp := measurePreserving_subtypeVal_comap walshDom_compl_null
  exact ⟨by rw [walshMeasure, ← Set.preimage_univ (f := Subtype.val),
    hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩

instance instIsProbabilityMeasureWalshMeasure : IsProbabilityMeasure walshMeasure :=
  isProbabilityMeasure_walshMeasure

theorem nonempty_walshDom : Nonempty walshDom :=
  ⟨⟨Classical.choice nonempty_unitHalfOpen, Set.mem_univ _⟩⟩

/-- Offset `K₀ ≥ 3` ensuring `(k + K₀)^{-α} (log (k + K₀))^{-β}` is strictly decreasing. -/
@[expose] noncomputable def walshK0 (α β : ℝ) : ℕ :=
  max 3 (Nat.ceil (Real.exp (|β| / α)) + 1)

/-- Polynomial-logarithmic weight `σ_k = (k + K₀)^{-α} (log (k + K₀))^{-β}`. -/
@[expose] noncomputable def walshWeight (α β : ℝ) (k : ℕ) : ℝ :=
  ((k + walshK0 α β : ℕ) : ℝ) ^ (-α) * (Real.log ((k + walshK0 α β : ℕ) : ℝ)) ^ (-β)

theorem walshWeight_def (α β : ℝ) (k : ℕ) :
    walshWeight α β k =
      ((k + walshK0 α β : ℕ) : ℝ) ^ (-α) * (Real.log ((k + walshK0 α β : ℕ) : ℝ)) ^ (-β) :=
  rfl

theorem walshWeight_pos (α β : ℝ) (k : ℕ) : 0 < walshWeight α β k := by
  have h3 : (3 : ℝ) ≤ ((k + walshK0 α β : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left 3 _).trans (Nat.le_add_left (walshK0 α β) k)
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)

private lemma log_add_le_two_log {K₀ n : ℕ} (hn2 : 2 ≤ n) (hnK : K₀ ≤ n) :
    Real.log ((n + K₀ : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h : ((n + K₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (calc n + K₀ ≤ 2 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right n hn2
      _ = n ^ 2 := by ring)
  simpa [Real.log_pow] using Real.log_le_log (by positivity) h

theorem walshWeight_strictAnti {α β : ℝ} (hα : 0 < α) : StrictAnti (walshWeight α β) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  let K₀ := walshK0 α β
  let x : ℝ := ((k + K₀ : ℕ) : ℝ)
  have hx1 : ((k + 1 + K₀ : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
  have hexp_lt : Real.exp (|β| / α) < x := by
    have h1 := Nat.le_ceil (Real.exp (|β| / α))
    have h2 : (Nat.ceil (Real.exp (|β| / α)) : ℝ) + 1 ≤ ((k + K₀ : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right 3 _).trans (Nat.le_add_left K₀ k)
    change _ < ((k + K₀ : ℕ) : ℝ); linarith
  have hx3 : 3 ≤ x := by
    change (3 : ℝ) ≤ ((k + K₀ : ℕ) : ℝ)
    exact_mod_cast (le_max_left 3 _).trans (Nat.le_add_left K₀ k)
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx1_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have hlog_exp_lt : -α * Real.log (x + 1) + (-β) * Real.log (Real.log (x + 1)) <
      -α * Real.log x + (-β) * Real.log (Real.log x) := by
    let L : ℝ := Real.log ((x + 1) / x)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hx_pos).mpr (by linarith))
    have hL_eq : L = Real.log (x + 1) - Real.log x := Real.log_div hx1_pos.ne' hx_pos.ne'
    have hαL : α * Real.log (x + 1) - α * Real.log x = α * L := by rw [hL_eq]; ring
    by_cases hβ : 0 ≤ β
    · have hlog_le := Real.log_le_log hlogx_pos (Real.log_le_log hx_pos (by linarith : x ≤ x + 1))
      linarith [mul_le_mul_of_nonpos_left hlog_le (by linarith : -β ≤ 0), mul_pos hα hL_pos]
    · have hlog_ratio : Real.log (Real.log (x + 1) / Real.log x) ≤ L / Real.log x := by
        have h1 : Real.log (x + 1) / Real.log x = 1 + L / Real.log x := by
          rw [hL_eq, one_add_div hlogx_pos.ne']; ring
        linarith [Real.log_le_sub_one_of_pos (div_pos hlogx1_pos hlogx_pos)]
      have hdiv_lt : (-β) / Real.log x < α := by
        have hlt_log := (Real.lt_log_iff_exp_lt hx_pos).mpr hexp_lt
        rw [abs_of_neg (not_le.mp hβ)] at hlt_log
        exact (div_lt_iff₀ hlogx_pos).mpr (((div_lt_iff₀ hα).mp hlt_log).trans_eq (mul_comm _ _))
      have hstep1 : (-β) * (Real.log (Real.log (x + 1)) - Real.log (Real.log x)) ≤
          ((-β) / Real.log x) * L := by
        rw [← Real.log_div hlogx1_pos.ne' hlogx_pos.ne']
        exact (mul_le_mul_of_nonneg_left hlog_ratio (by linarith)).trans_eq (by ring)
      linarith [mul_lt_mul_of_pos_right hdiv_lt hL_pos]
  have hexp := Real.exp_lt_exp.mpr hlog_exp_lt
  rw [Real.exp_add, Real.exp_add, mul_comm (-α), mul_comm (-β), mul_comm (-α), mul_comm (-β),
    ← Real.rpow_def_of_pos hx1_pos, ← Real.rpow_def_of_pos hlogx1_pos,
    ← Real.rpow_def_of_pos hx_pos, ← Real.rpow_def_of_pos hlogx_pos] at hexp
  dsimp only [walshWeight]; rwa [hx1]

theorem summable_walshWeight_sq {α β : ℝ} (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)) :
    Summable fun k : ℕ ↦ walshWeight α β k ^ 2 := by
  have hab : 1 < 2 * α ∨ (2 * α = 1 ∧ 1 < 2 * β) := by
    rcases hcase with hα | ⟨rfl, hβ⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by norm_num, by linarith⟩
  let K₀ := walshK0 α β
  have hK₀2 : 2 ≤ K₀ := le_trans (by decide) (le_max_left 3 _)
  let emb : ℕ → {k : ℕ // K₀ ≤ k} := fun k ↦ ⟨k + K₀, Nat.le_add_left K₀ k⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ by simpa [emb] using congrArg Subtype.val h
  refine (((tail_rpow_log_bound (2 * α) (2 * β) hab).choose_spec.2 K₀ hK₀2).1.comp_injective
    hemb).congr fun k ↦ ?_
  dsimp only [Function.comp_apply, emb, walshWeight]
  have hk_pos : (0 : ℝ) < ((k + K₀ : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hK₀2.trans (Nat.le_add_left K₀ k))
  have hlog_pos : 0 < Real.log ((k + K₀ : ℕ) : ℝ) := Real.log_pos (by
    exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (hK₀2.trans (Nat.le_add_left K₀ k)))
  rw [mul_pow, rpow_neg_sq hk_pos, rpow_neg_sq hlog_pos]

theorem walshKernel_summable {α β : ℝ} (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β))
    (x : unitHalfOpen) (_hx : x ∈ walshDom) :
    Summable fun k : ℕ ↦ walshWeight α β k ^ 2 * ‖walshFunc k x‖ ^ 2 := by
  simpa [norm_walshFunc] using summable_walshWeight_sq hcase

/-- Weighted Walsh RKHS on `walshDom` with weights `walshWeight α β`. -/
abbrev walshRKHS (α β : ℝ) (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)) : Type :=
  WeightedOrthoRKHS memLp_walshFunc orthonormal_walshFunc (walshWeight_pos α β)
    (summable_walshWeight_sq hcase) walshDom_compl_null (walshKernel_summable hcase)

theorem walshRKHS_memLp {α β : ℝ} {hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)}
    (f : walshRKHS α β hcase) : MemLp (f : walshDom → ℂ) 2 walshMeasure :=
  WeightedOrthoRKHS.memLp f

/-- The unit ball of any separable complex RKHS embedding into `L²(μ)` satisfies Assumption A. -/
theorem isAssumptionA_rkhsUnitBall {D H : Type*} {_mD : MeasurableSpace D} (μ : Measure D)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) :
    Function.IsAssumptionA μ (rkhsUnitBall H) := by
  let toFun : H →ₗ[ℂ] D → ℂ :=
    { toFun := fun f ↦ (f : D → ℂ), map_add' := RKHS.coe_add,
      map_smul' := fun c f ↦ RKHS.coe_smul f c }
  exact Function.isAssumptionA_of_separable_normedSpace μ toFun RKHS.coeCLM_injective
    (rkhsToLpCLM H μ hmem) (fun f ↦ rkhsToLpCLM_coeFn_ae H μ hmem f)
    (fun x ↦ RKHS.continuous_eval_const x)

private lemma walshRKHS_kolmogorovWidthE_eq {α β : ℝ}
    (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)) (n : ℕ) :
    Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall (walshRKHS α β hcase) ↦
      (memLp_rkhsUnitBall walshRKHS_memLp f.1 f.2).toLp f.1) n =
      ENNReal.ofReal (walshWeight α β n) := by
  have hα : 0 < α := by rcases hcase with h | ⟨rfl, _⟩ <;> linarith
  rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (hmem := walshRKHS_memLp),
    show rkhsSingVal (walshRKHS α β hcase) walshMeasure walshRKHS_memLp n = walshWeight α β n from
      WeightedOrthoRKHS.rkhsSingVal_eq (walshWeight_strictAnti hα).antitone n]

theorem walshRKHS_kolmogorovWidthE_le {α β : ℝ}
    (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n ≥ max 2 (walshK0 α β),
      Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall (walshRKHS α β hcase) ↦
          (memLp_rkhsUnitBall walshRKHS_memLp f.1 f.2).toLp f.1) n ≤
        ENNReal.ofReal (C₁ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) := by
  have hα : 0 < α := by rcases hcase with hα | ⟨rfl, _⟩ <;> linarith
  refine ⟨(2 : ℝ) ^ (max (-β) 0), by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_le : (n : ℝ) ≤ ((n + walshK0 α β : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n _
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le := Real.log_le_log hn_pos hn_le
  have hlog_rpow : (Real.log ((n + walshK0 α β : ℕ) : ℝ)) ^ (-β) ≤
      (2 : ℝ) ^ (max (-β) 0) * (Real.log (n : ℝ)) ^ (-β) := by
    by_cases hβ : 0 ≤ β
    · exact (Real.rpow_le_rpow_of_nonpos hlogn_pos hlog_le (by linarith)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hlogn_pos.le _)
          (Real.one_le_rpow one_le_two (le_max_right _ _)))
    · have h1 := Real.rpow_le_rpow (hlogn_pos.trans_le hlog_le).le
        (log_add_le_two_log (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn))
        (by linarith : 0 ≤ -β)
      rw [Real.mul_rpow zero_le_two hlogn_pos.le] at h1; rwa [max_eq_left (by linarith : 0 ≤ -β)]
  rw [walshRKHS_kolmogorovWidthE_eq]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul (Real.rpow_le_rpow_of_nonpos hn_pos hn_le (by linarith))
      hlog_rpow (Real.rpow_nonneg (hlogn_pos.trans_le hlog_le).le _)
      (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring))

private lemma ofReal_le_samplingNumberE_of_vanishing_prob {D : Type*} {_mD : MeasurableSpace D}
    {μ : Measure D} [IsProbabilityMeasure μ] {F : Set (D → ℂ)} (hmem : ∀ f ∈ F, MemLp f 2 μ)
    {n : ℕ} {r : ℝ}
    (hex : ∀ x : Fin n → D, ∃ f ∈ F, (∀ i : Fin n, f (x i) = 0) ∧ r ≤ ‖∫ t, f t ∂μ‖) :
    ENNReal.ofReal r ≤ MeasureTheory.samplingNumberE ℂ μ F n := by
  rw [MeasureTheory.samplingNumberE_eq_iInf_memLp]
  refine le_iInf fun x ↦ le_iInf fun ψ ↦ le_iInf fun _ ↦ ?_
  obtain ⟨f, hf_mem, hf_vanish, hf_int⟩ := hex x
  have hone : MemLp (fun _ : D ↦ (1 : ℂ)) 2 μ := memLp_const 1
  have h1_norm : ‖hone.toLp (fun _ : D ↦ (1 : ℂ))‖ = 1 := by
    have hsq : ‖hone.toLp (fun _ : D ↦ (1 : ℂ))‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj, show ((‖hone.toLp (fun _ : D ↦ (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) =
          ⟪hone.toLp (fun _ : D ↦ (1 : ℂ)), hone.toLp (fun _ : D ↦ (1 : ℂ))⟫_ℂ by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast,
        L2.inner_def, integral_congr_ae (g := fun _ ↦ (1 : ℂ))
          (by filter_upwards [hone.coeFn_toLp] with t ht; rw [ht]; simp),
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one]; simp
    nlinarith [norm_nonneg (hone.toLp (fun _ : D ↦ (1 : ℂ)))]
  have hint_norm : ‖∫ t, f t ∂μ‖ ≤ (eLpNorm f 2 μ).toReal := by
    have hint : ∫ t, f t ∂μ = ⟪hone.toLp (fun _ : D ↦ (1 : ℂ)), (hmem f hf_mem).toLp f⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hone.coeFn_toLp, (hmem f hf_mem).coeFn_toLp] with t h1 h2; rw [h1, h2]; simp
    calc ‖∫ t, f t ∂μ‖ = ‖⟪hone.toLp (fun _ ↦ 1), (hmem f hf_mem).toLp f⟫_ℂ‖ := by rw [hint]
      _ ≤ ‖hone.toLp (fun _ ↦ 1)‖ * ‖(hmem f hf_mem).toLp f‖ := norm_inner_le_norm _ _
      _ = (eLpNorm f 2 μ).toReal := by
          rw [h1_norm, one_mul, Lp.norm_def, eLpNorm_congr_ae (hmem f hf_mem).coeFn_toLp]
  have hle : ENNReal.ofReal r ≤ eLpNorm f 2 μ := (ENNReal.ofReal_le_ofReal
    (hf_int.trans hint_norm)).trans_eq (ENNReal.ofReal_toReal (hmem f hf_mem).eLpNorm_ne_top)
  have hsup := le_iSup (fun g : F ↦ eLpNorm (fun t ↦ g.1 t - ∑ i, g.1 (x i) * ψ i t) 2 μ)
    ⟨f, hf_mem⟩
  dsimp only at hsup
  rw [show (fun t ↦ f t - ∑ i, f (x i) * ψ i t) = f from by ext t; simp [hf_vanish]] at hsup
  exact hle.trans hsup

private lemma walsh_bucket_sq_lower {n : ℕ} (hn : 1 ≤ n) (x : Fin n → walshDom) (y : Fin n → ℂ)
    {ℓ : ℕ} (hℓ : 2 * n ≤ 2 ^ ℓ) :
    ((2 ^ ℓ : ℝ) / (2 * (n : ℝ))) * ‖∑ i : Fin n, y i‖ ^ 2 ≤
      ∑ k ∈ Finset.Ico 1 (2 ^ ℓ), ‖∑ i : Fin n, y i * walshFunc k (x i).1‖ ^ 2 := by
  let S : ℝ := ∑ k ∈ Finset.range (2 ^ ℓ), ‖∑ i : Fin n, y i * walshFunc k (x i).1‖ ^ 2
  let I : Finset (Fin (2 ^ ℓ)) := Finset.univ.image fun i : Fin n ↦ dyadicIndex ℓ (x i).1
  let b : Fin (2 ^ ℓ) → ℂ := fun m ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ dyadicIndex ℓ (x i).1 = m), y i
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hterm (k : ℕ) : ((‖∑ i : Fin n, y i * walshFunc k (x i).1‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n,
        star (y i) * y j * (star (walshFunc k (x i).1) * walshFunc k (x j).1) := by
    rw [hnorm_sq, star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul]; ring
  have hS_eq : ((S : ℝ) : ℂ) = ((2 ^ ℓ : ℕ) : ℂ) * ∑ m ∈ I, star (b m) * b m := by
    rw [show ((S : ℝ) : ℂ) = ∑ k ∈ Finset.range (2 ^ ℓ),
      ((‖∑ i : Fin n, y i * walshFunc k (x i).1‖ ^ 2 : ℝ) : ℂ) by simp [S, Complex.ofReal_sum]]
    simp_rw [hterm]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range (2 ^ ℓ)), ← Finset.mul_sum, walsh_kernel_sum]
    have hbucket (i : Fin n) : ∑ j : Fin n, star (y i) * y j *
        (if dyadicIndex ℓ (x i).1 = dyadicIndex ℓ (x j).1 then ((2 ^ ℓ : ℕ) : ℂ) else 0) =
        ((2 ^ ℓ : ℕ) : ℂ) * (star (y i) * b (dyadicIndex ℓ (x i).1)) := by
      refine (Finset.sum_congr rfl (g := fun j ↦ ((2 ^ ℓ : ℕ) : ℂ) *
        if dyadicIndex ℓ (x i).1 = dyadicIndex ℓ (x j).1 then star (y i) * y j else 0)
        fun j _ ↦ by split_ifs <;> ring).trans ?_
      rw [← Finset.mul_sum]; congr 1; rw [Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [eq_comm]) fun _ _ ↦ rfl
    simp_rw [hbucket, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin n ↦ dyadicIndex ℓ (x i).1)
      (f := fun i : Fin n ↦ star (y i) * b (dyadicIndex ℓ (x i).1)) (s := Finset.univ)
      (t := I) (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun i ↦ star (y i) * b m) fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2], ← Finset.sum_mul, ← star_sum]
  have hS_real : S = (2 ^ ℓ : ℝ) * ∑ m ∈ I, ‖b m‖ ^ 2 := by
    have hre := congrArg Complex.re hS_eq
    simp_rw [← hnorm_sq, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre; push_cast at hre; exact hre
  have hsum_y : ∑ i : Fin n, y i = ∑ m ∈ I, b m := by
    simpa [b] using (Finset.sum_fiberwise_of_maps_to
      (g := fun i : Fin n ↦ dyadicIndex ℓ (x i).1) (f := y) (s := Finset.univ) (t := I)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
  have hcs : ‖∑ i : Fin n, y i‖ ^ 2 ≤ (n : ℝ) * ∑ m ∈ I, ‖b m‖ ^ 2 :=
    ((pow_le_pow_left₀ (norm_nonneg _) (by rw [hsum_y]; exact norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := I) (f := fun m ↦ ‖b m‖))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le.trans (by simp))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hS_ge : ((2 ^ ℓ : ℝ) / (n : ℝ)) * ‖∑ i : Fin n, y i‖ ^ 2 ≤ S := by
    rw [hS_real, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hn)]
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
  have hS_split : S = ‖∑ i : Fin n, y i‖ ^ 2 +
      ∑ k ∈ Finset.Ico 1 (2 ^ ℓ), ‖∑ i : Fin n, y i * walshFunc k (x i).1‖ ^ 2 := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (f := fun k ↦ ‖∑ i : Fin n, y i * walshFunc k (x i).1‖ ^ 2) (Nat.one_le_pow ℓ 2 (by decide))
    rw [Finset.sum_range_one] at hsplit; simpa [S, walshFunc_zero] using hsplit.symm
  have hhalf : 1 ≤ (2 ^ ℓ : ℝ) / (2 * (n : ℝ)) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hℓ)
  have hcoef : (2 ^ ℓ : ℝ) / (2 * (n : ℝ)) ≤ (2 ^ ℓ : ℝ) / (n : ℝ) - 1 := by
    linarith [show (2 ^ ℓ : ℝ) / (n : ℝ) - (2 ^ ℓ : ℝ) / (2 * (n : ℝ)) =
      (2 ^ ℓ : ℝ) / (2 * (n : ℝ)) by ring]
  linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖∑ i : Fin n, y i‖),
    show ((2 ^ ℓ : ℝ) / (n : ℝ) - 1) * ‖∑ i : Fin n, y i‖ ^ 2 =
      ((2 ^ ℓ : ℝ) / (n : ℝ)) * ‖∑ i : Fin n, y i‖ ^ 2 - ‖∑ i : Fin n, y i‖ ^ 2 by ring]

private lemma sum_Ico_sub_succ {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      ih (by omega)]; ring

private lemma abel_sum_Ico_le {u a : ℕ → ℝ} (hu_anti : Antitone u) (hu_nn : ∀ k, 0 ≤ u k)
    (ha_nn : ∀ k, 0 ≤ a k) {L₀ L : ℕ} :
    ∑ ℓ ∈ Finset.Ico L₀ L, (u (2 ^ ℓ) - u (2 ^ (ℓ + 1))) * ∑ k ∈ Finset.Ico 1 (2 ^ ℓ), a k ≤
      ∑ k ∈ Finset.Ico 1 (2 ^ L), u k * a k := by
  let w : ℕ → ℝ := fun ℓ ↦ u (2 ^ ℓ)
  have hinner (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico L₀ L) :
      (w ℓ - w (ℓ + 1)) * ∑ k ∈ Finset.Ico 1 (2 ^ ℓ), a k =
        ∑ k ∈ Finset.Ico 1 (2 ^ L), (if k < 2 ^ ℓ then w ℓ - w (ℓ + 1) else 0) * a k := by
    have h2ℓ_le : 2 ^ ℓ ≤ 2 ^ L := Nat.pow_le_pow_right Nat.two_pos (Finset.mem_Ico.mp hℓ).2.le
    have hsub : Finset.Ico 1 (2 ^ ℓ) = (Finset.Ico 1 (2 ^ L)).filter (· < 2 ^ ℓ) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    rw [Finset.mul_sum, hsub, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm,
    Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (ha_nn k)
  let m := max L₀ (Nat.clog 2 (k + 1))
  have hcond (ℓ : ℕ) : k < 2 ^ ℓ ∧ L₀ ≤ ℓ ↔ m ≤ ℓ := by
    have hclog : Nat.clog 2 (k + 1) ≤ ℓ ↔ k < 2 ^ ℓ :=
      (Nat.clog_le_iff_le_pow one_lt_two).trans Nat.succ_le_iff
    simp only [m, max_le_iff, ← hclog, and_comm]
  by_cases hmL : m < L
  · have hsum_eq : ∑ ℓ ∈ Finset.Ico L₀ L, (if k < 2 ^ ℓ then w ℓ - w (ℓ + 1) else 0) =
        ∑ ℓ ∈ Finset.Ico m L, (w ℓ - w (ℓ + 1)) := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨(hcond ℓ).mp ⟨h3, h1⟩, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨((hcond ℓ).mpr h1).2, h2⟩, ((hcond ℓ).mpr h1).1⟩⟩
    rw [hsum_eq, sum_Ico_sub_succ hmL.le]
    exact (sub_le_self (w m) (hu_nn _)).trans (hu_anti ((Nat.lt_succ_self k).le.trans
      ((Nat.le_pow_clog one_lt_two (k + 1)).trans (Nat.pow_le_pow_right Nat.two_pos
        (le_max_right L₀ _)))))
  · rw [Finset.sum_eq_zero fun ℓ hℓ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (((hcond ℓ).mp ⟨h, (Finset.mem_Ico.mp hℓ).1⟩).trans_lt (Finset.mem_Ico.mp hℓ).2) hmL]
    exact hu_nn k

private lemma walsh_case2_abel_tail_bound {β : ℝ} (hβ : 1 / 2 < β) {n : ℕ} (hn4 : 4 ≤ n)
    (hnK : walshK0 (1 / 2) β ≤ n) {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    {S_y S_lim : ℝ} (hS_y : 0 ≤ S_y)
    (h_buck : ∀ ℓ, 2 * n ≤ 2 ^ ℓ →
      ((2 ^ ℓ : ℝ) / (2 * (n : ℝ))) * S_y ≤ ∑ k ∈ Finset.Ico 1 (2 ^ ℓ), a k)
    (h_sum : Summable (fun k ↦ walshWeight (1 / 2) β (k + 1) ^ 2 * a (k + 1)) ∧
      ∑' k, walshWeight (1 / 2) β (k + 1) ^ 2 * a (k + 1) = S_lim) :
    (S_y / (2 * (n : ℝ))) *
      ((1 / 3 : ℝ) * (5 : ℝ) ^ (-(2 * β)) * (Real.log (n : ℝ)) ^ (-(2 * β) + 1)) ≤ S_lim := by
  let K₀ := walshK0 (1 / 2) β
  have hK₀3 : 3 ≤ K₀ := le_max_left 3 _
  let u : ℕ → ℝ := fun k ↦ walshWeight (1 / 2) β k ^ 2
  have hu_anti : Antitone u := fun j k hjk ↦ pow_le_pow_left₀ (walshWeight_pos (1 / 2) β k).le
    ((walshWeight_strictAnti (by norm_num)).antitone hjk) 2
  let L₀ : ℕ := Nat.clog 2 (2 * n)
  have h2n_le_L₀ : 2 * n ≤ 2 ^ L₀ := Nat.le_pow_clog one_lt_two (2 * n)
  have hL₀_ge2 : 2 ≤ L₀ := by
    by_contra! hlt
    have : 2 ^ L₀ ≤ 2 := (Nat.pow_le_pow_right Nat.two_pos (by omega : L₀ ≤ 1)).trans_eq (by decide)
    omega
  have hL₀_lt : 2 ^ L₀ < 4 * n := by
    have hL₀_pos : 1 ≤ L₀ := by omega
    have hlt : 2 ^ L₀.pred < 2 * n := Nat.pow_pred_clog_lt_self 2 (by omega)
    have h2L₀ : 2 ^ L₀ = 2 * 2 ^ L₀.pred := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hL₀_pos, pow_succ']
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hL₀_ge_log : Real.log (n : ℝ) ≤ (L₀ : ℝ) := by
    have h1 := Real.log_lt_log hn_pos
      (by exact_mod_cast (by omega : n < 2 ^ L₀) : (n : ℝ) < (2 : ℝ) ^ L₀)
    rw [Real.log_pow] at h1
    exact (h1.trans ((mul_lt_mul_of_pos_left log_two_lt_one (by positivity)).trans_eq
      (mul_one _))).le
  let w : ℕ → ℝ := fun ℓ ↦ u (2 ^ ℓ)
  have hw_pos : ∀ ℓ, 0 < w ℓ := fun ℓ ↦ sq_pos_of_pos (walshWeight_pos (1 / 2) β _)
  let M₀ : ℝ := ((2 ^ L₀ : ℝ) * w L₀)⁻¹
  let L : ℕ := max (2 * L₀) (Nat.ceil (2 * M₀) + 2)
  have h2L₀_le_L : 2 * L₀ ≤ L := le_max_left _ _
  have hL₀_le_L : L₀ ≤ L := by omega
  have h2L_wL_le : (2 ^ L : ℝ) * w L ≤ (2 ^ L₀ : ℝ) * w L₀ := by
    have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
    have hL_gt : 2 * M₀ < (L : ℝ) := by
      have h1 := Nat.le_ceil (2 * M₀)
      have h2 : (Nat.ceil (2 * M₀) : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    have h2L_gt1 : 1 < 2 ^ L := one_lt_pow₀ one_lt_two (by omega)
    have hlog2L_pos : 0 < Real.log ((2 ^ L : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast h2L_gt1)
    have hwL_le : w L ≤ (2 ^ L : ℝ)⁻¹ * (Real.log ((2 ^ L : ℕ) : ℝ)) ^ (-(2 * β)) := by
      dsimp [w, u, walshWeight]
      have h1lt : 1 < 2 ^ L + K₀ := lt_of_lt_of_le (by decide : 1 < 3)
        (hK₀3.trans (Nat.le_add_left K₀ _))
      have hlog_pos : 0 < Real.log ((2 ^ L + K₀ : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast h1lt)
      rw [mul_pow, rpow_neg_sq (by positivity : (0 : ℝ) < ((2 ^ L + K₀ : ℕ) : ℝ)),
        rpow_neg_sq hlog_pos, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_neg_one]
      exact mul_le_mul (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_add_right (2 ^ L) K₀))
        (Real.rpow_le_rpow_of_nonpos hlog2L_pos (Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.le_add_right (2 ^ L) K₀)) (by linarith))
        (Real.rpow_nonneg hlog_pos.le _) (inv_nonneg.mpr (by positivity))
    have hlog2L_ge : (L : ℝ) / 2 ≤ Real.log ((2 ^ L : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith [half_lt_log_two]
    have hlog2L_rpow : (Real.log ((2 ^ L : ℕ) : ℝ)) ^ (-(2 * β)) ≤ 2 / (L : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (L : ℝ) / 2) hlog2L_ge
        (by linarith : -(2 * β) ≤ 0)).trans ((Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ (L : ℝ) / 2) (by linarith : -(2 * β) ≤ -1)).trans_eq
          (by rw [Real.rpow_neg_one, inv_div]))
    have h2M₀ : 2 / (L : ℝ) ≤ (2 ^ L₀ : ℝ) * w L₀ := by
      refine (div_le_iff₀ (by linarith)).mpr ?_
      have hne : (2 ^ L₀ : ℝ) * w L₀ ≠ 0 := (mul_pos (by positivity) (hw_pos L₀)).ne'
      have h2eq : (2 : ℝ) = ((2 ^ L₀ : ℝ) * w L₀) * (2 * M₀) := by
        dsimp [M₀]; rw [mul_comm 2, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      exact h2eq.le.trans (mul_le_mul_of_nonneg_left hL_gt.le (by positivity))
    calc (2 ^ L : ℝ) * w L
        ≤ (2 ^ L : ℝ) * ((2 ^ L : ℝ)⁻¹ * (Real.log ((2 ^ L : ℕ) : ℝ)) ^ (-(2 * β))) :=
          mul_le_mul_of_nonneg_left hwL_le (by positivity)
      _ = (Real.log ((2 ^ L : ℕ) : ℝ)) ^ (-(2 * β)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ 2 / (L : ℝ) := hlog2L_rpow
      _ ≤ (2 ^ L₀ : ℝ) * w L₀ := h2M₀
  have hsum_Ico_le : ∑ k ∈ Finset.Ico 1 (2 ^ L), u k * a k ≤ S_lim := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j], ← h_sum.2]
    exact h_sum.1.sum_le_tsum _ fun j _ ↦ mul_nonneg (sq_nonneg _) (ha_nn _)
  have habel_lower : (S_y / (2 * (n : ℝ))) *
      ∑ ℓ ∈ Finset.Ico L₀ L, (2 ^ ℓ : ℝ) * (w ℓ - w (ℓ + 1)) ≤ S_lim := by
    have hpt (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico L₀ L) :
        (S_y / (2 * (n : ℝ))) * ((2 ^ ℓ : ℝ) * (w ℓ - w (ℓ + 1))) ≤
          (w ℓ - w (ℓ + 1)) * ∑ k ∈ Finset.Ico 1 (2 ^ ℓ), a k := by
      have h2ℓ := h2n_le_L₀.trans (Nat.pow_le_pow_right Nat.two_pos (Finset.mem_Ico.mp hℓ).1)
      have hwdiff : 0 ≤ w ℓ - w (ℓ + 1) := sub_nonneg.mpr
        (hu_anti (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ ℓ)))
      exact (by ring : _ = (w ℓ - w (ℓ + 1)) * (((2 ^ ℓ : ℝ) / (2 * (n : ℝ))) * S_y)).le.trans
        (mul_le_mul_of_nonneg_left (h_buck ℓ h2ℓ) hwdiff)
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum hpt).trans
      ((abel_sum_Ico_le hu_anti (fun _ ↦ sq_nonneg _) ha_nn).trans hsum_Ico_le)
  have hsum_w_ge : (L₀ : ℝ) * ((1 / 3 : ℝ) * (5 : ℝ) ^ (-(2 * β)) *
        (Real.log (n : ℝ)) ^ (-(2 * β))) ≤
      ∑ ℓ ∈ Finset.Ico L₀ L, (2 ^ ℓ : ℝ) * (w ℓ - w (ℓ + 1)) := by
    have hsplit : ∑ ℓ ∈ Finset.Ico L₀ L, (2 ^ ℓ : ℝ) * (w ℓ - w (ℓ + 1)) =
        ((2 ^ L₀ : ℝ) * w L₀ - (2 ^ L : ℝ) * w L) +
          ∑ ℓ ∈ Finset.Ico L₀ L, (2 ^ ℓ : ℝ) * w (ℓ + 1) := by
      have hterm (ℓ : ℕ) : (2 ^ ℓ : ℝ) * (w ℓ - w (ℓ + 1)) =
          ((2 ^ ℓ : ℝ) * w ℓ - (2 ^ (ℓ + 1) : ℝ) * w (ℓ + 1)) + (2 ^ ℓ : ℝ) * w (ℓ + 1) := by
        rw [pow_succ']; ring
      rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib, sum_Ico_sub_succ hL₀_le_L]
    have hterm_ge (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico L₀ (2 * L₀)) :
        (1 / 3 : ℝ) * (5 : ℝ) ^ (-(2 * β)) * (Real.log (n : ℝ)) ^ (-(2 * β)) ≤
          (2 ^ ℓ : ℝ) * w (ℓ + 1) := by
      have h2ℓ_ge := h2n_le_L₀.trans (Nat.pow_le_pow_right Nat.two_pos (Finset.mem_Ico.mp hℓ).1)
      have hden_le : ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ) ≤ 3 * (2 ^ ℓ : ℝ) := by
        exact_mod_cast (by rw [pow_succ']; omega : 2 ^ (ℓ + 1) + K₀ ≤ 3 * 2 ^ ℓ)
      have hratio_ge : (1 / 3 : ℝ) ≤ (2 ^ ℓ : ℝ) * ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      have hn5 : 2 ^ (ℓ + 1) + K₀ ≤ n ^ 5 := by
        have h1 : 2 ^ (ℓ + 1) ≤ 2 ^ (2 * L₀) :=
          Nat.pow_le_pow_right Nat.two_pos (by have := (Finset.mem_Ico.mp hℓ).2; omega)
        have h2 : 2 ^ (2 * L₀) = (2 ^ L₀) ^ 2 := by rw [mul_comm, pow_mul]
        have h3 := Nat.pow_le_pow_left hL₀_lt.le 2
        have h4 : 17 ≤ n ^ 3 := by have := Nat.pow_le_pow_left hn4 3; omega
        nlinarith
      have hlog_le5 : Real.log ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ) ≤ 5 * Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (by positivity)
          (by exact_mod_cast hn5 : ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ 5)
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlog_pos : 0 < Real.log ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ) := Real.log_pos (by
        exact_mod_cast lt_of_lt_of_le (by decide : 1 < 3) (hK₀3.trans (Nat.le_add_left K₀ _)))
      have hlog_rpow_ge : (5 : ℝ) ^ (-(2 * β)) * (Real.log (n : ℝ)) ^ (-(2 * β)) ≤
          (Real.log ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ)) ^ (-(2 * β)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le5 (by linarith : -(2 * β) ≤ 0)
        rwa [Real.mul_rpow (by norm_num) hlogn_pos.le] at h1
      have hw_eq : w (ℓ + 1) = ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ)⁻¹ *
          (Real.log ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ)) ^ (-(2 * β)) := by
        dsimp [w, u, walshWeight]
        rw [mul_pow, rpow_neg_sq (by positivity : (0 : ℝ) < ((2 ^ (ℓ + 1) + K₀ : ℕ) : ℝ)),
          rpow_neg_sq hlog_pos, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_neg_one]
      exact (by ring : _ = (1 / 3 : ℝ) * ((5 : ℝ) ^ (-(2 * β)) *
          (Real.log (n : ℝ)) ^ (-(2 * β)))).le.trans ((mul_le_mul hratio_ge hlog_rpow_ge
        (by positivity) (by positivity)).trans_eq (by rw [hw_eq, mul_assoc]))
    have hconst : (L₀ : ℝ) * ((1 / 3 : ℝ) * (5 : ℝ) ^ (-(2 * β)) *
          (Real.log (n : ℝ)) ^ (-(2 * β))) ≤
        ∑ ℓ ∈ Finset.Ico L₀ (2 * L₀), (2 ^ ℓ : ℝ) * w (ℓ + 1) := by
      have := Finset.sum_le_sum hterm_ge
      rwa [Finset.sum_const, Nat.card_Ico, show 2 * L₀ - L₀ = L₀ by omega, nsmul_eq_mul] at this
    have hsub_sum : ∑ ℓ ∈ Finset.Ico L₀ (2 * L₀), (2 ^ ℓ : ℝ) * w (ℓ + 1) ≤
        ∑ ℓ ∈ Finset.Ico L₀ L, (2 ^ ℓ : ℝ) * w (ℓ + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h2L₀_le_L) fun ℓ _ _ ↦
        mul_nonneg (by positivity) (hw_pos _).le
    linarith [sub_nonneg.mpr h2L_wL_le]
  have hlog_mul : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (-(2 * β)) =
      (Real.log (n : ℝ)) ^ (-(2 * β) + 1) := by
    nth_rw 1 [← Real.rpow_one (Real.log (n : ℝ))]; rw [← Real.rpow_add hlogn_pos]; congr 1; ring
  have h1 : (1 / 3 : ℝ) * (5 : ℝ) ^ (-(2 * β)) * (Real.log (n : ℝ)) ^ (-(2 * β) + 1) ≤
      (L₀ : ℝ) * ((1 / 3 : ℝ) * (5 : ℝ) ^ (-(2 * β)) * (Real.log (n : ℝ)) ^ (-(2 * β))) :=
    (by rw [← hlog_mul]; ring : _ = Real.log (n : ℝ) * ((1 / 3 : ℝ) * (5 : ℝ) ^ (-(2 * β)) *
        (Real.log (n : ℝ)) ^ (-(2 * β)))).le.trans
      (mul_le_mul_of_nonneg_right hL₀_ge_log (by positivity))
  exact (mul_le_mul_of_nonneg_left (h1.trans hsum_w_ge) (by positivity)).trans habel_lower

private lemma walshRKHS_samplingNumberE_ge_case2 {β : ℝ} (hβ : 1 / 2 < β) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ENNReal.ofReal (c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1 / 2)) ≤
        MeasureTheory.samplingNumberE ℂ walshMeasure
          (rkhsUnitBall (walshRKHS (1 / 2) β (Or.inr ⟨rfl, hβ⟩))) n := by
  let α : ℝ := 1 / 2
  have hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β) := Or.inr ⟨rfl, hβ⟩
  let H := walshRKHS α β hcase
  let σ := walshWeight α β
  have hσ0_pos := walshWeight_pos α β 0
  let c₀ : ℝ := (1 / 6 : ℝ) * (5 : ℝ) ^ (-(2 * β)) * (σ 0) ^ (-2 : ℝ)
  let c₁ : ℝ := min c₀ 1
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) zero_lt_one
  let c₂ : ℝ := σ 0 * Real.sqrt (c₁ / 2)
  refine ⟨c₂, by positivity, max 4 (walshK0 α β), fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnK : walshK0 α β ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast (by omega : 3 ≤ n)))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  refine ofReal_le_samplingNumberE_of_vanishing_prob
    (memLp_rkhsUnitBall walshRKHS_memLp) fun x ↦ ?_
  let e₀ : H := WeightedOrthoRKHS.basis 0
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range fun i : Fin n ↦ RKHS.kerFun H (x i) 1)
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hV_comp : CompleteSpace V := V.isClosed_of_finiteDimensional.completeSpace_coe
  let g₀ : H := (V.starProjection e₀ : H)
  have hg₀_mem : g₀ ∈ V := Submodule.coe_mem _
  have hsub_orth : e₀ - g₀ ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal e₀
  have hinner_eg : ⟪e₀ - g₀, g₀⟫_ℂ = 0 := by rw [← inner_conj_symm]; simp [hsub_orth g₀ hg₀_mem]
  have hpyth : ‖e₀ - g₀‖ ^ 2 + ‖g₀‖ ^ 2 = 1 := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (e₀ - g₀) g₀ hinner_eg
    rw [sub_add_cancel, ← sq, ← sq, ← sq, WeightedOrthoRKHS.basis.orthonormal.norm_eq_one 0,
      one_pow] at h1; exact h1.symm
  let t : ℝ := ‖e₀ - g₀‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by linarith [sq_nonneg ‖g₀‖]
  have hg₀_norm : ‖g₀‖ ^ 2 = 1 - t := by linarith
  have hinner_e₀g₀ : ⟪e₀, g₀⟫_ℂ = ((1 - t : ℝ) : ℂ) := by
    calc ⟪e₀, g₀⟫_ℂ = ⟪(e₀ - g₀) + g₀, g₀⟫_ℂ := by rw [sub_add_cancel]
      _ = ⟪e₀ - g₀, g₀⟫_ℂ + ⟪g₀, g₀⟫_ℂ := inner_add_left _ _ _
      _ = ((‖g₀‖ ^ 2 : ℝ) : ℂ) := by
          rw [hinner_eg, zero_add, inner_self_eq_norm_sq_to_K]; norm_cast
      _ = ((1 - t : ℝ) : ℂ) := by rw [hg₀_norm]
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg₀_mem
  have hg₀_coeff (k : ℕ) : g₀.coeff k = (σ k : ℂ) * ∑ i : Fin n, y i * walshFunc k (x i).1 := by
    rw [← WeightedOrthoRKHS.inner_basis_left k g₀, ← hy, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm, RKHS.kerFun_inner]
    have hbk : (WeightedOrthoRKHS.basis (hb_mem := memLp_walshFunc)
        (hb_ortho := orthonormal_walshFunc) (hσ_pos := walshWeight_pos α β)
        (hσ_sum := summable_walshWeight_sq hcase)
        (hD₀_null := walshDom_compl_null)
        (hK_sum := walshKernel_summable hcase) k : walshDom → ℂ) (x i) =
        (σ k : ℂ) * walshFunc k (x i).1 := WeightedOrthoRKHS.basis_apply k (x i)
    have hbk_real : star ((σ k : ℂ) * walshFunc k (x i).1) = (σ k : ℂ) * walshFunc k (x i).1 := by
      rw [walshFunc_eq_walshCoeff (lt_two_pow_clog k), ← Complex.ofReal_mul, Complex.star_def,
        Complex.conj_ofReal]
    simp only [RCLike.inner_apply, map_one, mul_one, hbk, ← RCLike.star_def, hbk_real]; ring
  have hg₀_coeff0 : g₀.coeff 0 = ((1 - t : ℝ) : ℂ) :=
    (WeightedOrthoRKHS.inner_basis_left 0 g₀).symm.trans hinner_e₀g₀
  have hsum_y_norm : ‖∑ i : Fin n, y i‖ ^ 2 = (1 - t) ^ 2 * (σ 0) ^ (-2 : ℝ) := by
    have h0 := hg₀_coeff 0; simp only [walshFunc_zero, mul_one, hg₀_coeff0] at h0
    have hσ0_ne : (σ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ0_pos.ne'
    have hsum_eq : ∑ i : Fin n, y i = ((1 - t : ℝ) : ℂ) * ((σ 0)⁻¹ : ℂ) := mul_left_cancel₀ hσ0_ne
      (by rw [← h0, mul_left_comm, mul_inv_cancel₀ hσ0_ne, mul_one])
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hσ0_pos.le, mul_pow, inv_pow,
      show (σ 0) ^ (-2 : ℝ) = ((σ 0) ^ 2)⁻¹ by rw [Real.rpow_neg hσ0_pos.le]; norm_cast]
  let a : ℕ → ℝ := fun k ↦ ‖∑ i : Fin n, y i * walshFunc k (x i).1‖ ^ 2
  have hg_sum : Summable fun k : ℕ ↦ ‖g₀.coeff k‖ ^ 2 := by
    simpa using (lp.memℓp g₀.coeff).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  have hcongr (k : ℕ) : ‖g₀.coeff (k + 1)‖ ^ 2 = σ (k + 1) ^ 2 * a (k + 1) := by
    rw [hg₀_coeff (k + 1), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have ht_sum : ∑' k : ℕ, σ (k + 1) ^ 2 * a (k + 1) = t * (1 - t) := by
    have hnorm : 1 - t = ‖g₀.coeff 0‖ ^ 2 + ∑' k : ℕ, ‖g₀.coeff (k + 1)‖ ^ 2 := by
      rw [← hg₀_norm, WeightedOrthoRKHS.norm_sq_eq_tsum g₀, hg_sum.tsum_eq_zero_add]
    rw [hg₀_coeff0, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hnorm
    simp_rw [← hcongr]; linarith
  have htail_bd := walsh_case2_abel_tail_bound hβ hn4 hnK (fun _ ↦ sq_nonneg _) (sq_nonneg _)
    (fun ℓ hℓ ↦ walsh_bucket_sq_lower (by omega) x y hℓ)
    ⟨(hg_sum.comp_injective (add_left_injective 1)).congr hcongr, ht_sum⟩
  let B : ℝ := c₁ * (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-(2 * β) + 1)
  have ht_quad : B * (1 - t) ^ 2 ≤ t * (1 - t) := by
    have hle1 : c₁ * (1 - t) ^ 2 * (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-(2 * β) + 1) ≤
        c₀ * (1 - t) ^ 2 * (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-(2 * β) + 1) := by
      gcongr; exact min_le_left _ _
    refine (by dsimp [B]; linarith : B * (1 - t) ^ 2 ≤
      c₁ * (1 - t) ^ 2 * (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-(2 * β) + 1)).trans (hle1.trans ?_)
    exact (by rw [hsum_y_norm]; dsimp [c₀]; ring : _ = _).le.trans htail_bd
  have hB_le1 : B ≤ 1 := by
    have hlog_le1 : (Real.log (n : ℝ)) ^ (-(2 * β) + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogn_gt1.le (by linarith)
    have hninv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
    exact (show B = c₁ * ((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-(2 * β) + 1)) by dsimp [B]; ring
      ▸ mul_le_mul (min_le_right _ _) (mul_le_mul hninv_le1 hlog_le1 (by positivity) zero_le_one)
        (by positivity) zero_le_one).trans_eq (by ring)
  have ht_ge : B / 2 ≤ t := by
    rcases eq_or_lt_of_le ht1 with ht_eq1 | ht_lt1
    · rw [ht_eq1]; linarith
    · have hB_mul : B * (1 - t) ≤ t :=
        le_of_mul_le_mul_right (by nlinarith [ht_quad]) (sub_pos.mpr ht_lt1)
      have : B - B * t ≤ t := by linarith [hB_mul, show B * (1 - t) = B - B * t by ring]
      linarith [mul_le_of_le_one_left ht0 hB_le1]
  have ht_pos : 0 < t := lt_of_lt_of_le (half_pos (by positivity : 0 < B)) ht_ge
  let f : H := ((Real.sqrt t)⁻¹ : ℂ) • (e₀ - g₀)
  have hf_norm : ‖f‖ = 1 := by
    dsimp [f]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t),
      show ‖e₀ - g₀‖ = Real.sqrt t by dsimp [t]; rw [Real.sqrt_sq (norm_nonneg _)],
      inv_mul_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne']
  refine ⟨(f : walshDom → ℂ), coe_mem_rkhsUnitBall hf_norm.le, fun i ↦ ?_, ?_⟩
  · have hker : RKHS.kerFun H (x i) 1 ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have heval : (e₀ - g₀ : H) (x i) = 0 := by
      have h := RKHS.kerFun_inner (H := H) (x i) 1 (e₀ - g₀)
      simp only [RCLike.inner_apply, map_one, mul_one] at h; exact h.symm.trans (hsub_orth _ hker)
    change ((((Real.sqrt t)⁻¹ : ℂ) • (e₀ - g₀) : H) : walshDom → ℂ) (x i) = 0
    rw [RKHS.coe_smul, Pi.smul_apply, heval, smul_zero]
  · have hf_int : ∫ u : walshDom, (f : walshDom → ℂ) u ∂walshMeasure = (σ 0 : ℂ) * f.coeff 0 := by
      let b₀ : ℕ → walshDom → ℂ := fun k u ↦ walshFunc k u.1
      have hb₀_mem := fun k ↦ memLp_comp_subtypeVal walshDom_compl_null (memLp_walshFunc k)
      have hb₀_ortho := orthonormal_toLp_comap_subtypeVal walshDom_compl_null
        memLp_walshFunc orthonormal_walshFunc
      have hsum := (innerSL ℂ ((hb₀_mem 0).toLp (b₀ 0))).hasSum
        (WeightedOrthoRKHS.hasSum_rkhsToLpCLM f)
      have hcongr : (fun k : ℕ ↦ (innerSL ℂ ((hb₀_mem 0).toLp (b₀ 0)))
            ((f.coeff k * (σ k : ℂ)) • (hb₀_mem k).toLp (b₀ k))) =
          fun k ↦ if k = 0 then f.coeff 0 * (σ 0 : ℂ) else 0 := by
        ext k; simp only [innerSL_apply_apply, inner_smul_right]
        split_ifs with hk0
        · subst hk0; rw [inner_self_eq_norm_sq_to_K, hb₀_ortho.norm_eq_one 0]; simp
        · rw [hb₀_ortho.inner_eq_zero (Ne.symm hk0), mul_zero]
      rw [hcongr] at hsum
      have heq := (hsum.unique (hasSum_ite_eq 0 _)).symm; rw [innerSL_apply_apply] at heq
      have hint_eq : ∫ u : walshDom, (f : walshDom → ℂ) u ∂walshMeasure =
          ⟪(hb₀_mem 0).toLp (b₀ 0), rkhsToLpCLM _ (Measure.comap Subtype.val unitHalfOpenVolume)
            WeightedOrthoRKHS.memLp f⟫_ℂ := by
        rw [show walshMeasure = Measure.comap Subtype.val unitHalfOpenVolume from rfl,
          L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hb₀_mem 0).coeFn_toLp, rkhsToLpCLM_coeFn_ae _
          (Measure.comap Subtype.val unitHalfOpenVolume) WeightedOrthoRKHS.memLp f] with u h1 h2
        rw [h1, h2, RCLike.inner_apply, walshFunc_zero, map_one, mul_one]
      rw [hint_eq, ← heq, mul_comm]
    have hf_coeff0 : f.coeff 0 = (Real.sqrt t : ℂ) := by
      rw [← WeightedOrthoRKHS.inner_basis_left 0 f]; dsimp [f]; rw [inner_smul_right]
      have hinner : ⟪e₀, e₀ - g₀⟫_ℂ = (t : ℂ) := by
        nth_rw 1 [← sub_add_cancel e₀ g₀]
        rw [inner_add_left, hsub_orth g₀ hg₀_mem, add_zero, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hinner, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
      rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr ht_pos).ne', Real.mul_self_sqrt ht0]
    rw [hf_int, hf_coeff0, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hσ0_pos.le (Real.sqrt_nonneg t))]
    have hB_half : Real.sqrt (B / 2) =
        Real.sqrt (c₁ / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1 / 2) := by
      rw [show B / 2 = (c₁ / 2) * (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-(2 * β) + 1) by
          dsimp [B]; ring, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((n : ℝ)⁻¹), Real.sqrt_eq_rpow ((Real.log (n : ℝ)) ^ (-(2 * β) + 1)),
        ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlogn_pos.le,
        show (-1 : ℝ) * (1 / 2) = -(1 / 2 : ℝ) by ring,
        show (-(2 * β) + 1) * (1 / 2) = -β + 1 / 2 by ring]
    exact (show c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1 / 2) =
        σ 0 * Real.sqrt (B / 2) by rw [hB_half]; dsimp [c₂]; ring).le.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_ge) hσ0_pos.le)

theorem walshRKHS_samplingNumberE_ge {α β : ℝ}
    (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ENNReal.ofReal (c₂ * (n : ℝ) ^ (-α) *
        (Real.log n) ^ (-β + if α = 1 / 2 then (1 / 2 : ℝ) else 0)) ≤
        MeasureTheory.samplingNumberE ℂ walshMeasure
          (rkhsUnitBall (walshRKHS α β hcase)) n := by
  by_cases hα : α = 1 / 2
  · subst hα
    have hβ : 1 / 2 < β := by
      rcases hcase with h | ⟨_, hβ⟩
      · exact absurd h (lt_irrefl _)
      · exact hβ
    obtain ⟨c₂, hc₂, N₂, hbd⟩ := walshRKHS_samplingNumberE_ge_case2 hβ
    exact ⟨c₂, hc₂, N₂, fun n hn ↦ by
      simpa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] using hbd n hn⟩
  · have hα_pos : 0 < α := by
      rcases hcase with h | ⟨rfl, _⟩
      · linarith
      · exact absurd rfl hα
    let c₂ : ℝ := (2 : ℝ) ^ (-α - max β 0)
    refine ⟨c₂, by positivity, max 2 (walshK0 α β), fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnK : walshK0 α β ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hrpow_ge : (2 : ℝ) ^ (-α) * (n : ℝ) ^ (-α) ≤ ((n + walshK0 α β : ℕ) : ℝ) ^ (-α) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast
        (by omega : n + walshK0 α β ≤ 2 * n) : ((n + walshK0 α β : ℕ) : ℝ) ≤ 2 * (n : ℝ))
        (by linarith : -α ≤ 0)
      rwa [Real.mul_rpow zero_le_two hn_pos.le] at h1
    have hlog_ge : Real.log (n : ℝ) ≤ Real.log ((n + walshK0 α β : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_add_right n _)
    have hlog_rpow_ge : (2 : ℝ) ^ (-max β 0) * (Real.log (n : ℝ)) ^ (-β) ≤
        (Real.log ((n + walshK0 α β : ℕ) : ℝ)) ^ (-β) := by
      by_cases hβ : 0 ≤ β
      · have h1 := Real.rpow_le_rpow_of_nonpos (hlogn_pos.trans_le hlog_ge)
          (log_add_le_two_log hn2 hnK) (by linarith : -β ≤ 0)
        rw [Real.mul_rpow zero_le_two hlogn_pos.le] at h1; rwa [max_eq_left hβ]
      · have h1 := Real.rpow_le_rpow hlogn_pos.le hlog_ge (by linarith : 0 ≤ -β)
        rwa [max_eq_right (not_le.mp hβ).le, neg_zero, Real.rpow_zero, one_mul]
    have hσ_ge : c₂ * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (-β) ≤ walshWeight α β n := by
      rw [show c₂ = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-max β 0) by
        dsimp [c₂]; rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]]
      exact (mul_le_mul hrpow_ge hlog_rpow_ge (by positivity) (by positivity)).trans_eq' (by ring)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα, add_zero]
    calc ENNReal.ofReal (c₂ * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (-β))
        ≤ ENNReal.ofReal (walshWeight α β n) := ENNReal.ofReal_le_ofReal hσ_ge
      _ = Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall (walshRKHS α β hcase) ↦
            (memLp_rkhsUnitBall walshRKHS_memLp f.1 f.2).toLp f.1) n :=
          (walshRKHS_kolmogorovWidthE_eq hcase n).symm
      _ ≤ _ := kolmogorovWidthE_rkhsUnitBall_le_samplingNumberE (walshRKHS α β hcase)
          walshMeasure walshRKHS_memLp n

/-- Sharpness of `cor_Hilbert` (`main.tex`, Corollary `\ref{cor:Hilbert}`, L347, L1325):
for every `(α, β)` with `1/2 < α` or `α = 1/2 < β`, `walshRKHS α β hcase` provides a
separable complex RKHS with finite trace against a probability measure satisfying both the
Kolmogorov-width upper bound and the matching sampling-number lower bound. -/
theorem cor_Hilbert_sharp (α β : ℝ) (hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)) :
    ∃ (D : Type) (_mD : MeasurableSpace D) (μ : Measure D) (_ : Nonempty D)
      (_ : IsProbabilityMeasure μ) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : SeparableSpace H)
      (_ : RKHS ℂ H D ℂ) (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ),
      Function.IsAssumptionA μ (rkhsUnitBall H) ∧ rkhsFiniteTrace H μ ∧
      ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
        Metric.kolmogorovWidthE ℂ
          (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ≤
            ENNReal.ofReal (C₁ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) ∧
        ENNReal.ofReal (c₂ * (n : ℝ) ^ (-α) *
          (Real.log n) ^ (-β + if α = 1 / 2 then (1 / 2 : ℝ) else 0)) ≤
            MeasureTheory.samplingNumberE ℂ μ (rkhsUnitBall H) n := by
  obtain ⟨C₁, hC₁, hbd⟩ := walshRKHS_kolmogorovWidthE_le hcase
  obtain ⟨c₂, hc₂, N₂, hge⟩ := walshRKHS_samplingNumberE_ge hcase
  refine ⟨walshDom, inferInstance, walshMeasure, nonempty_walshDom,
    instIsProbabilityMeasureWalshMeasure, walshRKHS α β hcase, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, walshRKHS_memLp,
    isAssumptionA_rkhsUnitBall walshMeasure walshRKHS_memLp,
    WeightedOrthoRKHS.rkhsFiniteTrace_weightedOrthoRKHS,
    C₁, c₂, hC₁, hc₂, max (max 2 (walshK0 α β)) N₂, fun n hn ↦
      ⟨hbd n (le_trans (le_max_left _ _) hn), hge n (le_trans (le_max_right _ _) hn)⟩⟩

end HilbertSharpness

end Papers.arxiv_2204_12621
