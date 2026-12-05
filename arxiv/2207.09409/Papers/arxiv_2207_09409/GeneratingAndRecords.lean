module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "Tur\'an
   Inequalities for Infinite Product Generating Functions", arXiv:2207.09409,
   https://arxiv.org/abs/2207.09409, DOI: https://doi.org/10.1007/s11139-023-00763-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2207_09409.AssocPoly
public import Papers.arxiv_2207_09409.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Series, Euler Products, Cauchy–Hadamard Bounds, and Finite Records

Formal and analytic generating-series identities, Euler product expansions, partition and plane
partition specializations, Cauchy–Hadamard radius bounds (`Remark (a)`),
exact finite verifications of Tables 1–3 and $\sigma_d$ exception sets, and the two simple positive
zeros of $\Delta_3^{\psi_5}$ and $\Delta_4^{\psi_5}$ (`Remark (b)`) for Bernhard Heim and Markus
Neuhauser, *Turán Inequalities for Infinite Product Generating Functions* (`arXiv:2207.09409`).

## Main declarations

* Formal generating series & partition identities: `mk_eval_assocPoly_eq_plethysticExp`,
  `hasProd_mk_eval_assocPoly`, `mk_eval_assocPoly_eq_tprod`, `eulerExp_sigmaSeq`,
  `mk_eval_assocPoly_sigmaSeq_one`, `mk_eval_assocPoly_sigmaSeq_one_eq_tprod`,
  `eval_assocPoly_sigmaSeq_at_one`, `eval_assocPoly_sigmaSeq_one_at_one`,
  `eval_assocPoly_sigmaSeq_two_at_one`.
* Analytic generating series, real Euler products & Remark (a):
  `summable_abs_eval_assocPoly_mul_pow`, `hasSum_eval_assocPoly_mul_pow_eq_exp`,
  `tsum_eval_assocPoly_mul_pow_eq_exp`, `radius_logGenSeries_le_ofScalars_assocPoly`,
  `exists_radius_bound_assocPoly`, `exists_radius_inv_pow_bound_assocPoly`,
  `tsum_eval_assocPoly_sigmaSeq_at_one_eq_tprod`, `tsum_eval_assocPoly_sigmaSeq_one_eq_tprod`,
  `tsum_eval_assocPoly_sigmaSeq_two_eq_tprod`, `hasProd_rpow_one_sub_pow_eq_tsum_eval_assocPoly`,
  `tsum_eval_assocPoly_psiSeq_eq_tprod`, `tsum_eval_assocPoly_sigmaSeq_eq_tprod`.
* Finite records (Tables 1–3, $\sigma_d$ exceptions) & $d = 5$ roots:
  `table1_psiSeq_exception_iff`, `table2_psiSeq_d1_to_d4`,
  `table2_psiSeq_d5_to_d8`, `table2_psiSeq_d9`, `exceptionSet_sigmaSeq_one_inter_Icc`,
  `exceptionSet_sigmaSeq_two_inter_Icc`, `exceptionSet_sigmaSeq_three_inter_Icc`,
  `exceptionSet_sigmaSeq_four_five_inter_Icc`, `exists_ten_exceptions_sigmaSeq_twenty`,
  `table3_psiSeq_nonneg_all_real`, `table3_psiSeq_nonneg_nonneg`,
  `turanPoly_psiSeq_five_three_two_simple_pos_roots`,
  `turanPoly_psiSeq_five_four_two_simple_pos_roots`, `eval_turanPoly_psiSeq_five_at_one_pos`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Abstract (`lines 135-145`), Section 1 (`lines 217-283`), Remarks (a)–(b) (`lines 362-366`),
  and Section 2 Records, Tables 2–3, and Figures 1–2 (`lines 370-483`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2207_09409

open Finset Polynomial
open scoped BigOperators Nat PowerSeries

/-! ### 1. Formal generating series, Euler products, and partition specializations -/

private lemma divisorTransform_mk_eulerExp {K : Type*} [Field K] [CharZero K]
    (g : ℕ → K) (x : K) :
    PowerSeries.divisorTransform (PowerSeries.mk fun m ↦ if m = 0 then 0 else x * eulerExp g m) =
      x • PowerSeries.mk fun n ↦ if n = 0 then 0 else g n / (n : K) := by
  ext n; rw [PowerSeries.coeff_divisorTransform, PowerSeries.coeff_smul, PowerSeries.coeff_mk]
  rw [smul_eq_mul]; rcases eq_or_ne n 0 with rfl | hn0; · simp
  simp only [hn0, ↓reduceIte]
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hsum : ∑ d ∈ n.divisors, algebraMap ℚ K (1 / (d : ℚ)) * PowerSeries.coeff (n / d)
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else x * eulerExp g m) =
      (x / (n : K)) * ∑ k ∈ n.divisors, (k : K) * eulerExp g k := by
    rw [Finset.mul_sum, ← Nat.sum_div_divisors]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_dvd := Nat.dvd_of_mem_divisors hk
    have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
    have hnk0 : n / k ≠ 0 := fun hz ↦ hn0 (by rw [← Nat.mul_div_cancel' hk_dvd, hz, mul_zero])
    have hmul : ((n / k : ℕ) : K) * (k : K) = (n : K) := by exact_mod_cast Nat.div_mul_cancel hk_dvd
    rw [Nat.div_div_self hk_dvd hn0, PowerSeries.coeff_mk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    simp only [map_div₀, map_one, map_natCast]
    field_simp [Nat.cast_ne_zero.mpr hnk0, hnK]; rw [← hmul]; ring
  rw [hsum, sum_divisors_mul_eulerExp_eq g (Nat.one_le_iff_ne_zero.mpr hn0)]; ring

/-- Formal plethystic-exponential identity
$\sum_{n = 0}^\infty P_n^g(x)\, X^n = \mathrm{PExp}\bigl(\sum_{m \ge 1} x f^g(m) X^m\bigr)$
over any field `K` of characteristic `0`. -/
theorem mk_eval_assocPoly_eq_plethysticExp {K : Type*} [Field K] [CharZero K]
    (g : ℕ → K) (x : K) :
    PowerSeries.mk (fun n ↦ (assocPoly g n).eval x) =
      PowerSeries.plethysticExp
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else x * eulerExp g m) := by
  rw [mk_eval_assocPoly, PowerSeries.plethysticExp_def, divisorTransform_mk_eulerExp]

private lemma plethysticExp_C_mul_X_pow {K : Type*} [Field K] [CharZero K]
    (a : K) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.plethysticExp (PowerSeries.C a * (PowerSeries.X : K⟦X⟧) ^ m) =
      (PowerSeries.exp K).subst ((-a) • PowerSeries.logOf (1 - (PowerSeries.X : K⟦X⟧) ^ m)) := by
  rw [PowerSeries.plethysticExp_def]; congr 1
  have hneg : PowerSeries.logOf (1 - (PowerSeries.X : K⟦X⟧) ^ m) =
      -PowerSeries.divisorTransform ((PowerSeries.X : K⟦X⟧) ^ m) := by
    rw [← PowerSeries.plethysticExp_neg_X_pow (A := K) hm, PowerSeries.plethysticExp_def,
      PowerSeries.logOf_subst_exp (PowerSeries.constantCoeff_divisorTransform _), map_neg]
  rw [hneg, smul_neg, neg_smul, neg_neg]
  ext n; rw [PowerSeries.coeff_divisorTransform, PowerSeries.coeff_smul,
    PowerSeries.coeff_divisorTransform, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  simp only [hn0, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [PowerSeries.coeff_C_mul]; ring

private lemma X_pow_dvd_divisorTransform_local {K : Type*} [Field K] [CharZero K]
    {N : ℕ} {f : K⟦X⟧} (hf : (PowerSeries.X : K⟦X⟧) ^ N ∣ f) :
    (PowerSeries.X : K⟦X⟧) ^ N ∣ PowerSeries.divisorTransform f := by
  rw [PowerSeries.X_pow_dvd_iff] at hf ⊢
  intro n hn; rw [PowerSeries.coeff_divisorTransform]
  split_ifs; · rfl
  exact Finset.sum_eq_zero fun d _ ↦ by
    rw [hf (n / d) (lt_of_le_of_lt (Nat.div_le_self n d) hn), mul_zero]

private lemma coeff_plethysticExp_mk_eq_coeff_prod {K : Type*} [Field K] [CharZero K]
    (c : ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.plethysticExp
      (PowerSeries.mk fun k ↦ if k = 0 then 0 else c k)) =
      PowerSeries.coeff n (∏ m ∈ Finset.range n,
        PowerSeries.plethysticExp
          (PowerSeries.C (c (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1))) := by
  let f : K⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else c k
  let fn : K⟦X⟧ := ∑ m ∈ Finset.range n,
    PowerSeries.C (c (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1)
  have hdvd_diff : (PowerSeries.X : K⟦X⟧) ^ (n + 1) ∣ f - fn := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk; rw [map_sub, PowerSeries.coeff_mk]
    rcases eq_or_ne k 0 with rfl | hk0; · simp [fn]
    simp only [hk0, ↓reduceIte, fn, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [Finset.sum_eq_single m (fun j _ hjm ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Nat.succ.inj h).symm hjm), mul_zero])
      (fun hm_not ↦ absurd (Finset.mem_range.mpr (Nat.succ_lt_succ_iff.mp hk)) hm_not)]; simp
  have hdvd_exp : (PowerSeries.X : K⟦X⟧) ^ (n + 1) ∣
      PowerSeries.plethysticExp f - PowerSeries.plethysticExp fn := by
    rw [PowerSeries.plethysticExp_def, PowerSeries.plethysticExp_def]
    exact PowerSeries.X_pow_dvd_subst_sub_subst (PowerSeries.constantCoeff_divisorTransform f)
      (by rw [← map_sub]; exact X_pow_dvd_divisorTransform_local hdvd_diff) (PowerSeries.exp K)
  have hcoeff_eq : PowerSeries.coeff n (PowerSeries.plethysticExp f) =
      PowerSeries.coeff n (PowerSeries.plethysticExp fn) :=
    sub_eq_zero.mp (by
      simpa only [map_sub] using PowerSeries.X_pow_dvd_iff.mp hdvd_exp n (Nat.lt_succ_self n))
  have hfn_prod : PowerSeries.plethysticExp fn =
      ∏ m ∈ Finset.range n, PowerSeries.plethysticExp
        (PowerSeries.C (c (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1)) := by
    let ψ : Multiplicative K⟦X⟧ →* K⟦X⟧ := (Units.coeHom K⟦X⟧).comp PowerSeries.plethysticExpUnits
    have hmap := map_prod ψ (fun m ↦ Multiplicative.ofAdd
      (PowerSeries.C (c (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1))) (Finset.range n)
    change PowerSeries.plethysticExp (Multiplicative.toAdd (∏ m ∈ Finset.range n,
      Multiplicative.ofAdd (PowerSeries.C (c (m + 1)) *
        (PowerSeries.X : K⟦X⟧) ^ (m + 1)))) = _ at hmap
    rwa [toAdd_prod] at hmap
  rw [hcoeff_eq, hfn_prod]

open scoped PowerSeries.WithPiTopology in
/-- Formal Euler product (`HasProd` form) for arbitrary `g : ℕ → K` and `x : K` in
`PowerSeries.WithPiTopology`:
$\prod_{m = 1}^\infty (1 - X^m)^{-x f^g(m)} = \sum_{n = 0}^\infty P_n^g(x)\, X^n$. -/
theorem hasProd_mk_eval_assocPoly {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (g : ℕ → K) (x : K) :
    HasProd
      (fun m : ℕ ↦
        (PowerSeries.exp K).subst
          ((-x * eulerExp g (m + 1)) • PowerSeries.logOf (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))))
      (PowerSeries.mk fun n ↦ (assocPoly g n).eval x) := by
  simp_rw [show ∀ m : ℕ, (PowerSeries.exp K).subst ((-x * eulerExp g (m + 1)) •
      PowerSeries.logOf (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))) = PowerSeries.plethysticExp
      (PowerSeries.C (x * eulerExp g (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1)) from fun m ↦ by
    rw [plethysticExp_C_mul_X_pow (x * eulerExp g (m + 1)) (Nat.succ_ne_zero m), neg_mul]]
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ PowerSeries.plethysticExp
      (PowerSeries.C (x * eulerExp g (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1)))
    Finset.range fun n m hm ↦ by
      have hle : n + 1 ≤ m + 1 := by rw [Finset.mem_range] at hm; omega
      have hdvd2 : (PowerSeries.X : K⟦X⟧) ^ (m + 1) ∣ PowerSeries.divisorTransform
          (PowerSeries.C (x * eulerExp g (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1)) - 0 := by
        rw [sub_zero]; exact X_pow_dvd_divisorTransform_local (dvd_mul_left _ _)
      have hsub := PowerSeries.X_pow_dvd_subst_sub_subst
        (PowerSeries.constantCoeff_divisorTransform _) hdvd2 (PowerSeries.exp K)
      rw [PowerSeries.subst_exp_zero, ← PowerSeries.plethysticExp_def] at hsub
      exact (pow_dvd_pow (PowerSeries.X : K⟦X⟧) hle).trans hsub
  have heq : PowerSeries.mk (fun n ↦ PowerSeries.coeff n (∏ m ∈ Finset.range n,
      PowerSeries.plethysticExp
        (PowerSeries.C (x * eulerExp g (m + 1)) * (PowerSeries.X : K⟦X⟧) ^ (m + 1)))) =
      PowerSeries.mk (fun n ↦ (assocPoly g n).eval x) := by
    rw [mk_eval_assocPoly_eq_plethysticExp]
    ext n; rw [PowerSeries.coeff_mk, coeff_plethysticExp_mk_eq_coeff_prod]
  rwa [heq] at hprod

open scoped PowerSeries.WithPiTopology in
/-- Formal Euler product (`tprod` form) over any Hausdorff field `K` of characteristic `0`. -/
theorem mk_eval_assocPoly_eq_tprod {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [T2Space K] (g : ℕ → K) (x : K) :
    PowerSeries.mk (fun n ↦ (assocPoly g n).eval x) =
      ∏' m : ℕ,
        (PowerSeries.exp K).subst
          ((-x * eulerExp g (m + 1)) •
            PowerSeries.logOf (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))) :=
  (hasProd_mk_eval_assocPoly g x).tprod_eq.symm

/-- For `1 ≤ d` and `1 ≤ n`, the Möbius-inverted Euler exponent of $\sigma_d$ is
$f^{\sigma_d}(n) = n^{d - 1}$. -/
theorem eulerExp_sigmaSeq {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    eulerExp (sigmaSeq d) n = (n : ℝ) ^ (d - 1) := by
  have hiff := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (R := ℝ) (f := fun k : ℕ ↦ (k : ℝ) * (k : ℝ) ^ (d - 1)) (g := sigmaSeq d)
  have hsum : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ m.divisors, (k : ℝ) * (k : ℝ) ^ (d - 1) = sigmaSeq d m := fun m _ ↦ by
    rw [sigmaSeq_apply, ArithmeticFunction.sigma_apply]; push_cast
    exact Finset.sum_congr rfl fun k _ ↦ by conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hmul : (n : ℝ) * eulerExp (sigmaSeq d) n = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
    rw [mul_eulerExp_eq_sum_divisors (sigmaSeq d) hn,
      ← Nat.sum_divisorsAntidiagonal fun a b ↦
        (ArithmeticFunction.moebius a : ℝ) * sigmaSeq d b, hiff.mp hsum n hn]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hmul

/-- At `x = 1` and `1 ≤ d`, the formal generating series of $P_n^{\sigma_d}(1)$ coincides with
`PowerSeries.weightedPartitionSeries ℝ (fun k ↦ k ^ (d - 1))`. -/
theorem mk_eval_assocPoly_sigmaSeq_one {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.mk (fun n ↦ (assocPoly (sigmaSeq d) n).eval 1) =
      PowerSeries.weightedPartitionSeries ℝ (fun k ↦ k ^ (d - 1)) := by
  rw [mk_eval_assocPoly_eq_plethysticExp, PowerSeries.weightedPartitionSeries_eq_plethysticExp]
  congr 1; ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  simp only [hm0, ↓reduceIte, one_mul]
  rw [eulerExp_sigmaSeq hd (Nat.one_le_iff_ne_zero.mpr hm0)]; push_cast; rfl

open scoped PowerSeries.WithPiTopology in
/-- Formal unit-power Euler product of $\sum_{n = 0}^\infty P_n^{\sigma_d}(1)\, X^n$ for `1 ≤ d`. -/
theorem mk_eval_assocPoly_sigmaSeq_one_eq_tprod {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.mk (fun n ↦ (assocPoly (sigmaSeq d) n).eval 1) =
      ∏' m : ℕ,
        (((PowerSeries.oneSubXPowUnit ℝ (m + 1) m.succ_ne_zero)⁻¹ ^ ((m + 1) ^ (d - 1)) :
          ℝ⟦X⟧ˣ) : ℝ⟦X⟧) := by
  rw [mk_eval_assocPoly_sigmaSeq_one hd, PowerSeries.weightedPartitionSeries_eq_tprod]

/-- Coefficientwise identity $P_n^{\sigma_d}(1) = \mathrm{weightedPartitionCount}(\cdot^{d-1}, n)$
for `1 ≤ d`. -/
theorem eval_assocPoly_sigmaSeq_at_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (assocPoly (sigmaSeq d) n).eval 1 =
      (Combinatorics.weightedPartitionCount (fun k ↦ k ^ (d - 1)) n : ℝ) := by
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries] using
    congr_arg (PowerSeries.coeff n) (mk_eval_assocPoly_sigmaSeq_one hd)

/-- Partition specialization $P_n^{\sigma_1}(1) = p(n)$. -/
theorem eval_assocPoly_sigmaSeq_one_at_one (n : ℕ) :
    (assocPoly (sigmaSeq 1) n).eval 1 = (Fintype.card n.Partition : ℝ) := by
  rw [eval_assocPoly_sigmaSeq_at_one le_rfl]
  simp only [Nat.sub_self, pow_zero]
  rw [Combinatorics.weightedPartitionCount_const_one]

/-- Plane-partition specialization $P_n^{\sigma_2}(1) = \mathrm{pp}(n)$. -/
theorem eval_assocPoly_sigmaSeq_two_at_one (n : ℕ) :
    (assocPoly (sigmaSeq 2) n).eval 1 =
      (Nat.card {π : PlanePartition // π.volume = n} : ℝ) := by
  rw [eval_assocPoly_sigmaSeq_at_one (by decide)]
  simp only [Nat.reduceSub, pow_one]
  exact_mod_cast Combinatorics.weightedPartitionCount_id n

/-! ### 2. Analytic generating series, real Euler products, and Cauchy–Hadamard bound -/

private lemma abs_list_prod_map (f : ℕ → ℝ) (L : List ℕ) :
    |(L.map f).prod| = (L.map fun m ↦ |f m|).prod := by
  induction L with | nil => simp | cons _ _ ih => simp [abs_mul, ih]

private lemma list_prod_map_nonneg {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (L : List ℕ) :
    0 ≤ (L.map f).prod := by
  induction L with | nil => simp | cons a _ ih => exact mul_nonneg (hf a) ih

private lemma list_prod_map_mul_pow (f : ℕ → ℝ) (q : ℝ) (L : List ℕ) :
    (L.map fun m ↦ f m * q ^ m).prod = (L.map f).prod * q ^ L.sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, ih]; ring

private lemma list_prod_map_const_mul (c : ℝ) (f : ℕ → ℝ) (L : List ℕ) :
    (L.map fun m ↦ c * f m).prod = c ^ L.length * (L.map f).prod := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]; ring

private lemma hasSum_posCompositionsOfLength_both {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha : Summable fun m ↦ |a m|) (ℓ : ℕ) :
    HasSum
      (fun n : ℕ ↦ ∑ M ∈ Combinatorics.posCompositionsOfLength ℓ n, (M.map fun m ↦ |a m|).prod)
      ((∑' m : ℕ, |a m|) ^ ℓ) ∧
    HasSum
      (fun n : ℕ ↦ ∑ M ∈ Combinatorics.posCompositionsOfLength ℓ n, (M.map a).prod)
      ((∑' m : ℕ, a m) ^ ℓ) := by
  induction ℓ with
  | zero =>
    have h0 : ∀ b : ℕ → ℝ,
        HasSum (fun n : ℕ ↦ ∑ M ∈ Combinatorics.posCompositionsOfLength 0 n, (M.map b).prod) 1 :=
      fun _ ↦ (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ by
        rw [Combinatorics.posCompositionsOfLength_zero_left]; split_ifs <;> simp
    exact ⟨by simpa only [pow_zero] using h0 _, by simpa only [pow_zero] using h0 _⟩
  | succ ℓ ih =>
    have hnorm_ih1 : Summable fun n ↦
        ‖∑ M ∈ Combinatorics.posCompositionsOfLength ℓ n, (M.map fun m ↦ |a m|).prod‖ :=
      ih.1.summable.congr fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun M _ ↦
          list_prod_map_nonneg (fun _ ↦ abs_nonneg _) M)]
    have hnorm_ih2 : Summable fun n ↦
        ‖∑ M ∈ Combinatorics.posCompositionsOfLength ℓ n, (M.map a).prod‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun M _ ↦ abs_list_prod_map a M)) ih.1.summable
    have hstep : ∀ (b : ℕ → ℝ), b 0 = 0 → ∀ n : ℕ,
        ∑ M ∈ Combinatorics.posCompositionsOfLength (ℓ + 1) n, (M.map b).prod =
        ∑ k ∈ Finset.range (n + 1),
          b k * ∑ M ∈ Combinatorics.posCompositionsOfLength ℓ (n - k), (M.map b).prod :=
      fun b hb0 n ↦ by
        rw [← Combinatorics.sum_weakCompositions_eq_sum_posCompositionsOfLength hb0,
          Combinatorics.sum_weakCompositions_succ]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Combinatorics.sum_weakCompositions_eq_sum_posCompositionsOfLength hb0]
    have hnorm_abs : Summable fun m ↦ ‖|a m|‖ := by simpa only [Real.norm_eq_abs, abs_abs] using ha
    have hp1 := hasSum_sum_range_mul_of_summable_norm hnorm_abs hnorm_ih1
    have hp2 := hasSum_sum_range_mul_of_summable_norm
      (by simpa only [Real.norm_eq_abs] using ha : Summable fun m ↦ ‖a m‖) hnorm_ih2
    rw [ih.1.tsum_eq, ← pow_succ'] at hp1; rw [ih.2.tsum_eq, ← pow_succ'] at hp2
    exact ⟨hp1.congr_fun (hstep (fun m ↦ |a m|) (by simp [ha0])), hp2.congr_fun (hstep a ha0)⟩

private lemma summable_logGenSeries_terms (h : ℕ → ℝ) (x : ℝ) {q : ℝ}
    (hq : ‖q‖ₑ < (logGenSeries h).radius) :
    Summable fun m : ℕ ↦ |(if m = 0 then 0 else x * h m / (m : ℝ)) * q ^ m| := by
  refine (((logGenSeries h).summable_norm_mul_pow (r := ‖q‖₊) hq).mul_left |x|).congr fun m ↦ ?_
  rw [show ‖logGenSeries h m‖ = |if m = 0 then 0 else h m / (m : ℝ)| by simp [logGenSeries_def],
    coe_nnNorm, Real.norm_eq_abs]
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  simp only [hm0, ↓reduceIte, abs_mul, abs_pow, mul_div_assoc]; ring

private lemma assocPoly_mul_pow_eq_kostant_sum (h : ℕ → ℝ) (x q : ℝ) (n : ℕ) :
    (assocPoly h n).eval x * q ^ n = ∑ ℓ ∈ Finset.range (n + 1), (1 / (ℓ.factorial : ℝ)) *
      ∑ M ∈ Combinatorics.posCompositionsOfLength ℓ n,
        (M.map fun m ↦ (if m = 0 then 0 else x * h m / (m : ℝ)) * q ^ m).prod := by
  rw [eval_assocPoly_eq_sum_posCompositionsOfLength, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_assoc, mul_assoc, ← mul_assoc _ (x ^ ℓ) (q ^ n)]; congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  rw [Combinatorics.mem_posCompositionsOfLength_iff] at hM
  have hmap : M.map (fun m ↦ (if m = 0 then 0 else x * h m / (m : ℝ)) * q ^ m) =
      M.map (fun m ↦ (x * (h m / (m : ℝ))) * q ^ m) :=
    List.map_congr_left fun m hm ↦ by
      have hm0 : m ≠ 0 := by have := hM.2.1 m hm; omega
      simp only [hm0, ↓reduceIte, mul_div_assoc]
  rw [hmap, list_prod_map_mul_pow, list_prod_map_const_mul, hM.1, hM.2.2]; ring

private lemma summable_and_hasSum_eval_assocPoly (h : ℕ → ℝ) (x : ℝ) {q : ℝ}
    (hq : ‖q‖ₑ < (logGenSeries h).radius) :
    Summable (fun n : ℕ ↦ |(assocPoly h n).eval x| * |q| ^ n) ∧
      HasSum (fun n : ℕ ↦ (assocPoly h n).eval x * q ^ n)
        (Real.exp (x * ∑' n : ℕ, (if n = 0 then 0 else h n / (n : ℝ)) * q ^ n)) := by
  let a : ℕ → ℝ := fun m ↦ (if m = 0 then 0 else x * h m / (m : ℝ)) * q ^ m
  have ha0 : a 0 = 0 := by simp [a]
  have ha : Summable fun m ↦ |a m| := summable_logGenSeries_terms h x hq
  let F : ℕ × ℕ → ℝ := fun p ↦ (1 / (p.1.factorial : ℝ)) *
    ∑ M ∈ Combinatorics.posCompositionsOfLength p.1 p.2, (M.map a).prod
  let Fabs : ℕ × ℕ → ℝ := fun p ↦ (1 / (p.1.factorial : ℝ)) *
    ∑ M ∈ Combinatorics.posCompositionsOfLength p.1 p.2, (M.map fun m ↦ |a m|).prod
  have hFabs_nn : 0 ≤ Fabs := fun _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun M _ ↦ list_prod_map_nonneg (fun _ ↦ abs_nonneg _) M)
  have hFabs_row : ∀ ℓ : ℕ,
      HasSum (fun n ↦ Fabs (ℓ, n)) ((1 / (ℓ.factorial : ℝ)) * (∑' m, |a m|) ^ ℓ) :=
    fun ℓ ↦ (hasSum_posCompositionsOfLength_both ha0 ha ℓ).1.mul_left _
  have hFabs_sum : Summable Fabs := (summable_prod_of_nonneg hFabs_nn).mpr
    ⟨fun ℓ ↦ (hFabs_row ℓ).summable,
      ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (∑' m, |a m|)).summable.congr
        fun ℓ ↦ by ring).congr fun ℓ ↦ (hFabs_row ℓ).tsum_eq.symm⟩
  have hFabs_swap : Summable fun p : ℕ × ℕ ↦ Fabs p.swap :=
    hFabs_sum.comp_injective Prod.swap_injective
  have hF_le : ∀ p : ℕ × ℕ, ‖F p‖ ≤ Fabs p := fun p ↦ by
    simp only [F, Fabs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p.1.factorial : ℝ))]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun M _ ↦ abs_list_prod_map a M)) (by positivity)
  have hF_sum : Summable F := Summable.of_norm_bounded hFabs_sum hF_le
  have htsum_fin : ∀ (G : ℕ × ℕ → ℝ), (∀ ℓ n, n < ℓ → G (ℓ, n) = 0) →
      ∀ n, ∑' ℓ : ℕ, G (ℓ, n) = ∑ ℓ ∈ Finset.range (n + 1), G (ℓ, n) := fun G hG n ↦
    tsum_eq_sum fun ℓ hℓ ↦ hG ℓ n (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hℓ)))
  have hsummable_abs : Summable fun n : ℕ ↦ |(assocPoly h n).eval x| * |q| ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_prod_of_nonneg (fun p ↦ hFabs_nn p.swap)).mp hFabs_swap).2
    change |(assocPoly h n).eval x| * |q| ^ n ≤ ∑' ℓ : ℕ, Fabs (ℓ, n)
    rw [htsum_fin Fabs (fun _ _ h ↦ by
      simp [Fabs, Combinatorics.posCompositionsOfLength_eq_empty_of_lt h]),
      ← abs_pow, ← abs_mul, assocPoly_mul_pow_eq_kostant_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ℓ _ ↦ by simpa only [Real.norm_eq_abs] using hF_le (ℓ, n))
  refine ⟨hsummable_abs, ?_⟩
  have hcol : ∀ n : ℕ, ∑' ℓ : ℕ, F (ℓ, n) = (assocPoly h n).eval x * q ^ n := fun n ↦ by
    rw [htsum_fin F (fun _ _ h ↦ by
      simp [F, Combinatorics.posCompositionsOfLength_eq_empty_of_lt h])]
    exact (assocPoly_mul_pow_eq_kostant_sum h x q n).symm
  have hcomm : ∑' n : ℕ, ∑' ℓ : ℕ, F (ℓ, n) = ∑' ℓ : ℕ, ∑' n : ℕ, F (ℓ, n) := by
    have h1 := hF_sum.tsum_prod' fun ℓ ↦
      ((hasSum_posCompositionsOfLength_both ha0 ha ℓ).2.mul_left (1 / (ℓ.factorial : ℝ))).summable
    have h2 : ∑' p : ℕ × ℕ, F p.swap = ∑' n : ℕ, ∑' ℓ : ℕ, F (ℓ, n) :=
      (hF_sum.comp_injective Prod.swap_injective).tsum_prod' fun n ↦
        Summable.of_norm_bounded
          (((summable_prod_of_nonneg (fun p ↦ hFabs_nn p.swap)).mp hFabs_swap).1 n)
          fun ℓ ↦ hF_le (ℓ, n)
    rw [← h1, ← h2]; exact (Equiv.prodComm ℕ ℕ).tsum_eq F
  have htsum_eq : ∑' n : ℕ, (assocPoly h n).eval x * q ^ n = Real.exp (∑' m : ℕ, a m) := by
    calc ∑' n : ℕ, (assocPoly h n).eval x * q ^ n
        = ∑' n : ℕ, ∑' ℓ : ℕ, F (ℓ, n) := tsum_congr fun n ↦ (hcol n).symm
      _ = ∑' ℓ : ℕ, ∑' n : ℕ, F (ℓ, n) := hcomm
      _ = ∑' ℓ : ℕ, (1 / (ℓ.factorial : ℝ)) * (∑' m, a m) ^ ℓ := tsum_congr fun ℓ ↦
          ((hasSum_posCompositionsOfLength_both ha0 ha ℓ).2.mul_left
            (1 / (ℓ.factorial : ℝ))).tsum_eq
      _ = Real.exp (∑' m : ℕ, a m) := by
          rw [Real.exp_eq_exp_ℝ]
          exact ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (∑' m, a m)).congr_fun
            fun ℓ ↦ by ring).tsum_eq
  have ha_eq : ∑' m : ℕ, a m = x * ∑' n : ℕ, (if n = 0 then 0 else h n / (n : ℝ)) * q ^ n := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [a]
    · simp only [a, hm0, ↓reduceIte]; ring
  rw [← ha_eq, ← htsum_eq]
  exact (Summable.of_norm_bounded hsummable_abs fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]).hasSum

/-- Absolute convergence of $\sum_{n = 0}^\infty |P_n^h(x)|\, |q|^n$ inside the open disk
`|q| < (logGenSeries h).radius`. -/
theorem summable_abs_eval_assocPoly_mul_pow (h : ℕ → ℝ) (x : ℝ) {q : ℝ}
    (hq : ‖q‖ₑ < (logGenSeries h).radius) :
    Summable fun n : ℕ ↦ |(assocPoly h n).eval x| * |q| ^ n :=
  (summable_and_hasSum_eval_assocPoly h x hq).1

/-- Analytic generating-series identity
$\sum_{n = 0}^\infty P_n^h(x)\, q^n = \exp\bigl(x \sum_{n = 1}^\infty h(n) \frac{q^n}{n}\bigr)$
for every `q : ℝ` inside the open disk of convergence `‖q‖ₑ < (logGenSeries h).radius`. -/
theorem hasSum_eval_assocPoly_mul_pow_eq_exp (h : ℕ → ℝ) (x : ℝ) {q : ℝ}
    (hq : ‖q‖ₑ < (logGenSeries h).radius) :
    HasSum (fun n : ℕ ↦ (assocPoly h n).eval x * q ^ n)
      (Real.exp (x * ∑' n : ℕ, (if n = 0 then 0 else h n / (n : ℝ)) * q ^ n)) :=
  (summable_and_hasSum_eval_assocPoly h x hq).2

/-- `tsum` form of the analytic generating-series identity. -/
theorem tsum_eval_assocPoly_mul_pow_eq_exp (h : ℕ → ℝ) (x : ℝ) {q : ℝ}
    (hq : ‖q‖ₑ < (logGenSeries h).radius) :
    (∑' n : ℕ, (assocPoly h n).eval x * q ^ n) =
      Real.exp (x * ∑' n : ℕ, (if n = 0 then 0 else h n / (n : ℝ)) * q ^ n) :=
  (hasSum_eval_assocPoly_mul_pow_eq_exp h x hq).tsum_eq

/-- The formal multilinear series $\sum_{n = 0}^\infty P_n^h(x) q^n$ has radius of convergence at
least `(logGenSeries h).radius`. -/
theorem radius_logGenSeries_le_ofScalars_assocPoly (h : ℕ → ℝ) (x : ℝ) :
    (logGenSeries h).radius ≤
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (assocPoly h n).eval x).radius := by
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr ↦
    FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
  have hq : ‖(r : ℝ)‖ₑ < (logGenSeries h).radius := by
    simpa only [Real.eNorm_eq_ofReal r.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hr
  exact (summable_abs_eval_assocPoly_mul_pow h x hq).congr fun n ↦ by
    simp [abs_of_nonneg r.coe_nonneg]

/-- **Remark (a)** (Cauchy–Hadamard existence of $r(x)$): for any $g \in \mathbb{D}$ and $x \in
\mathbb{R}$, there exists $0 < r < R = \mathrm{radius}(\sum_{n \ge 1} g_1(n) q^n / n)$ such that
$|P_n^{g_1}(x)| \le r^{-n}$ for all $n \in \mathbb{N}$. -/
theorem exists_radius_bound_assocPoly {g : ℕ → ℕ → ℝ} (hg : MemClassD g) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < (logGenSeries (g 1)).radius ∧
      ∀ n : ℕ, |(assocPoly (g 1) n).eval x| ≤ r ^ (-(n : ℤ)) := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp (hg.radius_logGenSeries_pos le_rfl)
  have hr₀_real_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_pos
  have hq : ‖(r₀ : ℝ)‖ₑ < (logGenSeries (g 1)).radius := by
    simpa only [Real.eNorm_eq_ofReal r₀.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hr₀_lt
  obtain ⟨C, hC⟩ :=
    (summable_abs_eval_assocPoly_mul_pow (g 1) x hq).tendsto_atTop_zero.bddAbove_range
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  refine ⟨(r₀ : ℝ) / M, div_pos hr₀_real_pos (lt_of_lt_of_le zero_lt_one hM1),
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (div_le_self hr₀_real_pos.le hM1))
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hr₀_lt), fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m =>
    have hbound : |(assocPoly (g 1) (m + 1)).eval x| * (r₀ : ℝ) ^ (m + 1) ≤ M := by
      simpa only [abs_of_pos hr₀_real_pos] using (hC ⟨m + 1, rfl⟩).trans (le_max_left C 1)
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_pow, one_div_div,
      le_div_iff₀ (pow_pos hr₀_real_pos (m + 1))]
    exact hbound.trans (by simpa only [pow_one] using pow_le_pow_right₀ hM1 (Nat.succ_pos m))

/-- Corollary of **Remark (a)** matching Theorem 1.2's binder shape $P_n^{g_1}(x) \le r^{-n}$. -/
theorem exists_radius_inv_pow_bound_assocPoly {g : ℕ → ℕ → ℝ} (hg : MemClassD g) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < (logGenSeries (g 1)).radius ∧
      ∀ n : ℕ, (assocPoly (g 1) n).eval x ≤ r⁻¹ ^ n := by
  obtain ⟨r, hr0, hrR, hbound⟩ := exists_radius_bound_assocPoly hg x
  exact ⟨r, hr0, hrR, fun n ↦ by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using (le_abs_self _).trans (hbound n)⟩

/-- Analytic Euler product at `x = 1` for $\sigma_d$ (`1 ≤ d`) on `|q| < 1`. -/
theorem tsum_eval_assocPoly_sigmaSeq_at_one_eq_tprod {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (assocPoly (sigmaSeq d) n).eval 1 * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ ((k + 1) ^ (d - 1)))⁻¹ := by
  simp_rw [eval_assocPoly_sigmaSeq_at_one hd]
  exact Combinatorics.tsum_real_weightedPartitionCount_pow_pred_eq_tprod d hq

/-- Analytic Euler product for the partition generating function $P_n^{\sigma_1}(1) = p(n)$. -/
theorem tsum_eval_assocPoly_sigmaSeq_one_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (assocPoly (sigmaSeq 1) n).eval 1 * q ^ n) =
      ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
  simp_rw [eval_assocPoly_sigmaSeq_one_at_one]
  exact Combinatorics.tsum_real_card_partition_eq_tprod hq

/-- Analytic Euler product for MacMahon's plane-partition function $P_n^{\sigma_2}(1) =
\mathrm{pp}(n)$. -/
theorem tsum_eval_assocPoly_sigmaSeq_two_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (assocPoly (sigmaSeq 2) n).eval 1 * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (k + 1))⁻¹ := by
  simp_rw [eval_assocPoly_sigmaSeq_two_at_one]
  exact Combinatorics.tsum_real_natCard_planePartition_eq_tprod hq

private lemma hasSum_neg_eulerExp_mul_log_one_sub {g : ℕ → ℝ} {q : ℝ} (hq : |q| < 1)
    (hf : Summable fun k : ℕ ↦ |eulerExp g (k + 1)| * |q| ^ (k + 1)) :
    HasSum (fun k : ℕ ↦ -eulerExp g (k + 1) * Real.log (1 - q ^ (k + 1)))
      (∑' n : ℕ, (if n = 0 then 0 else g n / (n : ℝ)) * q ^ n) := by
  have hq0 : 0 ≤ |q| := abs_nonneg q
  have h1q : 0 < 1 - |q| := by linarith
  let F : ℕ × ℕ → ℝ := fun p ↦
    eulerExp g (p.1 + 1) * ((q ^ (p.1 + 1)) ^ (p.2 + 1) / ((p.2 : ℝ) + 1))
  let Fabs : ℕ × ℕ → ℝ := fun p ↦
    |eulerExp g (p.1 + 1)| * ((|q| ^ (p.1 + 1)) ^ (p.2 + 1) / ((p.2 : ℝ) + 1))
  have hFabs_nn : 0 ≤ Fabs := fun _ ↦ by positivity
  have hFabs_le_geom : ∀ k j : ℕ,
      Fabs (k, j) ≤ |eulerExp g (k + 1)| * (|q| ^ (k + 1)) ^ (j + 1) :=
    fun k j ↦ mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])) (abs_nonneg _)
  have hgeom : ∀ k : ℕ, HasSum (fun j : ℕ ↦ (|q| ^ (k + 1)) ^ (j + 1))
      (|q| ^ (k + 1) * (1 - |q| ^ (k + 1))⁻¹) := fun k ↦ by
    have hqk : |q| ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq (Nat.succ_ne_zero k)
    exact ((hasSum_geometric_of_lt_one (by positivity) hqk).mul_left
      (|q| ^ (k + 1))).congr_fun fun j ↦ by ring
  have hFabs_row : ∀ k : ℕ, Summable fun j : ℕ ↦ Fabs (k, j) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hFabs_le_geom k)
      ((hgeom k).summable.mul_left |eulerExp g (k + 1)|)
  have hFabs_row_le : ∀ k : ℕ, ∑' j : ℕ, Fabs (k, j) ≤
      (1 - |q|)⁻¹ * (|eulerExp g (k + 1)| * |q| ^ (k + 1)) := fun k ↦ by
    have hle1 : ∑' j : ℕ, Fabs (k, j) ≤
        |eulerExp g (k + 1)| * (|q| ^ (k + 1) * (1 - |q| ^ (k + 1))⁻¹) := by
      rw [← (hgeom k).tsum_eq, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (hFabs_le_geom k) (hFabs_row k) ((hgeom k).summable.mul_left _)
    have hqk_le : |q| ^ (k + 1) ≤ |q| := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq0 hq.le (Nat.succ_pos k)
    have hinv_le : (1 - |q| ^ (k + 1))⁻¹ ≤ (1 - |q|)⁻¹ := inv_anti₀ h1q (by linarith)
    exact hle1.trans ((by gcongr :
      _ ≤ |eulerExp g (k + 1)| * (|q| ^ (k + 1) * (1 - |q|)⁻¹)).trans_eq (by ring))
  have hFabs_sum : Summable Fabs := (summable_prod_of_nonneg hFabs_nn).mpr
    ⟨hFabs_row, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hFabs_nn _) hFabs_row_le
      (hf.mul_left _)⟩
  have hF_le : ∀ p : ℕ × ℕ, ‖F p‖ ≤ Fabs p := fun p ↦ by
    simp only [F, Fabs, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (p.2 : ℝ) + 1), le_rfl]
  have hF_sum : Summable F := Summable.of_norm_bounded hFabs_sum hF_le
  have hrow_hasSum : ∀ k : ℕ,
      HasSum (fun j : ℕ ↦ F (k, j)) (-eulerExp g (k + 1) * Real.log (1 - q ^ (k + 1))) := fun k ↦ by
    have hqk : |q ^ (k + 1)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ hq0 hq (Nat.succ_ne_zero k)
    simpa only [F, mul_neg, neg_mul] using
      (Real.hasSum_pow_div_log_of_abs_lt_one hqk).mul_left (eulerExp g (k + 1))
  have htsum_k : HasSum (fun k : ℕ ↦ -eulerExp g (k + 1) * Real.log (1 - q ^ (k + 1)))
      (∑' p : ℕ × ℕ, F p) := by
    have hsum_k : Summable fun k : ℕ ↦ ∑' j : ℕ, F (k, j) :=
      Summable.of_norm_bounded ((summable_prod_of_nonneg hFabs_nn).mp hFabs_sum).2 fun k ↦
        let hk := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun j ↦ hF_le (k, j)) (hFabs_row k)
        (norm_tsum_le_tsum_norm hk).trans
          (Summable.tsum_le_tsum (fun j ↦ hF_le (k, j)) hk (hFabs_row k))
    rw [hF_sum.tsum_prod' fun k ↦ (hrow_hasSum k).summable]
    exact hsum_k.hasSum.congr_fun fun k ↦ (hrow_hasSum k).tsum_eq.symm
  let mulPair : ℕ × ℕ → ℕ := fun p ↦ (p.1 + 1) * (p.2 + 1)
  have hfiber : ∀ n : ℕ,
      ∑' p : mulPair ⁻¹' {n}, F p.1 = (if n = 0 then 0 else g n / (n : ℝ)) * q ^ n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · have : IsEmpty (mulPair ⁻¹' {0}) :=
        ⟨fun ⟨p, hp⟩ ↦ Nat.mul_ne_zero p.1.succ_ne_zero p.2.succ_ne_zero hp⟩
      simp
    simp only [hn0, ↓reduceIte]
    have hfin : (mulPair ⁻¹' {n}).Finite :=
      ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset fun p hp ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, mulPair] at hp
        have h1 : p.1 + 1 ≤ n :=
          (mul_one _).symm.trans_le ((Nat.mul_le_mul_left _ p.2.succ_pos).trans_eq hp)
        have h2 : p.2 + 1 ≤ n :=
          (one_mul _).symm.trans_le ((Nat.mul_le_mul_right _ p.1.succ_pos).trans_eq hp)
        exact ⟨show p.1 < n by omega, show p.2 < n by omega⟩
    have hsum_sub : ∑' p : mulPair ⁻¹' {n}, F p.1 = ∑ x ∈ hfin.toFinset.attach, F x.1 :=
      (Equiv.tsum_eq (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset.symm)
        fun x : hfin.toFinset ↦ F x.1).trans (tsum_fintype _)
    rw [hsum_sub]
    have hbij : ∑ x ∈ hfin.toFinset.attach, F x.1 =
        ∑ m ∈ n.divisors, ((m : ℝ) * eulerExp g m / (n : ℝ)) * q ^ n :=
      Finset.sum_bij (fun x _ ↦ x.1.1 + 1)
        (fun x _ ↦ Nat.mem_divisors.mpr ⟨⟨x.1.2 + 1, (hfin.mem_toFinset.mp x.2).symm⟩, hn0⟩)
        (fun x₁ _ x₂ _ h ↦ by
          have hx1 : (x₁.1.1 + 1) * (x₁.1.2 + 1) = n := hfin.mem_toFinset.mp x₁.2
          have hx2 : (x₂.1.1 + 1) * (x₂.1.2 + 1) = n := hfin.mem_toFinset.mp x₂.2
          have h1 := Nat.succ.inj h; rw [← h1] at hx2
          exact Subtype.ext (Prod.ext h1
            (Nat.succ.inj (mul_left_cancel₀ x₁.1.1.succ_ne_zero (hx1.trans hx2.symm)))))
        (fun m hm ↦ by
          have hm_dvd := Nat.dvd_of_mem_divisors hm
          have hm0 := (Nat.pos_of_mem_divisors hm).ne'
          have hnm0 : n / m ≠ 0 := fun hz ↦ hn0 (by rw [← Nat.mul_div_cancel' hm_dvd, hz, mul_zero])
          have hp : (m - 1, n / m - 1) ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by
            change (m - 1 + 1) * (n / m - 1 + 1) = n
            rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0),
              Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hnm0), Nat.mul_div_cancel' hm_dvd])
          exact ⟨⟨_, hp⟩, Finset.mem_attach _ _,
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)⟩)
        fun x _ ↦ by
          have hx : (x.1.1 + 1) * (x.1.2 + 1) = n := hfin.mem_toFinset.mp x.2
          have hmul : ((x.1.1 + 1 : ℕ) : ℝ) * ((x.1.2 : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hx
          simp only [F, ← pow_mul, hx]
          field_simp [Nat.cast_ne_zero.mpr hn0, (by positivity : ((x.1.2 : ℝ) + 1) ≠ 0)]
          rw [← hmul]; push_cast; ring
    rw [hbij, ← Finset.sum_mul]; simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_divisors_mul_eulerExp_eq g (Nat.one_le_iff_ne_zero.mpr hn0)]
  have hfib_hasSum : HasSum (fun n : ℕ ↦ ∑' p : mulPair ⁻¹' {n}, F p.1) (∑' p : ℕ × ℕ, F p) :=
    ((Equiv.sigmaFiberEquiv mulPair).hasSum_iff.mpr hF_sum.hasSum).sigma fun _ ↦
      (hF_sum.subtype _).hasSum
  rwa [show ∑' p : ℕ × ℕ, F p = ∑' n : ℕ, (if n = 0 then 0 else g n / (n : ℝ)) * q ^ n by
    rw [← hfib_hasSum.tsum_eq]; exact tsum_congr hfiber] at htsum_k

/-- General real-analytic Euler product
$\prod_{k = 1}^\infty (1 - q^k)^{-x f^g(k)} = \sum_{n = 0}^\infty P_n^g(x)\, q^n$
for any `g : ℕ → ℝ`, `x : ℝ`, and `|q| < 1` whenever $\sum_{k \ge 1} |f^g(k)| |q|^k < \infty$
and `‖q‖ₑ < (logGenSeries g).radius`. -/
theorem hasProd_rpow_one_sub_pow_eq_tsum_eval_assocPoly (g : ℕ → ℝ) (x : ℝ) {q : ℝ}
    (hq : |q| < 1) (hqR : ‖q‖ₑ < (logGenSeries g).radius)
    (hf : Summable fun k : ℕ ↦ |eulerExp g (k + 1)| * |q| ^ (k + 1)) :
    HasProd (fun k : ℕ ↦ (1 - q ^ (k + 1)) ^ (-(x * eulerExp g (k + 1))))
      (∑' n : ℕ, (assocPoly g n).eval x * q ^ n) := by
  rw [tsum_eval_assocPoly_mul_pow_eq_exp g x hqR]
  have hsum := (hasSum_neg_eulerExp_mul_log_one_sub hq hf).mul_left x
  have hexp : HasProd
      (fun k : ℕ ↦ Real.exp (x * (-eulerExp g (k + 1) * Real.log (1 - q ^ (k + 1)))))
      (Real.exp (x * ∑' n : ℕ, (if n = 0 then 0 else g n / (n : ℝ)) * q ^ n)) := by
    rw [HasProd]
    exact ((Real.continuous_exp.tendsto _).comp hsum).congr fun s ↦ Real.exp_sum s _
  refine hexp.congr_fun fun k ↦ ?_
  have hqk : q ^ (k + 1) < 1 :=
    (le_abs_self _).trans_lt (by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k))
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1 - q ^ (k + 1))]; congr 1; ring

private lemma abs_eulerExp_psiSeq_le (d m : ℕ) (hm : 1 ≤ m) :
    |eulerExp (psiSeq d) m| ≤ (m : ℝ) ^ d := by
  rw [eulerExp_def, ite_eq_right_iff.mpr (by omega)]
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
  calc (1 / (m : ℝ)) * |∑ ℓ ∈ m.divisors, (ArithmeticFunction.moebius ℓ : ℝ) * psiSeq d (m / ℓ)|
      ≤ (1 / (m : ℝ)) *
          ∑ ℓ ∈ m.divisors, |(ArithmeticFunction.moebius ℓ : ℝ) * psiSeq d (m / ℓ)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (m : ℝ)) * ∑ _ℓ ∈ m.divisors, (m : ℝ) ^ d := by
        gcongr with ℓ _
        rw [abs_mul, psiSeq_apply, abs_of_nonneg (a := ((m / ℓ : ℕ) : ℝ) ^ d) (by positivity)]
        have hmu : |(ArithmeticFunction.moebius ℓ : ℝ)| ≤ 1 := by
          rcases ArithmeticFunction.moebius_eq_or ℓ with h | h | h <;> simp [h]
        have hdiv : ((m / ℓ : ℕ) : ℝ) ^ d ≤ (m : ℝ) ^ d := by
          gcongr; exact_mod_cast Nat.div_le_self m ℓ
        exact (mul_le_mul hmu hdiv (by positivity) zero_le_one).trans_eq (one_mul _)
    _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * (m : ℝ) ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : m.divisors.card ≤ m :=
          (Finset.card_le_card fun ℓ hℓ ↦ Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hℓ,
              Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hℓ)⟩).trans (by simp)
        gcongr
    _ = (m : ℝ) ^ d := by field_simp

private lemma enorm_lt_one_of_abs_lt_one {q : ℝ} (hq : |q| < 1) : ‖q‖ₑ < 1 := by
  rw [show ‖q‖ₑ = ENNReal.ofReal |q| by rw [← Real.eNorm_eq_ofReal (abs_nonneg q)]; simp]
  exact ENNReal.ofReal_lt_one.mpr hq

/-- Real-analytic Euler product for $\psi_d$ (`d : ℕ`, arbitrary `x : ℝ`, `|q| < 1`). -/
theorem tsum_eval_assocPoly_psiSeq_eq_tprod (d : ℕ) (x : ℝ) {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (assocPoly (psiSeq d) n).eval x * q ^ n) =
      ∏' k : ℕ, (1 - q ^ (k + 1)) ^ (-(x * eulerExp (psiSeq d) (k + 1))) := by
  have hqR : ‖q‖ₑ < (logGenSeries (psiSeq d)).radius := by
    rw [radius_logGenSeries_eq_shiftedGenSeries, radius_shiftedGenSeries_psiSeq]
    exact enorm_lt_one_of_abs_lt_one hq
  have hf : Summable fun k : ℕ ↦ |eulerExp (psiSeq d) (k + 1)| * |q| ^ (k + 1) := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_eq_abs, abs_abs])
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right (abs_eulerExp_psiSeq_le d (k + 1) (Nat.succ_pos k))
        (by positivity)) ((summable_nat_add_iff 1).mpr hpow)
  exact (hasProd_rpow_one_sub_pow_eq_tsum_eval_assocPoly (psiSeq d) x hq hqR hf).tprod_eq.symm

/-- Real-analytic Euler product for $\sigma_d$ (`1 ≤ d`, arbitrary `x : ℝ`, `|q| < 1`). -/
theorem tsum_eval_assocPoly_sigmaSeq_eq_tprod {d : ℕ} (hd : 1 ≤ d) (x : ℝ) {q : ℝ}
    (hq : |q| < 1) :
    (∑' n : ℕ, (assocPoly (sigmaSeq d) n).eval x * q ^ n) =
      ∏' k : ℕ, (1 - q ^ (k + 1)) ^ (-(x * ((k + 1 : ℝ) ^ (d - 1)))) := by
  have hqR : ‖q‖ₑ < (logGenSeries (sigmaSeq d)).radius := by
    rw [radius_logGenSeries_eq_shiftedGenSeries, radius_shiftedGenSeries_sigmaSeq]
    exact enorm_lt_one_of_abs_lt_one hq
  have hf : Summable fun k : ℕ ↦ |eulerExp (sigmaSeq d) (k + 1)| * |q| ^ (k + 1) := by
    have hpow :=
      summable_pow_mul_geometric_of_norm_lt_one (d - 1) (by rwa [Real.norm_eq_abs, abs_abs])
    refine ((summable_nat_add_iff 1).mpr hpow).congr fun k ↦ ?_
    rw [eulerExp_sigmaSeq hd (Nat.succ_pos k),
      abs_of_nonneg (a := ((k + 1 : ℕ) : ℝ) ^ (d - 1)) (by positivity)]
  rw [← (hasProd_rpow_one_sub_pow_eq_tsum_eval_assocPoly (sigmaSeq d) x hq hqR hf).tprod_eq]
  exact tprod_congr fun k ↦ by rw [eulerExp_sigmaSeq hd (Nat.succ_pos k)]; push_cast; rfl

/-! ### 3. Fast exact integer DP and finite records (Tables 1–2 and $\sigma_d$ exceptions) -/

private def factAssocDot (g : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, _, _, [] => 0
  | k, mult, rem, q :: rest =>
    g k * mult * q + factAssocDot g (k + 1) (mult * rem) (rem - 1) rest

private def factAssocRevList (g : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := factAssocRevList g n
    factAssocDot g 1 1 n L :: L

private lemma factDot_eq_aux {α : Type*} (g : ℕ → ℕ) (val : α → ℝ) (dflt : α)
    (dot : ℕ → ℕ → ℕ → List α → ℝ) (hdot_nil : ∀ k mult rem, dot k mult rem [] = 0)
    (hdot_cons : ∀ k mult rem a rest, dot k mult rem (a :: rest) =
      (g k : ℝ) * (mult : ℝ) * val a + dot (k + 1) (mult * rem) (rem - 1) rest)
    (L : List α) (k mult rem : ℕ) (hrem : L.length = rem + 1)
    (hmult : mult * rem.factorial = (rem + k - 1).factorial) (hk1 : 1 ≤ k) :
    dot k mult rem L = ((rem + k - 1).factorial : ℝ) *
      ∑ i ∈ Finset.range L.length,
        (g (k + i) : ℝ) * (val (L.getD i dflt) / ((rem - i).factorial : ℝ)) := by
  induction L generalizing k mult rem with
  | nil => simp at hrem
  | cons a rest ih =>
    simp only [List.length_cons] at hrem
    rw [hdot_cons, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.sub_zero, List.getD_cons_zero, mul_add]
    have hhead : (g k : ℝ) * (mult : ℝ) * val a =
        ((rem + k - 1).factorial : ℝ) * ((g k : ℝ) * (val a / (rem.factorial : ℝ))) := by
      have hmR : (mult : ℝ) * (rem.factorial : ℝ) = ((rem + k - 1).factorial : ℝ) := by
        exact_mod_cast hmult
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero rem)]; rw [← hmR]; ring
    cases rest with
    | nil => simp [hdot_nil, hhead]
    | cons _ _ =>
      have hrem_pos : rem ≠ 0 := by simp only [List.length_cons] at hrem; omega
      have hmult1 : mult * rem * (rem - 1).factorial = ((rem - 1) + (k + 1) - 1).factorial := by
        rw [show (rem - 1) + (k + 1) - 1 = rem + k - 1 by omega, mul_assoc,
          Nat.mul_factorial_pred hrem_pos, hmult]
      have htail := ih (k + 1) (mult * rem) (rem - 1) (by omega) hmult1 (by omega)
      rw [show (rem - 1) + (k + 1) - 1 = rem + k - 1 by omega] at htail
      rw [hhead, htail, add_comm]; congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [List.getD_cons_succ, show k + 1 + i = k + (i + 1) by omega,
          show rem - 1 - i = rem - (i + 1) by omega]

private lemma factAssocDot_eq (g : ℕ → ℕ) (L : List ℕ) (k mult rem : ℕ)
    (hrem : L.length = rem + 1) (hmult : mult * rem.factorial = (rem + k - 1).factorial)
    (hk1 : 1 ≤ k) :
    (factAssocDot g k mult rem L : ℝ) = ((rem + k - 1).factorial : ℝ) *
      ∑ i ∈ Finset.range L.length,
        (g (k + i) : ℝ) * ((L.getD i 0 : ℝ) / ((rem - i).factorial : ℝ)) :=
  factDot_eq_aux g (Nat.cast (R := ℝ)) 0 (fun k m r L ↦ (factAssocDot g k m r L : ℝ))
    (fun _ _ _ ↦ by simp [factAssocDot]) (fun _ _ _ _ _ ↦ by simp [factAssocDot])
    L k mult rem hrem hmult hk1

private lemma sum_range_shift_assocPoly (g : ℕ → ℕ) (n : ℕ) (x : ℝ) (f : ℕ → ℝ)
    (hf : ∀ j ≤ n, f j = ((n - j).factorial : ℝ) * (assocPoly (fun m ↦ (g m : ℝ)) (n - j)).eval x) :
    ∑ j ∈ Finset.range (n + 1), (g (1 + j) : ℝ) * (f j / ((n - j).factorial : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (g k : ℝ) * (assocPoly (fun m ↦ (g m : ℝ)) (n + 1 - k)).eval x :=
  Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [hf j (by omega), show 1 + j = j + 1 by omega, show n + 1 - (j + 1) = n - j by omega,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j)))]

private lemma factorial_turan_mul_eq {n : ℕ} (hn : 1 ≤ n) (p0 pm pp : ℝ) :
    ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) * (p0 ^ 2 - pm * pp) =
      ((n : ℝ) + 1) * ((n.factorial : ℝ) * p0) ^ 2 -
        (n : ℝ) * (((n - 1).factorial : ℝ) * pm) * (((n + 1).factorial : ℝ) * pp) := by
  have hnf : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  rw [Nat.factorial_succ n]; push_cast
  calc ((n.factorial : ℝ) * (((n : ℝ) + 1) * (n.factorial : ℝ))) * (p0 ^ 2 - pm * pp)
      = ((n : ℝ) + 1) * ((n.factorial : ℝ) * p0) ^ 2 -
          ((n : ℝ) * ((n - 1).factorial : ℝ)) * pm * (((n : ℝ) + 1) * (n.factorial : ℝ) * pp) := by
        rw [hnf]; ring
    _ = _ := by ring

private lemma factAssocRevList_spec (g : ℕ → ℕ) (N : ℕ) :
    (factAssocRevList g N).length = N + 1 ∧
      ∀ i ≤ N, ((factAssocRevList g N).getD i 0 : ℝ) =
        ((N - i).factorial : ℝ) * (assocPoly (fun k ↦ (g k : ℝ)) (N - i)).eval 1 := by
  induction N with
  | zero => exact ⟨rfl, fun i hi ↦ by obtain rfl : i = 0 := by omega
                                      simp [factAssocRevList]⟩
  | succ n ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by simp [factAssocRevList, hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [Nat.sub_zero, factAssocRevList, List.getD_cons_zero]
      have hdot := factAssocDot_eq g (factAssocRevList g n) 1 1 n hlen (by simp) le_rfl
      simp only [Nat.add_sub_cancel, hlen] at hdot
      rw [hdot, eval_assocPoly_succ, sum_range_shift_assocPoly g n 1 _ hget, Nat.factorial_succ]
      push_cast; field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
    | succ j =>
      simp only [factAssocRevList, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact hget j (by omega)

private lemma eval_turanPoly_at_one_signs_factAssoc (g : ℕ → ℕ) {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n + 1 ≤ N) :
    ((turanPoly (fun k ↦ (g k : ℝ)) n).eval 1 < 0 ↔
      (n + 1) * (factAssocRevList g N).getD (N - n) 0 ^ 2 <
        n * (factAssocRevList g N).getD (N - (n - 1)) 0 *
          (factAssocRevList g N).getD (N - (n + 1)) 0) ∧
    (0 < (turanPoly (fun k ↦ (g k : ℝ)) n).eval 1 ↔
      n * (factAssocRevList g N).getD (N - (n - 1)) 0 *
        (factAssocRevList g N).getD (N - (n + 1)) 0 <
      (n + 1) * (factAssocRevList g N).getD (N - n) 0 ^ 2) := by
  have hspec := (factAssocRevList_spec g N).2
  have hQ0 := hspec (N - n) (by omega); rw [Nat.sub_sub_self (by omega)] at hQ0
  have hQm := hspec (N - (n - 1)) (by omega); rw [Nat.sub_sub_self (by omega)] at hQm
  have hQp := hspec (N - (n + 1)) (by omega); rw [Nat.sub_sub_self hnN] at hQp
  set A := (n + 1) * (factAssocRevList g N).getD (N - n) 0 ^ 2
  set B := n * (factAssocRevList g N).getD (N - (n - 1)) 0 *
    (factAssocRevList g N).getD (N - (n + 1)) 0
  have hident : ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
      (turanPoly (fun k ↦ (g k : ℝ)) n).eval 1 = (A : ℝ) - (B : ℝ) := by
    rw [eval_turanPoly_of_one_le _ hn1, factorial_turan_mul_eq hn1]
    simp only [A, B]; push_cast; rw [hQ0, hQm, hQp]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) * ((n + 1).factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
  exact ⟨⟨fun h ↦ Nat.cast_lt (α := ℝ).mp (by nlinarith),
          fun h ↦ by have : (A : ℝ) < (B : ℝ) := Nat.cast_lt.mpr h; nlinarith⟩,
         ⟨fun h ↦ Nat.cast_lt (α := ℝ).mp (by nlinarith),
          fun h ↦ by have : (B : ℝ) < (A : ℝ) := Nat.cast_lt.mpr h; nlinarith⟩⟩

private lemma iff_of_decide_eq {p : Prop} [Decidable p] {b : Bool} (h : decide p = b) :
    p ↔ b = true := by rw [← h, decide_eq_true_eq]

private def table1Pred (d n : ℕ) : Bool :=
  (n == 1 && 1 <= d) || (n == 4 && 5 <= d) || (n == 7 && 11 <= d) ||
  (n == 8 && 9 <= d) || (n == 10 && 16 <= d) || (n == 11 && 12 <= d) ||
  (n == 14 && 15 <= d)

private def checkTable1Row (d : ℕ) : Bool :=
  let L := factAssocRevList (fun k ↦ k ^ d) 15
  (List.range' 1 14).all fun n ↦
    decide ((n + 1) * L.getD (15 - n) 0 ^ 2 <
      n * L.getD (15 - (n - 1)) 0 * L.getD (15 - (n + 1)) 0) == table1Pred d n

private lemma checkTable1_all : (List.range' 1 18).all checkTable1Row = true := by decide

/-- **Table 1** (exact 252-cell verification for $g_d = \psi_d$, $1 \le d \le 18$,
$1 \le n \le 14$): $n \in E^{\psi_d}$ if and only if $(d, n)$ is a marked cell of Table 1. -/
theorem table1_psiSeq_exception_iff {d n : ℕ} (hd : d ∈ Finset.Icc 1 18)
    (hn : n ∈ Finset.Icc 1 14) :
    n ∈ exceptionSet (psiSeq d) ↔
      (n = 1 ∧ 1 ≤ d) ∨ (n = 4 ∧ 5 ≤ d) ∨ (n = 7 ∧ 11 ≤ d) ∨ (n = 8 ∧ 9 ≤ d) ∨
      (n = 10 ∧ 16 ≤ d) ∨ (n = 11 ∧ 12 ≤ d) ∨ (n = 14 ∧ 15 ≤ d) := by
  rw [Finset.mem_Icc] at hd hn
  have hrow :=
    List.all_eq_true.mp checkTable1_all d (List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩)
  have hcell := List.all_eq_true.mp hrow n (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  have hpsi : psiSeq d = fun k ↦ ((k ^ d : ℕ) : ℝ) := by ext k; simp
  rw [mem_exceptionSet_iff, and_iff_right hn.1, hpsi,
    (eval_turanPoly_at_one_signs_factAssoc (fun k ↦ k ^ d) (N := 15) hn.1 (by omega)).1,
    iff_of_decide_eq (beq_iff_eq.mp hcell)]
  simp [table1Pred, or_assoc]

private def checkTable2Row (d : ℕ) (excs : List ℕ) : Bool :=
  let L := factAssocRevList (fun k ↦ k ^ d) 31
  (List.range' 1 30).all fun n ↦
    let lhs := (n + 1) * L.getD (31 - n) 0 ^ 2
    let rhs := n * L.getD (31 - (n - 1)) 0 * L.getD (31 - (n + 1)) 0
    if excs.contains n then decide (lhs < rhs) else decide (rhs < lhs)

private lemma checkTable2_d1_to_d4 :
    (List.range' 1 4).all (checkTable2Row · [1]) = true := by decide
private lemma checkTable2_d5_to_d8 :
    (List.range' 5 4).all (checkTable2Row · [1, 4]) = true := by decide
private lemma checkTable2_d9 : checkTable2Row 9 [1, 4, 8] = true := by decide

private lemma table2_of_checkTable2Row {d n : ℕ} {excs : List ℕ}
    (hrow : checkTable2Row d excs = true) (hn : n ∈ Finset.Icc 1 30) :
    (n ∈ excs → (turanPoly (psiSeq d) n).eval 1 < 0) ∧
    (n ∉ excs → 0 < (turanPoly (psiSeq d) n).eval 1) := by
  rw [Finset.mem_Icc] at hn
  have hcell := List.all_eq_true.mp hrow n (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  have hpsi : psiSeq d = fun k ↦ ((k ^ d : ℕ) : ℝ) := by ext k; simp
  have hsigns := eval_turanPoly_at_one_signs_factAssoc (fun k ↦ k ^ d) (N := 31) hn.1 (by omega)
  refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
  · rw [hpsi, hsigns.1]
    have hc : excs.contains n = true := List.contains_iff_mem.mpr hmem
    exact of_decide_eq_true (by simpa only [hc, ↓reduceIte] using hcell)
  · rw [hpsi, hsigns.2]
    have hc : excs.contains n = false :=
      Bool.eq_false_iff.mpr fun h ↦ hnot (List.contains_iff_mem.mp h)
    exact of_decide_eq_true (by simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hcell)

/-- **Table 2** ($1 \le d \le 4$, verified on $1 \le n \le 30$): $\Delta_1^{\psi_d}(1) < 0$ and
$\Delta_n^{\psi_d}(1) > 0$ for $2 \le n \le 30$. -/
theorem table2_psiSeq_d1_to_d4 {d n : ℕ} (hd : d ∈ Finset.Icc 1 4) (hn : n ∈ Finset.Icc 1 30) :
    (n = 1 → (turanPoly (psiSeq d) n).eval 1 < 0) ∧
    (2 ≤ n → 0 < (turanPoly (psiSeq d) n).eval 1) := by
  rw [Finset.mem_Icc] at hd
  have hrow :=
    List.all_eq_true.mp checkTable2_d1_to_d4 d (List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩)
  have h := table2_of_checkTable2Row hrow hn
  exact ⟨fun h1 ↦ h.1 (by simp [h1]), fun h2 ↦ h.2 (by simp; omega)⟩

/-- **Table 2** ($5 \le d \le 8$, verified on $1 \le n \le 30$): $\Delta_n^{\psi_d}(1) < 0$ for
$n \in \{1, 4\}$ and $\Delta_n^{\psi_d}(1) > 0$ for $n \in \{2, 3\} \cup [5, 30]$. -/
theorem table2_psiSeq_d5_to_d8 {d n : ℕ} (hd : d ∈ Finset.Icc 5 8) (hn : n ∈ Finset.Icc 1 30) :
    ((n = 1 ∨ n = 4) → (turanPoly (psiSeq d) n).eval 1 < 0) ∧
    (n ≠ 1 → n ≠ 4 → 0 < (turanPoly (psiSeq d) n).eval 1) := by
  rw [Finset.mem_Icc] at hd
  have hrow :=
    List.all_eq_true.mp checkTable2_d5_to_d8 d (List.mem_range'.mpr ⟨d - 5, by omega, by omega⟩)
  have h := table2_of_checkTable2Row hrow hn
  exact ⟨fun h14 ↦ h.1 (by simp [h14]), fun h1 h4 ↦ h.2 (by simp [h1, h4])⟩

/-- **Table 2** ($d = 9$, verified on $1 \le n \le 30$): $\Delta_n^{\psi_9}(1) < 0$ for
$n \in \{1, 4, 8\}$ and $\Delta_n^{\psi_9}(1) > 0$ for all other $n \in [1, 30]$. -/
theorem table2_psiSeq_d9 {n : ℕ} (hn : n ∈ Finset.Icc 1 30) :
    ((n = 1 ∨ n = 4 ∨ n = 8) → (turanPoly (psiSeq 9) n).eval 1 < 0) ∧
    (n ≠ 1 → n ≠ 4 → n ≠ 8 → 0 < (turanPoly (psiSeq 9) n).eval 1) := by
  have h := table2_of_checkTable2Row checkTable2_d9 hn
  exact ⟨fun h148 ↦ h.1 (by simp [h148]), fun h1 h4 h8 ↦ h.2 (by simp [h1, h4, h8])⟩

/-! #### Section 1 $\sigma_d$ exception checks via `weightedPartitionRevList` -/

private lemma mem_exceptionSet_sigmaSeq_iff_weightedRevList {d N n : ℕ} (hd : 1 ≤ d)
    (hn1 : 1 ≤ n) (hnN : n + 1 ≤ N) :
    n ∈ exceptionSet (sigmaSeq d) ↔
      let L := Combinatorics.weightedPartitionRevList (fun k ↦ k ^ (d - 1)) N
      L.getD (N - n) 0 ^ 2 < L.getD (N - (n - 1)) 0 * L.getD (N - (n + 1)) 0 := by
  have hspec := (Combinatorics.weightedPartitionRevList_spec (fun k ↦ k ^ (d - 1)) N).2
  have h0 := hspec (N - n) (by omega); rw [Nat.sub_sub_self (by omega)] at h0
  have hm := hspec (N - (n - 1)) (by omega); rw [Nat.sub_sub_self (by omega)] at hm
  have hp := hspec (N - (n + 1)) (by omega); rw [Nat.sub_sub_self hnN] at hp
  rw [mem_exceptionSet_iff, and_iff_right hn1, eval_turanPoly_of_one_le _ hn1,
    eval_assocPoly_sigmaSeq_at_one hd, eval_assocPoly_sigmaSeq_at_one hd,
    eval_assocPoly_sigmaSeq_at_one hd, ← h0, ← hm, ← hp, sub_lt_zero]
  exact_mod_cast Iff.rfl

private def checkSigmaRow (d N : ℕ) (excs : List ℕ) : Bool :=
  let L := Combinatorics.weightedPartitionRevList (fun k ↦ k ^ (d - 1)) (N + 1)
  (List.range' 1 N).all fun n ↦
    decide (L.getD (N + 1 - n) 0 ^ 2 <
      L.getD (N + 1 - (n - 1)) 0 * L.getD (N + 1 - (n + 1)) 0) == excs.contains n

private lemma checkSigma1 :
    checkSigmaRow 1 27 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] = true := by decide

private lemma checkSigma2 : checkSigmaRow 2 27 [1, 3, 5, 7, 9, 11] = true := by decide
private lemma checkSigma3 : checkSigmaRow 3 27 [1, 3, 5, 7] = true := by decide
private lemma checkSigma4 : checkSigmaRow 4 27 [1, 5] = true := by decide
private lemma checkSigma5 : checkSigmaRow 5 27 [1, 5] = true := by decide
private lemma checkSigma20 :
    let L := Combinatorics.weightedPartitionRevList (fun k ↦ k ^ 19) 21
    ([1, 4, 7, 8, 10, 11, 13, 14, 17, 20] : List ℕ).all (fun n ↦
      decide (L.getD (21 - n) 0 ^ 2 < L.getD (21 - (n - 1)) 0 * L.getD (21 - (n + 1)) 0)) =
      true := by decide

private lemma mem_exceptionSet_sigmaSeq_of_checkSigmaRow {d N n : ℕ} {excs : List ℕ}
    (hd : 1 ≤ d) (hchk : checkSigmaRow d N excs = true) (hn : n ∈ Finset.Icc 1 N) :
    n ∈ exceptionSet (sigmaSeq d) ↔ n ∈ excs := by
  rw [Finset.mem_Icc] at hn
  have hcell := List.all_eq_true.mp hchk n (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  rw [mem_exceptionSet_sigmaSeq_iff_weightedRevList (N := N + 1) hd hn.1 (by omega),
    iff_of_decide_eq (beq_iff_eq.mp hcell), List.contains_iff_mem]

/-- Exact exception set $E^{\sigma_1} \cap [1, 27] = \{1, 3, 5, \dots, 25\}$. -/
theorem exceptionSet_sigmaSeq_one_inter_Icc {n : ℕ} (hn : n ∈ Finset.Icc 1 27) :
    n ∈ exceptionSet (sigmaSeq 1) ↔
      n ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25} : Finset ℕ) := by
  rw [mem_exceptionSet_sigmaSeq_of_checkSigmaRow le_rfl checkSigma1 hn]; simp

/-- Exact exception set $E^{\sigma_2} \cap [1, 27] = \{1, 3, 5, 7, 9, 11\}$. -/
theorem exceptionSet_sigmaSeq_two_inter_Icc {n : ℕ} (hn : n ∈ Finset.Icc 1 27) :
    n ∈ exceptionSet (sigmaSeq 2) ↔ n ∈ ({1, 3, 5, 7, 9, 11} : Finset ℕ) := by
  rw [mem_exceptionSet_sigmaSeq_of_checkSigmaRow (by decide) checkSigma2 hn]; simp

/-- Exact exception set $E^{\sigma_3} \cap [1, 27] = \{1, 3, 5, 7\}$. -/
theorem exceptionSet_sigmaSeq_three_inter_Icc {n : ℕ} (hn : n ∈ Finset.Icc 1 27) :
    n ∈ exceptionSet (sigmaSeq 3) ↔ n ∈ ({1, 3, 5, 7} : Finset ℕ) := by
  rw [mem_exceptionSet_sigmaSeq_of_checkSigmaRow (by decide) checkSigma3 hn]; simp

/-- Exact exception set $E^{\sigma_4} \cap [1, 27] = E^{\sigma_5} \cap [1, 27] = \{1, 5\}$. -/
theorem exceptionSet_sigmaSeq_four_five_inter_Icc {d n : ℕ} (hd : d = 4 ∨ d = 5)
    (hn : n ∈ Finset.Icc 1 27) :
    n ∈ exceptionSet (sigmaSeq d) ↔ n ∈ ({1, 5} : Finset ℕ) := by
  rcases hd with rfl | rfl
  · rw [mem_exceptionSet_sigmaSeq_of_checkSigmaRow (by decide) checkSigma4 hn]; simp
  · rw [mem_exceptionSet_sigmaSeq_of_checkSigmaRow (by decide) checkSigma5 hn]; simp

/-- Section 1 observation: $E^{\sigma_{20}}$ contains at least $10$ elements
(explicitly $\{1, 4, 7, 8, 10, 11, 13, 14, 17, 20\}$). -/
theorem exists_ten_exceptions_sigmaSeq_twenty :
    ∃ S : Finset ℕ, S.card = 10 ∧ ∀ n ∈ S, n ∈ exceptionSet (sigmaSeq 20) := by
  refine ⟨{1, 4, 7, 8, 10, 11, 13, 14, 17, 20}, by decide, fun n hn ↦ ?_⟩
  have hmem : n ∈ ([1, 4, 7, 8, 10, 11, 13, 14, 17, 20] : List ℕ) := by simpa using hn
  have h1 : 1 ≤ n ∧ n + 1 ≤ 21 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
  rw [mem_exceptionSet_sigmaSeq_iff_weightedRevList (N := 21) (by decide) h1.1 h1.2]
  exact of_decide_eq_true (List.all_eq_true.mp checkSigma20 n hmem)

/-! ### 4. Table 3 polynomial checks and $d = 5$ two simple positive zeros (Remark (b)) -/

private def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], q => q | p, [] => p | a :: p', b :: q' => (a + b) :: polyAddZ p' q'
private def polySubZ : List ℤ → List ℤ → List ℤ
  | [], q => q.map (-·) | p, [] => p | a :: p', b :: q' => (a - b) :: polySubZ p' q'
private def polyScaleZ (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)
private def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: p', q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ p' q)
private def evalListZ : List ℤ → ℝ → ℝ
  | [], _ => 0 | a :: p', x => (a : ℝ) + x * evalListZ p' x

private lemma evalListZ_polyAddZ (p q : List ℤ) (x : ℝ) :
    evalListZ (polyAddZ p q) x = evalListZ p x + evalListZ q x := by
  induction p generalizing q with
  | nil => simp [polyAddZ, evalListZ]
  | cons _ _ ih => cases q <;> simp [polyAddZ, evalListZ, ih]; ring

private lemma evalListZ_polySubZ (p q : List ℤ) (x : ℝ) :
    evalListZ (polySubZ p q) x = evalListZ p x - evalListZ q x := by
  induction p generalizing q with
  | nil =>
    simp only [polySubZ, evalListZ, zero_sub]
    induction q with | nil => simp [evalListZ] | cons _ _ ihq => simp [evalListZ, ihq]; ring
  | cons _ _ ih => cases q <;> simp [polySubZ, evalListZ, ih]; ring

private lemma evalListZ_polyScaleZ (c : ℤ) (p : List ℤ) (x : ℝ) :
    evalListZ (polyScaleZ c p) x = (c : ℝ) * evalListZ p x := by
  induction p with
  | nil => simp [polyScaleZ, evalListZ]
  | cons _ _ ih =>
    simp only [polyScaleZ, List.map_cons, evalListZ, Int.cast_mul] at ih ⊢; rw [ih]; ring

private lemma evalListZ_polyMulZ (p q : List ℤ) (x : ℝ) :
    evalListZ (polyMulZ p q) x = evalListZ p x * evalListZ q x := by
  induction p with
  | nil => simp [polyMulZ, evalListZ]
  | cons _ _ ih => simp [polyMulZ, evalListZ_polyAddZ, evalListZ_polyScaleZ, evalListZ, ih]; ring

private def factPolyDotZ (g : ℕ → ℕ) : ℕ → ℕ → ℕ → List (List ℤ) → List ℤ
  | _, _, _, [] => []
  | k, mult, rem, p :: rest =>
    polyAddZ (polyScaleZ ((g k * mult : ℕ) : ℤ) p)
      (factPolyDotZ g (k + 1) (mult * rem) (rem - 1) rest)
private def factPolyRevListZ (g : ℕ → ℕ) : ℕ → List (List ℤ)
  | 0 => [[1]]
  | n + 1 => let L := factPolyRevListZ g n; (0 :: factPolyDotZ g 1 1 n L) :: L

private lemma evalListZ_factPolyDotZ (g : ℕ → ℕ) (L : List (List ℤ)) (k mult rem : ℕ) (x : ℝ)
    (hrem : L.length = rem + 1) (hmult : mult * rem.factorial = (rem + k - 1).factorial)
    (hk1 : 1 ≤ k) :
    evalListZ (factPolyDotZ g k mult rem L) x = ((rem + k - 1).factorial : ℝ) *
      ∑ i ∈ Finset.range L.length,
        (g (k + i) : ℝ) * (evalListZ (L.getD i []) x / ((rem - i).factorial : ℝ)) :=
  factDot_eq_aux g (evalListZ · x) [] (fun k m r L ↦ evalListZ (factPolyDotZ g k m r L) x)
    (fun _ _ _ ↦ by simp [factPolyDotZ, evalListZ])
    (fun _ _ _ _ _ ↦ by simp [factPolyDotZ, evalListZ_polyAddZ, evalListZ_polyScaleZ])
    L k mult rem hrem hmult hk1

private lemma factPolyRevListZ_spec (g : ℕ → ℕ) (N : ℕ) :
    (factPolyRevListZ g N).length = N + 1 ∧ ∀ i ≤ N, ∀ x : ℝ,
      evalListZ ((factPolyRevListZ g N).getD i []) x =
        ((N - i).factorial : ℝ) * (assocPoly (fun k ↦ (g k : ℝ)) (N - i)).eval x := by
  induction N with
  | zero => exact ⟨rfl, fun i hi x ↦ by obtain rfl : i = 0 := by omega
                                        simp [factPolyRevListZ, evalListZ]⟩
  | succ n ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by simp [factPolyRevListZ, hlen], fun i hi x ↦ ?_⟩
    cases i with
    | zero =>
      simp only [Nat.sub_zero, factPolyRevListZ, List.getD_cons_zero, evalListZ, Int.cast_zero,
        zero_add]
      have hdot := evalListZ_factPolyDotZ g (factPolyRevListZ g n) 1 1 n x hlen (by simp) le_rfl
      simp only [Nat.add_sub_cancel, hlen] at hdot
      rw [hdot, eval_assocPoly_succ,
        sum_range_shift_assocPoly g n x _ (fun j hj ↦ hget j hj x), Nat.factorial_succ]
      push_cast; field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
    | succ j =>
      simp only [factPolyRevListZ, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact hget j (by omega) x

private def factTuranPolyListZ (g : ℕ → ℕ) (n : ℕ) : List ℤ :=
  let L := factPolyRevListZ g (n + 1)
  polySubZ (polyScaleZ ((n + 1 : ℕ) : ℤ) (polyMulZ (L.getD 1 []) (L.getD 1 [])))
    (polyScaleZ (n : ℤ) (polyMulZ (L.getD 2 []) (L.getD 0 [])))

private lemma evalListZ_factTuranPolyListZ (g : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    evalListZ (factTuranPolyListZ g n) x = ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
      (turanPoly (fun k ↦ (g k : ℝ)) n).eval x := by
  have hspec := (factPolyRevListZ_spec g (n + 1)).2
  have h0 := hspec 1 (by omega) x; rw [show n + 1 - 1 = n by omega] at h0
  have hm := hspec 2 (by omega) x; rw [show n + 1 - 2 = n - 1 by omega] at hm
  have hp := hspec 0 (by omega) x; rw [Nat.sub_zero] at hp
  rw [factTuranPolyListZ, evalListZ_polySubZ, evalListZ_polyScaleZ, evalListZ_polyScaleZ,
    evalListZ_polyMulZ, evalListZ_polyMulZ, h0, hm, hp, eval_turanPoly_of_one_le _ hn,
    factorial_turan_mul_eq hn]
  push_cast; ring

/-- Pure-integer greedy quadratic SoS verifier (structural on fuel for kernel `decide`). -/
private def checkGreedySoSZ : ℕ → ℤ → List ℤ → Bool
  | _, rem, [] => decide (0 ≤ rem)
  | _, _, [_] => false
  | 0, _, _ :: _ :: _ => false
  | fuel + 1, rem, b :: c :: rest =>
    if rem < 0 then false
    else if rem == 0 then if b == 0 then checkGreedySoSZ fuel c rest else false
    else
      let rem' := 4 * rem * c - b * b
      if rem' < 0 then false else checkGreedySoSZ fuel rem' (polyScaleZ (4 * rem) rest)

private lemma evalListZ_nonneg_of_checkGreedySoSZ (fuel : ℕ) (rem : ℤ) (p : List ℤ)
    (h : checkGreedySoSZ fuel rem p = true) (x : ℝ) :
    0 ≤ (rem : ℝ) + x * evalListZ p x := by
  induction fuel generalizing rem p with
  | zero =>
    match p with
    | [] => simp only [checkGreedySoSZ, decide_eq_true_eq] at h
            simp only [evalListZ, mul_zero, add_zero]; exact_mod_cast h
    | [_] | _ :: _ :: _ => simp [checkGreedySoSZ] at h
  | succ fuel ih =>
    match p with
    | [] => simp only [checkGreedySoSZ, decide_eq_true_eq] at h
            simp only [evalListZ, mul_zero, add_zero]; exact_mod_cast h
    | [_] => simp [checkGreedySoSZ] at h
    | b :: c :: rest =>
      simp only [checkGreedySoSZ] at h
      by_cases hneg : rem < 0; · simp [hneg] at h
      simp only [hneg, ↓reduceIte] at h
      by_cases hz : rem = 0
      · subst hz; simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases hb : b = 0; swap; · simp [hb] at h
        subst hb; simp only [beq_self_eq_true, ↓reduceIte] at h
        have hih := ih c rest h
        simp only [evalListZ, Int.cast_zero, zero_add]
        rw [show x * (x * ((c : ℝ) + x * evalListZ rest x)) =
          x ^ 2 * ((c : ℝ) + x * evalListZ rest x) by ring]
        exact mul_nonneg (sq_nonneg x) hih
      · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : 4 * rem * c - b * b < 0; · simp [hlt] at h
        simp only [hlt, ↓reduceIte] at h
        have hih := ih (4 * rem * c - b * b) (polyScaleZ (4 * rem) rest) h
        rw [evalListZ_polyScaleZ] at hih
        have hrem_pos : (0 : ℝ) < (rem : ℝ) := by
          exact_mod_cast lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hz)
        simp only [evalListZ]
        have h4 : 4 * (rem : ℝ) *
            ((rem : ℝ) + x * ((b : ℝ) + x * ((c : ℝ) + x * evalListZ rest x))) =
            (2 * (rem : ℝ) + (b : ℝ) * x) ^ 2 + x ^ 2 *
              (((4 * rem * c - b * b : ℤ) : ℝ) +
                x * (((4 * rem : ℤ) : ℝ) * evalListZ rest x)) := by
          push_cast; ring
        have hrhs : 0 ≤ (2 * (rem : ℝ) + (b : ℝ) * x) ^ 2 + x ^ 2 *
            (((4 * rem * c - b * b : ℤ) : ℝ) +
              x * (((4 * rem : ℤ) : ℝ) * evalListZ rest x)) :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg x) hih)
        nlinarith

private def checkPolySoSZ : List ℤ → Bool
  | [] => true | a :: rest => checkGreedySoSZ rest.length a rest

private lemma checkTable3_allReal :
    ([(2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)] : List (ℕ × ℕ)).all
      (fun dn ↦ checkPolySoSZ (factTuranPolyListZ (· ^ dn.1) dn.2)) = true := by decide

/-- **Table 3** (all real `x : ℝ`, finite verified cases): $\Delta_n^{\psi_d}(x) \ge 0$ for all
$x \in \mathbb{R}$ when $(d, n) \in \{(2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)\}$. -/
theorem table3_psiSeq_nonneg_all_real {d n : ℕ}
    (hdn : (d = 2 ∧ (n = 2 ∨ n = 3)) ∨ (d = 3 ∧ (n = 2 ∨ n = 3 ∨ n = 4)) ∨
      (d = 4 ∧ (n = 2 ∨ n = 3))) (x : ℝ) :
    0 ≤ (turanPoly (psiSeq d) n).eval x := by
  have hmem : (d, n) ∈
      ([(2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)] : List (ℕ × ℕ)) := by
    rcases hdn with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
  have hchk := List.all_eq_true.mp checkTable3_allReal (d, n) hmem
  have hn : 1 ≤ n := by
    rcases hdn with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
  have hpsi : psiSeq d = fun k ↦ ((k ^ d : ℕ) : ℝ) := by ext k; simp
  have hnn : 0 ≤ evalListZ (factTuranPolyListZ (· ^ d) n) x := by
    cases hp : factTuranPolyListZ (· ^ d) n with
    | nil => simp [evalListZ]
    | cons a rest =>
      rw [hp] at hchk; exact evalListZ_nonneg_of_checkGreedySoSZ rest.length a rest hchk x
  rw [evalListZ_factTuranPolyListZ (· ^ d) hn x, ← hpsi] at hnn
  exact nonneg_of_mul_nonneg_right hnn
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))))

private def checkPolyNonnegZ : List ℤ → Bool
  | a :: b :: c2 :: c3 :: c4 :: rest =>
    (a == 0) && (b == 0) && decide (0 < c2) && decide (c3 * c3 ≤ 4 * c2 * c4) &&
      rest.all (fun c ↦ decide (0 ≤ c))
  | _ => false

private lemma evalListZ_nonneg_of_all_nonneg (p : List ℤ)
    (hp : p.all (fun c ↦ decide (0 ≤ c)) = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalListZ p x := by
  induction p with
  | nil => simp [evalListZ]
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact add_nonneg (by exact_mod_cast hp.1) (mul_nonneg hx (ih hp.2))

private lemma evalListZ_nonneg_of_checkPolyNonnegZ (p : List ℤ)
    (h : checkPolyNonnegZ p = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalListZ p x := by
  match p with
  | a :: b :: c2 :: c3 :: c4 :: rest =>
    simp only [checkPolyNonnegZ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hc2⟩, hdisc⟩, hrest⟩ := h
    have hc2R : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast hc2
    have hdiscR : (c3 : ℝ) * (c3 : ℝ) ≤ 4 * (c2 : ℝ) * (c4 : ℝ) := by exact_mod_cast hdisc
    have hquad : 0 ≤ (c2 : ℝ) + (c3 : ℝ) * x + (c4 : ℝ) * x ^ 2 := by
      have := add_nonneg (sq_nonneg (2 * (c2 : ℝ) + (c3 : ℝ) * x))
        (mul_nonneg (by linarith : 0 ≤ 4 * (c2 : ℝ) * (c4 : ℝ) - (c3 : ℝ) * (c3 : ℝ))
          (sq_nonneg x))
      nlinarith
    have htail := evalListZ_nonneg_of_all_nonneg rest hrest hx
    simp only [evalListZ, Int.cast_zero, zero_add]
    rw [show x * (x * ((c2 : ℝ) + x * ((c3 : ℝ) + x * ((c4 : ℝ) + x * evalListZ rest x)))) =
      x ^ 2 * ((c2 : ℝ) + (c3 : ℝ) * x + (c4 : ℝ) * x ^ 2) + x ^ 5 * evalListZ rest x by ring]
    exact add_nonneg (mul_nonneg (sq_nonneg x) hquad) (mul_nonneg (pow_nonneg hx 5) htail)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [checkPolyNonnegZ] at h

private lemma checkTable3_nonneg :
    ([2, 3, 4] : List ℕ).all (fun d ↦
      (List.range' 2 7).all (fun n ↦ checkPolyNonnegZ (factTuranPolyListZ (· ^ d) n))) =
      true := by decide

/-- **Table 3** ($x \ge 0$, $d \in \{2, 3, 4\}$, $2 \le n \le 8$): $\Delta_n^{\psi_d}(x) \ge 0$
for all $x \ge 0$. -/
theorem table3_psiSeq_nonneg_nonneg {d n : ℕ} (hd : d ∈ Finset.Icc 2 4)
    (hn : n ∈ Finset.Icc 2 8) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (turanPoly (psiSeq d) n).eval x := by
  rw [Finset.mem_Icc] at hd hn
  have hrow := List.all_eq_true.mp checkTable3_nonneg d (by simp; omega)
  have hcell := List.all_eq_true.mp hrow n (List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩)
  have hpsi : psiSeq d = fun k ↦ ((k ^ d : ℕ) : ℝ) := by ext k; simp
  have hnn := evalListZ_nonneg_of_checkPolyNonnegZ _ hcell hx
  rw [evalListZ_factTuranPolyListZ (· ^ d) (by omega) x, ← hpsi] at hnn
  exact nonneg_of_mul_nonneg_right hnn
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))))

/-! #### Remark (b) and $d = 5$: two simple positive real zeros for $n = 3$ and $n = 4$ -/

private lemma two_simple_pos_roots_of_scaled_poly {T P : ℝ[X]} {c a b : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a < b)
    (heq : ∀ x : ℝ, c * T.eval x = x ^ 2 * P.eval x)
    (hP'' : ∀ x : ℝ, 0 ≤ x → 0 < (Polynomial.derivative (Polynomial.derivative P)).eval x)
    (h0 : 0 < P.eval 0) (hPa : P.eval a < 0) (hPb : 0 < P.eval b) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ α₁ < a ∧ a < α₂ ∧ α₂ < b ∧
      T.eval α₁ = 0 ∧ T.eval α₂ = 0 ∧
      (Polynomial.derivative T).eval α₁ < 0 ∧ 0 < (Polynomial.derivative T).eval α₂ ∧
      ∀ x : ℝ, 0 < x → T.eval x = 0 → x = α₁ ∨ x = α₂ := by
  have hcont : ∀ Q : ℝ[X], Continuous (fun x ↦ Q.eval x) := fun Q ↦
    continuous_iff_continuousAt.mpr fun x ↦ (Q.hasDerivAt x).continuousAt
  have hQ_cont := hcont P
  have hQ'_mono : StrictMonoOn (fun x ↦ (Polynomial.derivative P).eval x) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (hcont (Polynomial.derivative P)).continuousOn
      fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [((Polynomial.derivative P).hasDerivAt x).deriv]; exact hP'' x hx.le
  obtain ⟨α₁, hα₁, hα₁_z⟩ : ∃ α₁ ∈ Set.Ioo 0 a, P.eval α₁ = 0 :=
    intermediate_value_Ioo' ha.le hQ_cont.continuousOn ⟨hPa, h0⟩
  obtain ⟨α₂, hα₂, hα₂_z⟩ : ∃ α₂ ∈ Set.Ioo a b, P.eval α₂ = 0 :=
    intermediate_value_Ioo hab.le hQ_cont.continuousOn ⟨hPa, hPb⟩
  have huniqP : ∀ x : ℝ, 0 < x → P.eval x = 0 → x = α₁ ∨ x = α₂ := by
    intro x hx hPx; by_contra hne; push Not at hne
    have hlt_three : ∃ r₁ r₂ r₃ : ℝ,
        0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ P.eval r₁ = 0 ∧ P.eval r₂ = 0 ∧ P.eval r₃ = 0 := by
      rcases lt_or_gt_of_ne hne.1 with hx1 | hx1
      · exact ⟨x, α₁, α₂, hx, hx1, hα₁.2.trans hα₂.1, hPx, hα₁_z, hα₂_z⟩
      · rcases lt_or_gt_of_ne hne.2 with hx2 | hx2
        · exact ⟨α₁, x, α₂, hα₁.1, hx1, hx2, hα₁_z, hPx, hα₂_z⟩
        · exact ⟨α₁, α₂, x, hα₁.1, hα₁.2.trans hα₂.1, hx2, hα₁_z, hα₂_z, hPx⟩
    obtain ⟨r₁, r₂, r₃, hr1, hr12, hr23, h1, h2, h3⟩ := hlt_three
    obtain ⟨c₁, hc₁, h'₁⟩ := exists_hasDerivAt_eq_zero hr12 hQ_cont.continuousOn
      (h1.trans h2.symm) fun y _ ↦ P.hasDerivAt y
    obtain ⟨c₂, hc₂, h'₂⟩ := exists_hasDerivAt_eq_zero hr23 hQ_cont.continuousOn
      (h2.trans h3.symm) fun y _ ↦ P.hasDerivAt y
    have hlt := hQ'_mono (hr1.trans hc₁.1).le (hr1.trans (hr12.trans hc₂.1)).le (hc₁.2.trans hc₂.1)
    linarith
  obtain ⟨m, hm, h'm⟩ := exists_hasDerivAt_eq_zero (hα₁.2.trans hα₂.1)
    hQ_cont.continuousOn (hα₁_z.trans hα₂_z.symm) fun y _ ↦ P.hasDerivAt y
  have hderiv : ∀ r : ℝ, P.eval r = 0 →
      c * (Polynomial.derivative T).eval r = r ^ 2 * (Polynomial.derivative P).eval r := by
    intro r hPr
    have hT := (T.hasDerivAt r).const_mul c
    have hR := (by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r).mul
      (P.hasDerivAt r)
    rw [show (fun x ↦ c * T.eval x) = fun x ↦ x ^ 2 * P.eval x from funext heq] at hT
    rw [hT.unique hR, hPr, mul_zero, zero_add]
  have hQ'1 : (Polynomial.derivative P).eval α₁ < 0 := by
    linarith [hQ'_mono hα₁.1.le (hα₁.1.trans hm.1).le hm.1]
  have hQ'2 : 0 < (Polynomial.derivative P).eval α₂ := by
    linarith [hQ'_mono (hα₁.1.trans hm.1).le (ha.trans hα₂.1).le hm.2]
  have hTz : ∀ r : ℝ, P.eval r = 0 → T.eval r = 0 := fun r hr ↦ by
    have h := heq r; rw [hr, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left hc.ne'
  refine ⟨α₁, α₂, hα₁.1, hα₁.2, hα₂.1, hα₂.2, hTz α₁ hα₁_z, hTz α₂ hα₂_z,
    by have := hderiv α₁ hα₁_z; have := mul_neg_of_pos_of_neg (sq_pos_of_pos hα₁.1) hQ'1; nlinarith,
    by have := hderiv α₂ hα₂_z; have := mul_pos (sq_pos_of_pos (ha.trans hα₂.1)) hQ'2; nlinarith,
    fun x hx hTx ↦ by
      have h := heq x; rw [hTx, mul_zero] at h
      exact huniqP x hx ((mul_eq_zero.mp h.symm).resolve_left (sq_pos_of_pos hx).ne')⟩

private lemma factTuranPolyListZ_psi5_three :
    factTuranPolyListZ (· ^ 5) 3 = [0, 0, 354960, -126720, 7272, 96, 1] := by decide
private lemma factTuranPolyListZ_psi5_four :
    factTuranPolyListZ (· ^ 5) 4 =
      [0, 0, 42943680, -82667520, 26473920, 560640, 28776, 256, 1] := by decide

private lemma eval_turanPoly_psiSeq_five_three (x : ℝ) :
    144 * (turanPoly (psiSeq 5) 3).eval x =
      x ^ 2 * (354960 - 126720 * x + 7272 * x ^ 2 + 96 * x ^ 3 + x ^ 4) := by
  have h := evalListZ_factTuranPolyListZ (· ^ 5) (n := 3) (by decide) x
  rw [factTuranPolyListZ_psi5_three, show (fun k ↦ ((k ^ 5 : ℕ) : ℝ)) = psiSeq 5 by ext k; simp,
    show ((3 : ℕ).factorial : ℝ) * ((3 + 1 : ℕ).factorial : ℝ) = 144 by norm_num] at h
  rw [← h]; simp only [evalListZ]; norm_num; ring

private lemma eval_turanPoly_psiSeq_five_four (x : ℝ) :
    2880 * (turanPoly (psiSeq 5) 4).eval x =
      x ^ 2 * (42943680 - 82667520 * x + 26473920 * x ^ 2 + 560640 * x ^ 3 +
        28776 * x ^ 4 + 256 * x ^ 5 + x ^ 6) := by
  have h := evalListZ_factTuranPolyListZ (· ^ 5) (n := 4) (by decide) x
  rw [factTuranPolyListZ_psi5_four, show (fun k ↦ ((k ^ 5 : ℕ) : ℝ)) = psiSeq 5 by ext k; simp,
    show ((4 : ℕ).factorial : ℝ) * ((4 + 1 : ℕ).factorial : ℝ) = 2880 by norm_num] at h
  rw [← h]; simp only [evalListZ]; norm_num; ring

/-- **Section 2 ($d = 5, n = 3$, Figure 2)**: $\Delta_3^{\psi_5}(x)$ has exactly two simple
positive real zeros $1 < \alpha_1 < \alpha_2$, hence $\Delta_3^{\psi_5}(1) > 0$. -/
theorem turanPoly_psiSeq_five_three_two_simple_pos_roots :
    ∃ α₁ α₂ : ℝ, 1 < α₁ ∧ α₁ < α₂ ∧
      (turanPoly (psiSeq 5) 3).eval α₁ = 0 ∧
      (turanPoly (psiSeq 5) 3).eval α₂ = 0 ∧
      (Polynomial.derivative (turanPoly (psiSeq 5) 3)).eval α₁ < 0 ∧
      0 < (Polynomial.derivative (turanPoly (psiSeq 5) 3)).eval α₂ ∧
      (∀ x : ℝ, 0 < x → (turanPoly (psiSeq 5) 3).eval x = 0 → x = α₁ ∨ x = α₂) ∧
      0 < (turanPoly (psiSeq 5) 3).eval 1 := by
  let P : ℝ[X] := C 354960 - C 126720 * X + C 7272 * X ^ 2 + C 96 * X ^ 3 + X ^ 4
  have hP : ∀ x : ℝ, P.eval x =
      354960 - 126720 * x + 7272 * x ^ 2 + 96 * x ^ 3 + x ^ 4 := fun x ↦ by simp [P]
  have hP'' : ∀ x : ℝ, (Polynomial.derivative (Polynomial.derivative P)).eval x =
      14544 + 576 * x + 12 * x ^ 2 := fun x ↦ by
    simp [P, derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  obtain ⟨α₁, α₂, hα1_pos, hα1_lt, hα2_gt, _, hT1, hT2, hD1, hD2, huniq⟩ :=
    two_simple_pos_roots_of_scaled_poly (T := turanPoly (psiSeq 5) 3) (P := P)
      (c := 144) (a := 5) (b := 12) (by norm_num) (by norm_num) (by norm_num)
      (fun x ↦ by rw [hP]; exact eval_turanPoly_psiSeq_five_three x)
      (fun x hx ↦ by rw [hP'']; positivity)
      (by rw [hP]; norm_num) (by rw [hP]; norm_num) (by rw [hP]; norm_num)
  have h1_lt : 1 < α₁ := by
    by_contra hle; push Not at hle
    have h0 := eval_turanPoly_psiSeq_five_three α₁; rw [hT1, mul_zero] at h0
    have hP0 := (mul_eq_zero.mp h0.symm).resolve_left (sq_pos_of_pos hα1_pos).ne'
    have : 0 ≤ 7272 * α₁ ^ 2 + 96 * α₁ ^ 3 + α₁ ^ 4 := by positivity
    linarith
  exact ⟨α₁, α₂, h1_lt, hα1_lt.trans hα2_gt, hT1, hT2, hD1, hD2, huniq,
    by have := eval_turanPoly_psiSeq_five_three 1; linarith⟩

/-- **Remark (b) & Section 2 ($d = 5, n = 4$, Figure 2)**: $\Delta_4^{\psi_5}(x)$ has exactly two
simple positive real zeros $0 < \alpha_1 < 1 < \alpha_2 < 4$, hence $\Delta_4^{\psi_5}(1) < 0$
and $\Delta_4^{\psi_5}$ changes sign on $(0, \infty)$. -/
theorem turanPoly_psiSeq_five_four_two_simple_pos_roots :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ α₁ < 1 ∧ 1 < α₂ ∧
      (turanPoly (psiSeq 5) 4).eval α₁ = 0 ∧
      (turanPoly (psiSeq 5) 4).eval α₂ = 0 ∧
      (Polynomial.derivative (turanPoly (psiSeq 5) 4)).eval α₁ < 0 ∧
      0 < (Polynomial.derivative (turanPoly (psiSeq 5) 4)).eval α₂ ∧
      (∀ x : ℝ, 0 < x → (turanPoly (psiSeq 5) 4).eval x = 0 → x = α₁ ∨ x = α₂) ∧
      (turanPoly (psiSeq 5) 4).eval 1 < 0 ∧
      0 < (turanPoly (psiSeq 5) 4).eval 4 := by
  let P : ℝ[X] := C 42943680 - C 82667520 * X + C 26473920 * X ^ 2 + C 560640 * X ^ 3 +
    C 28776 * X ^ 4 + C 256 * X ^ 5 + X ^ 6
  have hP : ∀ x : ℝ, P.eval x =
      42943680 - 82667520 * x + 26473920 * x ^ 2 + 560640 * x ^ 3 +
        28776 * x ^ 4 + 256 * x ^ 5 + x ^ 6 := fun x ↦ by simp [P]
  have hP'' : ∀ x : ℝ, (Polynomial.derivative (Polynomial.derivative P)).eval x =
      52947840 + 3363840 * x + 345312 * x ^ 2 + 5120 * x ^ 3 + 30 * x ^ 4 := fun x ↦ by
    simp [P, derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  obtain ⟨α₁, α₂, hα1_pos, hα1_lt, hα2_gt, _, hT1, hT2, hD1, hD2, huniq⟩ :=
    two_simple_pos_roots_of_scaled_poly (T := turanPoly (psiSeq 5) 4) (P := P)
      (c := 2880) (a := 1) (b := 4) (by norm_num) (by norm_num) (by norm_num)
      (fun x ↦ by rw [hP]; exact eval_turanPoly_psiSeq_five_four x)
      (fun x hx ↦ by rw [hP'']; positivity)
      (by rw [hP]; norm_num) (by rw [hP]; norm_num) (by rw [hP]; norm_num)
  exact ⟨α₁, α₂, hα1_pos, hα1_lt, hα2_gt, hT1, hT2, hD1, hD2, huniq,
    by have := eval_turanPoly_psiSeq_five_four 1; linarith,
    by have := eval_turanPoly_psiSeq_five_four 4; linarith⟩

/-- **Section 2 ($d = 5$, $5 \le n \le 30$)**: $\Delta_n^{\psi_5}(1) > 0$ for $5 \le n \le 30$. -/
theorem eval_turanPoly_psiSeq_five_at_one_pos {n : ℕ} (hn : n ∈ Finset.Icc 5 30) :
    0 < (turanPoly (psiSeq 5) n).eval 1 := by
  rw [Finset.mem_Icc] at hn
  exact (table2_psiSeq_d5_to_d8 (d := 5) (by decide) (Finset.mem_Icc.mpr ⟨by omega, hn.2⟩)).2
    (by omega) (by omega)

end Papers.arxiv_2207_09409
