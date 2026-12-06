module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05431.OrliczLuxemburg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trigonometric and Walsh Dirichlet Polynomials in Orlicz Spaces

Formalization of the Dirichlet polynomial norm asymptotics from Section 3 of `arXiv:2212.05431`
(*Trigonometric subsystems*, Eq. (3.7)):

1. **Dirichlet polynomials (Eq. (3.7))**: `trigDirichletPoly n` (`D_{2^n}^T`) and
   `walshDirichletPoly n` (`D_{2^n}^W`), Walsh–Rademacher product decomposition
   `walshDirichletPoly_eq_prod_sub_one_add`, and exact `L^2(0, 1)` Luxemburg norms
   (`luxemburgNormUnit_rpow_two_walshDirichletPoly`,
   `luxemburgNormUnit_rpow_two_trigDirichletPoly`).
2. **Integral condition at `0` vs. `∞` and general divergence criterion**:
   `not_integrableOn_inv_Ioi_zero_of_isPaperYoungFunction` (showing `\int_0^\infty dt / \Phi(t)`
   diverges at `0` for every strictly positive Young function),
   `counterexample_dirichlet_integral_condition` (showing `\Phi(t) = t^2` has bounded ratio
   `1 / \sqrt{2}` despite divergence at `0`),
   `tendsto_dirichlet_luxemburgNormUnit_ratio_xlogx` (explicit divergence for
   `\Phi(t) = t \log(1 + t)`), and the general divergence theorems
   `not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi` and
   `not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi_one` for every Young
   function with `\int_T^\infty dt / \Phi(t) = \infty` (`0 < \Phi(T)`).

## Main declarations

* `Papers.arxiv_2212_05431.trigDirichletPoly`, `Papers.arxiv_2212_05431.walshDirichletPoly`,
  `Papers.arxiv_2212_05431.one_add_sum_walshFun_Icc`,
  `Papers.arxiv_2212_05431.walshDirichletPoly_eq_prod_sub_one_add`.
* `Papers.arxiv_2212_05431.luxemburgNormUnit_rpow_two_walshDirichletPoly`,
  `Papers.arxiv_2212_05431.luxemburgNormUnit_rpow_two_trigDirichletPoly`.
* `Papers.arxiv_2212_05431.counterexample_dirichlet_integral_condition`,
  `Papers.arxiv_2212_05431.not_integrableOn_inv_Ioi_zero_of_isPaperYoungFunction`,
  `Papers.arxiv_2212_05431.tendsto_dirichlet_luxemburgNormUnit_ratio_xlogx`,
  `Papers.arxiv_2212_05431.not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi`,
  `Papers.arxiv_2212_05431.not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi_one`.

## Source correspondence

- Specification file: `main.tex`.
- Section 3 (Eq. (3.7)): `trigDirichletPoly`, `walshDirichletPoly`,
  `counterexample_dirichlet_integral_condition`,
  `not_integrableOn_inv_Ioi_zero_of_isPaperYoungFunction`,
  `tendsto_dirichlet_luxemburgNormUnit_ratio_xlogx`,
  `not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi`,
  `not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi_one`.

## Formalization notes

* Around Eq. (3.7) of `main.tex`, the condition
  `\int_0^\infty dt / \Phi(t) = \infty` holds automatically at `0` for every strictly positive
  Young function (`not_integrableOn_inv_Ioi_zero_of_isPaperYoungFunction`), including
  `\Phi(t) = t^2` where the norm ratio is identically `1 / \sqrt{2}`
  (`counterexample_dirichlet_integral_condition`). Imposing divergence at infinity,
  `\int_T^\infty dt / \Phi(t) = \infty` with `0 < \Phi(T)` (in particular `T = 1` with
  `0 < \Phi(1)`), yields unboundedness of the ratio `\|D_{2^n}^T\|_\Phi / \|D_{2^n}^W\|_\Phi`
  for every `IsPaperYoungFunction`
  (`not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi`), while full convergence
  to `∞` holds for regular Young functions such as `t log(1 + t)`
  (`tendsto_dirichlet_luxemburgNormUnit_ratio_xlogx`) but can fail for oscillating Young
  functions (`Section3Counterexamples.lean`, `counterexample_dirichlet_tendsto_atTop`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2212_05431

section DirichletPolynomials

/-- The trigonometric Dirichlet polynomial `D_{2^n}^T(x) = ∑_{k=1}^{2^n} cos(2π k x)`. -/
@[expose] noncomputable def trigDirichletPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), Real.cos (2 * Real.pi * (k : ℝ) * x)

/-- Definitional unfolding of `trigDirichletPoly`. -/
theorem trigDirichletPoly_def (n : ℕ) (x : ℝ) :
    trigDirichletPoly n x =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), Real.cos (2 * Real.pi * (k : ℝ) * x) :=
  rfl

/-- The Walsh Dirichlet polynomial `D_{2^n}^W(x) = ∑_{k=1}^{2^n} w_k(x)`. -/
@[expose] noncomputable def walshDirichletPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), MeasureTheory.walshFun k x

/-- Definitional unfolding of `walshDirichletPoly`. -/
theorem walshDirichletPoly_def (n : ℕ) (x : ℝ) :
    walshDirichletPoly n x = ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), MeasureTheory.walshFun k x :=
  rfl

private theorem sum_prod_binary_real (m : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 ^ m), ∏ i ∈ Finset.range m, a i ^ ((k / 2 ^ i) % 2) =
      ∏ i ∈ Finset.range m, (1 + a i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, Finset.prod_range_succ, ← ih, mul_add,
      mul_one, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_range_succ, Nat.div_eq_of_lt (Finset.mem_range.mp hk), Nat.zero_mod,
        pow_zero, mul_one]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Finset.prod_range_succ, Nat.add_div_left _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hk,
        Nat.one_mod, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hpow : 2 ^ m = 2 ^ i * (2 ^ (m - 1 - i) * 2) := by
        rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]
      congr 1; omega

private theorem range_two_pow_eq_insert_Icc (n : ℕ) :
    Finset.range (2 ^ n) = insert 0 (Finset.Icc 1 (2 ^ n - 1)) := by
  ext k; have := Nat.one_le_two_pow (n := n)
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-- Product identity for the first `2 ^ n` Walsh functions:
`1 + ∑_{k=1}^{2^n - 1} w_k(x) = ∏_{j=0}^{n-1} (1 + r_{j+1}(x))`. -/
theorem one_add_sum_walshFun_Icc (n : ℕ) (x : ℝ) :
    1 + ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), MeasureTheory.walshFun k x =
      ∏ j ∈ Finset.range n, (1 + MeasureTheory.rademacherFun (j + 1) x) := by
  have hsum : 1 + ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), MeasureTheory.walshFun k x =
      ∑ k ∈ Finset.range (2 ^ n), MeasureTheory.walshFun k x := by
    rw [range_two_pow_eq_insert_Icc, Finset.sum_insert (by simp), MeasureTheory.walshFun_zero]
  rw [hsum, Finset.sum_congr rfl fun k hk ↦
    MeasureTheory.walshFun_eq_prod_range (Finset.mem_range.mp hk) x, sum_prod_binary_real]

/-- On `(0, 2^{-n})`, the Rademacher product `∏_{j=0}^{n-1} (1 + r_{j+1}(x))` equals `2 ^ n`. -/
theorem prod_one_add_rademacherFun_eq_two_pow_of_mem_Ioo {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ n)) :
    ∏ j ∈ Finset.range n, (1 + MeasureTheory.rademacherFun (j + 1) x) = (2 : ℝ) ^ n := by
  have hterm : ∀ j ∈ Finset.range n, 1 + MeasureTheory.rademacherFun (j + 1) x = 2 := by
    intro j hj; rw [Finset.mem_range] at hj
    have h1 : (2 : ℝ) ^ (j + 1) * x < 1 := by
      calc (2 : ℝ) ^ (j + 1) * x < (2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ n :=
            mul_lt_mul_of_pos_left hx.2 (by positivity)
        _ ≤ (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n := by
            gcongr
            · norm_num
            · omega
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have hfl : ⌊(2 : ℝ) ^ (j + 1) * x⌋ = 0 :=
      Int.floor_eq_iff.mpr
        ⟨by simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1)) hx.1.le,
         by simpa using h1⟩
    rw [MeasureTheory.rademacherFun_def, hfl]; norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- On `(2^{-n}, 1)`, the Rademacher product `∏_{j=0}^{n-1} (1 + r_{j+1}(x))` vanishes. -/
theorem prod_one_add_rademacherFun_eq_zero_of_mem_Ioo {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((2 : ℝ)⁻¹ ^ n) 1) :
    ∏ j ∈ Finset.range n, (1 + MeasureTheory.rademacherFun (j + 1) x) = 0 := by
  by_contra hne
  rw [← Ne, Finset.prod_ne_zero_iff] at hne
  have hnot_odd : ∀ j < n, ¬ Odd ⌊(2 : ℝ) ^ (j + 1) * x⌋ := by
    intro j hj hodd
    have h0 := hne j (Finset.mem_range.mpr hj)
    rw [MeasureTheory.rademacherFun_def, hodd.neg_one_zpow] at h0; norm_num at h0
  have hx0 : 0 < x := lt_trans (by positivity) hx.1
  have hlt_one : ∀ m ≤ n, (2 : ℝ) ^ m * x < 1 := by
    intro m hm
    induction m with
    | zero => simpa using hx.2
    | succ m ih =>
      have ihm := ih (by omega)
      have h0 : 0 ≤ (2 : ℝ) ^ (m + 1) * x := mul_nonneg (by positivity) hx0.le
      have h2 : (2 : ℝ) ^ (m + 1) * x < 2 := by rw [pow_succ', mul_assoc]; linarith
      have hfl0 : 0 ≤ ⌊(2 : ℝ) ^ (m + 1) * x⌋ := Int.floor_nonneg.mpr h0
      have hfl2 : ⌊(2 : ℝ) ^ (m + 1) * x⌋ < 2 := Int.floor_lt.mpr (by simpa using h2)
      have hfl_eq : ⌊(2 : ℝ) ^ (m + 1) * x⌋ = 0 := by
        rcases Int.even_or_odd ⌊(2 : ℝ) ^ (m + 1) * x⌋ with ⟨r, hr⟩ | hodd
        · omega
        · exact absurd hodd (hnot_odd m (by omega))
      exact (Int.floor_eq_iff.mp hfl_eq).2 |> fun h ↦ by simpa using h
  have hn1 := hlt_one n le_rfl
  have hn2 : (1 : ℝ) < (2 : ℝ) ^ n * x := by
    calc (1 : ℝ) = (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      _ < (2 : ℝ) ^ n * x := mul_lt_mul_of_pos_left hx.1 (by positivity)
  linarith

/-- Decomposition of `walshDirichletPoly n x` in terms of the Rademacher product:
`D_{2^n}^W(x) = ∏_{j=0}^{n-1} (1 + r_{j+1}(x)) - 1 + r_{n+1}(x)`. -/
theorem walshDirichletPoly_eq_prod_sub_one_add (n : ℕ) (x : ℝ) :
    walshDirichletPoly n x =
      (∏ j ∈ Finset.range n, (1 + MeasureTheory.rademacherFun (j + 1) x)) - 1 +
        MeasureTheory.rademacherFun (n + 1) x := by
  have := Nat.one_le_two_pow (n := n)
  have hIcc : Finset.Icc 1 (2 ^ n) = insert (2 ^ n) (Finset.Icc 1 (2 ^ n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : 2 ^ n ∉ Finset.Icc 1 (2 ^ n - 1) := by
    simp only [Finset.mem_Icc, not_and_or, not_le]; right; omega
  rw [walshDirichletPoly_def, hIcc, Finset.sum_insert hnotmem, MeasureTheory.walshFun_two_pow,
    ← one_add_sum_walshFun_Icc]
  ring

private theorem setIntegral_finset_sum_Ioo {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioo 0 1) volume) :
    ∫ x in Set.Ioo (0 : ℝ) 1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in Set.Ioo (0 : ℝ) 1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem setIntegral_double_finset_sum_Ioo {ι : Type*} (s : Finset ι)
    {f : ι → ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, IntegrableOn (f i j) (Set.Ioo 0 1) volume) :
    ∫ x in Set.Ioo (0 : ℝ) 1, ∑ i ∈ s, ∑ j ∈ s, f i j x =
      ∑ i ∈ s, ∑ j ∈ s, ∫ x in Set.Ioo (0 : ℝ) 1, f i j x := by
  rw [setIntegral_finset_sum_Ioo s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hf i hi j hj]
  exact Finset.sum_congr rfl fun i hi ↦ setIntegral_finset_sum_Ioo s fun j hj ↦ hf i hi j hj

private theorem measurable_walshDirichletPoly (n : ℕ) : Measurable (walshDirichletPoly n) :=
  Finset.measurable_sum _ fun k _ ↦ MeasureTheory.measurable_walshFun k

private theorem abs_walshDirichletPoly_le (n : ℕ) (x : ℝ) :
    |walshDirichletPoly n x| ≤ (2 : ℝ) ^ n := by
  rw [walshDirichletPoly_def]
  calc |∑ k ∈ Finset.Icc 1 (2 ^ n), MeasureTheory.walshFun k x|
      ≤ ∑ k ∈ Finset.Icc 1 (2 ^ n), |MeasureTheory.walshFun k x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _ ∈ Finset.Icc 1 (2 ^ n), (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ MeasureTheory.abs_walshFun k x
    _ = (2 : ℝ) ^ n := by simp

private theorem integral_sq_walshDirichletPoly (n : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (walshDirichletPoly n x) ^ 2 = (2 : ℝ) ^ n := by
  have hint : ∀ k ∈ Finset.Icc 1 (2 ^ n), ∀ k' ∈ Finset.Icc 1 (2 ^ n),
      IntegrableOn (fun x ↦ MeasureTheory.walshFun k x * MeasureTheory.walshFun k' x)
        (Set.Ioo 0 1) volume := fun k _ k' _ ↦
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      ((MeasureTheory.measurable_walshFun k).mul
        (MeasureTheory.measurable_walshFun k')).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, MeasureTheory.abs_walshFun, MeasureTheory.abs_walshFun,
          mul_one])
  rw [show (fun x ↦ (walshDirichletPoly n x) ^ 2) =
      fun x ↦ ∑ k ∈ Finset.Icc 1 (2 ^ n), ∑ k' ∈ Finset.Icc 1 (2 ^ n),
        MeasureTheory.walshFun k x * MeasureTheory.walshFun k' x by
      ext x; rw [walshDirichletPoly_def, sq, Finset.sum_mul_sum],
    setIntegral_double_finset_sum_Ioo _ hint]
  have hinner : ∀ k ∈ Finset.Icc 1 (2 ^ n), ∀ k' ∈ Finset.Icc 1 (2 ^ n),
      ∫ x in Set.Ioo (0 : ℝ) 1, MeasureTheory.walshFun k x * MeasureTheory.walshFun k' x =
        if k = k' then (1 : ℝ) else 0 := by
    intro k _ k' _
    rw [← MeasureTheory.unitIntervalVolume_def]
    have hcongr : (fun x ↦ MeasureTheory.walshFun k x * MeasureTheory.walshFun k' x) =ᵐ[
        MeasureTheory.unitIntervalVolume]
        fun x ↦ inner ℝ (MeasureTheory.walshL2 k x) (MeasureTheory.walshL2 k' x) := by
      filter_upwards [MeasureTheory.coeFn_walshL2 k, MeasureTheory.coeFn_walshL2 k'] with x h1 h2
      simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hcongr, ← L2.inner_def, MeasureTheory.inner_walshL2]
  rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun k' hk' ↦ hinner k hk k' hk']
  rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun k hk ↦ by simp [hk]]
  simp

/-- The `L^2(0, 1)` Luxemburg norm of `walshDirichletPoly n` is `2 ^ (n / 2)`. -/
theorem luxemburgNormUnit_rpow_two_walshDirichletPoly (n : ℕ) :
    luxemburgNormUnit (fun t ↦ t ^ (2 : ℝ)) (walshDirichletPoly n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [luxemburgNormUnit_rpow (by norm_num : (1 : ℝ) < 2)
    (measurable_walshDirichletPoly n).aestronglyMeasurable
    ⟨(2 : ℝ) ^ n, Eventually.of_forall fun x ↦ abs_walshDirichletPoly_le n x⟩]
  have hsq : (fun x ↦ |walshDirichletPoly n x| ^ (2 : ℝ)) =
      fun x ↦ (walshDirichletPoly n x) ^ 2 := by ext x; rw [Real.rpow_two, sq_abs]
  rw [hsq, integral_sq_walshDirichletPoly n, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]

private theorem measurable_trigDirichletPoly (n : ℕ) : Measurable (trigDirichletPoly n) :=
  Finset.measurable_sum _ fun _ _ ↦ Real.measurable_cos.comp (measurable_const.mul measurable_id)

private theorem abs_trigDirichletPoly_le (n : ℕ) (x : ℝ) :
    |trigDirichletPoly n x| ≤ (2 : ℝ) ^ n := by
  rw [trigDirichletPoly_def]
  calc |∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), Real.cos (2 * Real.pi * (k : ℝ) * x)|
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), |Real.cos (2 * Real.pi * (k : ℝ) * x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc (1 : ℕ) (2 ^ n), (1 : ℝ) := by
        gcongr with k _; exact Real.abs_cos_le_one _
    _ = (2 : ℝ) ^ n := by simp

private theorem continuous_integrableOn_Ioo {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Set.Ioo 0 1) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hg.intervalIntegrable 0 1

private theorem integral_cos_two_pi_int_mul {m : ℤ} (hm : m ≠ 0) :
    ∫ x in Set.Ioo (0 : ℝ) 1, Real.cos (2 * Real.pi * (m : ℝ) * x) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * (m : ℝ) * t) / (2 * Real.pi * (m : ℝ)))
        (Real.cos (2 * Real.pi * (m : ℝ) * x)) x := fun x _ ↦ by
    have hd := (Real.hasDerivAt_sin (2 * Real.pi * (m : ℝ) * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (m : ℝ)))
    simpa [mul_div_cancel_right₀ _ hc] using hd.div_const (2 * Real.pi * (m : ℝ))
  have hcont : Continuous (fun x : ℝ ↦ Real.cos (2 * Real.pi * (m : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have hsin1 : Real.sin (2 * Real.pi * (m : ℝ) * 1) = 0 := by
    rw [show 2 * Real.pi * (m : ℝ) * 1 = 0 + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  rw [hsin1]; simp

private theorem integral_cos_mul_cos_Ioo {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
      Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.cos (2 * Real.pi * (m : ℝ) * x) =
      if k = m then 1 / 2 else 0 := by
  have hprod : (fun x : ℝ ↦
      Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.cos (2 * Real.pi * (m : ℝ) * x)) =
      fun x ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x) := by
    ext x
    have h2 := Real.two_mul_cos_mul_cos (2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * (m : ℝ) * x)
    have hsub : 2 * Real.pi * (k : ℝ) * x - 2 * Real.pi * (m : ℝ) * x =
        2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x := by push_cast; ring
    have hadd : 2 * Real.pi * (k : ℝ) * x + 2 * Real.pi * (m : ℝ) * x =
        2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x := by push_cast; ring
    rw [hsub, hadd] at h2; linarith
  have hint_half : ∀ d : ℤ, IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (d : ℝ) * x)) (Set.Ioo 0 1) volume :=
    fun _ ↦ continuous_integrableOn_Ioo
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  rw [hprod, integral_add (hint_half _) (hint_half _), integral_const_mul, integral_const_mul,
    integral_cos_two_pi_int_mul (by omega : (k : ℤ) + (m : ℤ) ≠ 0), mul_zero, add_zero]
  split_ifs with hkm
  · subst hkm; simp [Real.volume_real_Ioo]
  · rw [integral_cos_two_pi_int_mul (by omega : (k : ℤ) - (m : ℤ) ≠ 0), mul_zero]

private theorem integral_sq_trigDirichletPoly {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (trigDirichletPoly n x) ^ 2 = (2 : ℝ) ^ (n - 1) := by
  have hint : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), ∀ m ∈ Finset.Icc (1 : ℕ) (2 ^ n),
      IntegrableOn
        (fun x ↦ Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.cos (2 * Real.pi * (m : ℝ) * x))
        (Set.Ioo 0 1) volume := fun _ _ _ _ ↦
    continuous_integrableOn_Ioo
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  rw [show (fun x ↦ (trigDirichletPoly n x) ^ 2) =
      fun x ↦ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.cos (2 * Real.pi * (m : ℝ) * x) by
      ext x; rw [trigDirichletPoly_def, sq, Finset.sum_mul_sum],
    setIntegral_double_finset_sum_Ioo _ hint,
    Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun m hm ↦
      integral_cos_mul_cos_Ioo (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hm).1]
  rw [Finset.sum_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun k hk ↦ by simp [hk]]
  simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]; ring

/-- For `n ≥ 1`, the `L^2(0, 1)` Luxemburg norm of `trigDirichletPoly n` is `2 ^ ((n - 1) / 2)`. -/
theorem luxemburgNormUnit_rpow_two_trigDirichletPoly {n : ℕ} (hn : 1 ≤ n) :
    luxemburgNormUnit (fun t ↦ t ^ (2 : ℝ)) (trigDirichletPoly n) =
      (2 : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  rw [luxemburgNormUnit_rpow (by norm_num : (1 : ℝ) < 2)
    (measurable_trigDirichletPoly n).aestronglyMeasurable
    ⟨(2 : ℝ) ^ n, Eventually.of_forall fun x ↦ abs_trigDirichletPoly_le n x⟩]
  have hsq : (fun x ↦ |trigDirichletPoly n x| ^ (2 : ℝ)) =
      fun x ↦ (trigDirichletPoly n x) ^ 2 := by ext x; rw [Real.rpow_two, sq_abs]
  rw [hsq, integral_sq_trigDirichletPoly hn, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div, Nat.cast_sub hn, Nat.cast_one]

/-- For `Φ(t) = t ^ 2`, `Φ` is an `IsPaperYoungFunction` whose reciprocal fails to be integrable
on `(0, ∞)` because of the singularity at `0`, yet the ratio
`‖D_{2^n}^T‖_{L^2} / ‖D_{2^n}^W‖_{L^2}` equals `1 / √2` for all `n ≥ 1` and therefore does not
tend to `∞`. This shows that around Eq. (3.7) of `main.tex`,
the divergence hypothesis on `\int dt / \Phi(t)` must be placed at `∞`. -/
theorem counterexample_dirichlet_integral_condition :
    let Φ : ℝ → ℝ := fun t ↦ t ^ (2 : ℝ)
    IsPaperYoungFunction Φ ∧
      ¬ IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioi 0) volume ∧
      (∀ {n : ℕ}, 1 ≤ n →
        luxemburgNormUnit Φ (trigDirichletPoly n) /
          luxemburgNormUnit Φ (walshDirichletPoly n) = 1 / Real.sqrt 2) ∧
      ¬ Filter.Tendsto (fun n ↦
        luxemburgNormUnit Φ (trigDirichletPoly n) /
          luxemburgNormUnit Φ (walshDirichletPoly n)) Filter.atTop Filter.atTop := by
  dsimp only
  have hratio : ∀ {n : ℕ}, 1 ≤ n →
      luxemburgNormUnit (fun t ↦ t ^ (2 : ℝ)) (trigDirichletPoly n) /
        luxemburgNormUnit (fun t ↦ t ^ (2 : ℝ)) (walshDirichletPoly n) = 1 / Real.sqrt 2 := by
    intro n hn
    rw [luxemburgNormUnit_rpow_two_trigDirichletPoly hn,
      luxemburgNormUnit_rpow_two_walshDirichletPoly n,
      ← Real.rpow_sub two_pos, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg two_pos.le]
    congr 1; ring
  refine ⟨isPaperYoungFunction_rpow (by norm_num), ?_, hratio, ?_⟩
  · intro hint
    have hint_ioo : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioo 0 1) volume :=
      (hint.mono_set Set.Ioo_subset_Ioi_self).congr_fun
        (fun t _ ↦ by dsimp only; rw [Real.rpow_neg_eq_inv_rpow]; norm_num) measurableSet_Ioo
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hint_ioo
    norm_num at hint_ioo
  · intro htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Ioi_mem_atTop 1))
    have hgt : (1 : ℝ) <
        luxemburgNormUnit (fun t ↦ t ^ (2 : ℝ)) (trigDirichletPoly (max N 1)) /
          luxemburgNormUnit (fun t ↦ t ^ (2 : ℝ)) (walshDirichletPoly (max N 1)) :=
      hN (max N 1) (le_max_left N 1)
    rw [hratio (le_max_right N 1)] at hgt
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hle1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr hsqrt.le
    linarith

/-- For every `IsPaperYoungFunction Φ` that is strictly positive on `(0, ∞)`, the reciprocal
`t ↦ (Φ t)⁻¹` is not integrable on `(0, ∞)` because `Φ(t) / t → 0` as `t → 0+` forces
`t⁻¹ ≤ (Φ t)⁻¹` near `0`. -/
theorem not_integrableOn_inv_Ioi_zero_of_isPaperYoungFunction
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) (hΦ_pos : ∀ t > 0, 0 < Φ t) :
    ¬ IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioi 0) volume := by
  intro hint
  obtain ⟨δ, hδ, hδ_le⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hΦ.tendsto_div_nhdsWithin_zero 1 zero_lt_one
  have hioo : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo 0 δ) volume := by
    refine (hint.mono_set Set.Ioo_subset_Ioi_self).mono'
      (ContinuousOn.aestronglyMeasurable
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (Set.mem_Ioo.mp ht).1.ne')
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have hdiv_lt : dist (Φ t / t) 0 < 1 :=
      hδ_le ht0 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht.2)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (hΦ.nonneg ht0.le) ht0.le)] at hdiv_lt
    have hΦt_pos : 0 < Φ t := hΦ_pos t ht0
    rw [Real.norm_eq_abs, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr ht0)]
    exact inv_anti₀ hΦt_pos ((div_le_one ht0).mp hdiv_lt.le)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ] at hioo
  norm_num at hioo

private theorem luxemburgNormUnit_walshDirichletPoly_le_of_sum_le
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hsum : (2 : ℝ)⁻¹ ^ n * Φ ((2 : ℝ) ^ n / lam) + Φ (2 / lam) ≤ 1) :
    luxemburgNormUnit Φ (walshDirichletPoly n) ≤ lam := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Φ (|walshDirichletPoly n x| / lam))
      (volume.restrict (Set.Ioo 0 1)) :=
    aemeasurable_comp_nonneg_of_continuousOn hΦ.continuousOn
      ((continuous_abs.div_const lam).comp_aestronglyMeasurable
        (measurable_walshDirichletPoly n).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hlam.le)
  have hbdd_all : ∀ x : ℝ, Φ (|walshDirichletPoly n x| / lam) ≤ Φ ((2 : ℝ) ^ n / lam) := fun x ↦
    hΦ.monotoneOn (div_nonneg (abs_nonneg _) hlam.le) (div_nonneg (by positivity) hlam.le)
      (div_le_div_of_nonneg_right (abs_walshDirichletPoly_le n x) hlam.le)
  have hint : IntegrableOn (fun x ↦ Φ (|walshDirichletPoly n x| / lam)) (Set.Ioo 0 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Φ ((2 : ℝ) ^ n / lam))).mono' hmeas
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hΦ.nonneg (div_nonneg (abs_nonneg _) hlam.le))]; exact hbdd_all x)
  let p : ℝ := (2 : ℝ)⁻¹ ^ n
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hunion : Set.Ioo (0 : ℝ) p ∪ Set.Ioo p 1 = Set.Ioo (0 : ℝ) 1 \ {p} := by
    ext x; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨⟨hx0, hx1⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨hx0, ·⟩) (⟨·, hx1⟩)⟩
    rintro (⟨hx0, hxp⟩ | ⟨hpx, hx1⟩)
    · exact ⟨⟨hx0, hxp.trans hp1⟩, hxp.ne⟩
    · exact ⟨⟨hp0.trans hpx, hx1⟩, hpx.ne'⟩
  have hintA :
      ∫ x in Set.Ioo (0 : ℝ) p, Φ (|walshDirichletPoly n x| / lam) ≤
        p * Φ ((2 : ℝ) ^ n / lam) := by
    calc ∫ x in Set.Ioo (0 : ℝ) p, Φ (|walshDirichletPoly n x| / lam)
        ≤ ∫ _ in Set.Ioo (0 : ℝ) p, Φ ((2 : ℝ) ^ n / lam) :=
          integral_mono (hint.mono_set (Set.Ioo_subset_Ioo_right hp1.le))
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hbdd_all
      _ = p * Φ ((2 : ℝ) ^ n / lam) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left hp0.le]
  have hintB : ∫ x in Set.Ioo p 1, Φ (|walshDirichletPoly n x| / lam) ≤ Φ (2 / lam) := by
    have hptB : ∀ x ∈ Set.Ioo p 1, Φ (|walshDirichletPoly n x| / lam) ≤ Φ (2 / lam) := by
      intro x hx
      have habs : |walshDirichletPoly n x| ≤ 2 := by
        rw [walshDirichletPoly_eq_prod_sub_one_add,
          prod_one_add_rademacherFun_eq_zero_of_mem_Ioo hx, zero_sub]
        calc |-1 + MeasureTheory.rademacherFun (n + 1) x|
            ≤ |-1| + |MeasureTheory.rademacherFun (n + 1) x| := abs_add_le _ _
          _ = 2 := by rw [abs_neg, abs_one, MeasureTheory.abs_rademacherFun]; norm_num
      exact hΦ.monotoneOn (div_nonneg (abs_nonneg _) hlam.le)
        (Set.mem_Ici.mpr (by positivity)) (div_le_div_of_nonneg_right habs hlam.le)
    calc ∫ x in Set.Ioo p 1, Φ (|walshDirichletPoly n x| / lam)
        ≤ ∫ _ in Set.Ioo p 1, Φ (2 / lam) :=
          setIntegral_mono_on (hint.mono_set (Set.Ioo_subset_Ioo_left hp0.le))
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hptB
      _ = (1 - p) * Φ (2 / lam) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left (by linarith)]
      _ ≤ 1 * Φ (2 / lam) := mul_le_mul_of_nonneg_right (by linarith) (hΦ.nonneg (by positivity))
      _ = Φ (2 / lam) := one_mul _
  have htot : ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|walshDirichletPoly n x| / lam) ≤ 1 := by
    have hae_set : (Set.Ioo (0 : ℝ) 1 \ {p} : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 :=
      ae_eq_set.mpr ⟨by simp, measure_mono_null
        (fun _ hx ↦ by simp only [Set.mem_sdiff, not_and, Classical.not_not] at hx; exact hx.2 hx.1)
        (measure_singleton p)⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) p) (Set.Ioo p 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦
        lt_irrefl _ ((Set.mem_Ioo.mp h1).2.trans (Set.mem_Ioo.mp h2).1)
    rw [← setIntegral_congr_set hae_set, ← hunion,
      setIntegral_union hdisj measurableSet_Ioo (hint.mono_set (Set.Ioo_subset_Ioo_right hp1.le))
        (hint.mono_set (Set.Ioo_subset_Ioo_left hp0.le))]
    dsimp only [p] at *; linarith
  exact luxemburgNormUnit_le_of_integral_le_one hΦ hlam hint htot

private theorem luxemburgNormUnit_xlogx_walshDirichletPoly_le {n : ℕ} (hn : 1 ≤ n) :
    luxemburgNormUnit (fun t ↦ t * Real.log (1 + t)) (walshDirichletPoly n) ≤
      8 * ((n : ℝ) + 1) := by
  let Φ : ℝ → ℝ := fun t ↦ t * Real.log (1 + t)
  let lam : ℝ := 8 * ((n : ℝ) + 1)
  have hlam : 0 < lam := by positivity
  have hlam16 : 16 ≤ lam := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    simp only [lam]; linarith
  refine luxemburgNormUnit_walshDirichletPoly_le_of_sum_le isPaperYoungFunction_xlogx hn hlam ?_
  have hlog2 : Real.log (1 + (2 : ℝ) ^ n / lam) ≤ ((n : ℝ) + 1) * Real.log 2 := by
    have h1le : 1 + (2 : ℝ) ^ n / lam ≤ (2 : ℝ) ^ (n + 1) := by
      have hdiv : (2 : ℝ) ^ n / lam ≤ (2 : ℝ) ^ n :=
        div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ lam)
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ']; linarith
    calc Real.log (1 + (2 : ℝ) ^ n / lam)
        ≤ Real.log ((2 : ℝ) ^ (n + 1)) := Real.log_le_log (by positivity) h1le
      _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 1)
      _ = ((n : ℝ) + 1) * Real.log 2 := by push_cast; ring
  have hpart1 : (2 : ℝ)⁻¹ ^ n * Φ ((2 : ℝ) ^ n / lam) ≤ 1 / 2 := by
    have hvalA : Φ ((2 : ℝ) ^ n / lam) ≤ (2 : ℝ) ^ n * (Real.log 2 / 8) := by
      simp only [Φ, lam]
      have hmul := mul_le_mul_of_nonneg_left hlog2
        (div_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) (by positivity))
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hcancel : (2 : ℝ) ^ n / (8 * ((n : ℝ) + 1)) * (((n : ℝ) + 1) * Real.log 2) =
          (2 : ℝ) ^ n * (Real.log 2 / 8) := by field_simp [hn0]
      linarith
    calc (2 : ℝ)⁻¹ ^ n * Φ ((2 : ℝ) ^ n / lam)
        ≤ (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (Real.log 2 / 8)) :=
          mul_le_mul_of_nonneg_left hvalA (by positivity)
      _ = Real.log 2 / 8 := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 1 / 2 := by linarith [Real.log_two_lt_d9]
  have hpart2 : Φ (2 / lam) ≤ 1 / 2 := by
    have ht_le : 2 / lam ≤ 1 / 8 :=
      (div_le_div₀ (by norm_num) le_rfl (by norm_num) hlam16).trans_eq (by norm_num)
    calc Φ (2 / lam) ≤ (2 / lam) * (2 / lam) :=
          mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)) (by positivity)
      _ ≤ (1 / 8) * (1 / 8) := mul_le_mul ht_le ht_le (by positivity) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  linarith

private theorem two_mul_sin_mul_trigDirichletPoly (n : ℕ) (x : ℝ) :
    2 * Real.sin (Real.pi * x) * trigDirichletPoly n x =
      Real.sin (Real.pi * (2 * (2 ^ n : ℝ) + 1) * x) - Real.sin (Real.pi * x) := by
  have hsum : ∀ N : ℕ,
      2 * Real.sin (Real.pi * x) * (∑ m ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (m : ℝ) * x)) =
        Real.sin (Real.pi * (2 * (N : ℝ) + 1) * x) - Real.sin (Real.pi * x) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      have htrig := Real.two_mul_sin_mul_cos (Real.pi * x) (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * x)
      rw [show Real.pi * x - 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * x =
            -(Real.pi * (2 * (N : ℝ) + 1) * x) by push_cast; ring,
          show Real.pi * x + 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * x =
            Real.pi * (2 * ((N + 1 : ℕ) : ℝ) + 1) * x by push_cast; ring,
          Real.sin_neg] at htrig
      linarith
  simpa [trigDirichletPoly_def] using hsum (2 ^ n)

private noncomputable def peakInterval (n : ℕ) (j : ℤ) : Set ℝ :=
  let ω : ℝ := Real.pi * (2 * (2 ^ n : ℝ) + 1)
  Set.Icc ((2 * (j : ℝ) * Real.pi + Real.pi / 3) / ω)
    ((2 * (j : ℝ) * Real.pi + 2 * Real.pi / 3) / ω)

private theorem trigDirichletPoly_ge_on_peakInterval {n k : ℕ} (hk : 3 ≤ k) {j : ℤ} {x : ℝ}
    (hx_peak : x ∈ peakInterval n j)
    (hx_dyad : x ∈ Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)) :
    (2 : ℝ) ^ k / 32 ≤ trigDirichletPoly n x := by
  let ω : ℝ := Real.pi * (2 * (2 ^ n : ℝ) + 1)
  have hω : 0 < ω := by positivity
  simp only [peakInterval, Set.mem_Icc] at hx_peak
  have hωx1 : 2 * (j : ℝ) * Real.pi + Real.pi / 3 ≤ ω * x := by
    rw [mul_comm ω x]; exact (div_le_iff₀ hω).mp hx_peak.1
  have hωx2 : ω * x ≤ 2 * (j : ℝ) * Real.pi + 2 * Real.pi / 3 := by
    rw [mul_comm ω x]; exact (le_div_iff₀ hω).mp hx_peak.2
  have hsin_ωx : (3 / 4 : ℝ) ≤ Real.sin (ω * x) := by
    rw [show ω * x = (ω * x - (j : ℝ) * (2 * Real.pi)) + (j : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
    set θ : ℝ := ω * x - (j : ℝ) * (2 * Real.pi)
    have hθ1 : Real.pi / 3 ≤ θ := by simp only [θ]; linarith
    have hθ2 : θ ≤ 2 * Real.pi / 3 := by simp only [θ]; linarith
    have hsin_ge : Real.sin (Real.pi / 3) ≤ Real.sin θ := by
      rcases le_total θ (Real.pi / 2) with hle | hge
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hθ1
      · rw [← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
          (by linarith)
    rw [Real.sin_pi_div_three] at hsin_ge
    exact ((le_div_iff₀ two_pos).mpr
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))).trans hsin_ge
  have hπx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos (lt_trans (by positivity) hx_dyad.1)
  have hπx_le : Real.pi * x ≤ Real.pi * (2 : ℝ)⁻¹ ^ k :=
    mul_le_mul_of_nonneg_left hx_dyad.2.le Real.pi_pos.le
  have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hπx_half : Real.pi * x < 1 / 2 := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have := mul_le_mul_of_nonneg_left hpow Real.pi_pos.le
    linarith [show Real.pi * (2 : ℝ)⁻¹ ^ 3 < 1 / 2 by linarith]
  have hsin_πx_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi hπx_pos (by linarith [Real.two_le_pi])
  have hsin_πx_le : Real.sin (Real.pi * x) ≤ Real.pi * x := Real.sin_le hπx_pos.le
  have hden_pos : 0 < 2 * Real.sin (Real.pi * x) := by positivity
  have hden_le : 2 * Real.sin (Real.pi * x) ≤ 8 * (2 : ℝ)⁻¹ ^ k := by
    nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]
  have hid := two_mul_sin_mul_trigDirichletPoly n x
  have hmul_ge : (1 / 4 : ℝ) ≤ (8 * (2 : ℝ)⁻¹ ^ k) * trigDirichletPoly n x := by
    have hpos_poly := nonneg_of_mul_nonneg_right (by rw [hid]; linarith) hden_pos
    calc (1 / 4 : ℝ) ≤ Real.sin (ω * x) - Real.sin (Real.pi * x) := by linarith
      _ = 2 * Real.sin (Real.pi * x) * trigDirichletPoly n x := hid.symm
      _ ≤ (8 * (2 : ℝ)⁻¹ ^ k) * trigDirichletPoly n x :=
          mul_le_mul_of_nonneg_right hden_le hpos_poly
  calc (2 : ℝ) ^ k / 32 = (8 * (2 : ℝ)⁻¹ ^ k)⁻¹ * (1 / 4) := by
        rw [mul_inv, inv_pow, inv_inv]; ring
    _ ≤ (8 * (2 : ℝ)⁻¹ ^ k)⁻¹ * ((8 * (2 : ℝ)⁻¹ ^ k) * trigDirichletPoly n x) :=
        mul_le_mul_of_nonneg_left hmul_ge (by positivity)
    _ = trigDirichletPoly n x := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem setIntegral_biUnion_finset_real {ι : Type*} (s : Finset ι) {f : ι → Set ℝ}
    {g : ℝ → ℝ} (hdisj : PairwiseDisjoint (s : Set ι) f)
    (hmeas : ∀ i ∈ s, MeasurableSet (f i))
    (hint : ∀ i ∈ s, IntegrableOn g (f i) volume) :
    ∫ x in ⋃ i ∈ s, f i, g x = ∑ i ∈ s, ∫ x in f i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs_mem : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ Finset.mem_insert_of_mem hi
    have h_ih := ih (hdisj.subset (Finset.subset_insert a s))
      (fun i hi ↦ hmeas i (hs_mem i hi)) (fun i hi ↦ hint i (hs_mem i hi))
    have h_un := setIntegral_union
      (disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (Finset.mem_insert_self a s)
        (hs_mem i hi) (ne_of_mem_of_not_mem hi ha).symm)
      (Finset.measurableSet_biUnion s fun i hi ↦ hmeas i (hs_mem i hi))
      (hint a (Finset.mem_insert_self a s))
      (integrableOn_finset_iUnion.mpr fun i hi ↦ hint i (hs_mem i hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, h_un]
    linarith

private theorem peakInterval_subset_dyadic {n k m : ℕ} (hnk3 : k + 3 ≤ n)
    (hm : m < 2 ^ (n - k - 2)) :
    let ω : ℝ := Real.pi * (2 * (2 ^ n : ℝ) + 1)
    let j₀ : ℤ := ⌊ω * (2 : ℝ)⁻¹ ^ (k + 1) / (2 * Real.pi)⌋ + 1
    peakInterval n (j₀ + (m : ℤ)) ⊆ Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) := by
  intro ω j₀ x hx
  have hω : 0 < ω := by positivity
  have hx1 : 2 * ((j₀ + (m : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 3 ≤ ω * x := by
    rw [mul_comm ω x]; exact (div_le_iff₀ hω).mp hx.1
  have hx2 : ω * x ≤ 2 * ((j₀ + (m : ℤ) : ℤ) : ℝ) * Real.pi + 2 * Real.pi / 3 := by
    rw [mul_comm ω x]; exact (le_div_iff₀ hω).mp hx.2
  rw [Set.mem_Ioo]
  refine ⟨lt_of_mul_lt_mul_left ?_ hω.le, lt_of_mul_lt_mul_left ?_ hω.le⟩
  · have hj₀ : ω * (2 : ℝ)⁻¹ ^ (k + 1) < 2 * (j₀ : ℝ) * Real.pi := by
      have hfl := Int.lt_floor_add_one (ω * (2 : ℝ)⁻¹ ^ (k + 1) / (2 * Real.pi))
      rw [div_lt_iff₀ (by positivity)] at hfl; push_cast [j₀]; linarith
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast at hx1; nlinarith [Real.pi_pos]
  · have hj₀ : 2 * (j₀ : ℝ) * Real.pi ≤ ω * (2 : ℝ)⁻¹ ^ (k + 1) + 2 * Real.pi := by
      have hfl := Int.floor_le (ω * (2 : ℝ)⁻¹ ^ (k + 1) / (2 * Real.pi))
      rw [le_div_iff₀ (by positivity)] at hfl; push_cast [j₀]; linarith
    have hm_le : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (n - k - 2) := by exact_mod_cast Nat.succ_le_of_lt hm
    have hlen : (2 : ℝ) ^ (n - k) * Real.pi < ω * (2 : ℝ)⁻¹ ^ k - ω * (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [← mul_sub, show (2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ (k + 1) by
        rw [pow_succ']; ring]
      have hω_gt : Real.pi * (2 : ℝ) ^ (n + 1) < ω := by
        simp only [ω]; rw [pow_succ']; nlinarith [Real.pi_pos]
      have hpow_eq : (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ) ^ (n - k) := by
        rw [show n + 1 = (n - k) + (k + 1) by omega, pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
      calc (2 : ℝ) ^ (n - k) * Real.pi
          = (Real.pi * (2 : ℝ) ^ (n + 1)) * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [← hpow_eq]; ring
        _ < ω * (2 : ℝ)⁻¹ ^ (k + 1) := mul_lt_mul_of_pos_right hω_gt (by positivity)
    have hpow_rel : 4 * (2 : ℝ) ^ (n - k - 2) = (2 : ℝ) ^ (n - k) := by
      rw [show n - k = (n - k - 2) + 2 by omega, pow_add]; norm_num; ring
    have hpow_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ (n - k) := by
      have h3 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (n - k) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h3; exact h3
    push_cast at hx2; nlinarith [Real.pi_pos]

private theorem sum_dyadic_phi_le_of_integral_le_one
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) {n : ℕ} {K : Finset ℕ}
    (hK : ∀ k ∈ K, 3 ≤ k ∧ k + 3 ≤ n) {lam : ℝ} (hlam_pos : 0 < lam)
    (hint : IntegrableOn (fun x ↦ Φ (|trigDirichletPoly n x| / lam)) (Set.Ioo 0 1) volume)
    (hle : ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|trigDirichletPoly n x| / lam) ≤ 1) :
    ∑ k ∈ K, ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam)) ≤ 1 := by
  let ω : ℝ := Real.pi * (2 * (2 ^ n : ℝ) + 1)
  have hω : 0 < ω := by positivity
  have hK_contrib : ∀ k ∈ K,
      ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam)) ≤
        ∫ x in Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k),
          Φ (|trigDirichletPoly n x| / lam) := by
    intro k hk
    obtain ⟨hk3, hnk3⟩ := hK k hk
    let j₀ : ℤ := ⌊ω * (2 : ℝ)⁻¹ ^ (k + 1) / (2 * Real.pi)⌋ + 1
    let M_cnt : ℕ := 2 ^ (n - k - 2)
    have hsub_peak : ∀ m ∈ Finset.range M_cnt,
        peakInterval n (j₀ + (m : ℤ)) ⊆ Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) :=
      fun m hm ↦ peakInterval_subset_dyadic hnk3 (Finset.mem_range.mp hm)
    let U : Set ℝ := ⋃ m ∈ Finset.range M_cnt, peakInterval n (j₀ + (m : ℤ))
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc
    have hU_sub : U ⊆ Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) := Set.iUnion₂_subset hsub_peak
    have hdisj_peak : PairwiseDisjoint (Finset.range M_cnt : Set ℕ)
        (fun m ↦ peakInterval n (j₀ + (m : ℤ))) := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      simp only [peakInterval, Set.mem_Icc] at hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt_m | hgt_m
      · have hm12 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_m
        have h1 := (le_div_iff₀ hω).mp hx1.2; have h2 := (div_le_iff₀ hω).mp hx2.1
        push_cast at h1 h2; nlinarith [Real.pi_pos]
      · have hm21 : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt_m
        have h1 := (le_div_iff₀ hω).mp hx2.2; have h2 := (div_le_iff₀ hω).mp hx1.1
        push_cast at h1 h2; nlinarith [Real.pi_pos]
    have hvol_U : (1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ volume.real U := by
      rw [measureReal_biUnion_finset hdisj_peak (fun _ _ ↦ measurableSet_Icc)
        (fun _ _ ↦ measure_Icc_lt_top.ne)]
      calc (1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k
          = (M_cnt : ℝ) * (1 / (9 * (2 : ℝ) ^ n)) := by
            simp only [M_cnt, Nat.cast_pow, Nat.cast_ofNat]
            have hnk : n = (n - k - 2) + k + 2 := by omega
            have hsub : n - k - 2 + k + 2 - k - 2 = n - k - 2 := by omega
            conv_rhs => rw [hnk, pow_add, pow_add, hsub]
            have hp1 : (2 : ℝ) ^ (n - k - 2) ≠ 0 := by positivity
            have hp2 : (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [inv_pow]; field_simp [hp1, hp2]; norm_num
        _ ≤ ∑ m ∈ Finset.range M_cnt, (1 / (9 * (2 : ℝ) ^ n)) := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ Finset.range M_cnt, volume.real (peakInterval n (j₀ + (m : ℤ))) :=
            Finset.sum_le_sum fun m _ ↦ by
              simp only [peakInterval, Real.volume_real_Icc]
              rw [show (2 * ((j₀ + (m : ℤ) : ℤ) : ℝ) * Real.pi + 2 * Real.pi / 3) / ω -
                  (2 * ((j₀ + (m : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 3) / ω =
                  (Real.pi / 3) / ω by ring,
                max_eq_left (by positivity), div_le_div_iff₀ (by positivity) hω]
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
              simp only [ω]; nlinarith [Real.pi_pos]
    have hpt_U : ∀ x ∈ U,
        Φ ((2 : ℝ) ^ k / (32 * lam)) ≤ Φ (|trigDirichletPoly n x| / lam) := by
      intro x hxU; rcases Set.mem_iUnion₂.mp hxU with ⟨m, hm, hxm⟩
      have habs : (2 : ℝ) ^ k / 32 ≤ |trigDirichletPoly n x| :=
        (trigDirichletPoly_ge_on_peakInterval hk3 hxm (hsub_peak m hm hxm)).trans (le_abs_self _)
      exact hΦ.monotoneOn (Set.mem_Ici.mpr (by positivity))
        (div_nonneg (abs_nonneg _) hlam_pos.le)
        (by rw [← div_div]; exact div_le_div_of_nonneg_right habs hlam_pos.le)
    have hint_dyad : IntegrableOn (fun x ↦ Φ (|trigDirichletPoly n x| / lam))
        (Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)) volume :=
      hint.mono_set
        (Set.Ioo_subset_Ioo (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    calc ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam))
        ≤ volume.real U * Φ ((2 : ℝ) ^ k / (32 * lam)) :=
          mul_le_mul_of_nonneg_right hvol_U (hΦ.nonneg (by positivity))
      _ = ∫ _ in U, Φ ((2 : ℝ) ^ k / (32 * lam)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in U, Φ (|trigDirichletPoly n x| / lam) :=
          setIntegral_mono_on
            (integrableOn_const (hs := (measure_mono hU_sub |>.trans_lt measure_Ioo_lt_top).ne))
            (hint_dyad.mono_set hU_sub) hU_meas hpt_U
      _ ≤ ∫ x in Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k),
            Φ (|trigDirichletPoly n x| / lam) :=
          setIntegral_mono_set hint_dyad
            (Eventually.of_forall fun _ ↦ hΦ.nonneg (div_nonneg (abs_nonneg _) hlam_pos.le))
            (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]))
  have hdisj_K : PairwiseDisjoint (K : Set ℕ)
      (fun k ↦ Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
    · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (show k₁ + 1 ≤ k₂ by omega)
      linarith [hx1.1, hx2.2]
    · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (show k₂ + 1 ≤ k₁ by omega)
      linarith [hx1.2, hx2.1]
  have hsub_K : (⋃ k ∈ K, Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.iUnion₂_subset fun _ _ _ hx ↦
      ⟨lt_trans (by positivity) hx.1, hx.2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  calc ∑ k ∈ K, ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam))
      ≤ ∑ k ∈ K, ∫ x in Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k),
          Φ (|trigDirichletPoly n x| / lam) := Finset.sum_le_sum hK_contrib
    _ = ∫ x in ⋃ k ∈ K, Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k),
          Φ (|trigDirichletPoly n x| / lam) :=
        (setIntegral_biUnion_finset_real K hdisj_K (fun _ _ ↦ measurableSet_Ioo)
          (fun _ _ ↦ hint.mono_set (Set.Ioo_subset_Ioo (by positivity)
            (pow_le_one₀ (by norm_num) (by norm_num))))).symm
    _ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|trigDirichletPoly n x| / lam) :=
        setIntegral_mono_set hint
          (Eventually.of_forall fun _ ↦ hΦ.nonneg (div_nonneg (abs_nonneg _) hlam_pos.le))
          (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub_K, measure_empty]))
    _ ≤ 1 := hle

private theorem exists_dyadic_xlogx_lower_bound {n : ℕ} (hn : 128 ≤ n) :
    (n : ℝ) ^ 2 / 32768 ≤
      luxemburgNormUnit (fun t ↦ t * Real.log (1 + t)) (trigDirichletPoly n) := by
  let Φ : ℝ → ℝ := fun t ↦ t * Real.log (1 + t)
  have hΦ : IsPaperYoungFunction Φ := isPaperYoungFunction_xlogx
  by_contra hlt_norm; push Not at hlt_norm
  obtain ⟨lam, hlam_pos, hlt, hint, hle⟩ :=
    exists_lt_integral_le_one_of_luxemburgNormUnit_lt hΦ
      (measurable_trigDirichletPoly n).aestronglyMeasurable
      ⟨(2 : ℝ) ^ n, Eventually.of_forall fun x ↦ abs_trigDirichletPoly_le n x⟩ hlt_norm
  let K : Finset ℕ := Finset.Icc (n / 2) (n - 3)
  have hsum_le := sum_dyadic_phi_le_of_integral_le_one hΦ (K := K)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) hlam_pos hint hle
  have hK_contrib : ∀ k ∈ K,
      (n : ℝ) / (9216 * lam) ≤
        ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hlog_ge : (n : ℝ) / 8 ≤ Real.log (1 + (2 : ℝ) ^ k / (32 * lam)) := by
      have htwo_pow : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 4) := by
        have h1 : (n : ℝ) ≤ 2 ^ (n / 8) := by
          exact_mod_cast (show n ≤ 2 ^ (n / 8) by
            have hbase : ∀ d : ℕ, 16 ≤ d → 8 * d + 7 ≤ 2 ^ d := fun d hd ↦ by
              induction d, hd using Nat.le_induction with
              | base => decide
              | succ d hd ih => rw [pow_succ']; omega
            have := hbase (n / 8) (by omega); omega)
        calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (n / 8)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = (2 : ℝ) ^ (2 * (n / 8)) := by rw [← pow_mul, mul_comm]
          _ ≤ (2 : ℝ) ^ (n / 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      have harg_ge : (2 : ℝ) ^ (n / 4) ≤ 1 + (2 : ℝ) ^ k / (32 * lam) := by
        have hquot : (2 : ℝ) ^ (n / 4) ≤ (2 : ℝ) ^ k / (32 * lam) := by
          rw [le_div_iff₀ (by positivity)]
          calc (2 : ℝ) ^ (n / 4) * (32 * lam)
              ≤ (2 : ℝ) ^ (n / 4) * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ ≤ (2 : ℝ) ^ (n / 4) * (2 : ℝ) ^ (n / 4) :=
                mul_le_mul_of_nonneg_left htwo_pow (by positivity)
            _ = (2 : ℝ) ^ (n / 4 + n / 4) := (pow_add _ _ _).symm
            _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      calc (n : ℝ) / 8 ≤ ((n / 4 : ℕ) : ℝ) * Real.log 2 := by
            have hn128 : (128 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hn4 : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 4 := by
              exact_mod_cast (show n ≤ 4 * (n / 4) + 4 by omega)
            nlinarith [Real.log_two_gt_d9]
        _ = Real.log ((2 : ℝ) ^ (n / 4)) := (Real.log_pow 2 (n / 4)).symm
        _ ≤ Real.log (1 + (2 : ℝ) ^ k / (32 * lam)) := Real.log_le_log (by positivity) harg_ge
    have hpow : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc (n : ℝ) / (9216 * lam)
        = ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * (((2 : ℝ) ^ k / (32 * lam)) * ((n : ℝ) / 8)) := by
          calc (n : ℝ) / (9216 * lam)
              = (1 / 36 : ℝ) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) * ((n : ℝ) / (256 * lam)) := by
                rw [hpow]; ring
            _ = _ := by ring
      _ ≤ ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam)) := by
          simp only [Φ]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_ge (by positivity)) (by positivity)
  have hK_card : (n : ℝ) / 3 ≤ (K.card : ℝ) := by
    have : (n : ℝ) ≤ 3 * (K.card : ℝ) := by
      exact_mod_cast (show n ≤ 3 * K.card by simp only [K, Nat.card_Icc]; omega)
    linarith
  have hbig : (1 : ℝ) < ∑ k ∈ K, ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam)) := by
    calc (1 : ℝ) < (n : ℝ) ^ 2 / (27648 * lam) := by rw [lt_div_iff₀ (by positivity)]; linarith
      _ = ((n : ℝ) / 3) * ((n : ℝ) / (9216 * lam)) := by ring
      _ ≤ (K.card : ℝ) * ((n : ℝ) / (9216 * lam)) :=
          mul_le_mul_of_nonneg_right hK_card (by positivity)
      _ = ∑ _ ∈ K, ((n : ℝ) / (9216 * lam)) := by simp
      _ ≤ ∑ k ∈ K, ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ k) * Φ ((2 : ℝ) ^ k / (32 * lam)) :=
          Finset.sum_le_sum hK_contrib
  linarith

private theorem luxemburgNormUnit_xlogx_walshDirichletPoly_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < luxemburgNormUnit (fun t ↦ t * Real.log (1 + t)) (walshDirichletPoly n) := by
  let Φ : ℝ → ℝ := fun t ↦ t * Real.log (1 + t)
  have hΦ : IsPaperYoungFunction Φ := isPaperYoungFunction_xlogx
  by_contra hle_zero; push Not at hle_zero
  obtain ⟨lam, hlam_pos, hlam_lt, hint, hle⟩ :=
    exists_lt_integral_le_one_of_luxemburgNormUnit_lt hΦ
      (measurable_walshDirichletPoly n).aestronglyMeasurable
      ⟨(2 : ℝ) ^ n, Eventually.of_forall fun x ↦ abs_walshDirichletPoly_le n x⟩
      (lt_of_le_of_lt hle_zero (by norm_num : (0 : ℝ) < 1 / 4))
  let p : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpt_p : ∀ x ∈ Set.Ioo (0 : ℝ) p,
      (8 : ℝ) * (2 : ℝ) ^ n ≤ Φ (|walshDirichletPoly n x| / lam) := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ n) :=
      ⟨hx.1, hx.2.trans
        ((pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr (by omega))⟩
    have h1 : (2 : ℝ) ^ (n + 1) * x < 1 :=
      (mul_lt_mul_of_pos_left hx.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))).trans_eq
        (by simp only [p, ← mul_pow]; norm_num)
    have hfl : ⌊(2 : ℝ) ^ (n + 1) * x⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨by simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)) hx.1.le,
       by simpa using h1⟩
    have habs : |walshDirichletPoly n x| = (2 : ℝ) ^ n := by
      rw [walshDirichletPoly_eq_prod_sub_one_add,
        prod_one_add_rademacherFun_eq_two_pow_of_mem_Ioo hx',
        MeasureTheory.rademacherFun_def, hfl]
      norm_num
    have hdiv : 4 * (2 : ℝ) ^ n ≤ |walshDirichletPoly n x| / lam := by
      rw [habs, le_div_iff₀ hlam_pos]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    have hlog2 : 2 ≤ Real.log (1 + 4 * (2 : ℝ) ^ n) := by
      have he2 : Real.exp 2 ≤ 8 := by
        have := Real.exp_one_lt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
      exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) (by linarith))
    have hvalΦ : (8 : ℝ) * (2 : ℝ) ^ n ≤ Φ (4 * (2 : ℝ) ^ n) := by
      simp only [Φ]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    exact hvalΦ.trans (hΦ.monotoneOn (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ n)
      (div_nonneg (abs_nonneg _) hlam_pos.le) hdiv)
  have hint_p : (4 : ℝ) ≤ ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|walshDirichletPoly n x| / lam) := by
    calc (4 : ℝ) = p * ((8 : ℝ) * (2 : ℝ) ^ n) := by
          have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
          simp only [p, pow_succ']; linear_combination 4 * hpow.symm
      _ = ∫ _ in Set.Ioo (0 : ℝ) p, ((8 : ℝ) * (2 : ℝ) ^ n) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left hp0.le]
      _ ≤ ∫ x in Set.Ioo (0 : ℝ) p, Φ (|walshDirichletPoly n x| / lam) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (hint.mono_set (Set.Ioo_subset_Ioo_right hp1.le)) measurableSet_Ioo hpt_p
      _ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|walshDirichletPoly n x| / lam) :=
          setIntegral_mono_set hint
            (Eventually.of_forall fun _ ↦ hΦ.nonneg (div_nonneg (abs_nonneg _) hlam_pos.le))
            (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr (Set.Ioo_subset_Ioo_right hp1.le),
              measure_empty]))
  linarith [hle]

/-- **Divergence asymptotic for `Φ(t) = t * Real.log (1 + t)`**: the ratio of Luxemburg norms
`‖D_{2^n}^T‖_Φ / ‖D_{2^n}^W‖_Φ` diverges to `∞` as `n → ∞`. -/
theorem tendsto_dirichlet_luxemburgNormUnit_ratio_xlogx :
    let Φ : ℝ → ℝ := fun t ↦ t * Real.log (1 + t)
    Filter.Tendsto
      (fun n ↦ luxemburgNormUnit Φ (trigDirichletPoly n) /
        luxemburgNormUnit Φ (walshDirichletPoly n))
      Filter.atTop Filter.atTop := by
  dsimp only
  let Φ : ℝ → ℝ := fun t ↦ t * Real.log (1 + t)
  have hn1_ne : ∀ n : ℕ, (n : ℝ) + 1 ≠ 0 := fun _ ↦ by positivity
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (262144 * ((n : ℝ) + 1))) atTop atTop := by
    rw [show (fun n : ℕ ↦ (n : ℝ) ^ 2 / (262144 * ((n : ℝ) + 1))) =
        fun n : ℕ ↦ (1 / 262144 : ℝ) * ((n : ℝ) * ((n : ℝ) / ((n : ℝ) + 1))) by
      ext n; have := hn1_ne n; field_simp [this]]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
      rw [show (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) by
        ext n; have := hn1_ne n; field_simp [this]; ring]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact Filter.Tendsto.atTop_mul_pos zero_lt_one tendsto_natCast_atTop_atTop h2
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 128] with n hn
  have hn1 : 1 ≤ n := by omega
  calc (n : ℝ) ^ 2 / (262144 * ((n : ℝ) + 1))
      = ((n : ℝ) ^ 2 / 32768) / (8 * ((n : ℝ) + 1)) := by
        have := hn1_ne n; field_simp [this]; ring
    _ ≤ luxemburgNormUnit Φ (trigDirichletPoly n) / (8 * ((n : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (exists_dyadic_xlogx_lower_bound hn) (by positivity)
    _ ≤ luxemburgNormUnit Φ (trigDirichletPoly n) / luxemburgNormUnit Φ (walshDirichletPoly n) :=
        div_le_div_of_nonneg_left (luxemburgNormUnit_nonneg Φ _)
          (luxemburgNormUnit_xlogx_walshDirichletPoly_pos hn1)
          (luxemburgNormUnit_xlogx_walshDirichletPoly_le hn1)

private theorem div_mono_of_isPaperYoungFunction {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Φ x / x ≤ Φ y / y := by
  have hy : 0 < y := hx.trans_le hxy
  have hmul := hΦ.map_mul_le (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy) hy.le
  rw [div_mul_cancel₀ x hy.ne', div_mul_eq_mul_div, le_div_iff₀ hy] at hmul
  rw [div_le_div_iff₀ hx hy]; linarith

private theorem walsh_norm_le_of_phi_two_pow
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsmall : ∀ y ≥ 0, y < δ₀ → Φ y < 1 / 2) {m : ℕ}
    (hgm : max 4 (2 / δ₀) ≤ Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) :
    let n : ℕ := Nat.log 2 ⌈Φ ((2 : ℝ) ^ m)⌉₊ + 2
    m + 4 ≤ n ∧ Φ ((2 : ℝ) ^ m) < (2 : ℝ) ^ (n - 1) ∧ (2 : ℝ) ^ n ≤ 8 * Φ ((2 : ℝ) ^ m) ∧
      luxemburgNormUnit Φ (walshDirichletPoly n) ≤ 8 * Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m := by
  intro n
  have hgm_δ : 2 / δ₀ ≤ Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m := (le_max_right _ _).trans hgm
  have hΦm_ge : (2 : ℝ) ^ (m + 2) ≤ Φ ((2 : ℝ) ^ m) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp ((le_max_left _ _).trans hgm)
    rw [pow_add]; norm_num; linarith
  have hΦm_pos : 0 < Φ ((2 : ℝ) ^ m) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 2)) hΦm_ge
  let L : ℕ := Nat.log 2 ⌈Φ ((2 : ℝ) ^ m)⌉₊
  have hn_eq : n = L + 2 := rfl
  have hpow_lo : (2 : ℝ) ^ L ≤ (⌈Φ ((2 : ℝ) ^ m)⌉₊ : ℝ) := by
    simp only [L]
    exact_mod_cast Nat.pow_log_le_self 2
      (Nat.one_le_iff_ne_zero.mp (Nat.one_le_ceil_iff.mpr hΦm_pos))
  have hΦm_lt_pow : Φ ((2 : ℝ) ^ m) < (2 : ℝ) ^ (n - 1) := by
    have h2 : (⌈Φ ((2 : ℝ) ^ m)⌉₊ : ℝ) < (2 : ℝ) ^ (L + 1) := by
      simp only [L]; exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈Φ ((2 : ℝ) ^ m)⌉₊
    rw [show n - 1 = L + 1 by omega]; exact lt_of_le_of_lt (Nat.le_ceil _) h2
  have h2pow_n_ge : 2 * Φ ((2 : ℝ) ^ m) ≤ (2 : ℝ) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    linarith
  have h2pow_n_le : (2 : ℝ) ^ n ≤ 8 * Φ ((2 : ℝ) ^ m) := by
    have hΦm1 : (1 : ℝ) ≤ Φ ((2 : ℝ) ^ m) := (one_le_pow₀ (by norm_num)).trans hΦm_ge
    have hceil_lt := Nat.ceil_lt_add_one hΦm_pos.le
    have h4 : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ L := by rw [hn_eq, pow_add]; norm_num; ring
    linarith
  have hm4_le_n : m + 4 ≤ n := by
    have hnat : 2 ^ (m + 2) < 2 ^ (L + 1) := by
      exact_mod_cast (show (2 : ℝ) ^ (m + 2) < (2 : ℝ) ^ (L + 1) by
        rw [← show n - 1 = L + 1 by omega]; exact lt_of_le_of_lt hΦm_ge hΦm_lt_pow)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnat
    omega
  refine ⟨hm4_le_n, hΦm_lt_pow, h2pow_n_le, ?_⟩
  let lamW : ℝ := (2 : ℝ) ^ n / (2 : ℝ) ^ m
  have hlamW : 0 < lamW := by positivity
  have h1 : (2 : ℝ)⁻¹ ^ n * Φ ((2 : ℝ) ^ n / lamW) ≤ 1 / 2 := by
    rw [show (2 : ℝ) ^ n / lamW = (2 : ℝ) ^ m by simp only [lamW]; field_simp]
    have hpow_inv : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc (2 : ℝ)⁻¹ ^ n * Φ ((2 : ℝ) ^ m)
        ≤ (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by rw [mul_div_assoc', hpow_inv]
  have h2 : Φ (2 / lamW) ≤ 1 / 2 := by
    have hstep1 : 2 / lamW ≤ (2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m) := by
      simp only [lamW]; rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hΦm_pos]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hstep2 : (2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m) ≤ δ₀ / 2 := by
      rw [div_le_div_iff₀ hδ₀ (by positivity)] at hgm_δ
      rw [div_le_div_iff₀ hΦm_pos two_pos]; linarith
    exact (hsmall (2 / lamW) (by positivity) (by linarith)).le
  exact (luxemburgNormUnit_walshDirichletPoly_le_of_sum_le hΦ (by omega) hlamW (by linarith)).trans
    (div_le_div_of_nonneg_right h2pow_n_le (by positivity))

private theorem sum_dyadic_phi_div_le_of_bdd_ratio
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) {δ₀ C' : ℝ} (hδ₀ : 0 < δ₀)
    (hsmall : ∀ y ≥ 0, y < δ₀ → Φ y < 1 / 2) (hC'1 : 1 ≤ C')
    (hC' : ∀ n : ℕ, 1 ≤ n →
      luxemburgNormUnit Φ (trigDirichletPoly n) ≤ C' * luxemburgNormUnit Φ (walshDirichletPoly n))
    {s₀ M₀ m : ℕ} (hs₀ : 288 * C' ≤ (2 : ℝ) ^ s₀)
    (hM₀ : ∀ j ≥ M₀, max 4 (2 / δ₀) ≤ Φ ((2 : ℝ) ^ j) / (2 : ℝ) ^ j)
    (hm : M₀ + (s₀ + 3) ≤ m) :
    ∑ j ∈ Finset.Icc M₀ (m - (s₀ + 3)), Φ ((2 : ℝ) ^ j) / (2 : ℝ) ^ j ≤
      (144 * (2 : ℝ) ^ s₀) * (Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) := by
  have hgm := hM₀ m (by omega)
  have hΦm_pos : 0 < Φ ((2 : ℝ) ^ m) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp ((le_max_left _ _).trans hgm)
    linarith [show (0 : ℝ) < 4 * (2 : ℝ) ^ m by positivity]
  let n : ℕ := Nat.log 2 ⌈Φ ((2 : ℝ) ^ m)⌉₊ + 2
  obtain ⟨hm4_le_n, hΦm_lt_pow, h2pow_n_le, hwalsh⟩ :=
    walsh_norm_le_of_phi_two_pow hΦ hδ₀ hsmall hgm
  have htrig_lt :
      luxemburgNormUnit Φ (trigDirichletPoly n) < 9 * C' * (Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) := by
    have hle := (hC' n (by omega)).trans (mul_le_mul_of_nonneg_left hwalsh (by linarith))
    have hpos : 0 < C' * (Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) := by positivity
    linarith [show C' * (8 * Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) =
      8 * (C' * (Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m)) by ring]
  obtain ⟨lam, hlam_pos, hlam_lt, hint, hle⟩ :=
    exists_lt_integral_le_one_of_luxemburgNormUnit_lt hΦ
      (measurable_trigDirichletPoly n).aestronglyMeasurable
      ⟨(2 : ℝ) ^ n, Eventually.of_forall fun x ↦ abs_trigDirichletPoly_le n x⟩ htrig_lt
  let d : ℕ := n - 1 - m
  let idx : ℕ → ℕ := fun j ↦ d + s₀ + j
  have hK_bounds : ∀ k ∈ (Finset.Icc M₀ (m - (s₀ + 3))).image idx, 3 ≤ k ∧ k + 3 ≤ n := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj; simp only [idx, d]; omega
  have hsum_K := sum_dyadic_phi_le_of_integral_le_one hΦ hK_bounds hlam_pos hint hle
  rw [Finset.sum_image (fun a _ b _ h ↦ by simp only [idx] at h; omega)] at hsum_K
  have h32lam : 32 * lam ≤ (2 : ℝ) ^ (d + s₀) := by
    have hmul : 32 * lam * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (d + s₀) * (2 : ℝ) ^ m := by
      rw [show (2 : ℝ) ^ (d + s₀) * (2 : ℝ) ^ m = (2 : ℝ) ^ s₀ * (2 : ℝ) ^ (n - 1) by
        rw [← pow_add, ← pow_add]; congr 1; simp only [d]; omega]
      calc 32 * lam * (2 : ℝ) ^ m
          ≤ (288 * C') * Φ ((2 : ℝ) ^ m) := by
            have := mul_le_mul_of_nonneg_right hlam_lt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
            have hne2m : (2 : ℝ) ^ m ≠ 0 := by positivity
            linarith [show 9 * C' * (Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) * (2 : ℝ) ^ m =
              9 * C' * Φ ((2 : ℝ) ^ m) by field_simp [hne2m]]
        _ ≤ (2 : ℝ) ^ s₀ * Φ ((2 : ℝ) ^ m) := mul_le_mul_of_nonneg_right hs₀ hΦm_pos.le
        _ ≤ (2 : ℝ) ^ s₀ * (2 : ℝ) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hΦm_lt_pow.le (by positivity)
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hinv_d : (2 : ℝ) ^ m / (4 * Φ ((2 : ℝ) ^ m)) ≤ (2 : ℝ)⁻¹ ^ d := by
    have h2n1 : (2 : ℝ) ^ (n - 1) ≤ 4 * Φ ((2 : ℝ) ^ m) := by
      have h2 : (2 : ℝ) ^ n ≤ 8 * Φ ((2 : ℝ) ^ m) := h2pow_n_le
      rw [show n = (n - 1) + 1 by omega, pow_succ'] at h2; linarith
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ m = (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d * (2 : ℝ) ^ m) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      _ = (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ (n - 1) := by
          congr 1; rw [← pow_add]; congr 1; simp only [d]; omega
      _ ≤ (2 : ℝ)⁻¹ ^ d * (4 * Φ ((2 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left h2n1 (by positivity)
  have hterm_ge : ∀ j ∈ Finset.Icc M₀ (m - (s₀ + 3)),
      ((1 / (144 * (2 : ℝ) ^ s₀)) * ((2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m))) *
          (Φ ((2 : ℝ) ^ j) / (2 : ℝ) ^ j) ≤
        ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ idx j) * Φ ((2 : ℝ) ^ idx j / (32 * lam)) := by
    intro j _
    have harg : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ idx j / (32 * lam) := by
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ j * (32 * lam)
          ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (d + s₀) := mul_le_mul_of_nonneg_left h32lam (by positivity)
        _ = (2 : ℝ) ^ idx j := by rw [← pow_add]; congr 1; simp only [idx]; omega
    have hwt : (1 / (144 * (2 : ℝ) ^ s₀)) * ((2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m)) *
        ((2 : ℝ) ^ j)⁻¹ ≤ (1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ idx j := by
      rw [show (1 / (144 * (2 : ℝ) ^ s₀)) * ((2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m)) * ((2 : ℝ) ^ j)⁻¹ =
            ((1 / 36 : ℝ) * ((2 : ℝ)⁻¹ ^ s₀ * (2 : ℝ)⁻¹ ^ j)) *
              ((2 : ℝ) ^ m / (4 * Φ ((2 : ℝ) ^ m))) by
            rw [inv_pow, inv_pow]
            have hp1 : (2 : ℝ) ^ s₀ ≠ 0 := by positivity
            have hp2 : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [hp1, hp2, hΦm_pos.ne']; ring,
          show (1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ idx j =
            ((1 / 36 : ℝ) * ((2 : ℝ)⁻¹ ^ s₀ * (2 : ℝ)⁻¹ ^ j)) * (2 : ℝ)⁻¹ ^ d by
            simp only [idx, pow_add]; ring]
      exact mul_le_mul_of_nonneg_left hinv_d (by positivity)
    calc ((1 / (144 * (2 : ℝ) ^ s₀)) * ((2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m))) *
            (Φ ((2 : ℝ) ^ j) / (2 : ℝ) ^ j)
        = ((1 / (144 * (2 : ℝ) ^ s₀)) * ((2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m)) *
            ((2 : ℝ) ^ j)⁻¹) * Φ ((2 : ℝ) ^ j) := by rw [div_eq_mul_inv]; ring
      _ ≤ ((1 / 36 : ℝ) * (2 : ℝ)⁻¹ ^ idx j) * Φ ((2 : ℝ) ^ idx j / (32 * lam)) :=
          mul_le_mul hwt (hΦ.monotoneOn (Set.mem_Ici.mpr (by positivity))
            (Set.mem_Ici.mpr (by positivity)) harg) (hΦ.nonneg (by positivity)) (by positivity)
  have hsum_le :
      ((1 / (144 * (2 : ℝ) ^ s₀)) * ((2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m))) *
          (∑ j ∈ Finset.Icc M₀ (m - (s₀ + 3)), Φ ((2 : ℝ) ^ j) / (2 : ℝ) ^ j) ≤ 1 := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm_ge).trans hsum_K
  have hmul_back := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : (0 : ℝ) ≤ 144 * (2 : ℝ) ^ s₀ * (Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m))
  have hcancel :
      (144 * (2 : ℝ) ^ s₀ * (Φ ((2 : ℝ) ^ m) / (2 : ℝ) ^ m)) *
          ((1 / (144 * (2 : ℝ) ^ s₀)) * ((2 : ℝ) ^ m / Φ ((2 : ℝ) ^ m))) = 1 := by
    have hp1 : (2 : ℝ) ^ s₀ ≠ 0 := by positivity
    have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hp1, hp2, hΦm_pos.ne']
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul_back
  exact hmul_back

private theorem geometric_lower_bound_of_sum_le
    {g : ℕ → ℝ} {M₀ r : ℕ} {K₀ : ℝ} (hK₀ : 1 < K₀)
    (hg_mono : ∀ i j, i ≤ j → g i ≤ g j) (hg_pos : 0 < g M₀)
    (hrec : ∀ m ≥ M₀ + r, ∑ j ∈ Finset.Icc M₀ (m - r), g j ≤ K₀ * g m) :
    ∃ c > 0, ∃ ρ > 1, ∀ d : ℕ, c * ρ ^ d ≤ g (M₀ + r + d) := by
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc M₀ m, g j
  let A : ℝ := K₀ + (r : ℝ)
  have hA1 : 1 < A := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; simp only [A]; linarith
  have hA_pos : 0 < A := zero_lt_one.trans hA1
  have hS_le : ∀ m ≥ M₀ + r, S m ≤ A * g m := by
    intro m hm
    have hsplit : Finset.Icc M₀ m = Finset.Icc M₀ (m - r) ∪ Finset.Ioc (m - r) m := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc M₀ (m - r)) (Finset.Ioc (m - r) m) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    have htail : ∑ j ∈ Finset.Ioc (m - r) m, g j ≤ (r : ℝ) * g m := by
      calc ∑ j ∈ Finset.Ioc (m - r) m, g j
          ≤ ∑ _ ∈ Finset.Ioc (m - r) m, g m :=
            Finset.sum_le_sum fun j hj ↦ hg_mono j m (Finset.mem_Ioc.mp hj).2
        _ = (r : ℝ) * g m := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            congr 1; exact_mod_cast (show (Finset.Ioc (m - r) m).card = r by
              rw [Nat.card_Ioc]; omega)
    have hS_eq : S m = ∑ j ∈ Finset.Icc M₀ (m - r), g j + ∑ j ∈ Finset.Ioc (m - r) m, g j := by
      simp only [S]; rw [hsplit, Finset.sum_union hdisj]
    have h1 := hrec m hm; simp only [A]; linarith
  let ρ : ℝ := A / (A - 1)
  have hρ : 1 < ρ := (one_lt_div (sub_pos.mpr hA1)).mpr (by linarith)
  have hstep : ∀ m ≥ M₀ + r, ρ * S m ≤ S (m + 1) := by
    intro m hm
    have hS_succ : S (m + 1) = S m + g (m + 1) := by
      simp only [S]
      rw [show Finset.Icc M₀ (m + 1) = insert (m + 1) (Finset.Icc M₀ m) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    have hle := hS_le (m + 1) (by omega)
    have hmul : A * S m ≤ (A - 1) * S (m + 1) := by nlinarith
    simp only [ρ]; rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hA1)]; linarith
  have hS_base : g M₀ ≤ S (M₀ + r) :=
    Finset.single_le_sum (fun j hj ↦ hg_pos.le.trans (hg_mono M₀ j (Finset.mem_Icc.mp hj).1))
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hS_grow : ∀ d : ℕ, ρ ^ d * S (M₀ + r) ≤ S (M₀ + r + d) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show M₀ + r + (d + 1) = (M₀ + r + d) + 1 by omega, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hρ).le).trans
        (hstep (M₀ + r + d) (by omega))
  refine ⟨g M₀ / A, div_pos hg_pos hA_pos, ρ, hρ, fun d ↦ ?_⟩
  have h1 : g M₀ * ρ ^ d ≤ A * g (M₀ + r + d) :=
    (by rw [mul_comm] : g M₀ * ρ ^ d = ρ ^ d * g M₀).trans_le
      ((mul_le_mul_of_nonneg_left hS_base (by positivity)).trans
        ((hS_grow d).trans (hS_le (M₀ + r + d) (by omega))))
  rw [div_mul_eq_mul_div, div_le_iff₀ hA_pos]; linarith

private theorem integrableOn_inv_Ioi_of_geometric_lower_bound
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) {T c ρ : ℝ} {M₁ : ℕ}
    (hT : 0 < T) (hΦT : 0 < Φ T) (hT_le : T ≤ (2 : ℝ) ^ M₁) (hc : 0 < c) (hρ : 1 < ρ)
    (hgrow : ∀ d : ℕ, c * ρ ^ d * (2 : ℝ) ^ (M₁ + d) ≤ Φ ((2 : ℝ) ^ (M₁ + d))) :
    IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioi T) volume := by
  have haesm_Ioi : AEStronglyMeasurable (fun t ↦ (Φ t)⁻¹) (volume.restrict (Set.Ioi T)) :=
    ((hΦ.continuousOn.mono fun t ht ↦ hT.le.trans (Set.mem_Ioi.mp ht).le).inv₀
      fun t ht ↦ (lt_of_lt_of_le hΦT
        (hΦ.monotoneOn hT.le (hT.le.trans ht.le) ht.le)).ne').aestronglyMeasurable measurableSet_Ioi
  have hint_init : IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioc T ((2 : ℝ) ^ M₁)) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (Φ T)⁻¹)).mono'
      (haesm_Ioi.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hΦt : Φ T ≤ Φ t := hΦ.monotoneOn hT.le (hT.le.trans ht.1.le) ht.1.le
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hΦT.le.trans hΦt))]; exact inv_anti₀ hΦT hΦt
  have hint_tail : IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioi ((2 : ℝ) ^ M₁)) volume := by
    let I : ℕ → Set ℝ := fun d ↦ Set.Ioc ((2 : ℝ) ^ (M₁ + d)) ((2 : ℝ) ^ (M₁ + d + 1))
    have hIoi_eq : Set.Ioi ((2 : ℝ) ^ M₁) = ⋃ d : ℕ, I d := by
      ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, I, Set.mem_Ioc]
      refine ⟨fun ht ↦ ?_, fun ⟨d, h1, _⟩ ↦
        lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega)) h1⟩
      have hex : ∃ d : ℕ, t ≤ (2 : ℝ) ^ (M₁ + d + 1) := by
        obtain ⟨d, hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop t).exists
        exact ⟨d, hd.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
      classical
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      cases hd0 : Nat.find hex with
      | zero => simpa using ht
      | succ d' =>
        have hlt := Nat.find_min hex (show d' < Nat.find hex by omega)
        push Not at hlt; simpa [Nat.add_assoc] using hlt
    have hpiece : ∀ d : ℕ, ∫⁻ t in I d, ‖(Φ t)⁻¹‖ₑ ≤ ENNReal.ofReal (c⁻¹ * ρ⁻¹ ^ d) := by
      intro d
      have hbd : ∀ t ∈ I d, ‖(Φ t)⁻¹‖ₑ ≤
          ENNReal.ofReal (c⁻¹ * ρ⁻¹ ^ d * ((2 : ℝ) ^ (M₁ + d))⁻¹) := by
        intro t ht
        have hbase_pos : 0 < c * ρ ^ d * (2 : ℝ) ^ (M₁ + d) := by positivity
        have hΦt : c * ρ ^ d * (2 : ℝ) ^ (M₁ + d) ≤ Φ t :=
          (hgrow d).trans (hΦ.monotoneOn (Set.mem_Ici.mpr (by positivity))
            (Set.mem_Ici.mpr ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M₁ + d)).trans ht.1.le))
            ht.1.le)
        rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr (hbase_pos.le.trans hΦt))]
        exact ENNReal.ofReal_le_ofReal ((inv_anti₀ hbase_pos hΦt).trans_eq
          (by rw [mul_inv, mul_inv, inv_pow]))
      calc ∫⁻ t in I d, ‖(Φ t)⁻¹‖ₑ
          ≤ ∫⁻ _ in I d, ENNReal.ofReal (c⁻¹ * ρ⁻¹ ^ d * ((2 : ℝ) ^ (M₁ + d))⁻¹) :=
            setLIntegral_mono' measurableSet_Ioc hbd
        _ = ENNReal.ofReal (c⁻¹ * ρ⁻¹ ^ d * ((2 : ℝ) ^ (M₁ + d))⁻¹) *
            ENNReal.ofReal ((2 : ℝ) ^ (M₁ + d)) := by
            rw [setLIntegral_const]; simp only [I, Real.volume_Ioc]; congr 2; rw [pow_succ']; ring
        _ = ENNReal.ofReal (c⁻¹ * ρ⁻¹ ^ d) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc,
              inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (M₁ + d) ≠ 0), mul_one]
    have hsumm : Summable (fun d : ℕ ↦ c⁻¹ * ρ⁻¹ ^ d) :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)).mul_left c⁻¹
    refine ⟨haesm_Ioi.mono_set (Set.Ioi_subset_Ioi hT_le), ?_⟩
    change ∫⁻ t in Set.Ioi ((2 : ℝ) ^ M₁), ‖(Φ t)⁻¹‖ₑ < ⊤
    calc ∫⁻ t in Set.Ioi ((2 : ℝ) ^ M₁), ‖(Φ t)⁻¹‖ₑ
        = ∫⁻ t in ⋃ d : ℕ, I d, ‖(Φ t)⁻¹‖ₑ := by rw [hIoi_eq]
      _ ≤ ∑' d : ℕ, ∫⁻ t in I d, ‖(Φ t)⁻¹‖ₑ := MeasureTheory.lintegral_iUnion_le _ _
      _ ≤ ∑' d : ℕ, ENNReal.ofReal (c⁻¹ * ρ⁻¹ ^ d) := tsum_le_tsum (Pi.le_def.mpr hpiece)
      _ = ENNReal.ofReal (∑' d : ℕ, c⁻¹ * ρ⁻¹ ^ d) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT_le]; exact hint_init.union hint_tail

/-- General divergence theorem for Eq. (3.7) of `main.tex`:
for any `IsPaperYoungFunction Φ` and `T > 0` with `0 < Φ T` such that
`\int_T^\infty dt / \Phi(t) = \infty`, the ratio `‖D_{2^n}^T‖_Φ / ‖D_{2^n}^W‖_Φ` is unbounded
as `n → ∞`. -/
theorem not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) {T : ℝ} (hT : 0 < T) (hΦT : 0 < Φ T)
    (hdiv : ¬ IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioi T) volume) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      luxemburgNormUnit Φ (trigDirichletPoly n) ≤
        C * luxemburgNormUnit Φ (walshDirichletPoly n) := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC' : ∀ n : ℕ, 1 ≤ n →
      luxemburgNormUnit Φ (trigDirichletPoly n) ≤
        C' * luxemburgNormUnit Φ (walshDirichletPoly n) := fun n hn ↦
    (hC n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (luxemburgNormUnit_nonneg Φ _))
  obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ :=
    Metric.continuousWithinAt_iff.mp (hΦ.continuousOn 0 (Set.mem_Ici.mpr le_rfl))
      (1 / 2) (by norm_num)
  have hsmall : ∀ y ≥ 0, y < δ₀ → Φ y < 1 / 2 := fun y hy hlt ↦ by
    have h := hδ₀_cont (Set.mem_Ici.mpr hy)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hy]; exact hlt)
    rwa [hΦ.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hΦ.nonneg hy)] at h
  obtain ⟨s₀, hs₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (288 * C')).exists
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hΦ.tendsto_div_atTop.eventually_ge_atTop (max 4 (2 / δ₀)))
  obtain ⟨M₀, hM₀_pow⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (max B T)).exists
  have hM₀ : ∀ j ≥ M₀, max 4 (2 / δ₀) ≤ Φ ((2 : ℝ) ^ j) / (2 : ℝ) ^ j := fun j hj ↦
    hB ((2 : ℝ) ^ j) ((le_max_left B T).trans
      (hM₀_pow.trans (pow_le_pow_right₀ (by norm_num) hj)))
  obtain ⟨c, hc, ρ, hρ, hgrow_div⟩ := geometric_lower_bound_of_sum_le
    (by have : (1 : ℝ) ≤ (2 : ℝ) ^ s₀ := one_le_pow₀ (by norm_num); linarith :
      (1 : ℝ) < 144 * (2 : ℝ) ^ s₀)
    (fun i j hij ↦ div_mono_of_isPaperYoungFunction hΦ (by positivity)
      (pow_le_pow_right₀ (by norm_num) hij))
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) ((le_max_left _ _).trans (hM₀ M₀ le_rfl)))
    (fun m hm ↦ sum_dyadic_phi_div_le_of_bdd_ratio hΦ hδ₀ hsmall (le_max_right C 1) hC' hs₀ hM₀ hm)
  exact hdiv (integrableOn_inv_Ioi_of_geometric_lower_bound hΦ hT hΦT
    ((le_max_right B T).trans (hM₀_pow.trans (pow_le_pow_right₀ (by norm_num) (by omega))))
    hc hρ fun d ↦ (le_div_iff₀ (by positivity)).mp (hgrow_div d))

/-- Specialization of `not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi` to
`T = 1`: for any `IsPaperYoungFunction Φ` with `0 < Φ 1` and `\int_1^\infty dt / \Phi(t) = \infty`,
the ratio `‖D_{2^n}^T‖_Φ / ‖D_{2^n}^W‖_Φ` is unbounded. -/
theorem not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi_one
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) (hΦ1 : 0 < Φ 1)
    (hdiv : ¬ IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioi 1) volume) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      luxemburgNormUnit Φ (trigDirichletPoly n) ≤
        C * luxemburgNormUnit Φ (walshDirichletPoly n) :=
  not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi hΦ zero_lt_one hΦ1 hdiv

end DirichletPolynomials

end Papers.arxiv_2212_05431
