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

public import Papers.arxiv_2208_14359.TruncatedGaussKuzmin
public import PaperLib.Algebra.GeneralisedGaussKuzmin.KhinchinLaw

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Khinchin Constant and Partial-Quotient Geometric Means

Formalizes Section 5 ("Khinchin's constant") and the almost-everywhere metric theorems T1--T2
from Section 6 ("The Role of Randomness") of Sibbertsen, Lampert, Müller, and Taktikos (*Do
algebraic numbers follow Khinchin's Law?*, `arXiv:2208.14359v1`) under standard Lean axioms:

1. **Truncated Khinchin constant `truncKhinchinConstant` (`KC(maxn)`)**: defines
   `KC(1) = 1` and `KC(M) = ∏ k ∈ Icc 2 M, k ^ (P_{truncK}(k; M))` (`M ≥ 2`), with `KC(0) = 0`.
   Proves `log (truncKhinchinConstant M) = truncKhinchinLogConstant M`, strict positivity, and
   strict monotonicity `truncKhinchinConstant M < truncKhinchinConstant (M + 1)` for `1 ≤ M` via
   strict excess of the truncated weights and log-convexity / positivity of tail increments.
2. **Upper bound & convergence to Khinchin's constant `K₀`**: proves
   `truncKhinchinConstant M < GenContFract.khinchinConstant` for all `1 ≤ M` and
   `Tendsto truncKhinchinConstant atTop (𝓝 GenContFract.khinchinConstant)` by proving
   `truncKhinchinLogConstant M → GenContFract.khinchinLogConstant`.
3. **Finite partial-quotient geometric means `partialQuotientGeomMean a n`** (`GM(a, n)`): defines
   `(∏ j ∈ range n, a.partialQuotient j) ^ (1 / n)` for `n ≥ 1` (`0` at `n = 0`), bridges to
   `GenContFract.ae_tendsto_geomMean_partialQuotient` (`GM → K₀` almost everywhere on `[0, 1)`),
   and proves the non-convergence witness at `√2 - 1`.
4. **Theorems T1 and T2**: exposes `theoremT1_khinchinLaw` and
   `theoremT2_khinchinGeometricMean` directly from `GenContFract.ae_tendsto_freq_partialQuotient`
   and `GenContFract.ae_tendsto_geomMean_partialQuotient`.

## Main declarations

- `truncKhinchinLogConstant`, `truncKhinchinConstant` (`KC`)
- `truncKhinchinConstant_one`, `truncKhinchinConstant_pos`,
  `truncKhinchinConstant_strictMono_from_one`, `truncKhinchinConstant_lt_khinchinConstant`,
  `tendsto_truncKhinchinConstant`
- `partialQuotientGeomMean` (`GM`), `partialQuotientGeomMean_irrational_pos`,
  `theoremT1_khinchinLaw`, `theoremT2_khinchinGeometricMean`
- `truncKhinchinConstant_and_geomMean_witness`

## Source correspondence

- Section 5 (`arXiv:2208.14359v1`): `truncKhinchinConstant`, `truncKhinchinConstant_one`,
  `truncKhinchinConstant_strictMono_from_one`, `truncKhinchinConstant_lt_khinchinConstant`,
  `tendsto_truncKhinchinConstant`, `partialQuotientGeomMean`.
- Section 6 (`arXiv:2208.14359v1`): Theorem T1 (`theoremT1_khinchinLaw`), Theorem T2
  (`theoremT2_khinchinGeometricMean`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter GenContFract MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2208_14359

/-! ### 1. Truncated Khinchin Log-Constant and `KC(maxn)` -/

/-- Logarithmic form `∑ k ∈ Finset.Icc 1 maxn, truncGaussKuzminProb maxn k * Real.log k`
of the truncated Khinchin constant (`0` when `maxn = 0`). -/
noncomputable def truncKhinchinLogConstant (maxn : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 maxn, truncGaussKuzminProb maxn k * Real.log (k : ℝ)

theorem truncKhinchinLogConstant_def (maxn : ℕ) :
    truncKhinchinLogConstant maxn =
      ∑ k ∈ Finset.Icc 1 maxn, truncGaussKuzminProb maxn k * Real.log (k : ℝ) := rfl

@[simp, grind =] theorem truncKhinchinLogConstant_zero : truncKhinchinLogConstant 0 = 0 := by
  simp [truncKhinchinLogConstant_def]

@[simp, grind =] theorem truncKhinchinLogConstant_one : truncKhinchinLogConstant 1 = 0 := by
  simp [truncKhinchinLogConstant_def]

/-- Truncated Khinchin constant `KC(maxn)`:
`0` for `maxn = 0`, `1` for `maxn = 1`, and `∏ k ∈ Finset.Icc 2 maxn, (k : ℝ) ^ GKT_maxn(k)`
for `maxn ≥ 2`. -/
noncomputable def truncKhinchinConstant (maxn : ℕ) : ℝ :=
  if maxn = 0 then 0 else
    if maxn = 1 then 1 else
      ∏ k ∈ Finset.Icc 2 maxn, (k : ℝ) ^ truncGaussKuzminProb maxn k

theorem truncKhinchinConstant_def (maxn : ℕ) :
    truncKhinchinConstant maxn =
      if maxn = 0 then 0 else
        if maxn = 1 then 1 else
          ∏ k ∈ Finset.Icc 2 maxn, (k : ℝ) ^ truncGaussKuzminProb maxn k := rfl

@[simp, grind =] theorem truncKhinchinConstant_zero : truncKhinchinConstant 0 = 0 := by
  simp [truncKhinchinConstant_def]

@[simp, grind =] theorem truncKhinchinConstant_one : truncKhinchinConstant 1 = 1 := by
  simp [truncKhinchinConstant_def]

theorem truncKhinchinConstant_eq_prod_of_two_le {maxn : ℕ} (h : 2 ≤ maxn) :
    truncKhinchinConstant maxn =
      ∏ k ∈ Finset.Icc 2 maxn, (k : ℝ) ^ truncGaussKuzminProb maxn k := by
  rw [truncKhinchinConstant_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Strict positivity of `truncKhinchinConstant maxn` for `1 ≤ maxn`. -/
theorem truncKhinchinConstant_pos {maxn : ℕ} (hmax : 1 ≤ maxn) :
    0 < truncKhinchinConstant maxn := by
  rcases Nat.eq_or_lt_of_le hmax with rfl | h2
  · simp
  · rw [truncKhinchinConstant_eq_prod_of_two_le h2]
    exact Finset.prod_pos fun k hk ↦
      Real.rpow_pos_of_pos (by exact_mod_cast (by
        have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)) _

/-- Exponential identity `truncKhinchinConstant maxn = exp (truncKhinchinLogConstant maxn)`
for `1 ≤ maxn`. -/
theorem truncKhinchinConstant_eq_exp {maxn : ℕ} (hmax : 1 ≤ maxn) :
    truncKhinchinConstant maxn = Real.exp (truncKhinchinLogConstant maxn) := by
  rcases Nat.eq_or_lt_of_le hmax with rfl | h2
  · simp
  · rw [truncKhinchinConstant_eq_prod_of_two_le h2, truncKhinchinLogConstant_def]
    have h1 : Finset.Icc 1 maxn = insert 1 (Finset.Icc 2 maxn) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one, mul_zero, zero_add,
      Real.exp_sum]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < k)), mul_comm]

/-- Logarithm of `truncKhinchinConstant maxn` equals `truncKhinchinLogConstant maxn` for
`1 ≤ maxn`. -/
theorem log_truncKhinchinConstant {maxn : ℕ} (hmax : 1 ≤ maxn) :
    Real.log (truncKhinchinConstant maxn) = truncKhinchinLogConstant maxn := by
  rw [truncKhinchinConstant_eq_exp hmax, Real.log_exp]

/-! ### 2. Strict Monotonicity, Upper Bound, and Convergence to `K₀` -/

private lemma truncKhinchinLogConstant_eq_weighted_avg {M : ℕ} (hM : 1 ≤ M) :
    truncKhinchinLogConstant M =
      (∑ k ∈ Finset.Icc 1 M, GenContFract.gaussKuzminProb k * Real.log (k : ℝ)) /
        truncGaussKuzminNorm M := by
  rw [truncKhinchinLogConstant_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [truncGaussKuzminProb_of_mem hM hk.1 hk.2]
  ring

private lemma log_succ_gt_sum_weighted_div {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 M, GenContFract.gaussKuzminProb k * Real.log (k : ℝ)) /
        truncGaussKuzminNorm M <
      Real.log ((M : ℝ) + 1) := by
  have hZ_pos : 0 < truncGaussKuzminNorm M := truncGaussKuzminNorm_pos hM
  rw [div_lt_iff₀ hZ_pos, truncGaussKuzminNorm_eq_sum, Finset.mul_sum]
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨1, h1_mem, ?_⟩
  · have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hlog_lt : Real.log (k : ℝ) < Real.log ((M : ℝ) + 1) :=
      Real.log_lt_log (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
        (by exact_mod_cast (by omega : k < M + 1))
    exact (mul_le_mul_of_nonneg_left hlog_lt.le
      (GenContFract.gaussKuzminProb_nonneg k)).trans_eq (mul_comm _ _)
  · have hlog_lt : Real.log ((1 : ℕ) : ℝ) < Real.log ((M : ℝ) + 1) :=
      Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 1 < M + 1))
    rw [Nat.cast_one] at hlog_lt ⊢
    exact (mul_lt_mul_of_pos_left hlog_lt
      (GenContFract.gaussKuzminProb_pos le_rfl)).trans_eq (mul_comm _ _)

/-- Strict monotonicity of the logarithmic truncated Khinchin constant for `1 ≤ M`. -/
theorem truncKhinchinLogConstant_strictMono_from_one :
    ∀ {M N : ℕ}, 1 ≤ M → M < N → truncKhinchinLogConstant M < truncKhinchinLogConstant N := by
  have hstep : ∀ M : ℕ, 1 ≤ M →
      truncKhinchinLogConstant M < truncKhinchinLogConstant (M + 1) := fun M hM ↦ by
    rw [truncKhinchinLogConstant_eq_weighted_avg hM,
      truncKhinchinLogConstant_eq_weighted_avg (by omega : 1 ≤ M + 1)]
    let S : ℝ := ∑ k ∈ Finset.Icc 1 M, GenContFract.gaussKuzminProb k * Real.log (k : ℝ)
    let Z : ℝ := truncGaussKuzminNorm M
    let p : ℝ := GenContFract.gaussKuzminProb (M + 1)
    let L : ℝ := Real.log ((M : ℝ) + 1)
    have hZ_pos : 0 < Z := truncGaussKuzminNorm_pos hM
    have hp_pos : 0 < p := GenContFract.gaussKuzminProb_pos (by omega)
    have hZ1_eq : truncGaussKuzminNorm (M + 1) = Z + p := by
      have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [truncGaussKuzminNorm_eq_sum (M + 1), hsplit, Finset.sum_insert (by simp)]
      have hZ_sum : ∑ k ∈ Finset.Icc 1 M, GenContFract.gaussKuzminProb k = Z :=
        (truncGaussKuzminNorm_eq_sum M).symm
      rw [hZ_sum, add_comm]
    have hS1_eq :
        ∑ k ∈ Finset.Icc 1 (M + 1), GenContFract.gaussKuzminProb k * Real.log (k : ℝ) =
          S + p * L := by
      have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      push_cast; ring
    change S / Z <
      (∑ k ∈ Finset.Icc 1 (M + 1), GenContFract.gaussKuzminProb k * Real.log (k : ℝ)) /
        truncGaussKuzminNorm (M + 1)
    rw [hZ1_eq, hS1_eq]
    have havg : S / Z < L := log_succ_gt_sum_weighted_div hM
    have hSL : S < L * Z := (div_lt_iff₀ hZ_pos).mp havg
    rw [div_lt_div_iff₀ hZ_pos (by linarith)]
    nlinarith
  intro M N hM hMN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hMN) with hlt | rfl
    · exact (ih hlt).trans (hstep N (by omega))
    · exact hstep M hM

/-- **Strict monotonicity of `KC(maxn)`**: `truncKhinchinConstant M < truncKhinchinConstant N`
for `1 ≤ M < N`. -/
theorem truncKhinchinConstant_strictMono_from_one {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    truncKhinchinConstant M < truncKhinchinConstant N := by
  rw [truncKhinchinConstant_eq_exp hM, truncKhinchinConstant_eq_exp (hM.trans hMN.le)]
  exact Real.exp_lt_exp.mpr (truncKhinchinLogConstant_strictMono_from_one hM hMN)

/-- Convergence of the truncated logarithmic constants:
`truncKhinchinLogConstant M → GenContFract.khinchinLogConstant`. -/
theorem tendsto_truncKhinchinLogConstant :
    Tendsto truncKhinchinLogConstant atTop (𝓝 GenContFract.khinchinLogConstant) := by
  have hsum : Summable (fun k : ℕ ↦ GenContFract.gaussKuzminProb k * Real.log k) :=
    GenContFract.summable_gaussKuzminProb_mul_log
  have htsum : (∑' k : ℕ, GenContFract.gaussKuzminProb k * Real.log k) =
      GenContFract.khinchinLogConstant :=
    GenContFract.khinchinLogConstant_def.symm
  have hrange : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1), GenContFract.gaussKuzminProb k * Real.log k)
      atTop (𝓝 GenContFract.khinchinLogConstant) := by
    rw [← htsum]
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hIcc : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, GenContFract.gaussKuzminProb k * Real.log k)
      atTop (𝓝 GenContFract.khinchinLogConstant) := by
    refine hrange.congr fun M ↦ ?_
    have h0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp), GenContFract.gaussKuzminProb_zero, zero_mul, zero_add]
  have hnorm : Tendsto truncGaussKuzminNorm atTop (𝓝 1) := by
    have heq : truncGaussKuzminNorm = fun M : ℕ ↦
        1 - Real.logb 2 ((2 + (M : ℝ)) / (1 + (M : ℝ))) := funext truncGaussKuzminNorm_def
    rw [heq]
    have hlim : Tendsto (fun M : ℕ ↦ (2 + (M : ℝ)) / (1 + (M : ℝ))) atTop (𝓝 1) := by
      have hrw : (fun M : ℕ ↦ (2 + (M : ℝ)) / (1 + (M : ℝ))) =
          fun M : ℕ ↦ (1 : ℝ) + ((M : ℝ) + 1)⁻¹ := by
        ext M
        have h : (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h]; ring
      rw [hrw]
      have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hinv
    have hlogb : Tendsto (fun M : ℕ ↦ Real.logb 2 ((2 + (M : ℝ)) / (1 + (M : ℝ))))
        atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.log x / Real.log 2) 1 :=
        (Real.continuousAt_log one_ne_zero).div_const _
      have hcmp : Tendsto (fun M : ℕ ↦ Real.log ((2 + (M : ℝ)) / (1 + (M : ℝ))) / Real.log 2)
          atTop (𝓝 (Real.log 1 / Real.log 2)) := hc.tendsto.comp hlim
      simpa [Real.logb, Real.log_one, zero_div] using hcmp
    simpa using tendsto_const_nhds.sub hlogb
  have hdiv : Tendsto (fun M : ℕ ↦
      (∑ k ∈ Finset.Icc 1 M, GenContFract.gaussKuzminProb k * Real.log (k : ℝ)) /
        truncGaussKuzminNorm M)
      atTop (𝓝 (GenContFract.khinchinLogConstant / 1)) :=
    hIcc.div hnorm one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact (truncKhinchinLogConstant_eq_weighted_avg hM).symm

/-- **Convergence of `KC(maxn)` to Khinchin's constant**:
`Tendsto truncKhinchinConstant atTop (𝓝 GenContFract.khinchinConstant)`. -/
theorem tendsto_truncKhinchinConstant :
    Tendsto truncKhinchinConstant atTop (𝓝 GenContFract.khinchinConstant) := by
  have hexp : Tendsto (fun M : ℕ ↦ Real.exp (truncKhinchinLogConstant M)) atTop
      (𝓝 (Real.exp GenContFract.khinchinLogConstant)) :=
    Real.continuous_exp.continuousAt.tendsto.comp tendsto_truncKhinchinLogConstant
  rw [← GenContFract.khinchinConstant_def] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact (truncKhinchinConstant_eq_exp hM).symm

/-- **Strict upper bound `KC(M) < K₀`** for every `M ≥ 1`. -/
theorem truncKhinchinConstant_lt_khinchinConstant {M : ℕ} (hM : 1 ≤ M) :
    truncKhinchinConstant M < GenContFract.khinchinConstant := by
  have hle : truncKhinchinConstant (M + 1) ≤ GenContFract.khinchinConstant := by
    refine ge_of_tendsto tendsto_truncKhinchinConstant ?_
    filter_upwards [eventually_ge_atTop (M + 1)] with N hN
    rcases Nat.eq_or_lt_of_le hN with rfl | hlt
    · exact le_rfl
    · exact (truncKhinchinConstant_strictMono_from_one (by omega) hlt).le
  exact (truncKhinchinConstant_strictMono_from_one hM (Nat.lt_succ_self M)).trans_le hle

/-! ### 3. Finite Partial-Quotient Geometric Means and Theorems T1, T2 -/

/-- Finite geometric mean `GM(a, n) = (∏ j ∈ Finset.range n, (a.partialQuotient j : ℝ)) ^ (1 / n)`
of the first `n` partial quotients of `a : ℝ` (`0` when `n = 0`). -/
noncomputable def partialQuotientGeomMean (a : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (∏ j ∈ Finset.range n, (a.partialQuotient j : ℝ)) ^ ((n : ℝ)⁻¹)

theorem partialQuotientGeomMean_def (a : ℝ) (n : ℕ) :
    partialQuotientGeomMean a n =
      if n = 0 then 0 else (∏ j ∈ Finset.range n, (a.partialQuotient j : ℝ)) ^ ((n : ℝ)⁻¹) :=
  rfl

@[simp, grind =] theorem partialQuotientGeomMean_zero (a : ℝ) :
    partialQuotientGeomMean a 0 = 0 := by simp [partialQuotientGeomMean_def]

theorem partialQuotientGeomMean_of_pos (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    partialQuotientGeomMean a n =
      (∏ j ∈ Finset.range n, (a.partialQuotient j : ℝ)) ^ ((n : ℝ)⁻¹) := by
  rw [partialQuotientGeomMean_def, ite_eq_right (by omega)]

/-- Strict positivity of `partialQuotientGeomMean a n` for irrational `a` and `1 ≤ n`. -/
theorem partialQuotientGeomMean_irrational_pos {a : ℝ} (ha : Irrational a) {n : ℕ}
    (hn : 1 ≤ n) : 0 < partialQuotientGeomMean a n := by
  rw [partialQuotientGeomMean_of_pos a hn]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦
    Nat.cast_pos.mpr (ha.one_le_partialQuotient j)) _

/-- **Theorem T1 (Khinchin's Law)**: for Lebesgue-almost every `x ∈ [0, 1)`, every `k ≥ 1` has
empirical partial-quotient frequency converging to `GenContFract.gaussKuzminProb k`. -/
theorem theoremT1_khinchinLaw :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun N : ℕ ↦ empiricalDigitProb x N k) atTop
          (𝓝 (GenContFract.gaussKuzminProb k)) := by
  filter_upwards [GenContFract.ae_tendsto_freq_partialQuotient] with x hx k hk
  refine (hx k hk).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [empiricalDigitProb_def, ite_eq_right (by omega)]

/-- **Theorem T2 (Khinchin's Geometric-Mean Theorem)**: for Lebesgue-almost every `x ∈ [0, 1)`,
`partialQuotientGeomMean x n → GenContFract.khinchinConstant`. -/
theorem theoremT2_khinchinGeometricMean :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (partialQuotientGeomMean x) atTop (𝓝 GenContFract.khinchinConstant) := by
  filter_upwards [GenContFract.ae_tendsto_geomMean_partialQuotient] with x hx
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (partialQuotientGeomMean_of_pos x hn).symm

/-- Non-vacuity and separation witness for `KC(M)` and `GM(x, n)`: `KC(1) = 1 < KC(2) < K₀`,
`KC(M) → K₀`, there exists `x ∈ [0, 1)` satisfying both T1 and T2, while `√2 - 1 ∈ [0, 1)` has
constant partial quotients `2` and geometric mean converging to `2 ≠ K₀`. -/
theorem truncKhinchinConstant_and_geomMean_witness :
    (truncKhinchinConstant 1 = 1 ∧
      truncKhinchinConstant 1 < truncKhinchinConstant 2 ∧
      truncKhinchinConstant 2 < GenContFract.khinchinConstant ∧
      Tendsto truncKhinchinConstant atTop (𝓝 GenContFract.khinchinConstant)) ∧
    (∃ x ∈ Ico (0 : ℝ) 1,
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun N : ℕ ↦ empiricalDigitProb x N k) atTop
          (𝓝 (GenContFract.gaussKuzminProb k))) ∧
      Tendsto (partialQuotientGeomMean x) atTop (𝓝 GenContFract.khinchinConstant)) ∧
    (∃ y ∈ Ico (0 : ℝ) 1,
      ¬ Tendsto (partialQuotientGeomMean y) atTop (𝓝 GenContFract.khinchinConstant)) := by
  refine ⟨⟨truncKhinchinConstant_one,
    truncKhinchinConstant_strictMono_from_one le_rfl (by omega),
    truncKhinchinConstant_lt_khinchinConstant (by omega),
    tendsto_truncKhinchinConstant⟩, ?_, ?_⟩
  · have hcomb : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), x ∈ Ico (0 : ℝ) 1 ∧
        (∀ k : ℕ, 1 ≤ k →
          Tendsto (fun N : ℕ ↦ empiricalDigitProb x N k) atTop
            (𝓝 (GenContFract.gaussKuzminProb k))) ∧
        Tendsto (partialQuotientGeomMean x) atTop (𝓝 GenContFract.khinchinConstant) :=
      (ae_restrict_mem measurableSet_Ico).and
        (theoremT1_khinchinLaw.and theoremT2_khinchinGeometricMean)
    have hne : (volume.restrict (Ico (0 : ℝ) 1)) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (· (Ico (0 : ℝ) 1)) h0
      rw [Measure.restrict_apply_self, Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at h1
      simp at h1
    have : NeZero (volume.restrict (Ico (0 : ℝ) 1)) := ⟨hne⟩
    exact hcomb.exists
  · have hlo : (1.41 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    let y : ℝ := √2 - 1
    have hy01 : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hy_irr : Irrational y := by
      have h1 : (√2 - 1 : ℝ) = √2 + ((-1 : ℤ) : ℝ) := by push_cast; ring
      change Irrational (√2 - 1)
      rw [h1]
      exact irrational_sqrt_two.add_intCast (-1)
    have hpq2 : ∀ j : ℕ, y.partialQuotient j = 2 := fun j ↦ by
      rw [GenContFract.partialQuotient_eq_cfDigit_of_mem_Ico hy01 hy_irr j]
      have hinv : (√2 - 1)⁻¹ = √2 + 1 := by
        have hne : √2 - 1 ≠ 0 := by linarith
        field_simp [hne]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hfl2 : ⌊√2 + 1⌋ = 2 := by
        rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
      have hrec : ∀ m : ℕ, GenContFract.gaussMap^[m] (√2 - 1) = √2 - 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih, GenContFract.gaussMap_eq_fract_inv, hinv,
            Int.fract, hfl2]
          push_cast; ring
      rw [GenContFract.cfDigit_succ]
      change (GenContFract.gaussDigit (GenContFract.gaussMap^[j] (√2 - 1))).toNat = 2
      rw [hrec j, GenContFract.gaussDigit_eq_floor_inv, hinv, hfl2]
      rfl
    refine ⟨y, hy01, fun ht ↦ ?_⟩
    have hgm : ∀ᶠ n : ℕ in atTop, partialQuotientGeomMean y n = 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [partialQuotientGeomMean_of_pos y hn]
      simp_rw [hpq2, Nat.cast_ofNat, Finset.prod_const, Finset.card_range]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', Real.rpow_one]
    have h2 : Tendsto (partialQuotientGeomMean y) atTop (𝓝 2) :=
      tendsto_const_nhds.congr' (hgm.mono fun _ h ↦ h.symm)
    exact GenContFract.khinchinConstant_gt_two.ne' (tendsto_nhds_unique ht h2)

end Papers.arxiv_2208_14359
