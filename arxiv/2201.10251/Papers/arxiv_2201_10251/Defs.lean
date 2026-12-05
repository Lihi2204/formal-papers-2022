module

/- Source paper attribution (adapted work):
Vern I. Paulsen and Dinesh Singh,
"A Simple Proof of Bohr's Inequality", arXiv:2201.10251 (2022-01-25),
https://arxiv.org/abs/2201.10251.
Copyright © 2022 Vern I. Paulsen and Dinesh Singh.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.DiskAlgebra

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Taylor Coefficients, Bohr Majorant, and Preliminary Observations (`arXiv:2201.10251`)

This module introduces the Maclaurin coefficients `Papers.arxiv_2201_10251.taylorCoeff`, the Bohr
majorant series `Papers.arxiv_2201_10251.majorant` (and its extended-nonnegative counterpart
`Papers.arxiv_2201_10251.ennrealMajorant` avoiding real `tsum` zero-truncation outside the unit
disc) on the complex disc algebra `Complex.DiskAlgebra`, proves the Cauchy product formula for
products in `Complex.DiskAlgebra`, and establishes the two elementary properties of $M(f, r)$ from
Section 2 of Vern I. Paulsen and Dinesh Singh, *A Simple Proof of Bohr's Inequality*
(`arXiv:2201.10251`).

## Main declarations

* `Papers.arxiv_2201_10251.taylorCoeff`, `Papers.arxiv_2201_10251.taylorCoeff_def`,
  `Papers.arxiv_2201_10251.taylorCoeff_zero`, `Papers.arxiv_2201_10251.taylorCoeff_add`,
  `Papers.arxiv_2201_10251.taylorCoeff_sub`, `Papers.arxiv_2201_10251.taylorCoeff_neg`,
  `Papers.arxiv_2201_10251.taylorCoeff_smul`, `Papers.arxiv_2201_10251.taylorCoeff_real_smul`,
  `Papers.arxiv_2201_10251.taylorCoeff_algebraMap`,
  `Papers.arxiv_2201_10251.taylorCoeff_mul`, `Papers.arxiv_2201_10251.taylorCoeff_mul_range`:
  Maclaurin coefficients of elements of `Complex.DiskAlgebra`, their linearity, and Cauchy product
  formula.
* `Papers.arxiv_2201_10251.majorant`, `Papers.arxiv_2201_10251.ennrealMajorant`: real-valued
  and $\mathbb{R}_{\ge 0}^\infty$-valued Bohr majorants $M(f, r) = \sum_{n=0}^\infty |a_n| r^n$.
* `Papers.arxiv_2201_10251.majorant_add_smul_le`,
  `Papers.arxiv_2201_10251.ennrealMajorant_add_smul_le`,
  `Papers.arxiv_2201_10251.majorant_finset_sum_smul_le`,
  `Papers.arxiv_2201_10251.majorant_convexCombination_le_one`:
  Preliminary observation (1) ($M(\alpha f + \beta g, r) \le |\alpha| M(f, r) + |\beta| M(g, r)$)
  and convexity over finite convex combinations.
* `Papers.arxiv_2201_10251.majorant_mul_le`,
  `Papers.arxiv_2201_10251.ennrealMajorant_mul_le`,
  `Papers.arxiv_2201_10251.majorant_finset_prod_le`,
  `Papers.arxiv_2201_10251.majorant_multiset_prod_le`:
  Preliminary observation (2) ($M(fg, r) \le M(f, r) M(g, r)$ for $0 \le r < 1$, and
  unconditionally in $\mathbb{R}_{\ge 0}^\infty$ for all $0 \le r$) and finite-product extensions.

## Source correspondence

* `main.tex` (Section 2, Preliminary observations, lines 42–50):
  - $M(f, r) = \sum_{n=0}^\infty |a_n| r^n$: `Papers.arxiv_2201_10251.taylorCoeff`,
    `Papers.arxiv_2201_10251.majorant`, `Papers.arxiv_2201_10251.ennrealMajorant`.
  - Observation (1): `Papers.arxiv_2201_10251.majorant_add_smul_le`,
    `Papers.arxiv_2201_10251.ennrealMajorant_add_smul_le`,
    `Papers.arxiv_2201_10251.majorant_finset_sum_smul_le`,
    `Papers.arxiv_2201_10251.majorant_convexCombination_le_one`.
  - Observation (2): `Papers.arxiv_2201_10251.majorant_mul_le`,
    `Papers.arxiv_2201_10251.ennrealMajorant_mul_le`,
    `Papers.arxiv_2201_10251.majorant_finset_prod_le`,
    `Papers.arxiv_2201_10251.majorant_multiset_prod_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_10251

open Complex Filter Metric Set
open scoped ENNReal Finset.Nat NNReal

/-! ### Section 1: Taylor Coefficients on `Complex.DiskAlgebra` -/

section TaylorCoefficients

/-- The $n$-th Maclaurin (Taylor at `0`) coefficient $a_n$ of an element `f : Complex.DiskAlgebra`.
-/
noncomputable def taylorCoeff (f : DiskAlgebra) (n : ℕ) : ℂ :=
  taylorCoeffAtZero (diskZeroExtend f.1) n

/-- Definitional expansion of `Papers.arxiv_2201_10251.taylorCoeff`. -/
lemma taylorCoeff_def (f : DiskAlgebra) (n : ℕ) :
    taylorCoeff f n = taylorCoeffAtZero (diskZeroExtend f.1) n := by rfl

/-- Explicit iterated-derivative formula `a_n(f) = (n!)⁻¹ * f^(n)(0)`. -/
lemma taylorCoeff_eq_iteratedDeriv (f : DiskAlgebra) (n : ℕ) :
    taylorCoeff f n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n (diskZeroExtend f.1) 0 :=
  taylorCoeffAtZero_def (diskZeroExtend f.1) n

/-- The `0`-th Taylor coefficient of `f : Complex.DiskAlgebra` is `f(0)`. -/
@[simp, grind =]
lemma taylorCoeff_zero (f : DiskAlgebra) :
    taylorCoeff f 0 = f.1 ⟨0, mem_closedBall_self zero_le_one⟩ := by
  rw [taylorCoeff_def, taylorCoeffAtZero_zero,
    diskZeroExtend_of_mem f.1 (mem_closedBall_self zero_le_one)]

/-- Taylor series expansion of `f : Complex.DiskAlgebra` on the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeff_mul_pow (f : DiskAlgebra) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f.1 ⟨z, ball_subset_closedBall hz⟩) := by
  have h := hasSum_taylorCoeffAtZero_mul_pow f.2 hz
  rwa [diskZeroExtend_of_mem f.1 (ball_subset_closedBall hz)] at h

/-- Uniqueness of Maclaurin coefficients from power-series convergence on `Metric.ball (0 : ℂ) 1`.
-/
theorem taylorCoeff_eq_of_hasSum {f : DiskAlgebra} {c : ℕ → ℂ}
    (h : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1),
      HasSum (fun n : ℕ ↦ c n * z ^ n) (f.1 ⟨z, ball_subset_closedBall hz⟩))
    (n : ℕ) : taylorCoeff f n = c n := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)
  have hp : HasFPowerSeriesAt (diskZeroExtend f.1) p 0 :=
    hasFPowerSeriesAt_iff.mpr <| (eventually_of_mem (ball_mem_nhds (0 : ℂ) zero_lt_one)
      fun z hz ↦ by
        rw [zero_add, diskZeroExtend_of_mem f.1 (ball_subset_closedBall hz)]
        exact (h z hz).congr_fun fun k ↦ by simp [p, mul_comm])
  have hq : HasFPowerSeriesAt (diskZeroExtend f.1) q 0 :=
    hasFPowerSeriesAt_iff.mpr <| (eventually_of_mem (ball_mem_nhds (0 : ℂ) zero_lt_one)
      fun z hz ↦ by
        rw [zero_add, diskZeroExtend_of_mem f.1 (ball_subset_closedBall hz)]
        exact (hasSum_taylorCoeff_mul_pow f hz).congr_fun fun k ↦ by simp [q, mul_comm])
  simpa [p, q] using congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s.coeff n)
    (HasFPowerSeriesAt.eq_formalMultilinearSeries hq hp)

/-- Linearity (addition) of `Papers.arxiv_2201_10251.taylorCoeff`. -/
@[simp, grind =]
theorem taylorCoeff_add (f g : DiskAlgebra) (n : ℕ) :
    taylorCoeff (f + g) n = taylorCoeff f n + taylorCoeff g n := by
  refine taylorCoeff_eq_of_hasSum (f := f + g)
    (c := fun k ↦ taylorCoeff f k + taylorCoeff g k) (fun z hz ↦ ?_) n
  have hsum := (hasSum_taylorCoeff_mul_pow f hz).add (hasSum_taylorCoeff_mul_pow g hz)
  refine hsum.congr_fun fun k ↦ ?_
  ring

/-- Linearity (negation) of `Papers.arxiv_2201_10251.taylorCoeff`. -/
@[simp, grind =]
theorem taylorCoeff_neg (f : DiskAlgebra) (n : ℕ) :
    taylorCoeff (-f) n = -taylorCoeff f n := by
  refine taylorCoeff_eq_of_hasSum (f := -f) (c := fun k ↦ -taylorCoeff f k) (fun z hz ↦ ?_) n
  have hsum := (hasSum_taylorCoeff_mul_pow f hz).neg
  refine hsum.congr_fun fun k ↦ ?_
  ring

/-- Linearity (subtraction) of `Papers.arxiv_2201_10251.taylorCoeff`. -/
@[simp, grind =]
theorem taylorCoeff_sub (f g : DiskAlgebra) (n : ℕ) :
    taylorCoeff (f - g) n = taylorCoeff f n - taylorCoeff g n := by
  rw [sub_eq_add_neg, taylorCoeff_add, taylorCoeff_neg, sub_eq_add_neg]

/-- Complex scalar homogeneity of `Papers.arxiv_2201_10251.taylorCoeff`. -/
@[simp, grind =]
theorem taylorCoeff_smul (α : ℂ) (f : DiskAlgebra) (n : ℕ) :
    taylorCoeff (α • f) n = α * taylorCoeff f n := by
  refine taylorCoeff_eq_of_hasSum (f := α • f) (c := fun k ↦ α * taylorCoeff f k)
    (fun z hz ↦ ?_) n
  have hsum := (hasSum_taylorCoeff_mul_pow f hz).mul_left α
  refine hsum.congr_fun fun k ↦ ?_
  ring

/-- Real scalar homogeneity of `Papers.arxiv_2201_10251.taylorCoeff`. -/
@[simp, grind =]
theorem taylorCoeff_real_smul (r : ℝ) (f : DiskAlgebra) (n : ℕ) :
    taylorCoeff (r • f) n = (r : ℂ) * taylorCoeff f n := by
  rw [← Complex.coe_smul r f, taylorCoeff_smul]

/-- Taylor coefficients of a constant function `algebraMap ℂ Complex.DiskAlgebra c`. -/
@[simp, grind =]
theorem taylorCoeff_algebraMap (c : ℂ) (n : ℕ) :
    taylorCoeff (algebraMap ℂ DiskAlgebra c) n = if n = 0 then c else 0 := by
  refine taylorCoeff_eq_of_hasSum (f := algebraMap ℂ DiskAlgebra c)
    (c := fun k ↦ if k = 0 then c else 0) (fun z hz ↦ ?_) n
  have h0 : HasSum (fun k : ℕ ↦ (if k = 0 then c else 0) * z ^ k) c := by
    convert hasSum_ite_eq 0 c using 1
    ext k
    split_ifs with hk <;> simp [hk]
  simpa [Algebra.algebraMap_eq_smul_one] using h0

/-- Taylor coefficients of `0 : Complex.DiskAlgebra`. -/
@[simp]
theorem taylorCoeff_zero_fun (n : ℕ) : taylorCoeff (0 : DiskAlgebra) n = 0 := by
  simpa using taylorCoeff_algebraMap 0 n

/-- Taylor coefficients of `1 : Complex.DiskAlgebra`. -/
@[simp]
theorem taylorCoeff_one_fun (n : ℕ) :
    taylorCoeff (1 : DiskAlgebra) n = if n = 0 then 1 else 0 := by
  simpa using taylorCoeff_algebraMap 1 n

/-- Finite-sum linearity of `Papers.arxiv_2201_10251.taylorCoeff`. -/
theorem taylorCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → DiskAlgebra) (n : ℕ) :
    taylorCoeff (∑ i ∈ s, f i) n = ∑ i ∈ s, taylorCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, taylorCoeff_add, ih]

/-- **Cauchy product formula** for Maclaurin coefficients of a product in `Complex.DiskAlgebra`.
-/
theorem taylorCoeff_mul (f g : DiskAlgebra) (n : ℕ) :
    taylorCoeff (f * g) n =
      ∑ kl ∈ Finset.antidiagonal n, taylorCoeff f kl.1 * taylorCoeff g kl.2 := by
  refine taylorCoeff_eq_of_hasSum (f := f * g)
    (c := fun m ↦ ∑ kl ∈ Finset.antidiagonal m, taylorCoeff f kl.1 * taylorCoeff g kl.2)
    (fun z hz ↦ ?_) n
  have hz_abs : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hsf : Summable fun k : ℕ ↦ ‖taylorCoeff f k * z ^ k‖ :=
    (summable_norm_taylorCoeffAtZero_mul_pow f.2 hz_abs).congr fun k ↦ by
      rw [taylorCoeff_def, norm_mul, norm_pow]
  have hsg : Summable fun k : ℕ ↦ ‖taylorCoeff g k * z ^ k‖ :=
    (summable_norm_taylorCoeffAtZero_mul_pow g.2 hz_abs).congr fun k ↦ by
      rw [taylorCoeff_def, norm_mul, norm_pow]
  have hs_anti := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsf hsg).of_norm
  have hprod : HasSum
      (fun m : ℕ ↦ ∑ kl ∈ Finset.antidiagonal m,
        (taylorCoeff f kl.1 * z ^ kl.1) * (taylorCoeff g kl.2 * z ^ kl.2))
      ((f * g).1 ⟨z, ball_subset_closedBall hz⟩) := by
    change HasSum _ (f.1 ⟨z, ball_subset_closedBall hz⟩ * g.1 ⟨z, ball_subset_closedBall hz⟩)
    rw [← (hasSum_taylorCoeff_mul_pow f hz).tsum_eq,
      ← (hasSum_taylorCoeff_mul_pow g hz).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsf hsg]
    exact hs_anti.hasSum
  refine hprod.congr_fun fun m ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hkl_eq : kl.1 + kl.2 = m := Finset.mem_antidiagonal.mp hkl
  rw [← hkl_eq, pow_add]
  ring

/-- Range-indexed Cauchy product formula for
`Papers.arxiv_2201_10251.taylorCoeff (f * g) n`. -/
theorem taylorCoeff_mul_range (f g : DiskAlgebra) (n : ℕ) :
    taylorCoeff (f * g) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeff f k * taylorCoeff g (n - k) := by
  rw [taylorCoeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ taylorCoeff f k * taylorCoeff g l)]

end TaylorCoefficients

/-! ### Section 2: Bohr Majorant and Preliminary Observations -/

section Majorant

/-- The Bohr majorant series $M(f, r) = \sum_{n=0}^\infty |a_n| r^n$ for
`f : Complex.DiskAlgebra` at radius `r : ℝ`. -/
noncomputable def majorant (f : DiskAlgebra) (r : ℝ) : ℝ :=
  bohrMajorant (diskZeroExtend f.1) r

/-- The extended-nonnegative Bohr majorant
$M_{\infty}(f, r) = \sum_{n=0}^\infty |a_n| r^n \in \mathbb{R}_{\ge 0}^\infty$ for
`f : Complex.DiskAlgebra` at nonnegative radius `r : ℝ≥0`, avoiding real `tsum` zero-truncation
outside `[0, 1)`. -/
noncomputable def ennrealMajorant (f : DiskAlgebra) (r : ℝ≥0) : ℝ≥0∞ :=
  ∑' n : ℕ, (‖taylorCoeff f n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n

/-- Definitional expansion of `Papers.arxiv_2201_10251.majorant`. -/
lemma majorant_def (f : DiskAlgebra) (r : ℝ) :
    majorant f r = bohrMajorant (diskZeroExtend f.1) r := by rfl

/-- Series formula `M(f, r) = ∑' n, ‖taylorCoeff f n‖ * r ^ n`. -/
lemma majorant_eq_tsum (f : DiskAlgebra) (r : ℝ) :
    majorant f r = ∑' n : ℕ, ‖taylorCoeff f n‖ * r ^ n := by rfl

/-- Definitional expansion of `Papers.arxiv_2201_10251.ennrealMajorant`. -/
lemma ennrealMajorant_def (f : DiskAlgebra) (r : ℝ≥0) :
    ennrealMajorant f r = ∑' n : ℕ, (‖taylorCoeff f n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n := by rfl

/-- At `r = 0`, `majorant f 0 = ‖f(0)‖`. -/
@[simp, grind =]
lemma majorant_zero (f : DiskAlgebra) :
    majorant f 0 = ‖f.1 ⟨0, mem_closedBall_self zero_le_one⟩‖ := by
  rw [majorant_def, bohrMajorant_zero,
    diskZeroExtend_of_mem f.1 (mem_closedBall_self zero_le_one)]

/-- For `0 ≤ r`, `majorant f r` is nonnegative. -/
lemma majorant_nonneg (f : DiskAlgebra) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ majorant f r :=
  bohrMajorant_nonneg (diskZeroExtend f.1) hr

/-- Summability of the majorant series for `f : Complex.DiskAlgebra` and `|r| < 1`. -/
theorem summable_majorant (f : DiskAlgebra) {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ ↦ ‖taylorCoeff f n‖ * r ^ n :=
  summable_norm_taylorCoeffAtZero_mul_pow f.2 hr

/-- `HasSum` witness for `Papers.arxiv_2201_10251.majorant f r` when `|r| < 1`. -/
theorem hasSum_majorant (f : DiskAlgebra) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeff f n‖ * r ^ n) (majorant f r) :=
  (summable_majorant f hr).hasSum

/-- Monotonicity of `Papers.arxiv_2201_10251.majorant f` on `[0, 1)`. -/
theorem majorant_mono (f : DiskAlgebra) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) : majorant f r₁ ≤ majorant f r₂ :=
  bohrMajorant_mono f.2 hr₁ hr₁₂ hr₂

/-- Pointwise evaluation bound `‖f(z)‖ ≤ majorant f ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_majorant (f : DiskAlgebra) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f.1 ⟨z, ball_subset_closedBall hz⟩‖ ≤ majorant f ‖z‖ := by
  have h := norm_apply_le_bohrMajorant f.2 hz
  rwa [diskZeroExtend_of_mem f.1 (ball_subset_closedBall hz)] at h

/-- Majorant of the zero function. -/
@[simp]
lemma majorant_zero_fun (r : ℝ) : majorant 0 r = 0 := by
  simp [majorant_eq_tsum]

/-- Majorant of a constant function `algebraMap ℂ Complex.DiskAlgebra c`. -/
@[simp, grind =]
lemma majorant_algebraMap (c : ℂ) (r : ℝ) :
    majorant (algebraMap ℂ DiskAlgebra c) r = ‖c‖ := by
  rw [majorant_eq_tsum]
  have heq : (fun n : ℕ ↦ ‖taylorCoeff (algebraMap ℂ DiskAlgebra c) n‖ * r ^ n) =
      fun n : ℕ ↦ if n = 0 then ‖c‖ else 0 := by
    ext n
    rw [taylorCoeff_algebraMap]
    split_ifs with hn <;> simp [hn]
  rw [heq, tsum_ite_eq]

/-- Majorant of `1 : Complex.DiskAlgebra`. -/
@[simp]
lemma majorant_one_fun (r : ℝ) : majorant 1 r = 1 := by
  simpa using majorant_algebraMap 1 r

/-- Scalar homogeneity `M(α • f, r) = ‖α‖ * M(f, r)`. -/
theorem majorant_smul (α : ℂ) (f : DiskAlgebra) (r : ℝ) :
    majorant (α • f) r = ‖α‖ * majorant f r := by
  rw [majorant_eq_tsum, majorant_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeff_smul, norm_mul, mul_assoc]

/-- Comparison between `ennrealMajorant f r` and `ENNReal.ofReal (majorant f r)` on `r < 1`. -/
theorem ennrealMajorant_eq_ofReal_majorant (f : DiskAlgebra) {r : ℝ≥0} (hr1 : r < 1) :
    ennrealMajorant f r = ENNReal.ofReal (majorant f r) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
  have hr1' : (r : ℝ) < 1 := hr1
  have hsum := hasSum_majorant f (by rwa [abs_of_nonneg hr0])
  have hterm : (fun n : ℕ ↦ (‖taylorCoeff f n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) =
      fun n : ℕ ↦ ENNReal.ofReal (‖taylorCoeff f n‖ * (r : ℝ) ^ n) := by
    ext n
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow hr0,
      ← coe_nnNorm (taylorCoeff f n), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rw [ennrealMajorant_def, hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))
    hsum.summable).symm

/-- Subadditivity and scaling for the Bohr majorant on `0 ≤ r < 1`:
$M(\alpha f + \beta g, r) \le |\alpha| M(f, r) + |\beta| M(g, r)$. -/
theorem majorant_add_smul_le (α β : ℂ) (f g : DiskAlgebra) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    majorant (α • f + β • g) r ≤ ‖α‖ * majorant f r + ‖β‖ * majorant g r := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hsf := (summable_majorant f hr).mul_left ‖α‖
  have hsg := (summable_majorant g hr).mul_left ‖β‖
  have hsfg := summable_majorant (α • f + β • g) hr
  have hterm : ∀ n : ℕ, ‖taylorCoeff (α • f + β • g) n‖ * r ^ n ≤
      ‖α‖ * (‖taylorCoeff f n‖ * r ^ n) + ‖β‖ * (‖taylorCoeff g n‖ * r ^ n) := fun n ↦ by
    rw [taylorCoeff_add, taylorCoeff_smul, taylorCoeff_smul]
    calc ‖α * taylorCoeff f n + β * taylorCoeff g n‖ * r ^ n
        ≤ (‖α * taylorCoeff f n‖ + ‖β * taylorCoeff g n‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr0 n)
      _ = ‖α‖ * (‖taylorCoeff f n‖ * r ^ n) + ‖β‖ * (‖taylorCoeff g n‖ * r ^ n) := by
          rw [norm_mul, norm_mul]; ring
  calc majorant (α • f + β • g) r
      ≤ ∑' n : ℕ, (‖α‖ * (‖taylorCoeff f n‖ * r ^ n) + ‖β‖ * (‖taylorCoeff g n‖ * r ^ n)) :=
        hsfg.tsum_le_tsum hterm (hsf.add hsg)
    _ = ‖α‖ * majorant f r + ‖β‖ * majorant g r := by
        rw [hsf.tsum_add hsg, tsum_mul_left, tsum_mul_left]; rfl

/-- Extended-nonnegative subadditivity and scaling of the Bohr majorant for all `r : ℝ≥0`:
$M_\infty(\alpha f + \beta g, r) \le |\alpha| M_\infty(f, r) + |\beta| M_\infty(g, r)$. -/
theorem ennrealMajorant_add_smul_le (α β : ℂ) (f g : DiskAlgebra) (r : ℝ≥0) :
    ennrealMajorant (α • f + β • g) r ≤
      (‖α‖₊ : ℝ≥0∞) * ennrealMajorant f r + (‖β‖₊ : ℝ≥0∞) * ennrealMajorant g r := by
  have hterm : ∀ n : ℕ, (‖taylorCoeff (α • f + β • g) n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n ≤
      (‖α‖₊ : ℝ≥0∞) * ((‖taylorCoeff f n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) +
        (‖β‖₊ : ℝ≥0∞) * ((‖taylorCoeff g n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) := fun n ↦ by
    rw [taylorCoeff_add, taylorCoeff_smul, taylorCoeff_smul]
    have hnn : ‖α * taylorCoeff f n + β * taylorCoeff g n‖₊ ≤
        ‖α‖₊ * ‖taylorCoeff f n‖₊ + ‖β‖₊ * ‖taylorCoeff g n‖₊ := by
      simpa only [nnNorm_mul] using nnNorm_add_le (α * taylorCoeff f n) (β * taylorCoeff g n)
    calc (‖α * taylorCoeff f n + β * taylorCoeff g n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n
        ≤ ((‖α‖₊ * ‖taylorCoeff f n‖₊ + ‖β‖₊ * ‖taylorCoeff g n‖₊ : ℝ≥0) : ℝ≥0∞) *
            (r : ℝ≥0∞) ^ n := by gcongr
      _ = (‖α‖₊ : ℝ≥0∞) * ((‖taylorCoeff f n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) +
            (‖β‖₊ : ℝ≥0∞) * ((‖taylorCoeff g n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) := by
          push_cast; ring
  calc ennrealMajorant (α • f + β • g) r
      ≤ ∑' n : ℕ, ((‖α‖₊ : ℝ≥0∞) * ((‖taylorCoeff f n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) +
          (‖β‖₊ : ℝ≥0∞) * ((‖taylorCoeff g n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n)) :=
        tsum_le_tsum hterm
    _ = (‖α‖₊ : ℝ≥0∞) * ennrealMajorant f r + (‖β‖₊ : ℝ≥0∞) * ennrealMajorant g r := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        rfl

/-- Finite real-linear combination bound for `Papers.arxiv_2201_10251.majorant` on
`0 ≤ r < 1`. -/
theorem majorant_finset_sum_smul_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (B : ι → DiskAlgebra)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    majorant (∑ i ∈ s, w i • B i) r ≤ ∑ i ∈ s, |w i| * majorant (B i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep := majorant_add_smul_le (w a : ℂ) 1 (B a) (∑ i ∈ s, w i • B i) hr0 hr1
    rw [Complex.coe_smul, one_smul, Complex.norm_real, Real.norm_eq_abs, norm_one, one_mul] at hstep
    exact hstep.trans (add_le_add_right ih _)

/-- If `w i ≥ 0`, `∑ i, w i = 1`, and `majorant (B i) r ≤ 1` on `0 ≤ r < 1`, then the convex
combination `∑ i, w i • B i` satisfies `majorant (∑ i, w i • B i) r ≤ 1`. -/
theorem majorant_convexCombination_le_one {n : ℕ} (w : Fin n → ℝ) (B : Fin n → DiskAlgebra)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hB : ∀ i, majorant (B i) r ≤ 1) :
    majorant (∑ i, w i • B i) r ≤ 1 := by
  calc majorant (∑ i, w i • B i) r
      ≤ ∑ i : Fin n, |w i| * majorant (B i) r :=
        majorant_finset_sum_smul_le Finset.univ w B hr0 hr1
    _ ≤ ∑ i : Fin n, w i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_of_nonneg (hw0 i)]
        exact mul_le_mul_of_nonneg_left (hB i) (hw0 i)
    _ = 1 := by simpa using hw1

/-- Submultiplicativity of the Bohr majorant on `0 ≤ r < 1`:
$M(fg, r) \le M(f, r) M(g, r)$. -/
theorem majorant_mul_le (f g : DiskAlgebra) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    majorant (f * g) r ≤ majorant f r * majorant g r := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hsf := summable_majorant f hr
  have hsg := summable_majorant g hr
  have hsf_norm : Summable fun k : ℕ ↦ ‖‖taylorCoeff f k‖ * r ^ k‖ :=
    hsf.congr fun k ↦ by rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))]
  have hsg_norm : Summable fun k : ℕ ↦ ‖‖taylorCoeff g k‖ * r ^ k‖ :=
    hsg.congr fun k ↦ by rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsf_norm hsg_norm
  have hsum_anti := summable_norm_sum_mul_antidiagonal_of_summable_norm hsf_norm hsg_norm
  have hsum_anti' : Summable fun n : ℕ ↦
      ∑ kl ∈ Finset.antidiagonal n,
        (‖taylorCoeff f kl.1‖ * r ^ kl.1) * (‖taylorCoeff g kl.2‖ * r ^ kl.2) :=
    hsum_anti.congr fun n ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun kl _ ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
          (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)))]
  have hterm : ∀ n : ℕ, ‖taylorCoeff (f * g) n‖ * r ^ n ≤
      ∑ kl ∈ Finset.antidiagonal n,
        (‖taylorCoeff f kl.1‖ * r ^ kl.1) * (‖taylorCoeff g kl.2‖ * r ^ kl.2) := fun n ↦ by
    rw [taylorCoeff_mul]
    calc ‖∑ kl ∈ Finset.antidiagonal n, taylorCoeff f kl.1 * taylorCoeff g kl.2‖ * r ^ n
        ≤ (∑ kl ∈ Finset.antidiagonal n, ‖taylorCoeff f kl.1 * taylorCoeff g kl.2‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr0 n)
      _ = ∑ kl ∈ Finset.antidiagonal n,
            (‖taylorCoeff f kl.1‖ * r ^ kl.1) * (‖taylorCoeff g kl.2‖ * r ^ kl.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          have hkl_eq : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
          rw [norm_mul, ← hkl_eq, pow_add]
          ring
  calc majorant (f * g) r
      ≤ ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
          (‖taylorCoeff f kl.1‖ * r ^ kl.1) * (‖taylorCoeff g kl.2‖ * r ^ kl.2) :=
        (summable_majorant (f * g) hr).tsum_le_tsum hterm hsum_anti'
    _ = majorant f r * majorant g r := hcauchy.symm

/-- Extended-nonnegative submultiplicativity of the Bohr majorant for all `r : ℝ≥0`:
$M_\infty(fg, r) \le M_\infty(f, r) M_\infty(g, r)$. -/
theorem ennrealMajorant_mul_le (f g : DiskAlgebra) (r : ℝ≥0) :
    ennrealMajorant (f * g) r ≤ ennrealMajorant f r * ennrealMajorant g r := by
  let a : ℕ → ℝ≥0∞ := fun k ↦ (‖taylorCoeff f k‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ k
  let b : ℕ → ℝ≥0∞ := fun l ↦ (‖taylorCoeff g l‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ l
  have hcauchy : (∑' k : ℕ, a k) * (∑' l : ℕ, b l) =
      ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := by
    calc (∑' k : ℕ, a k) * (∑' l : ℕ, b l)
        = ∑' k : ℕ, a k * (∑' l : ℕ, b l) := (ENNReal.tsum_mul_right).symm
      _ = ∑' k : ℕ, ∑' l : ℕ, a k * b l := tsum_congr fun k ↦ (ENNReal.tsum_mul_left).symm
      _ = ∑' p : ℕ × ℕ, a p.1 * b p.2 := (tsum_prod (f := fun k l ↦ a k * b l)).symm
      _ = ∑' q : (Σ n : ℕ, Finset.antidiagonal n), a q.2.1.1 * b q.2.1.2 :=
          (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq
            (fun p : ℕ × ℕ ↦ a p.1 * b p.2) |>.symm
      _ = ∑' n : ℕ, ∑' kl : Finset.antidiagonal n, a kl.1.1 * b kl.1.2 := tsum_sigma' _
      _ = ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := by
          refine tsum_congr fun n ↦ ?_
          rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) fun kl ↦ a kl.1 * b kl.2]
  rw [ennrealMajorant_def, ennrealMajorant_def, ennrealMajorant_def]
  change (∑' n : ℕ, (‖taylorCoeff (f * g) n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) ≤
      (∑' k : ℕ, a k) * (∑' l : ℕ, b l)
  rw [hcauchy]
  refine tsum_le_tsum fun n ↦ ?_
  rw [taylorCoeff_mul]
  have hnn : ‖∑ kl ∈ Finset.antidiagonal n, taylorCoeff f kl.1 * taylorCoeff g kl.2‖₊ ≤
      ∑ kl ∈ Finset.antidiagonal n, ‖taylorCoeff f kl.1‖₊ * ‖taylorCoeff g kl.2‖₊ := by
    simpa only [nnNorm_mul] using
      nnNorm_sum_le (Finset.antidiagonal n) fun kl ↦ taylorCoeff f kl.1 * taylorCoeff g kl.2
  calc (‖∑ kl ∈ Finset.antidiagonal n, taylorCoeff f kl.1 * taylorCoeff g kl.2‖₊ : ℝ≥0∞) *
        (r : ℝ≥0∞) ^ n
      ≤ ((∑ kl ∈ Finset.antidiagonal n,
            ‖taylorCoeff f kl.1‖₊ * ‖taylorCoeff g kl.2‖₊ : ℝ≥0) : ℝ≥0∞) *
          (r : ℝ≥0∞) ^ n := by gcongr
    _ = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hkl_eq : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
        dsimp only [a, b]
        rw [← hkl_eq, pow_add]
        ring

/-- Finite-product submultiplicativity for `Papers.arxiv_2201_10251.majorant` on
`0 ≤ r < 1`. -/
theorem majorant_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → DiskAlgebra)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    majorant (∏ i ∈ s, f i) r ≤ ∏ i ∈ s, majorant (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (majorant_mul_le (f a) (∏ i ∈ s, f i) hr0 hr1).trans
      (mul_le_mul_of_nonneg_left ih (majorant_nonneg (f a) hr0))

/-- Multiset-product submultiplicativity for `Papers.arxiv_2201_10251.majorant` on
`0 ≤ r < 1`. -/
theorem majorant_multiset_prod_le (s : Multiset DiskAlgebra) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    majorant s.prod r ≤ (s.map fun f ↦ majorant f r).prod := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact (majorant_mul_le f s.prod hr0 hr1).trans
      (mul_le_mul_of_nonneg_left ih (majorant_nonneg f hr0))

end Majorant

end Papers.arxiv_2201_10251
