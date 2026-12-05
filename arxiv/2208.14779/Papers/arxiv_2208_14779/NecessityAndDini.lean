module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, "Necessary and
   sufficient conditions for a family of continuous functions to form a Karhunen-Lo\`eve basis",
   arXiv:2208.14779, https://arxiv.org/abs/2208.14779. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_14779.Preliminaries

import Mathlib.Topology.UniformSpace.Dini

/-!
# Quantitative Increment Inequalities, Unconditional Necessity, and Dini Equivalence

This module develops the quantitative increment inequalities, unconditional diagonal
equicontinuity, exact sup-norm Cauchy equality, and five-way Dini equivalence for continuous
Karhunen–Loève expansions on compact subsets of Euclidean space (`arXiv:2208.14779v1`, Ricardo
Carrizo Vergara, *Necessary and sufficient conditions for a family of continuous functions to form
a Karhunen-Loève basis*, August 2022), proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Quantitative Increment Inequalities**:
   Finite-sum Cauchy–Schwarz bounds and pointwise/continuous-limit kernel increment bounds on the
   diagonal variance partial sums `Papers.«arxiv-2208.14779».klDiagPartialSum`
   (`Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_sqrt_mul_sqrt`,
   `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_kernel_increment`,
   `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_two_sqrt_norm_mul`).
2. **Unconditional Necessity**:
   Pointwise convergence of `Papers.«arxiv-2208.14779».klKernelPartialSum` to a continuous kernel
   on a compact Euclidean domain `D ⊆ ℝ^d` implies uniform equicontinuity of the diagonal sums
   without any open-positivity hypothesis on `D`, and uniform convergence implies both uniform
   equicontinuity and equicontinuity even without sign constraints on `lam`
   (`Papers.«arxiv-2208.14779».uniformEquicontinuous_klDiagPartialSum_of_tendsto_continuous`,
   `Papers.«arxiv-2208.14779».equicontinuous_klDiagPartialSum_of_tendstoUniformly`).
3. **Off-Diagonal Cauchy–Schwarz, Exact Sup-Norm Equality, and Dini Equivalence**:
   Exact equality of the uniform-norm Cauchy differences of `klKernelPartialSum` and
   `klDiagPartialSum` (`Papers.«arxiv-2208.14779».abs_klKernelPartialSum_sub_le_sqrt_mul_sqrt`,
   `Papers.«arxiv-2208.14779».norm_klKernelPartialSum_sub_eq_norm_klDiagPartialSum_sub`), five-way
   `List.TFAE` equivalence for uniform and pointwise convergence
   (`Papers.«arxiv-2208.14779».klKernelPartialSum_convergence_tfae`), and equivalence of uniform and
   pointwise convergence to a continuous covariance kernel
   (`Papers.«arxiv-2208.14779».exists_tendstoUniformly_klKernelPartialSum_iff_pointwise`).

## Main declarations

* `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_sqrt_mul_sqrt`,
  `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_kernel_increment`,
  `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_two_sqrt_norm_mul`.
* `Papers.«arxiv-2208.14779».uniformEquicontinuous_klDiagPartialSum_of_tendsto_continuous`,
  `Papers.«arxiv-2208.14779».equicontinuous_klDiagPartialSum_of_tendstoUniformly`.
* `Papers.«arxiv-2208.14779».abs_klKernelPartialSum_sub_le_sqrt_mul_sqrt`,
  `Papers.«arxiv-2208.14779».norm_klKernelPartialSum_sub_eq_norm_klDiagPartialSum_sub`,
  `Papers.«arxiv-2208.14779».klKernelPartialSum_convergence_tfae`,
  `Papers.«arxiv-2208.14779».exists_tendstoUniformly_klKernelPartialSum_iff_pointwise`.

## Source correspondence

* `CarrizoV_-_Necessary_and_sufficient_conditions_for_KL_basis.tex`
  (`arXiv:2208.14779v1`):
  * `\label{Eq:BoundingIncrementsVn}` (lines 224–231):
    `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_sqrt_mul_sqrt`,
    `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_kernel_increment`,
    `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_le_two_sqrt_norm_mul`.
  * `\label{Eq:KunifContinuous}`, `\label{Eq:VnEquicontinuous}` (lines 222–243):
    `Papers.«arxiv-2208.14779».uniformEquicontinuous_klDiagPartialSum_of_tendsto_continuous`,
    `Papers.«arxiv-2208.14779».equicontinuous_klDiagPartialSum_of_tendstoUniformly`.
  * Line 207 & `\label{Eq:UniformCauchyConvExpansionK}` (lines 255–260):
    `Papers.«arxiv-2208.14779».abs_klKernelPartialSum_sub_le_sqrt_mul_sqrt`,
    `Papers.«arxiv-2208.14779».norm_klKernelPartialSum_sub_eq_norm_klDiagPartialSum_sub`,
    `Papers.«arxiv-2208.14779».klKernelPartialSum_convergence_tfae`,
    `Papers.«arxiv-2208.14779».exists_tendstoUniformly_klKernelPartialSum_iff_pointwise`.
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14779

open Filter Finset MeasureTheory Topology

/-! ### 1. Quantitative increment inequalities -/

section IncrementInequalities

private lemma abs_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    |∑ j ∈ s, u j * v j| ≤ Real.sqrt (∑ j ∈ s, (u j) ^ 2) * Real.sqrt (∑ j ∈ s, (v j) ^ 2) := by
  rw [abs_le]
  refine ⟨?_, Real.sum_mul_le_sqrt_mul_sqrt s u v⟩
  have hneg := Real.sum_mul_le_sqrt_mul_sqrt s (fun j ↦ -u j) v
  simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hneg
  linarith

private lemma hasSum_kl_diag_of_tendsto {X : Type*} [TopologicalSpace X] {f : ℕ → C(X, ℝ)}
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {x : X} {L : ℝ}
    (htend : Tendsto (fun m ↦ klKernelPartialSum f lam m (x, x)) atTop (𝓝 L)) :
    HasSum (fun j ↦ lam j * (f j x) ^ 2) L := by
  have hshift : Tendsto (fun m ↦ ∑ j ∈ Finset.range m, lam j * (f j x) ^ 2) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine htend.congr fun m ↦ ?_
    rw [klKernelPartialSum_diag, klDiagPartialSum_apply, Nat.range_succ_eq_Iic]
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun j ↦ mul_nonneg (hlam j) (sq_nonneg (f j x))) L).mpr hshift

private lemma hasSum_kl_offDiag_of_tendsto {X : Type*} [TopologicalSpace X] {f : ℕ → C(X, ℝ)}
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {K : X × X → ℝ}
    (htend : ∀ p : X × X, Tendsto (fun m ↦ klKernelPartialSum f lam m p) atTop (𝓝 (K p)))
    (x y : X) :
    HasSum (fun j ↦ lam j * (f j x * f j y)) (K (x, y)) := by
  have hx := (hasSum_kl_diag_of_tendsto hlam (htend (x, x))).summable
  have hy := (hasSum_kl_diag_of_tendsto hlam (htend (y, y))).summable
  have hsumm : Summable (fun j ↦ lam j * (f j x * f j y)) := by
    refine (hx.add hy).of_norm_bounded fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam j)]
    have hsq : |f j x * f j y| ≤ (f j x) ^ 2 + (f j y) ^ 2 := by
      have h2 := two_mul_le_add_sq |f j x| |f j y|
      rw [sq_abs, sq_abs] at h2
      rw [abs_mul]
      nlinarith [abs_nonneg (f j x), abs_nonneg (f j y)]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsq (hlam j)
  have ht_tsum :
      Tendsto (fun m ↦ klKernelPartialSum f lam m (x, y)) atTop
        (𝓝 (∑' j, lam j * (f j x * f j y))) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [Nat.range_succ_eq_Iic, klKernelPartialSum_apply]
  rw [← tendsto_nhds_unique ht_tsum (htend (x, y))]
  exact hsumm.hasSum

/-- Finite-sum Cauchy–Schwarz increment bound for the diagonal Karhunen–Loève partial sums
`klDiagPartialSum` under nonnegative weights `0 ≤ lam j`. -/
theorem abs_klDiagPartialSum_sub_le_sqrt_mul_sqrt
    {X : Type*} [TopologicalSpace X] (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (n : ℕ) (x y : X) :
    |klDiagPartialSum f lam n x - klDiagPartialSum f lam n y| ≤
      Real.sqrt (∑ j ∈ Finset.Iic n, lam j * (f j x - f j y) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.Iic n, lam j * (f j x + f j y) ^ 2) := by
  have hdiff : klDiagPartialSum f lam n x - klDiagPartialSum f lam n y =
      ∑ j ∈ Finset.Iic n, (Real.sqrt (lam j) * (f j x - f j y)) *
        (Real.sqrt (lam j) * (f j x + f j y)) := by
    rw [klDiagPartialSum_apply, klDiagPartialSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc lam j * (f j x) ^ 2 - lam j * (f j y) ^ 2
        = lam j * ((f j x - f j y) * (f j x + f j y)) := by ring
      _ = (Real.sqrt (lam j)) ^ 2 * ((f j x - f j y) * (f j x + f j y)) := by
          rw [Real.sq_sqrt (hlam j)]
      _ = (Real.sqrt (lam j) * (f j x - f j y)) * (Real.sqrt (lam j) * (f j x + f j y)) := by
          ring
  rw [hdiff]
  have hbound := abs_sum_mul_le_sqrt_mul_sqrt (Finset.Iic n)
    (fun j ↦ Real.sqrt (lam j) * (f j x - f j y))
    (fun j ↦ Real.sqrt (lam j) * (f j x + f j y))
  have hsq1 : ∑ j ∈ Finset.Iic n, (Real.sqrt (lam j) * (f j x - f j y)) ^ 2 =
      ∑ j ∈ Finset.Iic n, lam j * (f j x - f j y) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hlam j)]
  have hsq2 : ∑ j ∈ Finset.Iic n, (Real.sqrt (lam j) * (f j x + f j y)) ^ 2 =
      ∑ j ∈ Finset.Iic n, lam j * (f j x + f j y) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hlam j)]
  simpa only [hsq1, hsq2] using hbound

/-- Kernel-increment bound for `|klDiagPartialSum f lam n x - klDiagPartialSum f lam n y|`
whenever `klKernelPartialSum f lam m` converges pointwise to a limit kernel `K : X × X → ℝ`. -/
theorem abs_klDiagPartialSum_sub_le_kernel_increment
    {X : Type*} [TopologicalSpace X] {f : ℕ → C(X, ℝ)} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {K : X × X → ℝ}
    (htend : ∀ p : X × X,
      Tendsto (fun m ↦ klKernelPartialSum f lam m p) atTop (𝓝 (K p)))
    (n : ℕ) (x y : X) :
    |klDiagPartialSum f lam n x - klDiagPartialSum f lam n y| ≤
      Real.sqrt (K (x, x) - 2 * K (x, y) + K (y, y)) *
        Real.sqrt (2 * (K (x, x) + K (y, y))) := by
  have hx := hasSum_kl_diag_of_tendsto hlam (htend (x, x))
  have hy := hasSum_kl_diag_of_tendsto hlam (htend (y, y))
  have hxy := hasSum_kl_offDiag_of_tendsto hlam htend x y
  have hdiff_has :
      HasSum (fun j ↦ lam j * (f j x - f j y) ^ 2) (K (x, x) - 2 * K (x, y) + K (y, y)) := by
    have hfun : (fun j ↦ lam j * (f j x - f j y) ^ 2) =
        fun j ↦ lam j * (f j x) ^ 2 - 2 * (lam j * (f j x * f j y)) + lam j * (f j y) ^ 2 := by
      ext j
      ring
    rw [hfun]
    exact (hx.sub (hxy.mul_left 2)).add hy
  have hsum_has :
      HasSum (fun j ↦ 2 * (lam j * (f j x) ^ 2 + lam j * (f j y) ^ 2))
        (2 * (K (x, x) + K (y, y))) :=
    (hx.add hy).mul_left 2
  have h1 : ∑ j ∈ Finset.Iic n, lam j * (f j x - f j y) ^ 2 ≤
      K (x, x) - 2 * K (x, y) + K (y, y) := by
    rw [← hdiff_has.tsum_eq]
    exact hdiff_has.summable.sum_le_tsum (Finset.Iic n) fun j _ ↦
      mul_nonneg (hlam j) (sq_nonneg _)
  have h2 : ∑ j ∈ Finset.Iic n, lam j * (f j x + f j y) ^ 2 ≤ 2 * (K (x, x) + K (y, y)) := by
    calc ∑ j ∈ Finset.Iic n, lam j * (f j x + f j y) ^ 2
        ≤ ∑ j ∈ Finset.Iic n, 2 * (lam j * (f j x) ^ 2 + lam j * (f j y) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          nlinarith [hlam j, sq_nonneg (f j x - f j y)]
      _ ≤ ∑' j, 2 * (lam j * (f j x) ^ 2 + lam j * (f j y) ^ 2) :=
          hsum_has.summable.sum_le_tsum (Finset.Iic n) fun j _ ↦
            mul_nonneg zero_le_two (add_nonneg (mul_nonneg (hlam j) (sq_nonneg _))
              (mul_nonneg (hlam j) (sq_nonneg _)))
      _ = 2 * (K (x, x) + K (y, y)) := hsum_has.tsum_eq
  calc |klDiagPartialSum f lam n x - klDiagPartialSum f lam n y|
      ≤ Real.sqrt (∑ j ∈ Finset.Iic n, lam j * (f j x - f j y) ^ 2) *
          Real.sqrt (∑ j ∈ Finset.Iic n, lam j * (f j x + f j y) ^ 2) :=
        abs_klDiagPartialSum_sub_le_sqrt_mul_sqrt f hlam n x y
    _ ≤ Real.sqrt (K (x, x) - 2 * K (x, y) + K (y, y)) *
          Real.sqrt (2 * (K (x, x) + K (y, y))) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Sup-norm kernel-increment bound for `|klDiagPartialSum f lam n x - klDiagPartialSum f lam n y|`
on any compact space `X` when `klKernelPartialSum f lam m` converges pointwise to a continuous
kernel `K : C(X × X, ℝ)`. -/
theorem abs_klDiagPartialSum_sub_le_two_sqrt_norm_mul
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : ℕ → C(X, ℝ)} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {K : C(X × X, ℝ)}
    (htend : ∀ p : X × X,
      Tendsto (fun m ↦ klKernelPartialSum f lam m p) atTop (𝓝 (K p)))
    (n : ℕ) (x y : X) :
    |klDiagPartialSum f lam n x - klDiagPartialSum f lam n y| ≤
      2 * Real.sqrt ‖K‖ * Real.sqrt (K (x, x) - 2 * K (x, y) + K (y, y)) := by
  have hle_diag : 2 * (K (x, x) + K (y, y)) ≤ 2 ^ 2 * ‖K‖ := by
    have hx := K.apply_le_norm (x, x)
    have hy := K.apply_le_norm (y, y)
    linarith
  have hsqrt : Real.sqrt (2 * (K (x, x) + K (y, y))) ≤ 2 * Real.sqrt ‖K‖ := by
    calc Real.sqrt (2 * (K (x, x) + K (y, y)))
        ≤ Real.sqrt (2 ^ 2 * ‖K‖) := Real.sqrt_le_sqrt hle_diag
      _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt ‖K‖ := Real.sqrt_mul (sq_nonneg 2) ‖K‖
      _ = 2 * Real.sqrt ‖K‖ := by rw [Real.sqrt_sq zero_le_two]
  calc |klDiagPartialSum f lam n x - klDiagPartialSum f lam n y|
      ≤ Real.sqrt (K (x, x) - 2 * K (x, y) + K (y, y)) *
          Real.sqrt (2 * (K (x, x) + K (y, y))) :=
        abs_klDiagPartialSum_sub_le_kernel_increment hlam htend n x y
    _ ≤ Real.sqrt (K (x, x) - 2 * K (x, y) + K (y, y)) * (2 * Real.sqrt ‖K‖) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt ‖K‖ * Real.sqrt (K (x, x) - 2 * K (x, y) + K (y, y)) := mul_comm _ _

end IncrementInequalities

/-! ### 2. Unconditional necessity -/

section UnconditionalNecessity

/-- Pointwise convergence of `klKernelPartialSum f lam n` with nonnegative weights `0 ≤ lam j`
to a continuous kernel `K : C(D × D, ℝ)` on a compact Euclidean domain `D ⊆ ℝ^d` unconditionally
implies uniform equicontinuity of `n ↦ klDiagPartialSum f lam n`. -/
theorem uniformEquicontinuous_klDiagPartialSum_of_tendsto_continuous
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : ℕ → C(D, ℝ)} {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {K : C(D × D, ℝ)}
    (htend : ∀ p : D × D,
      Tendsto (fun n ↦ klKernelPartialSum f lam n p) atTop (𝓝 (K p))) :
    UniformEquicontinuous (fun n (x : D) ↦ klDiagPartialSum f lam n x) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hη_pos : 0 < ε ^ 2 / (16 * (‖K‖ + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := K.uniform_continuity (ε ^ 2 / (16 * (‖K‖ + 1))) hη_pos
  refine ⟨δ, hδ_pos, fun x y hxy n ↦ ?_⟩
  have hdist₁ : dist (x, x) (x, y) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hxy
  have hdist₂ : dist (y, y) (x, y) < δ := by
    rw [Prod.dist_eq, dist_self, dist_comm y x, max_eq_left dist_nonneg]
    exact hxy
  have hK1 : |K (x, x) - K (x, y)| < ε ^ 2 / (16 * (‖K‖ + 1)) := by
    simpa only [Real.dist_eq] using hδ hdist₁
  have hK2 : |K (y, y) - K (x, y)| < ε ^ 2 / (16 * (‖K‖ + 1)) := by
    simpa only [Real.dist_eq] using hδ hdist₂
  have hKinc : K (x, x) - 2 * K (x, y) + K (y, y) ≤ ε ^ 2 / (8 * (‖K‖ + 1)) := by
    have hsplit : K (x, x) - 2 * K (x, y) + K (y, y) =
        (K (x, x) - K (x, y)) + (K (y, y) - K (x, y)) := by ring
    have hsum_half :
        ε ^ 2 / (16 * (‖K‖ + 1)) + ε ^ 2 / (16 * (‖K‖ + 1)) = ε ^ 2 / (8 * (‖K‖ + 1)) := by
      have hne1 : ‖K‖ + 1 ≠ 0 := by positivity
      field_simp [hne1]
      norm_num
    linarith [le_abs_self (K (x, x) - K (x, y)), le_abs_self (K (y, y) - K (x, y))]
  have hnorm : 2 * Real.sqrt ‖K‖ ≤ 2 * Real.sqrt (‖K‖ + 1) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) zero_le_two
  have hbound :
      dist (klDiagPartialSum f lam n x) (klDiagPartialSum f lam n y) ≤
        2 * Real.sqrt (‖K‖ + 1) * Real.sqrt (ε ^ 2 / (8 * (‖K‖ + 1))) := by
    rw [Real.dist_eq]
    calc |klDiagPartialSum f lam n x - klDiagPartialSum f lam n y|
        ≤ 2 * Real.sqrt ‖K‖ * Real.sqrt (K (x, x) - 2 * K (x, y) + K (y, y)) :=
          abs_klDiagPartialSum_sub_le_two_sqrt_norm_mul hlam htend n x y
      _ ≤ (2 * Real.sqrt (‖K‖ + 1)) * Real.sqrt (ε ^ 2 / (8 * (‖K‖ + 1))) :=
          mul_le_mul hnorm (Real.sqrt_le_sqrt hKinc) (Real.sqrt_nonneg _) (by positivity)
  have hstrict : 2 * Real.sqrt (‖K‖ + 1) * Real.sqrt (ε ^ 2 / (8 * (‖K‖ + 1))) < ε := by
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have hpos1 : (0 : ℝ) ≤ ‖K‖ + 1 := by positivity
    have hne1 : ‖K‖ + 1 ≠ 0 := by positivity
    calc (2 * Real.sqrt (‖K‖ + 1) * Real.sqrt (ε ^ 2 / (8 * (‖K‖ + 1)))) ^ 2
        = 4 * (Real.sqrt (‖K‖ + 1)) ^ 2 * (Real.sqrt (ε ^ 2 / (8 * (‖K‖ + 1)))) ^ 2 := by ring
      _ = 4 * (‖K‖ + 1) * (ε ^ 2 / (8 * (‖K‖ + 1))) := by
          rw [Real.sq_sqrt hpos1, Real.sq_sqrt (by positivity)]
      _ = ε ^ 2 / 2 := by
          field_simp [hne1]
          norm_num
      _ < ε ^ 2 := by
          have : 0 < ε ^ 2 := sq_pos_of_pos hε
          linarith
  exact hbound.trans_lt hstrict

private lemma equicontinuous_of_tendstoUniformly_continuousMap {X : Type*} [TopologicalSpace X]
    {F : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hunif : TendstoUniformly (fun n x ↦ F n x) g atTop) :
    Equicontinuous (fun n x ↦ F n x) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity))
  have hg_cont : ∀ᶠ x in 𝓝 x₀, dist (g x₀) (g x) < ε / 3 :=
    Metric.tendsto_nhds.mp g.continuous.continuousAt (ε / 3) (by positivity) |>.mono fun x hx ↦
      by rwa [dist_comm]
  have hfin : ∀ᶠ x in 𝓝 x₀, ∀ k ∈ Finset.range N, dist (F k x₀) (F k x) < ε := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact (Metric.tendsto_nhds.mp (F k).continuous.continuousAt ε hε).mono fun x hx ↦
      by rwa [dist_comm]
  filter_upwards [hg_cont, hfin] with x hxg hxk n
  rcases lt_or_ge n N with hn | hn
  · exact hxk n (Finset.mem_range.mpr hn)
  · have h1 : dist (F n x₀) (g x₀) < ε / 3 := by
      rw [dist_comm]
      exact hN n hn x₀
    have h2 : dist (g x) (F n x) < ε / 3 := hN n hn x
    calc dist (F n x₀) (F n x)
        ≤ dist (F n x₀) (g x₀) + dist (g x₀) (F n x) := dist_triangle _ _ _
      _ ≤ dist (F n x₀) (g x₀) + (dist (g x₀) (g x) + dist (g x) (F n x)) := by
          gcongr
          exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

/-- Uniform convergence of `klKernelPartialSum f lam n` to a continuous kernel `K : C(D × D, ℝ)`
on a compact Euclidean domain `D ⊆ ℝ^d` implies both uniform equicontinuity and equicontinuity
of the diagonal partial sums `n ↦ klDiagPartialSum f lam n` (without assuming nonnegativity of
`lam`). -/
theorem equicontinuous_klDiagPartialSum_of_tendstoUniformly
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : ℕ → C(D, ℝ)} {lam : ℕ → ℝ} {K : C(D × D, ℝ)}
    (hunif : TendstoUniformly (fun n (p : D × D) ↦ klKernelPartialSum f lam n p) K atTop) :
    UniformEquicontinuous (fun n (x : D) ↦ klDiagPartialSum f lam n x) ∧
      Equicontinuous (fun n (x : D) ↦ klDiagPartialSum f lam n x) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let Kdiag : C(D, ℝ) := ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
  have hunif_diag :
      TendstoUniformly (fun n (x : D) ↦ klDiagPartialSum f lam n x) Kdiag atTop := by
    have hcomp :
        TendstoUniformly (fun n (x : D) ↦ klDiagPartialSum f lam n x)
          (fun x : D ↦ K (x, x)) atTop := by
      simpa only [Function.comp_def, klKernelPartialSum_diag] using hunif.comp fun x : D ↦ (x, x)
    exact hcomp
  have heq : Equicontinuous (fun n (x : D) ↦ klDiagPartialSum f lam n x) :=
    equicontinuous_of_tendstoUniformly_continuousMap (F := klDiagPartialSum f lam) hunif_diag
  exact ⟨CompactSpace.uniformEquicontinuous_of_equicontinuous heq, heq⟩

end UnconditionalNecessity

/-! ### 3. Off-diagonal Cauchy–Schwarz, exact sup-norm equality, and Dini equivalence -/

section CauchyAndDini

private lemma abs_klKernelPartialSum_sub_le_of_le {X : Type*} [TopologicalSpace X]
    (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {m n : ℕ} (hmn : m ≤ n)
    (x y : X) :
    |klKernelPartialSum f lam n (x, y) - klKernelPartialSum f lam m (x, y)| ≤
      Real.sqrt |klDiagPartialSum f lam n x - klDiagPartialSum f lam m x| *
        Real.sqrt |klDiagPartialSum f lam n y - klDiagPartialSum f lam m y| := by
  rw [klKernelPartialSum_sub_of_le f lam hmn (x, y)]
  have hrew : ∑ j ∈ Finset.Ioc m n, lam j * (f j x * f j y) =
      ∑ j ∈ Finset.Ioc m n, (Real.sqrt (lam j) * f j x) * (Real.sqrt (lam j) * f j y) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc lam j * (f j x * f j y)
        = (Real.sqrt (lam j)) ^ 2 * (f j x * f j y) := by rw [Real.sq_sqrt (hlam j)]
      _ = (Real.sqrt (lam j) * f j x) * (Real.sqrt (lam j) * f j y) := by ring
  rw [hrew]
  have hbound := abs_sum_mul_le_sqrt_mul_sqrt (Finset.Ioc m n)
    (fun j ↦ Real.sqrt (lam j) * f j x) (fun j ↦ Real.sqrt (lam j) * f j y)
  have hx : ∑ j ∈ Finset.Ioc m n, (Real.sqrt (lam j) * f j x) ^ 2 =
      |klDiagPartialSum f lam n x - klDiagPartialSum f lam m x| := by
    rw [abs_klDiagPartialSum_sub_eq f hlam n m x, min_eq_right hmn, max_eq_left hmn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hlam j)]
  have hy : ∑ j ∈ Finset.Ioc m n, (Real.sqrt (lam j) * f j y) ^ 2 =
      |klDiagPartialSum f lam n y - klDiagPartialSum f lam m y| := by
    rw [abs_klDiagPartialSum_sub_eq f hlam n m y, min_eq_right hmn, max_eq_left hmn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hlam j)]
  simpa only [hx, hy] using hbound

/-- Off-diagonal Cauchy–Schwarz inequality bounding the difference of two truncated kernel partial
sums by the geometric mean of the corresponding diagonal differences. -/
theorem abs_klKernelPartialSum_sub_le_sqrt_mul_sqrt
    {X : Type*} [TopologicalSpace X] (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (n m : ℕ) (x y : X) :
    |klKernelPartialSum f lam n (x, y) - klKernelPartialSum f lam m (x, y)| ≤
      Real.sqrt |klDiagPartialSum f lam n x - klDiagPartialSum f lam m x| *
        Real.sqrt |klDiagPartialSum f lam n y - klDiagPartialSum f lam m y| := by
  rcases le_total m n with hmn | hnm
  · exact abs_klKernelPartialSum_sub_le_of_le f hlam hmn x y
  · rw [abs_sub_comm, abs_sub_comm (klDiagPartialSum f lam n x),
      abs_sub_comm (klDiagPartialSum f lam n y)]
    exact abs_klKernelPartialSum_sub_le_of_le f hlam hnm x y

/-- Exact equality of sup norms of Cauchy differences between the off-diagonal kernel partial
sums `klKernelPartialSum` and the diagonal partial sums `klDiagPartialSum` on any compact space
`X` under nonnegative weights `0 ≤ lam j`. -/
theorem norm_klKernelPartialSum_sub_eq_norm_klDiagPartialSum_sub
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (n m : ℕ) :
    ‖klKernelPartialSum f lam n - klKernelPartialSum f lam m‖ =
      ‖klDiagPartialSum f lam n - klDiagPartialSum f lam m‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    rintro ⟨x, y⟩
    have hx : |klDiagPartialSum f lam n x - klDiagPartialSum f lam m x| ≤
        ‖klDiagPartialSum f lam n - klDiagPartialSum f lam m‖ := by
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
        (klDiagPartialSum f lam n - klDiagPartialSum f lam m).norm_coe_le_norm x
    have hy : |klDiagPartialSum f lam n y - klDiagPartialSum f lam m y| ≤
        ‖klDiagPartialSum f lam n - klDiagPartialSum f lam m‖ := by
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
        (klDiagPartialSum f lam n - klDiagPartialSum f lam m).norm_coe_le_norm y
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    calc |klKernelPartialSum f lam n (x, y) - klKernelPartialSum f lam m (x, y)|
        ≤ Real.sqrt |klDiagPartialSum f lam n x - klDiagPartialSum f lam m x| *
            Real.sqrt |klDiagPartialSum f lam n y - klDiagPartialSum f lam m y| :=
          abs_klKernelPartialSum_sub_le_sqrt_mul_sqrt f hlam n m x y
      _ ≤ Real.sqrt ‖klDiagPartialSum f lam n - klDiagPartialSum f lam m‖ *
            Real.sqrt ‖klDiagPartialSum f lam n - klDiagPartialSum f lam m‖ :=
          mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖klDiagPartialSum f lam n - klDiagPartialSum f lam m‖ :=
          Real.mul_self_sqrt (norm_nonneg _)
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, ← klKernelPartialSum_diag,
      ← klKernelPartialSum_diag]
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      (klKernelPartialSum f lam n - klKernelPartialSum f lam m).norm_coe_le_norm (x, x)

/-- Five-way equivalence between uniform and pointwise convergence of `klKernelPartialSum f lam n`
(with or without explicitly recording the covariance-kernel property) and uniform convergence of the
diagonal variance partial sums `klDiagPartialSum f lam n` on any compact domain `D ⊆ ℝ^d` under
nonnegative weights `0 ≤ lam j`. -/
theorem klKernelPartialSum_convergence_tfae
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : ℕ → C(D, ℝ)} {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    List.TFAE [
      ∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
        TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop,
      ∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
        ∀ p : D × D, Tendsto (fun n ↦ klKernelPartialSum f lam n p) atTop (𝓝 (K p)),
      ∃ K : C(D × D, ℝ),
        TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop,
      ∃ K : C(D × D, ℝ),
        ∀ p : D × D, Tendsto (fun n ↦ klKernelPartialSum f lam n p) atTop (𝓝 (K p)),
      ∃ v : C(D, ℝ),
        TendstoUniformly (fun n x ↦ klDiagPartialSum f lam n x) v atTop
    ] := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  tfae_have 1 → 2 := fun ⟨K, hcov, hunif⟩ ↦ ⟨K, hcov, fun p ↦ hunif.tendsto_at p⟩
  tfae_have 2 → 4 := fun ⟨K, _, htend⟩ ↦ ⟨K, htend⟩
  tfae_have 4 → 5 := by
    rintro ⟨K, htend⟩
    refine ⟨⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩, ?_⟩
    refine Monotone.tendstoUniformly_of_forall_tendsto
      (fun n ↦ (klDiagPartialSum f lam n).continuous)
      (fun m n hmn x ↦ klDiagPartialSum_mono f hlam x hmn)
      (K.continuous.comp (continuous_id.prodMk continuous_id)) fun x ↦ ?_
    simpa only [klKernelPartialSum_diag, ContinuousMap.coe_mk] using htend (x, x)
  tfae_have 5 → 3 := by
    rintro ⟨v, hv⟩
    have hcauchy_diag :
        CauchySeq (fun n ↦ BoundedContinuousFunction.mkOfCompact (klDiagPartialSum f lam n)) :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly
        (f := BoundedContinuousFunction.mkOfCompact v).mpr hv).cauchySeq
    have hcauchy_kern :
        CauchySeq (fun n ↦ BoundedContinuousFunction.mkOfCompact (klKernelPartialSum f lam n)) := by
      rw [Metric.cauchySeq_iff] at hcauchy_diag ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_diag ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist_eq :
          dist (BoundedContinuousFunction.mkOfCompact (klKernelPartialSum f lam m))
            (BoundedContinuousFunction.mkOfCompact (klKernelPartialSum f lam n)) =
          dist (BoundedContinuousFunction.mkOfCompact (klDiagPartialSum f lam m))
            (BoundedContinuousFunction.mkOfCompact (klDiagPartialSum f lam n)) := by
        rw [dist_eq_norm, dist_eq_norm]
        change ‖BoundedContinuousFunction.mkOfCompact
            (klKernelPartialSum f lam m - klKernelPartialSum f lam n)‖ =
          ‖BoundedContinuousFunction.mkOfCompact
            (klDiagPartialSum f lam m - klDiagPartialSum f lam n)‖
        rw [BoundedContinuousFunction.norm_mkOfCompact, BoundedContinuousFunction.norm_mkOfCompact,
          norm_klKernelPartialSum_sub_eq_norm_klDiagPartialSum_sub f hlam m n]
      rw [hdist_eq]
      exact hN m hm n hn
    obtain ⟨Kb, hKb⟩ := cauchySeq_tendsto_of_complete hcauchy_kern
    refine ⟨Kb.toContinuousMap, ?_⟩
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hKb
  tfae_have 3 → 1 := fun ⟨K, hunif⟩ ↦
    ⟨K, isCovarianceKernel_of_tendstoUniformly_klKernelPartialSum hlam hunif, hunif⟩
  tfae_finish

/-- Equivalence between uniform and pointwise convergence of `klKernelPartialSum f lam n`
to a continuous covariance kernel on a compact domain `D ⊆ ℝ^d` under nonnegative weights
`0 ≤ lam j`. -/
theorem exists_tendstoUniformly_klKernelPartialSum_iff_pointwise
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : ℕ → C(D, ℝ)} {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    ∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      ∀ p : D × D, Tendsto (fun n ↦ klKernelPartialSum f lam n p) atTop (𝓝 (K p)) :=
  (klKernelPartialSum_convergence_tfae hD hlam).out 1 2

end CauchyAndDini

end Papers.arxiv_2208_14779
