module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N.
   Van Buggenhout, "A Lanczos-type procedure for tensors", arXiv:2206.03730 (v1),
   https://arxiv.org/abs/2206.03730. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2206_03730.FrobeniusNorm
public import Papers.arxiv_2206_03730.LanczosProcess
public import Papers.arxiv_2206_03730.TimeOrderedDiscretization

/-!
# Tensor `⋆`-Resolvent Neumann Series, ODE Approximation, and Schur Continued Fraction

This file formalizes the 4-mode `⋆`-resolvent Neumann series, its convergence under power
contraction in the tensor Frobenius norm, the approximate sampled ODE solution vector, the
recursive Schur-complement matrix continued fraction for the `(0, 0)` slice of the Jacobi tensor
`⋆`-resolvent, exact resolvent recovery at lucky breakdown, and a smooth time-dependent ODE
counterexample for the transposed continued-fraction order in Section 5 of `arXiv:2206.03730`
(`arXiv:2206.03730v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03730.starResolvent`,
  `Papers.arxiv_2206_03730.norm_apply_le_tensor4FrobNorm`,
  `Papers.arxiv_2206_03730.one_le_tensor4FrobNorm_jacobiTensor_unrescaled`,
  `Papers.arxiv_2206_03730.summable_starTensorPow_of_pow_frobNorm_lt_one`,
  `Papers.arxiv_2206_03730.summable_starTensorPow_of_frobNorm_lt_one`,
  `Papers.arxiv_2206_03730.starResolvent_eq_id_add_tsum_succ`,
  `Papers.arxiv_2206_03730.starTensorId_sub_starTensorMul_starResolvent`,
  `Papers.arxiv_2206_03730.starResolvent_starTensorMul_starTensorId_sub`,
  `Papers.arxiv_2206_03730.eq_starResolvent_of_starTensorId_sub_starTensorMul_eq_id`,
  `Papers.arxiv_2206_03730.eq_starResolvent_of_starTensorId_sub_starTensorMul_eq_id_right`:
  `⋆`-resolvent Neumann series, power-contraction summability, and two-sided inverse uniqueness.
* `Papers.arxiv_2206_03730.approxSampledSolution`,
  `Papers.arxiv_2206_03730.approxSampledSolution_eq_heavisideTheta_one`: approximate sampled ODE
  solution `s_n = h⁻¹ (θ * R_*(𝒯_n)_{0,0}) e_0` and step-size cancellation for `h ≠ 0`.
* `Papers.arxiv_2206_03730.jacobiSchurDenom`, `Papers.arxiv_2206_03730.jacobiContinuedFraction`,
  `Papers.arxiv_2206_03730.jacobiFirstCol`,
  `Papers.arxiv_2206_03730.starTensorId_sub_jacobiTensor_starTensorHyperVec_jacobiFirstCol`,
  `Papers.arxiv_2206_03730.starResolvent_jacobiTensor_zero_zero_eq_continuedFraction`,
  `Papers.arxiv_2206_03730.jacobiContinuedFraction_three_unrescaled`,
  `Papers.arxiv_2206_03730.starResolvent_jacobiTensor_three_unrescaled`,
  `Papers.arxiv_2206_03730.starResolvent_lanczos_eq_of_lucky_breakdown`: backward Schur-complement
  matrix continued fraction, first-column solver, `n = 3` specialization, and lucky-breakdown
  exactness.
* `Papers.arxiv_2206_03730.swapped_continued_fraction_counterexample`: smooth time-dependent ODE
  witness showing that reversing the outer factors to `β_{k+1} (...)⁻¹ γ_{k+1}` disagrees with
  `R_*(𝒯_n)_{0,0}` even when `γ ≡ I_M`.

## Source correspondence

* Section 5 (`eq:odeappro`, `eq:starres`, `eq:heavisideDiscr`, `eq:star_resolvent`, lines 545–580
  in `arXiv:2206.03730v1`): `starResolvent`, `summable_starTensorPow_of_pow_frobNorm_lt_one`,
  `summable_starTensorPow_of_frobNorm_lt_one`, `starResolvent_eq_id_add_tsum_succ`,
  `starTensorId_sub_starTensorMul_starResolvent`, `starResolvent_starTensorMul_starTensorId_sub`,
  `approxSampledSolution`, `approxSampledSolution_eq_heavisideTheta_one`, `jacobiSchurDenom`,
  `jacobiContinuedFraction`, `starResolvent_jacobiTensor_zero_zero_eq_continuedFraction`,
  `starResolvent_lanczos_eq_of_lucky_breakdown`.
* Section 5.2.1 (line 730 in `arXiv:2206.03730v1`): `jacobiContinuedFraction_three_unrescaled`,
  `starResolvent_jacobiTensor_three_unrescaled`.

## Formalization Notes

* In Section 5 Eq. `(eq:star_resolvent)` (line 573 of `arXiv:2206.03730v1`), the general matrix
  continued fraction places `β_{k+1}` on the left and `γ_{k+1}` on the right
  (`α̃_1 - β_2 (...)⁻¹ γ_2`), opposite to the `γ_{k+1} (...)⁻¹ β_{k+1}` order required by block
  Gaussian elimination on `ℐ_* - 𝒯_n` and displayed for `n = 3`, `γ ≡ I_M` on line 730. Because the
  `M × M` coefficient slices do not commute in general, the two orders differ even for unrescaled
  Lanczos (`γ ≡ I_M`), as verified on the smooth time-dependent `2 × 2` ODE
  `A(t) = [[0, 1], [1, t]]` in `swapped_continued_fraction_counterexample`.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### `⋆`-Resolvent Neumann Series and Power-Contraction Convergence -/

section StarResolvent

/-- The 4-mode `⋆`-resolvent `R_*(𝒯) = ∑' k : ℕ, 𝒯^{k_*}` of `𝒯 : Tensor4 ℂ n n M`. -/
noncomputable def starResolvent {n M : ℕ} (𝒯 : Tensor4 ℂ n n M) : Tensor4 ℂ n n M :=
  ∑' k : ℕ, starTensorPow 𝒯 k

theorem starResolvent_def {n M : ℕ} (𝒯 : Tensor4 ℂ n n M) :
    starResolvent 𝒯 = ∑' k : ℕ, starTensorPow 𝒯 k := by rfl

/-- Every coordinate entry of a 4-mode tensor over `RCLike` scalars is bounded in norm by
`tensor4FrobNorm`. -/
theorem norm_apply_le_tensor4FrobNorm {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ M : ℕ}
    (𝒜 : Tensor4 𝕜 N₁ N₂ M) (i₁ : Fin N₁) (i₂ : Fin N₂) (j₁ j₂ : Fin M) :
    ‖𝒜 i₁ i₂ j₁ j₂‖ ≤ tensor4FrobNorm 𝒜 := by
  rw [← Real.sqrt_sq (norm_nonneg (𝒜 i₁ i₂ j₁ j₂)), tensor4FrobNorm_def]
  refine Real.sqrt_le_sqrt <|
    (Finset.single_le_sum (f := fun d : Fin M ↦ ‖𝒜 i₁ i₂ j₁ d‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₂)).trans <|
    (Finset.single_le_sum (f := fun c : Fin M ↦ ∑ d : Fin M, ‖𝒜 i₁ i₂ c d‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₁)).trans <|
    (Finset.single_le_sum (f := fun b : Fin N₂ ↦ ∑ c : Fin M, ∑ d : Fin M, ‖𝒜 i₁ b c d‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i₂)).trans <|
    Finset.single_le_sum
      (f := fun a : Fin N₁ ↦ ∑ b : Fin N₂, ∑ c : Fin M, ∑ d : Fin M, ‖𝒜 a b c d‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁)

/-- For unrescaled Lanczos (`γ ≡ I_M`) with `2 ≤ n` and `1 ≤ M`, the superdiagonal identity slice
forces `1 ≤ tensor4FrobNorm (jacobiTensor n α β (fun _ ↦ 1))`, so single-step contraction
`tensor4FrobNorm 𝒯_n < 1` never holds even when higher `⋆`-powers contract. -/
theorem one_le_tensor4FrobNorm_jacobiTensor_unrescaled {𝕜 : Type*} [RCLike 𝕜] {n M : ℕ}
    (hn : 2 ≤ n) (hM : 1 ≤ M) (α β : ℕ → Matrix (Fin M) (Fin M) 𝕜) :
    1 ≤ tensor4FrobNorm (jacobiTensor n α β (fun _ ↦ 1)) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩; let j₀ : Fin M := ⟨0, by omega⟩
  have hentry : jacobiTensor n α β (fun _ ↦ 1) i₀ i₁ j₀ j₀ = 1 := by
    rw [jacobiTensor_superdiag α β (fun _ ↦ (1 : Matrix (Fin M) (Fin M) 𝕜)) (i₁ := i₀) (i₂ := i₁)
      rfl, Matrix.one_apply_eq]
  simpa only [hentry, norm_one] using
    norm_apply_le_tensor4FrobNorm (jacobiTensor n α β (fun _ ↦ 1)) i₀ i₁ j₀ j₀

private lemma tensor4FrobNorm_starTensorPow_mul_succ_le {n M : ℕ} (𝒯 : Tensor4 ℂ n n M) (m : ℕ) :
    ∀ q : ℕ, tensor4FrobNorm (starTensorPow 𝒯 ((q + 1) * m)) ≤
      tensor4FrobNorm (starTensorPow 𝒯 m) ^ (q + 1)
  | 0 => by rw [zero_add, one_mul, pow_one]
  | q + 1 => by
    rw [show (q + 1 + 1) * m = (q + 1) * m + m by ring, starTensorPow_add, pow_succ]
    exact (tensor4FrobNorm_starTensorMul_le _ _).trans <|
      mul_le_mul_of_nonneg_right (tensor4FrobNorm_starTensorPow_mul_succ_le 𝒯 m q)
        (tensor4FrobNorm_nonneg _)

private lemma sum_range_mul_pow_div {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    ∀ Q : ℕ, (∑ k ∈ Finset.range (Q * m), r ^ (k / m)) = (m : ℝ) * ∑ q ∈ Finset.range Q, r ^ q
  | 0 => by simp
  | Q + 1 => by
    have hm0 : 0 < m := by omega
    rw [show (Q + 1) * m = Q * m + m by ring, Finset.sum_range_add, sum_range_mul_pow_div hm r Q,
      Finset.sum_range_succ, mul_add]
    congr 1
    have hblock : ∀ j ∈ Finset.range m, r ^ ((Q * m + j) / m) = r ^ Q := fun j hj ↦ by
      rw [mul_comm Q m, Nat.mul_add_div hm0, Nat.div_eq_of_lt (Finset.mem_range.mp hj), add_zero]
    rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma summable_pow_div_mul_const {m : ℕ} (hm : 1 ≤ m) {r C : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hC : 0 ≤ C) : Summable (fun k : ℕ ↦ r ^ (k / m + 1) * C) := by
  refine summable_of_sum_range_le (c := (m : ℝ) * (r * C) / (1 - r))
    (fun _ ↦ mul_nonneg (pow_nonneg hr0 _) hC) fun K ↦ ?_
  have hsub : (∑ k ∈ Finset.range K, r ^ (k / m + 1) * C) ≤
      ∑ k ∈ Finset.range (K * m), r ^ (k / m + 1) * C :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_mul_of_pos_right K (by omega)))
      (fun _ _ _ ↦ mul_nonneg (pow_nonneg hr0 _) hC)
  have hfactor : (∑ k ∈ Finset.range (K * m), r ^ (k / m + 1) * C) =
      (r * C) * ∑ k ∈ Finset.range (K * m), r ^ (k / m) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
  rw [hfactor, sum_range_mul_pow_div hm r K] at hsub
  have hgeom : ∑ q ∈ Finset.range K, r ^ q ≤ (1 - r)⁻¹ := by
    have hsum := hasSum_geometric_of_lt_one hr0 hr1
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range K) fun q _ ↦ pow_nonneg hr0 q
  have hrC : 0 ≤ r * C := mul_nonneg hr0 hC
  exact hsub.trans <| (by gcongr : (r * C) * ((m : ℝ) * ∑ q ∈ Finset.range K, r ^ q) ≤
    (r * C) * ((m : ℝ) * (1 - r)⁻¹)).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Power-contraction convergence of the `⋆`-resolvent Neumann series: if `1 ≤ m` and
`tensor4FrobNorm (starTensorPow 𝒯 m) < 1`, then `starTensorPow 𝒯` is summable in `Tensor4 ℂ n n M`.
-/
theorem summable_starTensorPow_of_pow_frobNorm_lt_one {n M m : ℕ} {𝒯 : Tensor4 ℂ n n M}
    (hm : 1 ≤ m) (hnorm : tensor4FrobNorm (starTensorPow 𝒯 m) < 1) :
    Summable (starTensorPow 𝒯) := by
  let r : ℝ := tensor4FrobNorm (starTensorPow 𝒯 m)
  let C : ℝ := ∑ s ∈ Finset.range m, tensor4FrobNorm (starTensorPow 𝒯 s)
  have hr0 : 0 ≤ r := tensor4FrobNorm_nonneg _
  have hmaj := summable_pow_div_mul_const hm hr0 hnorm
    (C := C) (Finset.sum_nonneg fun s _ ↦ tensor4FrobNorm_nonneg _)
  refine Pi.summable.mpr fun i₁ ↦ Pi.summable.mpr fun i₂ ↦
    Pi.summable.mpr fun j₁ ↦ Pi.summable.mpr fun j₂ ↦ (summable_nat_add_iff m).mp ?_
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  have hdiv : k + m = (k / m + 1) * m + k % m := by
    calc k + m = m * (k / m) + k % m + m := by rw [Nat.div_add_mod]
      _ = (k / m + 1) * m + k % m := by ring
  have hrem_le : tensor4FrobNorm (starTensorPow 𝒯 (k % m)) ≤ C :=
    Finset.single_le_sum (fun _ _ ↦ tensor4FrobNorm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  calc
    ‖starTensorPow 𝒯 (k + m) i₁ i₂ j₁ j₂‖
      ≤ tensor4FrobNorm (starTensorPow 𝒯 (k + m)) := norm_apply_le_tensor4FrobNorm _ i₁ i₂ j₁ j₂
    _ ≤ tensor4FrobNorm (starTensorPow 𝒯 ((k / m + 1) * m)) *
          tensor4FrobNorm (starTensorPow 𝒯 (k % m)) := by
        rw [hdiv, starTensorPow_add]; exact tensor4FrobNorm_starTensorMul_le _ _
    _ ≤ r ^ (k / m + 1) * C :=
        mul_le_mul (tensor4FrobNorm_starTensorPow_mul_succ_le 𝒯 m (k / m)) hrem_le
          (tensor4FrobNorm_nonneg _) (pow_nonneg hr0 _)

/-- Single-step contraction specialization (`m = 1`): if `tensor4FrobNorm 𝒯 < 1`, then
`starTensorPow 𝒯` is summable. -/
theorem summable_starTensorPow_of_frobNorm_lt_one {n M : ℕ} {𝒯 : Tensor4 ℂ n n M}
    (hnorm : tensor4FrobNorm 𝒯 < 1) : Summable (starTensorPow 𝒯) :=
  summable_starTensorPow_of_pow_frobNorm_lt_one (m := 1) le_rfl (by rwa [starTensorPow_one])

/-- Decomposition `R_*(𝒯) = ℐ_* + ∑' k : ℕ, 𝒯^{(k + 1)_*}` when `starTensorPow 𝒯` is summable. -/
theorem starResolvent_eq_id_add_tsum_succ {n M : ℕ} {𝒯 : Tensor4 ℂ n n M}
    (hsum : Summable (starTensorPow 𝒯)) :
    starResolvent 𝒯 = starTensorId n M + ∑' k : ℕ, starTensorPow 𝒯 (k + 1) := by
  rw [starResolvent_def, hsum.tsum_eq_zero_add, starTensorPow_zero]

private lemma starTensorId_sub_mul_sum_range {R : Type*} [Ring R] {n M : ℕ} (𝒯 : Tensor4 R n n M) :
    ∀ K : ℕ, (starTensorId n M - 𝒯) ⋆ₜ (∑ k ∈ Finset.range K, starTensorPow 𝒯 k) =
      starTensorId n M - starTensorPow 𝒯 K
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty, starTensorMul_zero, starTensorPow_zero, sub_self]
  | K + 1 => by
    rw [Finset.sum_range_succ, starTensorMul_add, starTensorId_sub_mul_sum_range 𝒯 K,
      sub_starTensorMul, starTensorId_starTensorMul, ← starTensorPow_succ']; abel
private lemma sum_range_mul_starTensorId_sub {R : Type*} [Ring R] {n M : ℕ} (𝒯 : Tensor4 R n n M) :
    ∀ K : ℕ, (∑ k ∈ Finset.range K, starTensorPow 𝒯 k) ⋆ₜ (starTensorId n M - 𝒯) =
      starTensorId n M - starTensorPow 𝒯 K
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty, zero_starTensorMul, starTensorPow_zero, sub_self]
  | K + 1 => by
    rw [Finset.sum_range_succ, add_starTensorMul, sum_range_mul_starTensorId_sub 𝒯 K,
      starTensorMul_sub, starTensorMul_starTensorId, ← starTensorPow_succ]; abel
private lemma continuous_starTensorMul_left {n M : ℕ} (𝒜 : Tensor4 ℂ n n M) :
    Continuous (fun 𝒳 : Tensor4 ℂ n n M ↦ 𝒜 ⋆ₜ 𝒳) := by
  refine continuous_pi fun i₁ ↦ continuous_pi fun i₂ ↦
    continuous_pi fun j₁ ↦ continuous_pi fun j₂ ↦ ?_
  have h : (fun 𝒳 : Tensor4 ℂ n n M ↦ (𝒜 ⋆ₜ 𝒳) i₁ i₂ j₁ j₂) =
      fun 𝒳 ↦ ∑ k : Fin n, ∑ m : Fin M, 𝒜 i₁ k j₁ m * 𝒳 k i₂ m j₂ := by
    ext 𝒳; simp only [starTensorMul_apply, Matrix.sum_apply, Matrix.mul_apply]
  rw [h]; fun_prop
private lemma continuous_starTensorMul_right {n M : ℕ} (𝒜 : Tensor4 ℂ n n M) :
    Continuous (fun 𝒳 : Tensor4 ℂ n n M ↦ 𝒳 ⋆ₜ 𝒜) := by
  refine continuous_pi fun i₁ ↦ continuous_pi fun i₂ ↦
    continuous_pi fun j₁ ↦ continuous_pi fun j₂ ↦ ?_
  have h : (fun 𝒳 : Tensor4 ℂ n n M ↦ (𝒳 ⋆ₜ 𝒜) i₁ i₂ j₁ j₂) =
      fun 𝒳 ↦ ∑ k : Fin n, ∑ m : Fin M, 𝒳 i₁ k j₁ m * 𝒜 k i₂ m j₂ := by
    ext 𝒳; simp only [starTensorMul_apply, Matrix.sum_apply, Matrix.mul_apply]
  rw [h]; fun_prop

/-- Right `⋆`-inverse identity `(ℐ_* - 𝒯) ⋆ₜ R_*(𝒯) = ℐ_*` whenever `starTensorPow 𝒯` is summable.
-/
theorem starTensorId_sub_starTensorMul_starResolvent {n M : ℕ} {𝒯 : Tensor4 ℂ n n M}
    (hsum : Summable (starTensorPow 𝒯)) :
    (starTensorId n M - 𝒯) ⋆ₜ starResolvent 𝒯 = starTensorId n M := by
  have hL := ((continuous_starTensorMul_left (starTensorId n M - 𝒯)).tendsto _).comp
    (starResolvent_def 𝒯 ▸ hsum.hasSum.tendsto_sum_nat)
  simp_rw [Function.comp_def, starTensorId_sub_mul_sum_range] at hL
  exact tendsto_nhds_unique hL
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hsum.tendsto_atTop_zero)

/-- Left `⋆`-inverse identity `R_*(𝒯) ⋆ₜ (ℐ_* - 𝒯) = ℐ_*` whenever `starTensorPow 𝒯` is summable. -/
theorem starResolvent_starTensorMul_starTensorId_sub {n M : ℕ} {𝒯 : Tensor4 ℂ n n M}
    (hsum : Summable (starTensorPow 𝒯)) :
    starResolvent 𝒯 ⋆ₜ (starTensorId n M - 𝒯) = starTensorId n M := by
  have hL := ((continuous_starTensorMul_right (starTensorId n M - 𝒯)).tendsto _).comp
    (starResolvent_def 𝒯 ▸ hsum.hasSum.tendsto_sum_nat)
  simp_rw [Function.comp_def, sum_range_mul_starTensorId_sub] at hL
  exact tendsto_nhds_unique hL
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hsum.tendsto_atTop_zero)

/-- Uniqueness of the right `⋆`-inverse of `ℐ_* - 𝒯`: when `starTensorPow 𝒯` is summable, any
tensor `𝒳` satisfying `(ℐ_* - 𝒯) ⋆ₜ 𝒳 = ℐ_*` equals `starResolvent 𝒯`. -/
theorem eq_starResolvent_of_starTensorId_sub_starTensorMul_eq_id {n M : ℕ}
    {𝒯 𝒳 : Tensor4 ℂ n n M} (hsum : Summable (starTensorPow 𝒯))
    (h𝒳 : (starTensorId n M - 𝒯) ⋆ₜ 𝒳 = starTensorId n M) : 𝒳 = starResolvent 𝒯 := by
  rw [← starTensorId_starTensorMul 𝒳, ← starResolvent_starTensorMul_starTensorId_sub hsum,
    starTensorMul_assoc, h𝒳, starTensorMul_starTensorId]

/-- Uniqueness of the left `⋆`-inverse of `ℐ_* - 𝒯`: when `starTensorPow 𝒯` is summable, any
tensor `𝒳` satisfying `𝒳 ⋆ₜ (ℐ_* - 𝒯) = ℐ_*` equals `starResolvent 𝒯`. -/
theorem eq_starResolvent_of_starTensorId_sub_starTensorMul_eq_id_right {n M : ℕ}
    {𝒯 𝒳 : Tensor4 ℂ n n M} (hsum : Summable (starTensorPow 𝒯))
    (h𝒳 : 𝒳 ⋆ₜ (starTensorId n M - 𝒯) = starTensorId n M) : 𝒳 = starResolvent 𝒯 := by
  rw [← starTensorMul_starTensorId 𝒳, ← starTensorId_sub_starTensorMul_starResolvent hsum,
    ← starTensorMul_assoc, h𝒳, starTensorId_starTensorMul]

end StarResolvent

/-! ### Approximate Sampled Solution of the Matrix ODE -/

section ApproxSampledSolution

/-- The Lanczos `⋆`-resolvent approximation `s_n = h⁻¹ • (θ * R_*(𝒯)_{0,0}) *ᵥ e_0` to the sampled
sesquilinear solution vector `ŝ ∈ ℂ^M`. -/
noncomputable def approxSampledSolution {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (h : ℝ)
    (𝒯 : Tensor4 ℂ n n M) : Fin M → ℂ :=
  ((h : ℂ)⁻¹ • (heavisideTheta M (h : ℂ) * starResolvent 𝒯 ⟨0, hn⟩ ⟨0, hn⟩)) *ᵥ
    Pi.single ⟨0, hM⟩ (1 : ℂ)

theorem approxSampledSolution_def {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (h : ℝ)
    (𝒯 : Tensor4 ℂ n n M) :
    approxSampledSolution hn hM h 𝒯 =
      ((h : ℂ)⁻¹ • (heavisideTheta M (h : ℂ) * starResolvent 𝒯 ⟨0, hn⟩ ⟨0, hn⟩)) *ᵥ
        Pi.single ⟨0, hM⟩ (1 : ℂ) := by rfl

/-- For nonzero step size `h ≠ 0`, the `h⁻¹` prefactor cancels the step-size factor inside
`heavisideTheta M (h : ℂ)`, expressing `approxSampledSolution` via `heavisideTheta M 1`. -/
theorem approxSampledSolution_eq_heavisideTheta_one {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {h : ℝ} (hh : h ≠ 0) (𝒯 : Tensor4 ℂ n n M) :
    approxSampledSolution hn hM h 𝒯 =
      (heavisideTheta M (1 : ℂ) * starResolvent 𝒯 ⟨0, hn⟩ ⟨0, hn⟩) *ᵥ
        Pi.single ⟨0, hM⟩ (1 : ℂ) := by
  rw [approxSampledSolution_def, heavisideTheta_eq_smul M (h : ℂ), Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh), one_smul]

end ApproxSampledSolution

/-! ### Recursive Schur-Complement Matrix Continued Fraction and Lucky-Breakdown Exactness -/

section SchurContinuedFraction

private lemma mul_inv_of_isUnit {R : Type*} [CommRing R] {M : ℕ} {A : Matrix (Fin M) (Fin M) R}
    (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
private lemma inv_mul_of_isUnit {R : Type*} [CommRing R] {M : ℕ} {A : Matrix (Fin M) (Fin M) R}
    (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

/-- Backward recursive Schur-complement denominator sequence `D_k` (`0 ≤ k < n`) associated with
`ℐ_* - jacobiTensor n α β γ`, satisfying `D_{n-1} = 1 - α (n - 1)` and
`D_k = (1 - α k) - γ (k + 1) * (D_{k+1})⁻¹ * β (k + 1)` for `k + 1 < n` (`0` for `n ≤ k`). -/
noncomputable def jacobiSchurDenom {R : Type*} [CommRing R] {M : ℕ} (n : ℕ)
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (k : ℕ) : Matrix (Fin M) (Fin M) R :=
  if _ : k < n then
    if k + 1 = n then 1 - α k
    else (1 - α k) - γ (k + 1) * (jacobiSchurDenom n α β γ (k + 1))⁻¹ * β (k + 1)
  else 0
termination_by n - k
decreasing_by omega

/-- Outside the active block range (`n ≤ k`), `jacobiSchurDenom n α β γ k` vanishes. -/
@[simp, grind =] theorem jacobiSchurDenom_of_ge {R : Type*} [CommRing R] {M n k : ℕ}
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (hk : n ≤ k) : jacobiSchurDenom n α β γ k = 0 := by
  rw [jacobiSchurDenom]; simp only [show ¬ k < n by omega, ↓reduceDIte]

/-- Terminal Schur-complement denominator (`k + 1 = n`): `D_{n-1} = 1 - α (n - 1)`. -/
@[simp, grind =] theorem jacobiSchurDenom_last {R : Type*} [CommRing R] {M n k : ℕ}
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (hk : k + 1 = n) :
    jacobiSchurDenom n α β γ k = 1 - α k := by
  rw [jacobiSchurDenom]; simp only [show k < n by omega, ↓reduceDIte, hk, ↓reduceIte]

/-- Stepwise backward Schur-complement recurrence for `k + 1 < n`:
`D_k = (1 - α k) - γ (k + 1) * (D_{k+1})⁻¹ * β (k + 1)`. -/
theorem jacobiSchurDenom_of_lt {R : Type*} [CommRing R] {M n k : ℕ}
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (hk : k + 1 < n) :
    jacobiSchurDenom n α β γ k =
      (1 - α k) - γ (k + 1) * (jacobiSchurDenom n α β γ (k + 1))⁻¹ * β (k + 1) := by
  rw [jacobiSchurDenom]
  simp only [show k < n by omega, ↓reduceDIte, show k + 1 ≠ n by omega, ↓reduceIte]

/-- The matrix continued fraction `(D_0)⁻¹ = (jacobiSchurDenom n α β γ 0)⁻¹` representing the
`(0, 0)` slice of `(ℐ_* - jacobiTensor n α β γ)⁻¹`. -/
noncomputable def jacobiContinuedFraction {R : Type*} [CommRing R] {M : ℕ} (n : ℕ)
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) : Matrix (Fin M) (Fin M) R :=
  (jacobiSchurDenom n α β γ 0)⁻¹

theorem jacobiContinuedFraction_def {R : Type*} [CommRing R] {M : ℕ} (n : ℕ)
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) :
    jacobiContinuedFraction n α β γ = (jacobiSchurDenom n α β γ 0)⁻¹ := by rfl

private noncomputable def jacobiFirstColSeq {R : Type*} [CommRing R] {M : ℕ} (n : ℕ)
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) : ℕ → Matrix (Fin M) (Fin M) R
  | 0 => (jacobiSchurDenom n α β γ 0)⁻¹
  | k + 1 => (jacobiSchurDenom n α β γ (k + 1))⁻¹ * β (k + 1) * jacobiFirstColSeq n α β γ k

/-- Forward-substituted hypervector column `X : HyperVec R n M` solving `(ℐ_* - 𝒯_n) ⋆ᵥ X = E_0`,
with `X_0 = (D_0)⁻¹` and `X_{k+1} = (D_{k+1})⁻¹ * β (k + 1) * X_k`. -/
noncomputable def jacobiFirstCol {R : Type*} [CommRing R] {M : ℕ} (n : ℕ)
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) : HyperVec R n M :=
  fun i ↦ jacobiFirstColSeq n α β γ i.1

/-- Initial block entry `X_0 = jacobiContinuedFraction n α β γ` of `jacobiFirstCol`. -/
@[simp, grind =] theorem jacobiFirstCol_zero {R : Type*} [CommRing R] {M n : ℕ} (hn : 1 ≤ n)
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) :
    jacobiFirstCol n α β γ ⟨0, hn⟩ = jacobiContinuedFraction n α β γ := by rfl

/-- Forward recurrence `X_{k+1} = (D_{k+1})⁻¹ * β (k + 1) * X_k` for `jacobiFirstCol`. -/
theorem jacobiFirstCol_succ {R : Type*} [CommRing R] {M n k : ℕ} (hk : k + 1 < n)
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) :
    jacobiFirstCol n α β γ ⟨k + 1, hk⟩ =
      (jacobiSchurDenom n α β γ (k + 1))⁻¹ * β (k + 1) *
        jacobiFirstCol n α β γ ⟨k, Nat.lt_of_succ_lt hk⟩ := by rfl

private lemma jacobiTensor_decomp {R : Type*} [AddCommMonoid R] {M n : ℕ}
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (i₁ i₂ : Fin n) :
    jacobiTensor n α β γ i₁ i₂ =
      (if i₁ = i₂ then α i₂.1 else 0) + (if i₂.1 = i₁.1 + 1 then γ i₂.1 else 0) +
        (if i₁.1 = i₂.1 + 1 then β i₁.1 else 0) := by
  rw [jacobiTensor_apply]
  by_cases h1 : i₁ = i₂
  · subst h1; simp
  · simp only [h1, show i₁.1 ≠ i₂.1 from fun h ↦ h1 (Fin.ext h), ↓reduceIte, zero_add]
    by_cases h2 : i₂.1 = i₁.1 + 1
    · simp [h2, show ¬ (i₁.1 = i₁.1 + 1 + 1) by omega]
    · simp [h2]
private lemma sum_fin_eq_pred {A : Type*} [AddCommMonoid A] {n : ℕ} (k : Fin n) (f : ℕ → A) :
    (∑ j : Fin n, if k.1 = j.1 + 1 then f j.1 else 0) = if k.1 = 0 then 0 else f (k.1 - 1) := by
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · have hconv : ∀ j : Fin n, (k.1 = j.1 + 1) ↔ j = ⟨k.1 - 1, by omega⟩ := fun j ↦
      ⟨fun h ↦ by ext; dsimp; omega, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega⟩
    simp [hk0, hconv]
private lemma sum_fin_eq_succ {A : Type*} [AddCommMonoid A] {n : ℕ} (k : Fin n) (f : ℕ → A) :
    (∑ j : Fin n, if j.1 = k.1 + 1 then f j.1 else 0) =
      if k.1 + 1 = n then 0 else f (k.1 + 1) := by
  by_cases hkn : k.1 + 1 = n
  · simp only [hkn, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> [omega; rfl]
  · have hconv : ∀ j : Fin n, (j.1 = k.1 + 1) ↔ j = ⟨k.1 + 1, by omega⟩ :=
      fun j ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congr_arg Fin.val h⟩
    simp [hkn, hconv]

/-- Algebraic first-column solver over any commutative ring: when every Schur-complement
denominator `D_k = jacobiSchurDenom n α β γ k` (`k < n`) is invertible, `jacobiFirstCol n α β γ`
solves `((ℐ_* - jacobiTensor n α β γ) ⋆ᵥ X) i = if i = ⟨0, hn⟩ then 1 else 0`. -/
theorem starTensorId_sub_jacobiTensor_starTensorHyperVec_jacobiFirstCol {R : Type*} [CommRing R]
    {M n : ℕ} (hn : 1 ≤ n) {α β γ : ℕ → Matrix (Fin M) (Fin M) R}
    (hunit : ∀ k < n, IsUnit (jacobiSchurDenom n α β γ k)) (i : Fin n) :
    ((starTensorId n M - jacobiTensor n α β γ) ⋆ᵥ jacobiFirstCol n α β γ) i =
      if i = ⟨0, hn⟩ then 1 else 0 := by
  rw [sub_starTensorHyperVec, starTensorId_starTensorHyperVec, Pi.sub_apply,
    starTensorHyperVec_apply]
  simp_rw [jacobiFirstCol, jacobiTensor_decomp, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    sum_fin_eq_succ i (fun m ↦ γ m * jacobiFirstColSeq n α β γ m),
    sum_fin_eq_pred i (fun m ↦ β i.1 * jacobiFirstColSeq n α β γ m)]
  have hfirst : jacobiFirstColSeq n α β γ i.1 -
      (α i.1 * jacobiFirstColSeq n α β γ i.1 +
        (if i.1 + 1 = n then 0 else γ (i.1 + 1) * jacobiFirstColSeq n α β γ (i.1 + 1))) =
      jacobiSchurDenom n α β γ i.1 * jacobiFirstColSeq n α β γ i.1 := by
    by_cases hkn : i.1 + 1 = n
    · simp only [hkn, ↓reduceIte, add_zero]
      rw [jacobiSchurDenom_last α β γ hkn, sub_mul, one_mul]
    · simp only [hkn, ↓reduceIte, jacobiFirstColSeq]
      rw [jacobiSchurDenom_of_lt α β γ (by omega : i.1 + 1 < n)]
      simp only [sub_mul, one_mul, Matrix.mul_assoc]; abel
  rw [show ∀ a b c : Matrix (Fin M) (Fin M) R, a - (b + c) = (a - b) - c from fun _ _ _ ↦ by abel,
    hfirst]
  rcases eq_or_ne i ⟨0, hn⟩ with rfl | hne
  · simp only [↓reduceIte, sub_zero, jacobiFirstColSeq]
    exact mul_inv_of_isUnit (hunit 0 hn)
  · have hi0 : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hi0)
    have hkn : k + 1 < n := hk ▸ i.2
    simp only [hne, hk, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, jacobiFirstColSeq]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_of_isUnit (hunit (k + 1) hkn),
      Matrix.one_mul, sub_self]

/-- Matrix continued-fraction formula for the `(0, 0)` slice of the Jacobi tensor `⋆`-resolvent:
when `starTensorPow (jacobiTensor n α β γ)` is summable and all Schur-complement denominators
`jacobiSchurDenom n α β γ k` (`k < n`) are invertible,
`starResolvent (jacobiTensor n α β γ) ⟨0, hn⟩ ⟨0, hn⟩ = jacobiContinuedFraction n α β γ`. -/
theorem starResolvent_jacobiTensor_zero_zero_eq_continuedFraction {n M : ℕ} (hn : 1 ≤ n)
    {α β γ : ℕ → Matrix (Fin M) (Fin M) ℂ}
    (hsum : Summable (starTensorPow (jacobiTensor n α β γ)))
    (hunit : ∀ k < n, IsUnit (jacobiSchurDenom n α β γ k)) :
    starResolvent (jacobiTensor n α β γ) ⟨0, hn⟩ ⟨0, hn⟩ = jacobiContinuedFraction n α β γ := by
  let E₀ : HyperVec ℂ n M := fun i ↦ if i = ⟨0, hn⟩ then 1 else 0
  have hcol : (starTensorId n M - jacobiTensor n α β γ) ⋆ᵥ jacobiFirstCol n α β γ = E₀ :=
    funext (starTensorId_sub_jacobiTensor_starTensorHyperVec_jacobiFirstCol hn hunit)
  have hX : jacobiFirstCol n α β γ = starResolvent (jacobiTensor n α β γ) ⋆ᵥ E₀ := by
    rw [← starTensorId_starTensorHyperVec (jacobiFirstCol n α β γ),
      ← starResolvent_starTensorMul_starTensorId_sub hsum, starTensorHyperVec_assoc, hcol]
  have h0 := congr_fun hX ⟨0, hn⟩
  rw [jacobiFirstCol_zero hn, starTensorHyperVec_apply] at h0
  simpa only [E₀, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using h0.symm

/-- Explicit three-level matrix continued fraction for `n = 3` and unrescaled `γ = fun _ ↦ 1`:
`jacobiContinuedFraction 3 α β (fun _ ↦ 1) =
  ((1 - α 0) - ((1 - α 1) - (1 - α 2)⁻¹ * β 2)⁻¹ * β 1)⁻¹`. -/
theorem jacobiContinuedFraction_three_unrescaled {R : Type*} [CommRing R] {M : ℕ}
    (α β : ℕ → Matrix (Fin M) (Fin M) R) :
    jacobiContinuedFraction 3 α β (fun _ ↦ 1) =
      ((1 - α 0) - ((1 - α 1) - (1 - α 2)⁻¹ * β 2)⁻¹ * β 1)⁻¹ := by
  rw [jacobiContinuedFraction_def, jacobiSchurDenom_of_lt α β (fun _ ↦ 1) (by omega : 0 + 1 < 3),
    jacobiSchurDenom_of_lt α β (fun _ ↦ 1) (by omega : 1 + 1 < 3),
    jacobiSchurDenom_last α β (fun _ ↦ 1) (rfl : 2 + 1 = 3), Matrix.one_mul, Matrix.one_mul]

/-- Explicit `(0, 0)` `⋆`-resolvent evaluation for `n = 3` and unrescaled `γ = fun _ ↦ 1`:
`R_*(𝒯_3)_{0,0} = ((1 - α 0) - ((1 - α 1) - (1 - α 2)⁻¹ * β 2)⁻¹ * β 1)⁻¹` when `starTensorPow 𝒯_3`
is summable and the three Schur-complement denominators are invertible. -/
theorem starResolvent_jacobiTensor_three_unrescaled {M : ℕ} {α β : ℕ → Matrix (Fin M) (Fin M) ℂ}
    (hsum : Summable (starTensorPow (jacobiTensor 3 α β (fun _ ↦ 1)))) (hu₂ : IsUnit (1 - α 2))
    (hu₁ : IsUnit ((1 - α 1) - (1 - α 2)⁻¹ * β 2))
    (hu₀ : IsUnit ((1 - α 0) - ((1 - α 1) - (1 - α 2)⁻¹ * β 2)⁻¹ * β 1)) :
    starResolvent (jacobiTensor 3 α β (fun _ ↦ 1)) 0 0 =
      ((1 - α 0) - ((1 - α 1) - (1 - α 2)⁻¹ * β 2)⁻¹ * β 1)⁻¹ := by
  have hunit : ∀ k < 3, IsUnit (jacobiSchurDenom 3 α β (fun _ ↦ 1) k) := by
    rintro (_ | _ | _ | _) hk
    · simpa only [jacobiSchurDenom_of_lt α β (fun _ ↦ 1) (by omega : 0 + 1 < 3),
        jacobiSchurDenom_of_lt α β (fun _ ↦ 1) (by omega : 1 + 1 < 3),
        jacobiSchurDenom_last α β (fun _ ↦ 1) (rfl : 2 + 1 = 3), Matrix.one_mul] using hu₀
    · simpa only [jacobiSchurDenom_of_lt α β (fun _ ↦ 1) (by omega : 1 + 1 < 3),
        jacobiSchurDenom_last α β (fun _ ↦ 1) (rfl : 2 + 1 = 3), Matrix.one_mul] using hu₁
    · simpa only [jacobiSchurDenom_last α β (fun _ ↦ 1) (rfl : 2 + 1 = 3)] using hu₂
    · omega
  have hcf := starResolvent_jacobiTensor_zero_zero_eq_continuedFraction (n := 3) (by omega) hsum
    hunit
  rwa [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, jacobiContinuedFraction_three_unrescaled] at hcf

/-- Exact `⋆`-resolvent projection at lucky breakdown: if `n`-step breakdown-free Lanczos
terminates with `lanczosVHat 𝒜 v w γ n = 0` and both `starTensorPow 𝒜` and `starTensorPow 𝒯_n` are
summable, then `(w̄ ⊗ᵢ I_M) ⋆ₕ (R_*(𝒜) ⋆ᵥ (v ⊗ᵢ I_M)) = R_*(𝒯_n)_{0,0}`. -/
theorem starResolvent_lanczos_eq_of_lucky_breakdown {N M n : ℕ} {𝒜 : Tensor4 ℂ N N M}
    {v w : Fin N → ℂ} {γ : ℕ → Matrix (Fin M) (Fin M) ℂ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) (hsum𝒜 : Summable (starTensorPow 𝒜))
    (hsum𝒯 : Summable (starTensorPow (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ)
      γ)))
    (hlucky : lanczosVHat 𝒜 v w γ n = 0) :
    dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) ℂ) ⋆ₕ
        (starResolvent 𝒜 ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) ℂ))) =
      starResolvent (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ)
        ⟨0, hn⟩ ⟨0, hn⟩ := by
  let 𝒱 := basisTensorV (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1)
  let 𝒲 := basisTensorW (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1)
  let 𝒯 := jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ
  have hres0 : residualTensorV n (0 : HyperVec ℂ N M) = 0 := by
    ext i k j₁ j₂; simp only [residualTensorV_apply, Pi.zero_apply, ite_self, Matrix.zero_apply]
  have hinter : 𝒜 ⋆ₜ 𝒱 = 𝒱 ⋆ₜ 𝒯 := by
    simpa only [𝒱, 𝒯, hlucky, hres0, add_zero] using lanczos_three_term_recurrence_V hbf
  have hsub : (starTensorId N M - 𝒜) ⋆ₜ 𝒱 = 𝒱 ⋆ₜ (starTensorId n M - 𝒯) := by
    rw [sub_starTensorMul, starTensorMul_sub, starTensorId_starTensorMul,
      starTensorMul_starTensorId, hinter]
  have hres_inter : starResolvent 𝒜 ⋆ₜ 𝒱 = 𝒱 ⋆ₜ starResolvent 𝒯 := by
    calc
      starResolvent 𝒜 ⋆ₜ 𝒱
        = starResolvent 𝒜 ⋆ₜ ((𝒱 ⋆ₜ (starTensorId n M - 𝒯)) ⋆ₜ starResolvent 𝒯) := by
            rw [starTensorMul_assoc, starTensorId_sub_starTensorMul_starResolvent hsum𝒯,
              starTensorMul_starTensorId]
      _ = 𝒱 ⋆ₜ starResolvent 𝒯 := by
            rw [← hsub]
            simp only [← starTensorMul_assoc, starResolvent_starTensorMul_starTensorId_sub hsum𝒜,
              starTensorId_starTensorMul]
  have hproj : 𝒲 ⋆ₜ (starResolvent 𝒜 ⋆ₜ 𝒱) = starResolvent 𝒯 := by
    rw [hres_inter, ← starTensorMul_assoc,
      (isStarBiorthonormal_def _ _).mp (lanczos_isStarBiorthonormal hbf),
      starTensorId_starTensorMul]
  let e₀ : Fin n := ⟨0, hn⟩
  have heval := congr_fun (congr_fun hproj e₀) e₀
  rw [starTensorMul_apply] at heval
  have hsum_eq : (∑ i : Fin N, 𝒲 e₀ i * (starResolvent 𝒜 ⋆ₜ 𝒱) i e₀) =
      lanczosW 𝒜 v w γ 0 ⋆ₕ (starResolvent 𝒜 ⋆ᵥ lanczosV 𝒜 v w γ 0) := by
    rw [starHyperVecInner_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [𝒲, 𝒱, e₀, basisTensorW_apply, starTensorMul_basisTensorV_apply]
  rwa [hsum_eq, lanczosW_zero, lanczosV_zero] at heval

end SchurContinuedFraction

/-! ### Smooth Time-Dependent ODE Counterexample to Transposed Continued Fraction -/

section SwappedOrderCounterexample

private lemma mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma mat2_inv_one : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
  simpa only [Matrix.mul_one] using
    inv_mul_of_isUnit (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ))
private lemma mat2_mul (a b c d e f g h : ℂ) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![a * e + b * g, a * f + b * h], ![c * e + d * g, c * f + d * h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mat2_add (a b c d e f g h : ℂ) :
    Matrix.of ![![a, b], ![c, d]] + Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![a + e, b + f], ![c + g, d + h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma mat2_sub (a b c d e f g h : ℂ) :
    Matrix.of ![![a, b], ![c, d]] - Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![a - e, b - f], ![c - g, d - h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isUnit_and_inv_mat2 (a b c d e f g h : ℂ)
    (h00 : a * e + b * g = 1) (h01 : a * f + b * h = 0)
    (h10 : c * e + d * g = 0) (h11 : c * f + d * h = 1) :
    IsUnit (Matrix.of ![![a, b], ![c, d]]) ∧
      (Matrix.of ![![a, b], ![c, d]])⁻¹ = Matrix.of ![![e, f], ![g, h]] := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, b], ![c, d]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![e, f], ![g, h]]
  have hAB : A * B = 1 := by simp only [A, B, mat2_mul, mat2_one, h00, h01, h10, h11]
  have hu : IsUnit A := ⟨⟨A, B, hAB, mul_eq_one_comm.mp hAB⟩, rfl⟩
  exact ⟨hu, by rw [← Matrix.mul_one A⁻¹, ← hAB, ← Matrix.mul_assoc, inv_mul_of_isUnit hu,
    Matrix.one_mul]⟩

/-- Smooth time-dependent `2 × 2` ODE counterexample on `[0, 1 / 4]` (`M = 2`, `n = 2`,
`v = w = ![1, 0]`, `γ = fun _ ↦ 1`) showing that `A(t) = [[0, 1], [1, t]]` yields a breakdown-free
Lanczos reduction whose 2-step `⋆`-power contracts in Frobenius norm (`‖𝒯₂^{2_*}‖_F < 1`), whose
Schur-complement denominators are invertible under both factor orderings, and whose exact `(0, 0)`
`⋆`-resolvent equals `((1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1)⁻¹` while strictly differing from the
transposed formula `((1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1)⁻¹`. -/
theorem swapped_continued_fraction_counterexample :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ Matrix.of ![![0, 1], ![1, (t : ℂ)]]
    let v : Fin 2 → ℂ := ![1, 0]; let w : Fin 2 → ℂ := ![1, 0]
    let γ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let 𝒜 : Tensor4 ℂ 2 2 2 := discretizeMatrixODE A 0 (1 / 4) 2
    let α := lanczosAlpha 𝒜 v w γ; let β := lanczosBeta 𝒜 v w γ
    let 𝒯₂ : Tensor4 ℂ 2 2 2 := jacobiTensor 2 α β γ
    Continuous A ∧ IsBreakdownFreeLanczos 𝒜 v w γ 2 ∧
    tensor4FrobNorm (starTensorPow 𝒯₂ 2) < 1 ∧ Summable (starTensorPow 𝒯₂) ∧
    IsUnit (1 - α 1) ∧ IsUnit ((1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1) ∧
    IsUnit ((1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1) ∧
    starResolvent 𝒯₂ 0 0 = ((1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1)⁻¹ ∧
    starResolvent 𝒯₂ 0 0 ≠ ((1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1)⁻¹ := by
  intro A v w γ 𝒜 α β 𝒯₂
  have hcont : Continuous A := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> fun_prop
  let θ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 4, 0], ![1 / 4, 1 / 4]]
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1 / 16, 1 / 16]]
  have h𝒜 : 𝒜 0 0 = 0 ∧ 𝒜 0 1 = θ ∧ 𝒜 1 0 = θ ∧ 𝒜 1 1 = E := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [𝒜, A, θ, E, discretizeMatrixODE_apply, equispacedMesh_apply, meshStep_def,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, le_refl, Fin.zero_le,
        show ¬ ((1 : Fin 2) ≤ 0) by decide, ↓reduceIte, Matrix.of_apply, Matrix.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  rcases h𝒜 with ⟨h𝒜00, h𝒜01, h𝒜10, h𝒜11⟩
  have hW0 : dualVecToHyperVec w (1 : Matrix (Fin 2) (Fin 2) ℂ) = v ⊗ᵢ 1 := by
    ext i j₁ j₂; fin_cases i <;> simp [v, w]
  have hAV0 : 𝒜 ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = fun i ↦ if i = 0 then 0 else θ := by
    ext i j₁ j₂; fin_cases i <;> simp [v, Fin.sum_univ_two, h𝒜00, h𝒜10]
  have hWA0 : dualVecToHyperVec w (1 : Matrix (Fin 2) (Fin 2) ℂ) ᵥ⋆ 𝒜 =
      fun i ↦ if i = 0 then 0 else θ := by
    rw [hW0]; ext i j₁ j₂; fin_cases i <;> simp [v, Fin.sum_univ_two, h𝒜00, h𝒜01]
  have hα0 : α 0 = 0 := by
    rw [show α 0 = lanczosAlpha 𝒜 v w γ 0 from rfl, lanczosAlpha_def, lanczosW_zero,
      lanczosV_zero, hW0, hAV0, starHyperVecInner_eq_sum]; simp [v, Fin.sum_univ_two]
  have hVHat1 : lanczosVHat 𝒜 v w γ 1 = fun i ↦ if i = 0 then 0 else θ := by
    rw [lanczosVHat_succ, lanczosV_zero, show lanczosAlpha 𝒜 v w γ 0 = α 0 from rfl, hα0]
    simp only [hyperVecMatRight_zero, sub_zero, ↓reduceIte, hAV0]
  have hWHat1 : lanczosWHat 𝒜 v w γ 1 = fun i ↦ if i = 0 then 0 else θ := by
    rw [lanczosWHat_succ, lanczosW_zero, show lanczosAlpha 𝒜 v w γ 0 = α 0 from rfl, hα0]
    simp only [zero_hyperVecMatLeft, sub_zero, ↓reduceIte, hWA0]
  let β₁_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 16, 0], ![1 / 8, 1 / 16]]
  let β₁_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![16, 0], ![-32, 16]]
  have hβ1 : β 1 = β₁_mat := by
    rw [show β 1 = lanczosBeta 𝒜 v w γ 1 from rfl, lanczosBeta_succ, show γ 1 = 1 from rfl,
      mat2_inv_one, Matrix.one_mul, hWHat1, hVHat1, starHyperVecInner_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add, θ, β₁_mat, mat2_mul]
    norm_num
  have hβ1_unit : IsUnit (β 1) ∧ (β 1)⁻¹ = β₁_inv :=
    hβ1 ▸ isUnit_and_inv_mat2 _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbf : IsBreakdownFreeLanczos 𝒜 v w γ 2 := by
    rw [isBreakdownFreeLanczos_def]
    refine ⟨by simp [v, w, dotProduct, Fin.sum_univ_two], fun k hk1 hk2 ↦ ?_⟩
    obtain rfl : k = 1 := by omega
    exact ⟨isUnit_one, hβ1_unit.1⟩
  let θ_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 0], ![-4, 4]]
  have hV1 : lanczosV 𝒜 v w γ 1 = fun i ↦ if i = 0 then 0 else θ_inv := by
    rw [lanczosV_succ, hVHat1, show lanczosBeta 𝒜 v w γ 1 = β 1 from rfl, hβ1_unit.2]
    have hmul : θ * β₁_inv = θ_inv := by simp only [θ, β₁_inv, θ_inv, mat2_mul]; norm_num
    ext i j₁ j₂; fin_cases i <;> simp [hmul]
  have hW1 : lanczosW 𝒜 v w γ 1 = fun i ↦ if i = 0 then 0 else θ := by
    rw [lanczosW_succ, show γ 1 = 1 from rfl, mat2_inv_one, one_hyperVecMatLeft, hWHat1]
  let α₁_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, 1 / 16]]
  have hα1 : α 1 = α₁_mat := by
    rw [show α 1 = lanczosAlpha 𝒜 v w γ 1 from rfl, lanczosAlpha_def, hW1, hV1,
      starHyperVecInner_eq_sum, Fin.sum_univ_two]
    simp only [starTensorHyperVec_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      zero_mul, mul_zero, zero_add, h𝒜01, h𝒜11, θ, E, θ_inv, α₁_mat, mat2_mul]; norm_num
  have h𝒯00 : 𝒯₂ 0 0 = 0 := by
    change jacobiTensor 2 α β γ 0 0 = 0; rw [jacobiTensor_diag]; exact hα0
  have h𝒯01 : 𝒯₂ 0 1 = 1 :=
    jacobiTensor_superdiag α β γ (i₁ := (0 : Fin 2)) (i₂ := (1 : Fin 2)) rfl
  have h𝒯10 : 𝒯₂ 1 0 = β₁_mat := by
    change jacobiTensor 2 α β γ 1 0 = β₁_mat
    rw [jacobiTensor_subdiag α β γ (i₁ := (1 : Fin 2)) (i₂ := (0 : Fin 2)) rfl]; exact hβ1
  have h𝒯11 : 𝒯₂ 1 1 = α₁_mat := by
    change jacobiTensor 2 α β γ 1 1 = α₁_mat; rw [jacobiTensor_diag]; exact hα1
  have hpow2 : starTensorPow 𝒯₂ 2 = 𝒯₂ ⋆ₜ 𝒯₂ := by simpa using starTensorPow_succ 𝒯₂ 1
  have hP00 : (starTensorPow 𝒯₂ 2) 0 0 = β₁_mat := by
    rw [hpow2, starTensorMul_apply, Fin.sum_univ_two, h𝒯00, h𝒯01, h𝒯10, zero_mul, one_mul, zero_add]
  have hP01 : (starTensorPow 𝒯₂ 2) 0 1 = α₁_mat := by
    rw [hpow2, starTensorMul_apply, Fin.sum_univ_two, h𝒯00, h𝒯01, h𝒯11, zero_mul, one_mul, zero_add]
  have hP10 : (starTensorPow 𝒯₂ 2) 1 0 = Matrix.of ![![0, 0], ![1 / 128, 1 / 256]] := by
    rw [hpow2, starTensorMul_apply, Fin.sum_univ_two, h𝒯10, h𝒯00, h𝒯11, mul_zero, zero_add]
    simp only [α₁_mat, β₁_mat, mat2_mul]; norm_num
  have hP11 : (starTensorPow 𝒯₂ 2) 1 1 = Matrix.of ![![1 / 16, 0], ![1 / 8, 17 / 256]] := by
    rw [hpow2, starTensorMul_apply, Fin.sum_univ_two, h𝒯10, h𝒯01, h𝒯11, mul_one]
    simp only [α₁_mat, β₁_mat, mat2_mul, mat2_add]; norm_num
  have hnorm_lt : tensor4FrobNorm (starTensorPow 𝒯₂ 2) < 1 := by
    have hsq : (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        ‖starTensorPow 𝒯₂ 2 i₁ i₂ j₁ j₂‖ ^ 2) < 1 := by
      simp only [Fin.sum_univ_two, Fin.isValue, hP00, hP01, hP10, hP11, β₁_mat, α₁_mat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    rw [tensor4FrobNorm_def, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq
  have hsum := summable_starTensorPow_of_pow_frobNorm_lt_one (m := 2) (by omega) hnorm_lt
  have h1_sub_α1 : 1 - α 1 = Matrix.of ![![1, 0], ![0, 15 / 16]] := by
    rw [hα1, mat2_one]; simp only [α₁_mat, mat2_sub]; norm_num
  have hu_α1 : IsUnit (1 - α 1) ∧ (1 - α 1)⁻¹ = Matrix.of ![![1, 0], ![0, 16 / 15]] :=
    h1_sub_α1 ▸ isUnit_and_inv_mat2 _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD0_true_eq : (1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1 =
      Matrix.of ![![15 / 16, 0], ![-2 / 15, 14 / 15]] := by
    rw [hα0, sub_zero, show γ 1 = 1 from rfl, Matrix.one_mul, hu_α1.2, hβ1]
    simp only [mat2_one, β₁_mat, mat2_mul, mat2_sub]; norm_num
  have hu_true : IsUnit ((1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1) ∧
      ((1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1)⁻¹ = Matrix.of ![![16 / 15, 0], ![16 / 105, 15 / 14]] :=
    hD0_true_eq ▸ isUnit_and_inv_mat2 _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD0_swap_eq : (1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1 =
      Matrix.of ![![15 / 16, 0], ![-1 / 8, 14 / 15]] := by
    rw [hα0, sub_zero, show γ 1 = 1 from rfl, Matrix.mul_one, hu_α1.2, hβ1]
    simp only [mat2_one, β₁_mat, mat2_mul, mat2_sub]; norm_num
  have hu_swap : IsUnit ((1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1) ∧
      ((1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1)⁻¹ = Matrix.of ![![16 / 15, 0], ![1 / 7, 15 / 14]] :=
    hD0_swap_eq ▸ isUnit_and_inv_mat2 _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_eq : starResolvent 𝒯₂ 0 0 = ((1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1)⁻¹ := by
    have hunit_schur : ∀ k < 2, IsUnit (jacobiSchurDenom 2 α β γ k) := by
      rintro (_ | _ | _) hk
      · simpa only [jacobiSchurDenom_of_lt α β γ (by omega : 0 + 1 < 2),
          jacobiSchurDenom_last α β γ (rfl : 1 + 1 = 2)] using hu_true.1
      · simpa only [jacobiSchurDenom_last α β γ (rfl : 1 + 1 = 2)] using hu_α1.1
      · omega
    have hcf := starResolvent_jacobiTensor_zero_zero_eq_continuedFraction (n := 2) (by omega) hsum
      hunit_schur
    rwa [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, jacobiContinuedFraction_def,
      jacobiSchurDenom_of_lt α β γ (by omega : 0 + 1 < 2),
      jacobiSchurDenom_last α β γ (rfl : 1 + 1 = 2)] at hcf
  have hres_ne : starResolvent 𝒯₂ 0 0 ≠ ((1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1)⁻¹ := by
    rw [hres_eq, hu_true.2, hu_swap.2]; intro heq
    have h10 := congr_fun (congr_fun heq 1) 0
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h10
    norm_num at h10
  exact ⟨hcont, hbf, hnorm_lt, hsum, hu_α1.1, hu_true.1, hu_swap.1, hres_eq, hres_ne⟩

end SwappedOrderCounterexample

end Papers.arxiv_2206_03730
