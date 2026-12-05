module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Andres Rivero, Pierluigi Vellucci, "A
   Solution for the Greedy Approximation of a Step Function with a Waveform Dictionary",
   arXiv:2206.11158, https://arxiv.org/abs/2206.11158, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106890. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11158.MainResults

/-!
# Discrete Wavelet Matching Pursuit Algorithm and Step-Function Invariance

This module formalizes the polynomial-time consecutive-subarray greedy algorithm for approximating
step functions with the rectangular wavelet dictionary in $L^2(\mathbb{R})$, its step-function
residual invariance, and the first-step sign-mixing phenomenon for the full waveform dictionary,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11158.consecutiveBlocks`,
  `Papers.arxiv_2206_11158.card_consecutiveBlocks`,
  `Papers.arxiv_2206_11158.sup_consecutiveBlocks_eq_waveletMaxFormula`: the finite search space
  of `N * (N + 1) / 2` consecutive index blocks `(n, t)` and its exact maximization equivalence to
  `waveletMaxFormula`.
* `Papers.arxiv_2206_11158.blockMean`, `Papers.arxiv_2206_11158.blockIndicatorCoeffs`,
  `Papers.arxiv_2206_11158.updateBlockCoeffs`,
  `Papers.arxiv_2206_11158.proj_waveletAtomLp_blockMidpoint_eq_stepFunLp`,
  `Papers.arxiv_2206_11158.mpResidual_stepFunLp_blockMidpoint`,
  `Papers.arxiv_2206_11158.mpResidual_stepFunLpℂ_blockMidpoint`: block-average projection
  identity and closure of unit-grid step functions under rectangular wavelet matching pursuit
  residuals.
* `Papers.arxiv_2206_11158.sum_updateBlockCoeffs_block_eq_zero`,
  `Papers.arxiv_2206_11158.exists_pos_and_neg_updateBlockCoeffs`,
  `Papers.arxiv_2206_11158.mixedSignWitnessSeq`,
  `Papers.arxiv_2206_11158.mixedSignWitnessSeq_attains_waveform_max`,
  `Papers.arxiv_2206_11158.mpResidual_mixedSignWitnessSeq`: zero-mean property on the updated
  block and proof that any non-constant optimal block produces strictly positive and strictly
  negative residual coefficients, together with a concrete first-step waveform witness `![2, 3]`.
* `Papers.arxiv_2206_11158.chooseOptimalBlock`, `Papers.arxiv_2206_11158.iterGreedyCoeffs`,
  `Papers.arxiv_2206_11158.iterGreedyAtom`, `Papers.arxiv_2206_11158.iterGreedyApproxLp`,
  `Papers.arxiv_2206_11158.stepFunLp_iterGreedyCoeffs_eq_mpIterResidual`,
  `Papers.arxiv_2206_11158.stepFunLp_eq_iterGreedyApproxLp_add_residual`,
  `Papers.arxiv_2206_11158.iterGreedyApproxLp_eq_stepFunLp_sub`,
  `Papers.arxiv_2206_11158.isWeakGreedyStep_iterGreedy`: iterated discrete wavelet matching
  pursuit and exact `α = 1` greedy optimality at every step.

## Source correspondence

* Formalized version: `arXiv:2206.11158v1` (`0templateArxiv.tex`, Section 4, lines 750–797).
* Residual sign-mixing after the first waveform step (lines 754–755):
  `sum_updateBlockCoeffs_block_eq_zero`, `exists_pos_and_neg_updateBlockCoeffs`,
  `mixedSignWitnessSeq`, `mpResidual_mixedSignWitnessSeq`.
* Consecutive-subarray search space and `N * (N + 1) / 2` block count (lines 756–760, 791–796):
  `consecutiveBlocks`, `card_consecutiveBlocks`, `sup_consecutiveBlocks_eq_waveletMaxFormula`.
* First-order and iterated discrete greedy updates (lines 762–789):
  `proj_waveletAtomLp_blockMidpoint_eq_stepFunLp`, `mpResidual_stepFunLp_blockMidpoint`,
  `iterGreedyCoeffs`, `iterGreedyAtom`, `iterGreedyApproxLp`,
  `stepFunLp_iterGreedyCoeffs_eq_mpIterResidual`,
  `stepFunLp_eq_iterGreedyApproxLp_add_residual`, `iterGreedyApproxLp_eq_stepFunLp_sub`,
  `isWeakGreedyStep_iterGreedy`.

## Formalization notes

In display equations (52)–(53) (`0templateArxiv.tex`, lines 776–786), the summands write
`⟨R^m f, G_{γ̃_i^*}⟩` with fixed superscript `m` instead of the step-indexed residual
`⟨R^i f, G_{γ̃_i^*}⟩`, and identify the truncated approximation `f̂ = f - R^{m+1} f` with
`∑_{j=1}^N R^m a_j rect(x - j)` rather than `∑_{j=1}^N (a_j - R^{m+1} a_j) rect(x - j)` (where
`R^m a` denotes the residual coefficient vector satisfying
`R^m f(x) = ∑_{j=1}^N R^m a_j rect(x - j)` from line 770). Both identities are stated in their
exact corrected forms in `stepFunLp_iterGreedyCoeffs_eq_mpIterResidual`,
`stepFunLp_eq_iterGreedyApproxLp_add_residual`, and `iterGreedyApproxLp_eq_stepFunLp_sub`.
-/

public section

namespace Papers.arxiv_2206_11158

open MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

/-! ### 1. Consecutive Subarray Search Space and Complexity Count -/

/-- Finite set of all valid consecutive subarray pairs `(n, t)` with `1 ≤ t ≤ N` and
`1 ≤ n ≤ N + 1 - t` (`n + t - 1 ≤ N`). -/
def consecutiveBlocks (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N).biUnion fun t ↦ (Finset.Icc 1 (N + 1 - t)).image fun n ↦ (n, t)

theorem consecutiveBlocks_def (N : ℕ) :
    consecutiveBlocks N =
      (Finset.Icc 1 N).biUnion fun t ↦ (Finset.Icc 1 (N + 1 - t)).image fun n ↦ (n, t) := by
  rfl

/-- Membership characterization for `consecutiveBlocks N`. -/
@[simp, grind =]
theorem mem_consecutiveBlocks_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ consecutiveBlocks N ↔ 1 ≤ p.2 ∧ p.2 ≤ N ∧ 1 ≤ p.1 ∧ p.1 + p.2 - 1 ≤ N := by
  rcases p with ⟨n, t⟩
  simp only [consecutiveBlocks_def, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t', ht', n', hn', rfl, rfl⟩
    omega
  · rintro ⟨ht1, htN, hn1, hnt⟩
    exact ⟨t, ⟨ht1, htN⟩, n, ⟨hn1, by omega⟩, rfl, rfl⟩

/-- `consecutiveBlocks N` is nonempty whenever `0 < N`. -/
theorem consecutiveBlocks_nonempty {N : ℕ} (hN : 0 < N) : (consecutiveBlocks N).Nonempty :=
  ⟨(1, 1), mem_consecutiveBlocks_iff.mpr ⟨le_rfl, hN, le_rfl, by omega⟩⟩

private theorem consecutiveBlocks_succ_eq_disjUnion (N : ℕ) :
    consecutiveBlocks (N + 1) =
      (consecutiveBlocks N).disjUnion
        ((Finset.range (N + 1)).image fun k ↦ (k + 1, N + 1 - k))
        (by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [mem_consecutiveBlocks_iff] at hp1
          simp only [Finset.mem_image, Finset.mem_range] at hp2
          rcases hp2 with ⟨k, hk, rfl⟩
          omega) := by
  ext ⟨n, t⟩
  simp only [Finset.mem_disjUnion, mem_consecutiveBlocks_iff, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨ht1, htN1, hn1, hnt⟩
    by_cases hle : n + t - 1 ≤ N
    · exact Or.inl ⟨ht1, by omega, hn1, hle⟩
    · exact Or.inr ⟨n - 1, by omega, by omega, by omega⟩
  · rintro (⟨ht1, htN, hn1, hnt⟩ | ⟨k, hk, rfl, rfl⟩)
    · exact ⟨ht1, by omega, hn1, by omega⟩
    · omega

/-- Exact number `N * (N + 1) / 2` of consecutive non-empty subarrays of `{1, …, N}`. -/
theorem card_consecutiveBlocks (N : ℕ) : (consecutiveBlocks N).card = N * (N + 1) / 2 := by
  suffices h2 : 2 * (consecutiveBlocks N).card = N * (N + 1) by omega
  induction N with
  | zero =>
    have hempty : consecutiveBlocks 0 = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false, mem_consecutiveBlocks_iff]
      omega
    simp [hempty]
  | succ m ih =>
    have hinj : Function.Injective (fun k : ℕ ↦ (k + 1, m + 1 - k)) := by
      intro k₁ k₂ h
      have := (Prod.mk.inj h).1
      omega
    rw [consecutiveBlocks_succ_eq_disjUnion, Finset.card_disjUnion,
      Finset.card_image_of_injective _ hinj, Finset.card_range, mul_add, ih]
    ring

/-- Maximizing `blockScore` over `consecutiveBlocks N` yields `waveletMaxFormula a hN`. -/
theorem sup_consecutiveBlocks_eq_waveletMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    (consecutiveBlocks N).sup' (consecutiveBlocks_nonempty hN)
        (fun p ↦ blockScore a p.1 p.2) =
      waveletMaxFormula a hN := by
  rw [waveletMaxFormula_eq_consecutiveBlockMax a hN]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro p hp
    rw [mem_consecutiveBlocks_iff] at hp
    exact le_consecutiveBlockMax_of_mem a hN
      (Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩) (Finset.mem_Icc.mpr ⟨hp.2.2.1, by omega⟩)
  · rw [consecutiveBlockMax_le_iff]
    intro t ht n hn
    simp only [Finset.mem_Icc] at ht hn
    have hmem : (n, t) ∈ consecutiveBlocks N :=
      mem_consecutiveBlocks_iff.mpr ⟨ht.1, ht.2, hn.1, by omega⟩
    exact Finset.le_sup' (fun p : ℕ × ℕ ↦ blockScore a p.1 p.2) hmem

/-! ### 2. Block Average Projection, Residual Step-Function Invariance, and Sign-Mixing -/

/-- Arithmetic mean `(1 / t) * ∑_{j=n}^{n+t-1} a_j` of `a` over the block `[n, n + t)`. -/
noncomputable def blockMean {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)), extCoeff a j) / (t : ℝ)

theorem blockMean_def {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) :
    blockMean a n t =
      (∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)), extCoeff a j) / (t : ℝ) := by
  rfl

/-- Step-sequence equal to `c` on `{i : Fin N | n ≤ i + 1 < n + t}` and `0` elsewhere. -/
def blockIndicatorCoeffs (N : ℕ) (c : ℝ) (n t : ℕ) (i : Fin N) : ℝ :=
  if n ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n + t then c else 0

theorem blockIndicatorCoeffs_def (N : ℕ) (c : ℝ) (n t : ℕ) :
    blockIndicatorCoeffs N c n t =
      fun i : Fin N ↦ if n ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n + t then c else 0 := by
  rfl

/-- Pointwise evaluation of `blockIndicatorCoeffs`. -/
@[simp, grind =]
theorem blockIndicatorCoeffs_apply (N : ℕ) (c : ℝ) (n t : ℕ) (i : Fin N) :
    blockIndicatorCoeffs N c n t i =
      if n ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n + t then c else 0 := by
  rfl

/-- Residual coefficient update subtracting `blockMean a n t` on `{i : Fin N | n ≤ i + 1 < n + t}`
and leaving entries outside the block unchanged. -/
noncomputable def updateBlockCoeffs {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) (i : Fin N) : ℝ :=
  if n ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n + t then a i - blockMean a n t else a i

theorem updateBlockCoeffs_def {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) :
    updateBlockCoeffs a n t =
      fun i : Fin N ↦
        if n ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n + t then a i - blockMean a n t else a i := by
  rfl

/-- Pointwise evaluation of `updateBlockCoeffs`. -/
@[simp, grind =]
theorem updateBlockCoeffs_apply {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) (i : Fin N) :
    updateBlockCoeffs a n t i =
      if n ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n + t then a i - blockMean a n t else a i := by
  rfl

/-- `updateBlockCoeffs` decomposes as `a - blockIndicatorCoeffs N (blockMean a n t) n t`. -/
theorem updateBlockCoeffs_eq_sub {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) :
    updateBlockCoeffs a n t = a - blockIndicatorCoeffs N (blockMean a n t) n t := by
  ext i
  simp only [Pi.sub_apply, updateBlockCoeffs_apply, blockIndicatorCoeffs_apply]
  split_ifs <;> ring

private theorem extCoeff_blockIndicatorCoeffs_of_mem {N : ℕ} (c : ℝ) {n t : ℕ} (hn : 1 ≤ n)
    (hnt : n + t - 1 ≤ N) {j : ℤ} (hj : j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ))) :
    extCoeff (blockIndicatorCoeffs N c n t) j = c := by
  simp only [Finset.mem_Ico] at hj
  let i : Fin N := ⟨(j - 1).toNat, by omega⟩
  have hij : ((i : ℕ) + 1 : ℤ) = j := by simp only [i]; omega
  rw [← hij, extCoeff_coe_succ, blockIndicatorCoeffs_apply, ite_eq_left_iff.mpr]
  intro hnot
  exfalso
  apply hnot
  simp only [i]
  omega

private theorem sum_Ico_extCoeff_blockIndicatorCoeffs {N : ℕ} (c : ℝ) {n t : ℕ} (hn : 1 ≤ n)
    (hnt : n + t - 1 ≤ N) :
    (∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)),
      extCoeff (blockIndicatorCoeffs N c n t) j) = (t : ℝ) * c := by
  rw [Finset.sum_congr rfl fun j hj ↦ extCoeff_blockIndicatorCoeffs_of_mem c hn hnt hj]
  have hbij : Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)) =
      (Finset.range t).image fun k : ℕ ↦ (n : ℤ) + (k : ℤ) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hj
      exact ⟨(j - (n : ℤ)).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have hinj : Function.Injective (fun k : ℕ ↦ (n : ℤ) + (k : ℤ)) := by
    intro k₁ k₂ (h : (n : ℤ) + (k₁ : ℤ) = (n : ℤ) + (k₂ : ℤ))
    omega
  rw [hbij, Finset.sum_const, Finset.card_image_of_injective _ hinj, Finset.card_range,
    nsmul_eq_mul]

private theorem norm_stepFunLp_blockIndicatorCoeffs_sq {N : ℕ} (c : ℝ) {n t : ℕ} (hn : 1 ≤ n)
    (hnt : n + t - 1 ≤ N) :
    ‖stepFunLp (blockIndicatorCoeffs N c n t)‖ ^ 2 = (t : ℝ) * c ^ 2 := by
  rw [norm_stepFunLp_sq]
  have hsq_eq : ∀ i : Fin N,
      (blockIndicatorCoeffs N c n t i) ^ 2 = blockIndicatorCoeffs N (c ^ 2) n t i := by
    intro i
    simp only [blockIndicatorCoeffs_apply]
    split_ifs <;> simp
  simp_rw [hsq_eq]
  have hsum_fin : (∑ i : Fin N, blockIndicatorCoeffs N (c ^ 2) n t i) =
      ∑ j ∈ Finset.Icc (1 : ℤ) N, extCoeff (blockIndicatorCoeffs N (c ^ 2) n t) j := by
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ ((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; ext; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨⟨(j - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _; rw [extCoeff_coe_succ]
  rw [hsum_fin]
  have hsub : Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)) ⊆ Finset.Icc (1 : ℤ) N := by
    intro j hj
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · exact sum_Ico_extCoeff_blockIndicatorCoeffs (c ^ 2) hn hnt
  · intro j hj hjnot
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_Ico] at hjnot
    let i : Fin N := ⟨(j - 1).toNat, by omega⟩
    have hij : ((i : ℕ) + 1 : ℤ) = j := by simp only [i]; omega
    rw [← hij, extCoeff_coe_succ, blockIndicatorCoeffs_apply, ite_eq_right_iff.mpr]
    intro hmem
    exfalso
    apply hjnot
    simp only [i] at hmem
    omega

private theorem smul_waveletAtomLp_blockMidpoint_eq_stepFunLp {N : ℕ} (c : ℝ) {n t : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hnt : n + t - 1 ≤ N) :
    (c * Real.sqrt (t : ℝ)) • waveletAtomLp (t : ℝ) (by positivity) (blockMidpoint n t) =
      stepFunLp (blockIndicatorCoeffs N c n t) := by
  set u := (c * Real.sqrt (t : ℝ)) • waveletAtomLp (t : ℝ) (by positivity) (blockMidpoint n t)
  set v := stepFunLp (blockIndicatorCoeffs N c n t)
  have ht0 : 0 ≤ (t : ℝ) := by positivity
  have hu_sq : ‖u‖ ^ 2 = (t : ℝ) * c ^ 2 := by
    simp only [u, norm_smul, norm_waveletAtomLp, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt ht0]
    ring
  have hv_sq : ‖v‖ ^ 2 = (t : ℝ) * c ^ 2 :=
    norm_stepFunLp_blockIndicatorCoeffs_sq c hn hnt
  have huv : ⟪u, v⟫_ℝ = (t : ℝ) * c ^ 2 := by
    simp only [u, v, real_inner_smul_left]
    rw [real_inner_comm,
      inner_stepFunLp_waveletAtomLp_blockMidpoint (blockIndicatorCoeffs N c n t) n ht,
      sum_Ico_extCoeff_blockIndicatorCoeffs c hn hnt]
    have hsqrt_ne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsqrt_ne]
  have hdiff_sq : ‖u - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu_sq, hv_sq, huv]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- Orthogonal projection of `stepFunLp a` onto `waveletAtomLp t _ (blockMidpoint n t)` equals
the step function with constant coefficient `blockMean a n t` on `[n, n + t)` and `0` outside. -/
theorem proj_waveletAtomLp_blockMidpoint_eq_stepFunLp {N : ℕ} (a : Fin N → ℝ) {n t : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hnt : n + t - 1 ≤ N) :
    ⟪waveletAtomLp (t : ℝ) (by positivity) (blockMidpoint n t), stepFunLp a⟫_ℝ •
        waveletAtomLp (t : ℝ) (by positivity) (blockMidpoint n t) =
      stepFunLp (blockIndicatorCoeffs N (blockMean a n t) n t) := by
  have hcoeff : ⟪waveletAtomLp (t : ℝ) (by positivity) (blockMidpoint n t), stepFunLp a⟫_ℝ =
      blockMean a n t * Real.sqrt (t : ℝ) := by
    have ht_pos : 0 < (t : ℝ) := by positivity
    have hsqrt_ne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    rw [real_inner_comm, inner_stepFunLp_waveletAtomLp_blockMidpoint a n ht, blockMean_def]
    apply (mul_left_inj' hsqrt_ne).mp
    rw [div_mul_cancel₀ _ hsqrt_ne, mul_assoc, Real.mul_self_sqrt ht_pos.le,
      div_mul_cancel₀ _ ht_pos.ne']
  rw [hcoeff]
  exact smul_waveletAtomLp_blockMidpoint_eq_stepFunLp (blockMean a n t) ht hn hnt

/-- Single-step matching pursuit residual of `stepFunLp a` along
`waveletAtomLp t _ (blockMidpoint n t)` equals `stepFunLp (updateBlockCoeffs a n t)`. -/
theorem mpResidual_stepFunLp_blockMidpoint {N : ℕ} (a : Fin N → ℝ) {n t : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ n) (hnt : n + t - 1 ≤ N) :
    mpResidual (stepFunLp a) (waveletAtomLp (t : ℝ) (by positivity) (blockMidpoint n t)) =
      stepFunLp (updateBlockCoeffs a n t) := by
  rw [mpResidual_def, proj_waveletAtomLp_blockMidpoint_eq_stepFunLp a ht hn hnt, ← stepFunLp_sub,
    updateBlockCoeffs_eq_sub]

private theorem waveformAtomLp_zero_eq_compLp (t : ℝ) (ht : 0 < t) (u : ℝ) :
    waveformAtomLp t ht 0 u = Complex.ofRealCLM.compLp (waveletAtomLp t ht u) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_waveformAtomLp t ht 0 u,
    Complex.ofRealCLM.coeFn_compLp (waveletAtomLp t ht u), coeFn_waveletAtomLp t ht u]
    with x h1 h2 h3
  simp only [Complex.ofRealCLM_apply] at h2
  rw [h1, h2, h3, waveformAtom_apply, waveletAtom_apply, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_mul]

/-- Complex-lifted single-step residual of `stepFunLpℂ a` along
`waveformAtomLp t _ 0 (blockMidpoint n t)` equals `stepFunLpℂ (updateBlockCoeffs a n t)`. -/
theorem mpResidual_stepFunLpℂ_blockMidpoint {N : ℕ} (a : Fin N → ℝ) {n t : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ n) (hnt : n + t - 1 ≤ N) :
    mpResidual (stepFunLpℂ a) (waveformAtomLp (t : ℝ) (by positivity) 0 (blockMidpoint n t)) =
      stepFunLpℂ (updateBlockCoeffs a n t) := by
  have ht0 : 0 < (t : ℝ) := by positivity
  have hinner : ⟪waveformAtomLp (t : ℝ) ht0 0 (blockMidpoint n t), stepFunLpℂ a⟫_ℂ =
      (⟪waveletAtomLp (t : ℝ) ht0 (blockMidpoint n t), stepFunLp a⟫_ℝ : ℂ) := by
    rw [← inner_conj_symm, inner_stepFunLpℂ_waveformAtomLp_zero, Complex.conj_ofReal,
      real_inner_comm]
  rw [mpResidual_def, hinner, stepFunLpℂ_eq_compLp a,
    stepFunLpℂ_eq_compLp (updateBlockCoeffs a n t),
    waveformAtomLp_zero_eq_compLp (t : ℝ) ht0 (blockMidpoint n t),
    ← mpResidual_stepFunLp_blockMidpoint a ht hn hnt, mpResidual_def]
  set f : Lp ℝ 2 (volume : Measure ℝ) := stepFunLp a
  set g : Lp ℝ 2 (volume : Measure ℝ) := waveletAtomLp (t : ℝ) ht0 (blockMidpoint n t)
  set c : ℝ := ⟪g, f⟫_ℝ
  rw [Lp.ext_iff]
  filter_upwards [
    Lp.coeFn_sub (Complex.ofRealCLM.compLp f) ((c : ℂ) • Complex.ofRealCLM.compLp g),
    Complex.ofRealCLM.coeFn_compLp f, Lp.coeFn_smul (c : ℂ) (Complex.ofRealCLM.compLp g),
    Complex.ofRealCLM.coeFn_compLp g, Complex.ofRealCLM.coeFn_compLp (f - c • g),
    Lp.coeFn_sub f (c • g), Lp.coeFn_smul c g] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    at h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]
  push_cast
  rfl

/-- The updated sequence `updateBlockCoeffs a n t` has zero sum over the selected block
`[n, n + t)`. -/
theorem sum_updateBlockCoeffs_block_eq_zero {N : ℕ} (a : Fin N → ℝ) {n t : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ n) (hnt : n + t - 1 ≤ N) :
    ∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)), extCoeff (updateBlockCoeffs a n t) j = 0 := by
  have hsub (j : ℤ) : extCoeff (updateBlockCoeffs a n t) j =
      extCoeff a j - extCoeff (blockIndicatorCoeffs N (blockMean a n t) n t) j := by
    rw [updateBlockCoeffs_eq_sub, sub_eq_add_neg, extCoeff_add_seq, extCoeff_neg_seq,
      ← sub_eq_add_neg]
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib,
    sum_Ico_extCoeff_blockIndicatorCoeffs (blockMean a n t) hn hnt, blockMean_def]
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  field_simp [ht_ne]
  ring

/-- Whenever two indices `i₁, i₂` inside a valid block `[n, n + t)` have distinct values
`a i₁ < a i₂`, the residual coefficient vector `updateBlockCoeffs a n t` contains both a strictly
negative entry and a strictly positive entry. -/
theorem exists_pos_and_neg_updateBlockCoeffs {N : ℕ} (a : Fin N → ℝ) {n t : ℕ} (hn : 1 ≤ n)
    (hnt : n + t - 1 ≤ N)
    (hvar : ∃ i₁ i₂ : Fin N,
      (n ≤ (i₁ : ℕ) + 1 ∧ (i₁ : ℕ) + 1 < n + t) ∧
      (n ≤ (i₂ : ℕ) + 1 ∧ (i₂ : ℕ) + 1 < n + t) ∧ a i₁ < a i₂) :
    ∃ i_neg i_pos : Fin N,
      updateBlockCoeffs a n t i_neg < 0 ∧ 0 < updateBlockCoeffs a n t i_pos := by
  rcases hvar with ⟨i₁, i₂, hi₁, hi₂, hlt⟩
  have ht : 1 ≤ t := by omega
  have hzero := sum_updateBlockCoeffs_block_eq_zero a ht hn hnt
  have hj₁ : ((i₁ : ℕ) + 1 : ℤ) ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)) := by
    simp only [Finset.mem_Ico]; omega
  have hj₂ : ((i₂ : ℕ) + 1 : ℤ) ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)) := by
    simp only [Finset.mem_Ico]; omega
  have hex_neg : ∃ i_neg : Fin N, updateBlockCoeffs a n t i_neg < 0 := by
    by_contra! hall_nn
    have hterm_nn : ∀ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)),
        0 ≤ extCoeff (updateBlockCoeffs a n t) j := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      let idx : Fin N := ⟨(j - 1).toNat, by omega⟩
      have hidx : ((idx : ℕ) + 1 : ℤ) = j := by simp only [idx]; omega
      rw [← hidx, extCoeff_coe_succ]
      exact hall_nn idx
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero
    have heq₁ := hall_zero _ hj₁
    have heq₂ := hall_zero _ hj₂
    rw [extCoeff_coe_succ, updateBlockCoeffs_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi₁ h]
      at heq₁
    rw [extCoeff_coe_succ, updateBlockCoeffs_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi₂ h]
      at heq₂
    linarith
  have hex_pos : ∃ i_pos : Fin N, 0 < updateBlockCoeffs a n t i_pos := by
    by_contra! hall_np
    have hterm_nn : ∀ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)),
        0 ≤ -extCoeff (updateBlockCoeffs a n t) j := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      let idx : Fin N := ⟨(j - 1).toNat, by omega⟩
      have hidx : ((idx : ℕ) + 1 : ℤ) = j := by simp only [idx]; omega
      rw [← hidx, extCoeff_coe_succ]
      linarith [hall_np idx]
    have hneg_zero :
        ∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)), -extCoeff (updateBlockCoeffs a n t) j = 0 :=
      by rw [Finset.sum_neg_distrib, hzero, neg_zero]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hneg_zero
    have heq₁ := neg_eq_zero.mp (hall_zero _ hj₁)
    have heq₂ := neg_eq_zero.mp (hall_zero _ hj₂)
    rw [extCoeff_coe_succ, updateBlockCoeffs_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi₁ h]
      at heq₁
    rw [extCoeff_coe_succ, updateBlockCoeffs_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi₂ h]
      at heq₂
    linarith
  rcases hex_neg with ⟨i_neg, hneg⟩
  rcases hex_pos with ⟨i_pos, hpos⟩
  exact ⟨i_neg, i_pos, hneg, hpos⟩

/-- Strictly positive sequence `![2, 3]` whose first optimal waveform greedy step produces a
mixed-sign step-function residual `![-1/2, 1/2]`. -/
def mixedSignWitnessSeq : Fin 2 → ℝ := ![2, 3]

theorem mixedSignWitnessSeq_def : mixedSignWitnessSeq = ![2, 3] := by
  rfl

/-- First entry of `mixedSignWitnessSeq`. -/
@[simp, grind =]
theorem mixedSignWitnessSeq_zero : mixedSignWitnessSeq 0 = 2 := by
  rfl

/-- Second entry of `mixedSignWitnessSeq`. -/
@[simp, grind =]
theorem mixedSignWitnessSeq_one : mixedSignWitnessSeq 1 = 3 := by
  rfl

/-- Every entry of `mixedSignWitnessSeq` is non-negative. -/
theorem mixedSignWitnessSeq_nonneg : ∀ i : Fin 2, 0 ≤ mixedSignWitnessSeq i :=
  Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

private theorem extCoeff_mixedSignWitnessSeq_one : extCoeff mixedSignWitnessSeq 1 = 2 := by
  simpa using extCoeff_coe_succ mixedSignWitnessSeq 0

private theorem extCoeff_mixedSignWitnessSeq_two : extCoeff mixedSignWitnessSeq 2 = 3 := by
  simpa using extCoeff_coe_succ mixedSignWitnessSeq 1

/-- The atom `waveformAtomLp 2 two_pos 0 (3 / 2)` attains the global waveform dictionary supremum
`5 / √2` for `mixedSignWitnessSeq = ![2, 3]`. -/
theorem mixedSignWitnessSeq_attains_waveform_max :
    ‖⟪stepFunLpℂ mixedSignWitnessSeq, waveformAtomLp 2 two_pos 0 (3 / 2 : ℝ)⟫_ℂ‖ =
      dictSupInner waveformDictLp (stepFunLpℂ mixedSignWitnessSeq) := by
  have hmid : (3 / 2 : ℝ) = blockMidpoint 1 2 := by rw [blockMidpoint_def]; norm_num
  have hset12 : Finset.Ico (1 : ℤ) 3 = {1, 2} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  have hb12 : blockScore mixedSignWitnessSeq 1 2 = 5 / Real.sqrt 2 := by
    rw [blockScore_def]
    push_cast
    rw [hset12, Finset.sum_pair (by decide), extCoeff_mixedSignWitnessSeq_one,
      extCoeff_mixedSignWitnessSeq_two]
    norm_num
  have hatt : ‖⟪stepFunLpℂ mixedSignWitnessSeq, waveformAtomLp 2 two_pos 0 (3 / 2 : ℝ)⟫_ℂ‖ =
      5 / Real.sqrt 2 := by
    have h := norm_inner_waveformAtomLp_blockMidpoint mixedSignWitnessSeq 1 (t := 2) (by decide)
    rw [← hmid, hb12] at h
    simpa using h
  rw [hatt, dictSupInner_waveformDictLp_eq_of_const_sign (by decide)
    (Or.inl mixedSignWitnessSeq_nonneg), waveletMaxFormula_eq_consecutiveBlockMax]
  refine (le_antisymm ?_ ?_).symm
  · rw [consecutiveBlockMax_le_iff]
    intro t ht n hn
    simp only [Finset.mem_Icc] at ht hn
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3_le : (3 : ℝ) ≤ 5 / Real.sqrt 2 := by
      rw [le_div_iff₀ hsqrt2_pos]
      have hsq : (3 * Real.sqrt 2) ^ 2 ≤ (5 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [hsqrt2_pos]
    have ht_cases : t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl
    · have hn_cases : n = 1 ∨ n = 2 := by omega
      rcases hn_cases with rfl | rfl
      · have hset1 : Finset.Ico (1 : ℤ) 2 = {1} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [blockScore_def]; push_cast
        rw [hset1, Finset.sum_singleton, extCoeff_mixedSignWitnessSeq_one, Real.sqrt_one, div_one]
        norm_num; linarith
      · have hset2 : Finset.Ico (2 : ℤ) 3 = {2} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [blockScore_def]; push_cast
        rw [hset2, Finset.sum_singleton, extCoeff_mixedSignWitnessSeq_two, Real.sqrt_one, div_one]
        norm_num; exact h3_le
    · have hn1 : n = 1 := by omega
      subst hn1
      exact hb12.le
  · rw [← hb12]
    exact le_consecutiveBlockMax_of_mem mixedSignWitnessSeq (by decide) (by decide) (by decide)

/-- After one optimal waveform matching pursuit step on `mixedSignWitnessSeq = ![2, 3]`, the
residual equals `stepFunLpℂ ![-1 / 2, 1 / 2]`, exhibiting opposite-sign coefficients. -/
theorem mpResidual_mixedSignWitnessSeq :
    mpResidual (stepFunLpℂ mixedSignWitnessSeq) (waveformAtomLp 2 two_pos 0 (3 / 2 : ℝ)) =
      stepFunLpℂ ![-1 / 2, 1 / 2] := by
  have hmid : (3 / 2 : ℝ) = blockMidpoint 1 2 := by rw [blockMidpoint_def]; norm_num
  have hres := mpResidual_stepFunLpℂ_blockMidpoint mixedSignWitnessSeq
    (n := 1) (t := 2) (by decide) (by decide) (by decide)
  rw [← hmid] at hres
  push_cast at hres
  rw [hres]
  congr 1
  have hmean : blockMean mixedSignWitnessSeq 1 2 = 5 / 2 := by
    have hset12 : Finset.Ico (1 : ℤ) 3 = {1, 2} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [blockMean_def]
    push_cast
    rw [hset12, Finset.sum_pair (by decide), extCoeff_mixedSignWitnessSeq_one,
      extCoeff_mixedSignWitnessSeq_two]
    norm_num
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
  · simp [updateBlockCoeffs_apply, hmean]
    norm_num
  · simp [updateBlockCoeffs_apply, hmean]
    norm_num

/-! ### 3. Iterated Wavelet Matching Pursuit Sequence and Exact Greedy Optimality -/

/-- Existence of a pair `p ∈ consecutiveBlocks N` attaining `waveletMaxFormula a hN`. -/
theorem exists_mem_consecutiveBlocks_eq_waveletMaxFormula {N : ℕ} (a : Fin N → ℝ)
    (hN : 0 < N) :
    ∃ p ∈ consecutiveBlocks N, blockScore a p.1 p.2 = waveletMaxFormula a hN := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup' (consecutiveBlocks_nonempty hN)
    (fun p ↦ blockScore a p.1 p.2)
  exact ⟨p, hp, heq.symm.trans (sup_consecutiveBlocks_eq_waveletMaxFormula a hN)⟩

/-- Optimal block selector returning `(n, t) ∈ consecutiveBlocks N` maximizing `blockScore a n t`.
-/
noncomputable def chooseOptimalBlock {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) : ℕ × ℕ :=
  (exists_mem_consecutiveBlocks_eq_waveletMaxFormula a hN).choose

theorem chooseOptimalBlock_def {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    chooseOptimalBlock a hN =
      (exists_mem_consecutiveBlocks_eq_waveletMaxFormula a hN).choose := by
  rfl

/-- `chooseOptimalBlock a hN` belongs to `consecutiveBlocks N`. -/
theorem chooseOptimalBlock_mem {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    chooseOptimalBlock a hN ∈ consecutiveBlocks N :=
  (exists_mem_consecutiveBlocks_eq_waveletMaxFormula a hN).choose_spec.1

/-- `chooseOptimalBlock a hN` attains `waveletMaxFormula a hN`. -/
theorem blockScore_chooseOptimalBlock {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    blockScore a (chooseOptimalBlock a hN).1 (chooseOptimalBlock a hN).2 =
      waveletMaxFormula a hN :=
  (exists_mem_consecutiveBlocks_eq_waveletMaxFormula a hN).choose_spec.2

/-- Lower bound `1 ≤ (chooseOptimalBlock a hN).2` on the chosen block length. -/
theorem one_le_chooseOptimalBlock_snd {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    1 ≤ (chooseOptimalBlock a hN).2 :=
  (mem_consecutiveBlocks_iff.mp (chooseOptimalBlock_mem a hN)).1

/-- Positivity `0 < ((chooseOptimalBlock a hN).2 : ℝ)` of the chosen block scale. -/
theorem chooseOptimalBlock_snd_pos {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    0 < ((chooseOptimalBlock a hN).2 : ℝ) := by
  have := one_le_chooseOptimalBlock_snd a hN
  positivity

/-- Lower bound `1 ≤ (chooseOptimalBlock a hN).1` on the chosen block start index. -/
theorem one_le_chooseOptimalBlock_fst {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    1 ≤ (chooseOptimalBlock a hN).1 :=
  (mem_consecutiveBlocks_iff.mp (chooseOptimalBlock_mem a hN)).2.2.1

/-- Upper bound `(chooseOptimalBlock a hN).1 + (chooseOptimalBlock a hN).2 - 1 ≤ N`. -/
theorem chooseOptimalBlock_bound {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    (chooseOptimalBlock a hN).1 + (chooseOptimalBlock a hN).2 - 1 ≤ N :=
  (mem_consecutiveBlocks_iff.mp (chooseOptimalBlock_mem a hN)).2.2.2

/-- Residual coefficient sequence `R^m a` produced by `m` iterations of discrete rectangular
wavelet matching pursuit. -/
noncomputable def iterGreedyCoeffs {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) : ℕ → Fin N → ℝ
  | 0 => a
  | m + 1 =>
    let cur := iterGreedyCoeffs a hN m
    let blk := chooseOptimalBlock cur hN
    updateBlockCoeffs cur blk.1 blk.2

/-- Initial residual coefficient vector at step `0`. -/
@[simp, grind =]
theorem iterGreedyCoeffs_zero {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    iterGreedyCoeffs a hN 0 = a := by
  rfl

/-- One-step recurrence for `iterGreedyCoeffs`. -/
@[simp, grind =]
theorem iterGreedyCoeffs_succ {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    iterGreedyCoeffs a hN (m + 1) =
      updateBlockCoeffs (iterGreedyCoeffs a hN m)
        (chooseOptimalBlock (iterGreedyCoeffs a hN m) hN).1
        (chooseOptimalBlock (iterGreedyCoeffs a hN m) hN).2 := by
  rfl

/-- Rectangular wavelet atom selected at iteration `m` of the discrete greedy algorithm. -/
noncomputable def iterGreedyAtom {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  let blk := chooseOptimalBlock (iterGreedyCoeffs a hN m) hN
  waveletAtomLp (blk.2 : ℝ) (chooseOptimalBlock_snd_pos (iterGreedyCoeffs a hN m) hN)
    (blockMidpoint blk.1 blk.2)

theorem iterGreedyAtom_def {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    iterGreedyAtom a hN m =
      waveletAtomLp ((chooseOptimalBlock (iterGreedyCoeffs a hN m) hN).2 : ℝ)
        (chooseOptimalBlock_snd_pos (iterGreedyCoeffs a hN m) hN)
        (blockMidpoint (chooseOptimalBlock (iterGreedyCoeffs a hN m) hN).1
          (chooseOptimalBlock (iterGreedyCoeffs a hN m) hN).2) := by
  rfl

/-- Every `iterGreedyAtom a hN m` belongs to `waveletDictLp`. -/
theorem iterGreedyAtom_mem_waveletDictLp {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    iterGreedyAtom a hN m ∈ waveletDictLp :=
  mem_waveletDictLp_iff.mpr ⟨_, _, _, rfl⟩

/-- Every `iterGreedyAtom a hN m` has unit $L^2(\mathbb{R})$ norm. -/
@[simp, grind =]
theorem norm_iterGreedyAtom {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    ‖iterGreedyAtom a hN m‖ = 1 := by
  rw [iterGreedyAtom_def, norm_waveletAtomLp]

/-- At each iteration `m`, `iterGreedyAtom a hN m` achieves the exact dictionary supremum
`dictSupInner waveletDictLp (stepFunLp (iterGreedyCoeffs a hN m))`. -/
theorem abs_inner_iterGreedyAtom_eq_dictSupInner {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    |⟪iterGreedyAtom a hN m, stepFunLp (iterGreedyCoeffs a hN m)⟫_ℝ| =
      dictSupInner waveletDictLp (stepFunLp (iterGreedyCoeffs a hN m)) := by
  set cur := iterGreedyCoeffs a hN m
  set blk := chooseOptimalBlock cur hN
  rw [iterGreedyAtom_def, real_inner_comm,
    ← norm_inner_stepFunLpℂ_waveformAtomLp_zero cur (chooseOptimalBlock_snd_pos cur hN)
      (blockMidpoint blk.1 blk.2),
    norm_inner_waveformAtomLp_blockMidpoint cur blk.1 (one_le_chooseOptimalBlock_snd cur hN),
    blockScore_chooseOptimalBlock cur hN, dictSupInner_waveletDictLp_eq cur hN]

/-- `m`-term wavelet greedy approximation
`∑_{i=0}^{m-1} ⟪g_i, stepFunLp (R^i a)⟫_ℝ • g_i` in $L^2(\mathbb{R})$. -/
noncomputable def iterGreedyApproxLp {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  ∑ i ∈ Finset.range m,
    ⟪iterGreedyAtom a hN i, stepFunLp (iterGreedyCoeffs a hN i)⟫_ℝ • iterGreedyAtom a hN i

theorem iterGreedyApproxLp_def {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    iterGreedyApproxLp a hN m =
      ∑ i ∈ Finset.range m,
        ⟪iterGreedyAtom a hN i, stepFunLp (iterGreedyCoeffs a hN i)⟫_ℝ •
          iterGreedyAtom a hN i := by
  rfl

/-- Zero-step greedy approximation vanishes. -/
@[simp, grind =]
theorem iterGreedyApproxLp_zero {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    iterGreedyApproxLp a hN 0 = 0 := by
  simp [iterGreedyApproxLp_def]

/-- One-step recurrence for `iterGreedyApproxLp`. -/
theorem iterGreedyApproxLp_succ {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    iterGreedyApproxLp a hN (m + 1) =
      iterGreedyApproxLp a hN m +
        ⟪iterGreedyAtom a hN m, stepFunLp (iterGreedyCoeffs a hN m)⟫_ℝ •
          iterGreedyAtom a hN m := by
  rw [iterGreedyApproxLp_def, Finset.sum_range_succ, ← iterGreedyApproxLp_def]

/-- Exact step-function invariance: for every `m : ℕ`, `stepFunLp (iterGreedyCoeffs a hN m)`
coincides with the abstract Hilbert-space matching pursuit residual
`mpIterResidual (stepFunLp a) (iterGreedyAtom a hN) m`. -/
theorem stepFunLp_iterGreedyCoeffs_eq_mpIterResidual {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N)
    (m : ℕ) :
    stepFunLp (iterGreedyCoeffs a hN m) =
      mpIterResidual (stepFunLp a) (iterGreedyAtom a hN) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mpIterResidual_succ, ← ih, iterGreedyCoeffs_succ, iterGreedyAtom_def]
    exact (mpResidual_stepFunLp_blockMidpoint (iterGreedyCoeffs a hN m)
      (one_le_chooseOptimalBlock_snd _ hN)
      (one_le_chooseOptimalBlock_fst _ hN)
      (chooseOptimalBlock_bound _ hN)).symm

/-- Exact decomposition
`stepFunLp a = iterGreedyApproxLp a hN m + stepFunLp (iterGreedyCoeffs a hN m)`. -/
theorem stepFunLp_eq_iterGreedyApproxLp_add_residual {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N)
    (m : ℕ) :
    stepFunLp a = iterGreedyApproxLp a hN m + stepFunLp (iterGreedyCoeffs a hN m) := by
  have h := eq_sum_greedy_add_mpIterResidual (stepFunLp a) (iterGreedyAtom a hN) m
  simp_rw [← stepFunLp_iterGreedyCoeffs_eq_mpIterResidual a hN] at h
  rwa [← iterGreedyApproxLp_def] at h

/-- The `m`-step greedy approximation `iterGreedyApproxLp a hN m` is itself the step function
associated with the shifted difference sequence `a - iterGreedyCoeffs a hN m`. -/
theorem iterGreedyApproxLp_eq_stepFunLp_sub {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    iterGreedyApproxLp a hN m = stepFunLp (a - iterGreedyCoeffs a hN m) := by
  rw [stepFunLp_sub, eq_sub_iff_add_eq]
  exact (stepFunLp_eq_iterGreedyApproxLp_add_residual a hN m).symm

/-- Every step of the discrete wavelet greedy algorithm satisfies `IsWeakGreedyStep` with optimal
parameter `α = 1`. -/
theorem isWeakGreedyStep_iterGreedy {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    IsWeakGreedyStep waveletDictLp (stepFunLp (iterGreedyCoeffs a hN m))
      (iterGreedyAtom a hN m) 1 := by
  rw [isWeakGreedyStep_iff]
  refine ⟨iterGreedyAtom_mem_waveletDictLp a hN m, zero_le_one, le_rfl, ?_⟩
  rw [one_mul, Real.norm_eq_abs, abs_inner_iterGreedyAtom_eq_dictSupInner]

/-- Iterated Pythagorean energy conservation for the discrete wavelet greedy algorithm. -/
theorem norm_stepFunLp_sq_eq_sum_iterGreedy {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (m : ℕ) :
    ‖stepFunLp a‖ ^ 2 =
      (∑ i ∈ Finset.range m,
        |⟪iterGreedyAtom a hN i, stepFunLp (iterGreedyCoeffs a hN i)⟫_ℝ| ^ 2) +
      ‖stepFunLp (iterGreedyCoeffs a hN m)‖ ^ 2 := by
  have h := norm_sq_eq_sum_add_norm_mpIterResidual_sq (stepFunLp a)
    (atoms := iterGreedyAtom a hN) (m := m) (fun k _ ↦ norm_iterGreedyAtom a hN k)
  simp_rw [← stepFunLp_iterGreedyCoeffs_eq_mpIterResidual a hN, Real.norm_eq_abs] at h
  exact h

end Papers.arxiv_2206_11158
