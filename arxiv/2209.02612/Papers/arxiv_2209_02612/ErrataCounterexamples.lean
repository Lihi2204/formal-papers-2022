module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "On the
   improvements of Hardy and Copson inequalities", arXiv:2209.02612,
   https://arxiv.org/abs/2209.02612, DOI: https://doi.org/10.1007/s13398-023-01426-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.GammaSpace
public import PaperLib.Analysis.SequenceSpace.GammaDual

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Source Discrepancies in `arXiv:2209.02612`

This module provides compiling counterexamples on canonical sequence-space carriers (`GammaSpace`,
`ℝ`, `ℕ → ℝ`) witnessing the mathematical statement and proof-step discrepancies in Bikram Das and
Atanu Manna, *On the improvements of Hardy and Copson inequalities* (`arXiv:2209.02612`,
`main.tex`, lines 242–688). Every witness satisfies all standing
positivity and integrability/summability assumptions of the source text.

## Main declarations

* **Erratum 1 (Proposition 4.1 — blanket non-absolute type claim)**:
  `Papers.arxiv_2209_02612.erratum_prop_4_1_twoPow_absolute`.
* **Erratum 2 (Proposition 4.3 — inverted Hilbert-space characterization)**:
  `Papers.arxiv_2209_02612.erratum_prop_4_3_two_is_hilbert`,
  `Papers.arxiv_2209_02612.erratum_prop_4_3_three_not_hilbert`.
* **Erratum 3 (Theorem 4.5 & `(\ref{DUALI})` — omitted `1 / q_k` weights)**:
  `Papers.arxiv_2209_02612.paperBetaMatrix`, `Papers.arxiv_2209_02612.paperBetaMatrix_def`,
  `Papers.arxiv_2209_02612.paperBetaMatrix_apply_of_lt`,
  `Papers.arxiv_2209_02612.paperBetaMatrix_diag`,
  `Papers.arxiv_2209_02612.paperBetaMatrix_apply_of_gt`,
  `Papers.arxiv_2209_02612.paperBetaCond`,
  `Papers.arxiv_2209_02612.paperBetaCond_def`,
  `Papers.arxiv_2209_02612.erratum_thm_4_5_abel_counterexample`,
  `Papers.arxiv_2209_02612.erratum_thm_4_5_abel_memGamma_counterexample`,
  `Papers.arxiv_2209_02612.erratum_thm_4_5_forward_counterexample`,
  `Papers.arxiv_2209_02612.erratum_thm_4_5_converse_counterexample`.
* **Erratum 4 (Proof-step discrepancies in Theorem 2.7, Section 3, Prop. 4.4(b), Thm. 4.6(ii))**:
  `Papers.arxiv_2209_02612.erratum_thm_2_7_proof_cutoff_negative`,
  `Papers.arxiv_2209_02612.erratum_thm_2_7_proof_step_reversed`,
  `Papers.arxiv_2209_02612.erratum_sec_3_proof_step_reversed`,
  `Papers.arxiv_2209_02612.erratum_prop_4_4_b_proof_q_zero`,
  `Papers.arxiv_2209_02612.erratum_thm_4_6_ii_proof_norm`.

## Source correspondence

* `main.tex` (`arXiv:2209.02612`):
  - Section 2, Theorem 2.7 proof (`\label{THMOPTI}`, ll. 389–404):
    `Papers.arxiv_2209_02612.erratum_thm_2_7_proof_cutoff_negative`,
    `Papers.arxiv_2209_02612.erratum_thm_2_7_proof_step_reversed`.
  - Section 3, optimality proof (ll. 542–557):
    `Papers.arxiv_2209_02612.erratum_sec_3_proof_step_reversed`.
  - Section 4, Proposition 4.1 (ll. 586–588):
    `Papers.arxiv_2209_02612.erratum_prop_4_1_twoPow_absolute`.
  - Section 4, Proposition 4.3 (ll. 628–630):
    `Papers.arxiv_2209_02612.erratum_prop_4_3_two_is_hilbert`,
    `Papers.arxiv_2209_02612.erratum_prop_4_3_three_not_hilbert`.
  - Section 4, Proposition 4.4(b) proof (l. 642):
    `Papers.arxiv_2209_02612.erratum_prop_4_4_b_proof_q_zero`.
  - Section 4, Theorem 4.5 & `(\ref{DUALI})` (ll. 645–665):
    `Papers.arxiv_2209_02612.paperBetaMatrix`, `Papers.arxiv_2209_02612.paperBetaCond`,
    `Papers.arxiv_2209_02612.erratum_thm_4_5_abel_counterexample`,
    `Papers.arxiv_2209_02612.erratum_thm_4_5_abel_memGamma_counterexample`,
    `Papers.arxiv_2209_02612.erratum_thm_4_5_forward_counterexample`,
    `Papers.arxiv_2209_02612.erratum_thm_4_5_converse_counterexample`.
  - Section 4, Theorem 4.6(ii) proof (ll. 682–685):
    `Papers.arxiv_2209_02612.erratum_thm_4_6_ii_proof_norm`.

## Formalization Notes

* Proposition 4.1 (l. 588) states unconditionally that `Γ_p` is of non-absolute type under
  `γ_n > 0`, `q_n > 0`, `1 < p < ∞`; however, `γ_n = 2^{-(n+1)}` yields an absolute-type space.
* Proposition 4.3 (l. 629) inverts the Hilbert condition (`"not a Hilbert space except when p ≠ 2"`
  rather than `"except when p = 2"`).
* Theorem 4.5 and `(\ref{DUALI})` (ll. 645–665) omit the `1 / q_k` factors in the Abel-summation
  matrix `H` and associate-space condition (and line 663 writes `lim_{k → ∞} h_{nk}` instead of
  `lim_{n → ∞} h_{nk}`), failing both directions when `q` is non-constant.
* Four proof-step discrepancies: Theorem 2.7's weighted cutoff `γ^N_n` (ll. 390–395) is negative
  at `n = N^2` and has boundary jumps whenever `λ_n > 1`; lines 404 and 556 reverse the monotonicity
  estimate on non-decreasing weights; Proposition 4.4(b)'s strictness example (l. 642) sets
  `q_n = 0` for `n ≥ 3`; and Theorem 4.6(ii)'s norm expansion (ll. 684–685) replaces the partial-sum
  norm on the first `n` coordinates by `∑_{k=1}^n γ_k q_k |a_k - μ_k|^p`.
-/

public section

open Filter Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2209_02612

open SequenceSpace

/-! ### Erratum 1: Proposition 4.1 blanket non-absolute type claim -/

section ErratumProp41

/-- Counterexample showing that a weighted `GammaSpace` with strictly positive weights can still be
of absolute type: over `[RCLike 𝕜]`, with `twoPowGamma n > 0`, constant weights
`(fun _ : ℕ ↦ (1 : ℝ)) n > 0`, and exponent `2` (`1 < 2`), every sequence `a` satisfying
`MemGammaSeq 𝕜 2 twoPowGamma (fun _ ↦ 1) a` has `fun k ↦ (‖a k‖ : 𝕜)` in the same space, and the
corresponding range closure holds for `GammaSpace 𝕜 2 twoPowGamma (fun _ ↦ 1)`. -/
theorem erratum_prop_4_1_twoPow_absolute (𝕜 : Type*) [RCLike 𝕜] :
    (∀ n, 0 < twoPowGamma n) ∧
      (∀ n : ℕ, 0 < (fun _ : ℕ ↦ (1 : ℝ)) n) ∧
      ((1 : ℝ) < 2) ∧
      (∀ a : ℕ → 𝕜, MemGammaSeq 𝕜 2 twoPowGamma (fun _ ↦ 1) a →
        MemGammaSeq 𝕜 2 twoPowGamma (fun _ ↦ 1) (fun k ↦ (‖a k‖ : 𝕜))) ∧
      (∀ x : GammaSpace 𝕜 2 twoPowGamma (fun _ ↦ 1) twoPowGamma_pos (fun _ ↦ zero_lt_one),
        (fun k ↦ (‖gammaSpaceToSeqLM 𝕜 2 twoPowGamma (fun _ ↦ 1)
          twoPowGamma_pos (fun _ ↦ zero_lt_one) x k‖ : 𝕜)) ∈
          Set.range (gammaSpaceToSeqLM 𝕜 2 twoPowGamma (fun _ ↦ 1)
            twoPowGamma_pos (fun _ ↦ zero_lt_one))) := by
  have htwo_real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h_abs_toReal : ∀ a : ℕ → 𝕜,
      MemGammaSeq 𝕜 (2 : ℝ≥0∞).toReal twoPowGamma (fun _ ↦ 1) a →
      MemGammaSeq 𝕜 (2 : ℝ≥0∞).toReal twoPowGamma (fun _ ↦ 1) (fun k ↦ (‖a k‖ : 𝕜)) :=
    fun a ha ↦ isAbsolute_gammaSpace_twoPow 𝕜 (p := (2 : ℝ≥0∞)) (by norm_num)
      (fun _ ↦ zero_lt_one) a ha
  have h_abs : ∀ a : ℕ → 𝕜, MemGammaSeq 𝕜 2 twoPowGamma (fun _ ↦ 1) a →
      MemGammaSeq 𝕜 2 twoPowGamma (fun _ ↦ 1) (fun k ↦ (‖a k‖ : 𝕜)) := by
    intro a ha
    rw [← htwo_real] at ha ⊢
    exact h_abs_toReal a ha
  refine ⟨twoPowGamma_pos, fun _ ↦ zero_lt_one, by norm_num, h_abs, fun x ↦ ?_⟩
  have hrange := range_gammaSpaceToSeqLM (𝕜 := 𝕜) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    twoPowGamma (fun _ ↦ 1) twoPowGamma_pos (fun _ ↦ zero_lt_one)
  rw [hrange]
  have hx : gammaSpaceToSeqLM 𝕜 2 twoPowGamma (fun _ ↦ 1)
      twoPowGamma_pos (fun _ ↦ zero_lt_one) x ∈
      Set.range (gammaSpaceToSeqLM 𝕜 2 twoPowGamma (fun _ ↦ 1)
        twoPowGamma_pos (fun _ ↦ zero_lt_one)) :=
    ⟨x, rfl⟩
  rw [hrange, Set.mem_ofPred_eq] at hx
  rw [Set.mem_ofPred_eq]
  exact h_abs_toReal _ hx

end ErratumProp41

/-! ### Erratum 2: Proposition 4.3 inverted Hilbert-space phrasing -/

section ErratumProp43

/-- Witness showing that `p = 2` yields a Hilbert space: for constant unit weights `fun _ ↦ 1`,
`GammaSpace ℝ 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)` admits an
`InnerProductSpace ℝ` instance (refuting any claim excluding `p = 2` from being Hilbert). -/
theorem erratum_prop_4_3_two_is_hilbert :
    Nonempty (InnerProductSpace ℝ
      (GammaSpace ℝ 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one))) :=
  ⟨instInnerProductSpaceGammaSpace⟩

/-- Local `Fact (1 ≤ (3 : ℝ≥0∞))` instance for the `p = 3` non-Hilbert counterexample. -/
local instance instFactOneLeThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Witness at `p = 3` (`3 ≠ 2`) showing that `GammaSpace` is not a Hilbert space when `p ≠ 2`: for
constant unit weights `fun _ ↦ 1`, `GammaSpace ℝ 3 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
(fun _ ↦ zero_lt_one)` admits no `InnerProductSpace ℝ` instance (`IsEmpty`), refuting any
characterization asserting Hilbert structure `"except when p ≠ 2"`. -/
theorem erratum_prop_4_3_three_not_hilbert :
    IsEmpty (InnerProductSpace ℝ
      (GammaSpace ℝ 3 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one))) := by
  refine ⟨fun inst ↦ ?_⟩
  have h3_ne : (3 : ℝ≥0∞) ≠ 2 := by norm_num
  obtain ⟨x, y, hne⟩ := exists_parallelogram_ne_gammaSpace (𝕜 := ℝ) (p := (3 : ℝ≥0∞))
    (by norm_num) h3_ne (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  exact hne (@parallelogram_law_with_norm ℝ _ _ _ inst x y)

end ErratumProp43

/-! ### Erratum 3: Theorem 4.5 & `(\ref{DUALI})` omitted `1 / q_k` weights -/

section ErratumThm45

/-- Unweighted (`q`-omitting) lower-triangular Abel-summation matrix `H` over `[RCLike 𝕜]` for
exponent `p : ℝ`, weight `γ : ℕ → ℝ`, and sequence `b : ℕ → 𝕜`, with entries
`γ_k^{-1/p} (b_k - b_{k+1})` for `k < n`, `γ_n^{-1/p} b_n` for `k = n`, and `0` for `n < k`. -/
noncomputable def paperBetaMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ)
    (b : ℕ → 𝕜) (n k : ℕ) : 𝕜 :=
  if k < n then (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k - b (k + 1))
  else if k = n then (((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * b n
  else 0

/-- Definitional unfolding of `paperBetaMatrix`. -/
theorem paperBetaMatrix_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) (b : ℕ → 𝕜)
    (n k : ℕ) :
    paperBetaMatrix 𝕜 p γ b n k =
      if k < n then (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k - b (k + 1))
      else if k = n then (((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * b n
      else 0 :=
  (rfl)

/-- Subdiagonal entry formula `k < n` for `paperBetaMatrix`. -/
@[simp]
theorem paperBetaMatrix_apply_of_lt (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) (b : ℕ → 𝕜)
    {n k : ℕ} (hk : k < n) :
    paperBetaMatrix 𝕜 p γ b n k = (((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k - b (k + 1)) := by
  simp [paperBetaMatrix, hk]

/-- Diagonal entry formula `k = n` for `paperBetaMatrix`. -/
@[simp]
theorem paperBetaMatrix_diag (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) (b : ℕ → 𝕜) (n : ℕ) :
    paperBetaMatrix 𝕜 p γ b n n = (((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * b n := by
  simp [paperBetaMatrix]

/-- Superdiagonal entry formula `n < k` for `paperBetaMatrix`. -/
@[simp]
theorem paperBetaMatrix_apply_of_gt (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ : ℕ → ℝ) (b : ℕ → 𝕜)
    {n k : ℕ} (hk : n < k) : paperBetaMatrix 𝕜 p γ b n k = 0 := by
  simp [paperBetaMatrix, not_lt.2 hk.le, hk.ne']

/-- Unweighted (`q`-omitting) associate-space boundedness predicate over `[RCLike 𝕜]` for
`p r : ℝ`, `γ : ℕ → ℝ`, and `b : ℕ → 𝕜`: uniform upper boundedness (`BddAbove`) over `n : ℕ` of
`∑ k ∈ Finset.range n, ‖γ_k^{-1/p} (b_k - b_{k+1})‖ ^ r + ‖γ_n^{-1/p} b_n‖ ^ r`. -/
def paperBetaCond (𝕜 : Type*) [RCLike 𝕜] (p r : ℝ) (γ : ℕ → ℝ) (b : ℕ → 𝕜) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦
    (∑ k ∈ Finset.range n,
        ‖(((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k - b (k + 1))‖ ^ r) +
      ‖(((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * b n‖ ^ r)

/-- Definitional unfolding of `paperBetaCond`. -/
theorem paperBetaCond_def (𝕜 : Type*) [RCLike 𝕜] (p r : ℝ) (γ : ℕ → ℝ) (b : ℕ → 𝕜) :
    paperBetaCond 𝕜 p r γ b ↔
      BddAbove (Set.range fun n : ℕ ↦
        (∑ k ∈ Finset.range n,
            ‖(((γ k) ^ (-(1 / p)) : ℝ) : 𝕜) * (b k - b (k + 1))‖ ^ r) +
          ‖(((γ n) ^ (-(1 / p)) : ℝ) : 𝕜) * b n‖ ^ r) :=
  Iff.rfl

/-- Counterexample to the `q`-omitting Abel-summation identity with `paperBetaMatrix`: at `p = 2`,
`γ = fun _ ↦ 1`, `q = fun _ ↦ 2`, `a = unitSeq 0`, `b = constOneSeq`, and `n = 0`, we have
`∑ k ∈ Finset.range 1, a k * b k = 1`, whereas the transformed partial sum
`∑ k ∈ Finset.range 1, paperBetaMatrix ℝ 2 (fun _ ↦ 1) b 0 k *`
`matrixTransform (gammaMatrix ℝ 2 (fun _ ↦ 1) (fun _ ↦ 2)) a k` equals `2` (`1 ≠ 2`). -/
theorem erratum_thm_4_5_abel_counterexample :
    let a : ℕ → ℝ := unitSeq 0
    let b : ℕ → ℝ := constOneSeq
    (∑ k ∈ Finset.range 1, a k * b k = (1 : ℝ)) ∧
      (∑ k ∈ Finset.range 1,
          paperBetaMatrix ℝ 2 (fun _ ↦ 1) b 0 k *
            matrixTransform (gammaMatrix ℝ 2 (fun _ ↦ 1) (fun _ ↦ 2)) a k = 2) ∧
      (1 : ℝ) ≠ 2 := by
  intro a b
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Finset.sum_range_one]
    simp only [a, b, unitSeq_self, constOneSeq_apply, mul_one]
  · rw [Finset.sum_range_one, paperBetaMatrix_diag, matrixTransform_gammaMatrix_apply,
      Finset.sum_range_one]
    simp only [a, b, constOneSeq_apply, unitSeq_self, Real.one_rpow, mul_one]
    norm_num

/-- Counterexample inside `MemGammaSeq` to the `q`-omitting Abel-summation identity with
`paperBetaMatrix`: taking `a = fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0` and
`b = constOneSeq` at `p = 2`, `γ = fun _ ↦ 1`, `q = fun _ ↦ 2`, `a` satisfies
`MemGammaSeq ℝ 2 (fun _ ↦ 1) (fun _ ↦ 2) a`, while at `n = 0` we have
`∑ k ∈ Finset.range 1, a k * b k = 1` whereas the `paperBetaMatrix` sum against
`matrixTransform (gammaMatrix ℝ 2 (fun _ ↦ 1) (fun _ ↦ 2)) a` equals `2` (`1 ≠ 2`). -/
theorem erratum_thm_4_5_abel_memGamma_counterexample :
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
    let b : ℕ → ℝ := constOneSeq
    MemGammaSeq ℝ 2 (fun _ ↦ 1) (fun _ ↦ 2) a ∧
      (∑ k ∈ Finset.range 1, a k * b k = (1 : ℝ)) ∧
      (∑ k ∈ Finset.range 1,
          paperBetaMatrix ℝ 2 (fun _ ↦ 1) b 0 k *
            matrixTransform (gammaMatrix ℝ 2 (fun _ ↦ 1) (fun _ ↦ 2)) a k = 2) ∧
      (1 : ℝ) ≠ 2 := by
  intro a b
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [memGammaSeq_def]
    refine summable_of_ne_finset_zero (s := Finset.range 1) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsum0 : ∑ k ∈ Finset.range (m + 2), (2 : ℝ) * a k = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range m, (2 : ℝ) * a (k + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [a]
      rw [htail]
      simp [a]
    simp [hsum0]
  · rw [Finset.sum_range_one]
    simp [a, b, constOneSeq_apply]
  · rw [Finset.sum_range_one, paperBetaMatrix_diag, matrixTransform_gammaMatrix_apply,
      Finset.sum_range_one]
    simp [a, b, constOneSeq_apply]

/-- Counterexample refuting sufficiency of `paperBetaCond` for `betaDual` membership: with positive
weights `q k = (1 / 2 : ℝ) ^ k`, `γ = fun _ ↦ 1`, `p = 2`, and `r = 2`, the constant sequence
`constOneSeq : ℕ → ℝ` satisfies `paperBetaCond ℝ 2 2 (fun _ ↦ 1) constOneSeq`, yet for every
`hq : ∀ k, 0 < q k` it fails to lie in
`betaDual (Set.range (gammaSpaceToSeqLM ℝ 2 (fun _ ↦ 1) q (fun _ ↦ zero_lt_one) hq))`. -/
theorem erratum_thm_4_5_forward_counterexample :
    let q : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    (∀ k, 0 < q k) ∧
      paperBetaCond ℝ 2 2 (fun _ ↦ 1) (constOneSeq : ℕ → ℝ) ∧
      ∀ hq : ∀ k, 0 < q k,
        (constOneSeq : ℕ → ℝ) ∉
          betaDual (Set.range (gammaSpaceToSeqLM ℝ 2 (fun _ ↦ 1) q (fun _ ↦ zero_lt_one) hq)) := by
  intro q
  have hq_pos : ∀ k, 0 < q k := fun k ↦ pow_pos (by norm_num) k
  refine ⟨hq_pos, ?_, fun hq hb ↦ ?_⟩
  · rw [paperBetaCond_def]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    simp [constOneSeq_apply]
  · let a : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), q k * a k = (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        rw [Finset.sum_range_one]
        simp [q, a]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [q, a]
        rw [pow_succ]
        ring
    have ha_mem : MemGammaSeq ℝ 2 (fun _ ↦ 1) q a := by
      rw [memGammaSeq_def]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hterm : ∀ n : ℕ, (1 : ℝ) * ‖∑ k ∈ Finset.range (n + 1), q k * a k‖ ^ (2 : ℝ) =
          (1 / 4 : ℝ) ^ (n + 1) := fun n ↦ by
        rw [one_mul, hpart n, Real.norm_of_nonneg (by positivity),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
          mul_comm (n + 1) 2, pow_mul]
        norm_num
      simp_rw [hterm]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
        |>.comp_injective Nat.succ_injective
    have ha_range : a ∈ Set.range (gammaSpaceToSeqLM ℝ 2 (fun _ ↦ 1) q
        (fun _ ↦ zero_lt_one) hq) := by
      rw [range_gammaSpaceToSeqLM (by norm_num) (by norm_num) (fun _ ↦ 1) q]
      simpa [Set.mem_ofPred_eq] using ha_mem
    have hcs : MemCSSeq fun k ↦ (constOneSeq : ℕ → ℝ) k * a k :=
      (mem_betaDual_iff.1 hb) a ha_range
    have hc0 : Tendsto (fun k ↦ (constOneSeq : ℕ → ℝ) k * a k) atTop (𝓝 0) :=
      (memC0Seq_def _).1 hcs.memC0Seq
    have hlim : Tendsto (fun k ↦ (constOneSeq : ℕ → ℝ) k * a k) atTop (𝓝 (-(1 / 2 : ℝ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      simp [constOneSeq_apply, a, show k ≠ 0 by omega]
    have heq : (-(1 / 2 : ℝ)) = 0 := tendsto_nhds_unique hlim hc0
    norm_num at heq

/-- Counterexample refuting necessity of `paperBetaCond` for `betaDual` membership: with positive
weights `q k = ((k + 1 : ℕ) : ℝ)`, `b k = ((k + 1 : ℕ) : ℝ)`, `γ = fun _ ↦ 1`, `p = 2`, and
`r = 2`, for every `hq : ∀ k, 0 < q k` the sequence `b` belongs to
`betaDual (Set.range (gammaSpaceToSeqLM ℝ 2 (fun _ ↦ 1) q (fun _ ↦ zero_lt_one) hq))`, yet
`¬ paperBetaCond ℝ 2 2 (fun _ ↦ 1) b`. -/
theorem erratum_thm_4_5_converse_counterexample :
    let q : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)
    let b : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)
    (∀ k, 0 < q k) ∧
      (∀ hq : ∀ k, 0 < q k,
        b ∈ betaDual (Set.range (gammaSpaceToSeqLM ℝ 2 (fun _ ↦ 1) q
          (fun _ ↦ zero_lt_one) hq))) ∧
      ¬ paperBetaCond ℝ 2 2 (fun _ ↦ 1) b := by
  intro q b
  have hq_pos : ∀ k, 0 < q k := fun k ↦ Nat.cast_pos.2 (Nat.succ_pos k)
  refine ⟨hq_pos, fun hq ↦ ?_, fun hcond ↦ ?_⟩
  · rw [mem_betaDual_gammaSpace_iff (p := (2 : ℝ≥0∞)) (r := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) (fun _ ↦ zero_lt_one) hq b]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hratio : ∀ k : ℕ, b k / q k = 1 := fun k ↦ div_self (hq_pos k).ne'
    have hsum0 : ∑ k ∈ Finset.range n,
        ((1 : ℝ) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
          ‖b k / q k - b (k + 1) / q (k + 1)‖) ^ (2 : ℝ≥0∞).toReal = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hratio k, hratio (k + 1), sub_self, norm_zero, mul_zero,
          Real.zero_rpow (by norm_num)]
    rw [hsum0, zero_add, hratio n, norm_one, Real.one_rpow, mul_one, Real.one_rpow]
  · rw [paperBetaCond_def] at hcond
    obtain ⟨M, hM⟩ := hcond
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : (((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ) ≤
        (∑ k ∈ Finset.range n,
            ‖(((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℝ) * (b k - b (k + 1))‖ ^ (2 : ℝ)) +
          ‖(((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℝ) * b n‖ ^ (2 : ℝ) := by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n,
          ‖(((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℝ) * (b k - b (k + 1))‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hlast : (((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ) =
          ‖(((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℝ) * b n‖ ^ (2 : ℝ) := by
        simp [b]
      linarith
    have hsq_ge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have hupper : (∑ k ∈ Finset.range n,
          ‖(((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℝ) * (b k - b (k + 1))‖ ^ (2 : ℝ)) +
        ‖(((1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℝ) * b n‖ ^ (2 : ℝ) ≤ M := hM ⟨n, rfl⟩
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    linarith

end ErratumThm45

/-! ### Erratum 4: Proof-step discrepancies in Sections 2, 3, and 4 -/

section ErratumProofSteps

/-- Counterexample showing that the `lam`-weighted logarithmic cutoff
`n ↦ (2 log N - √(lam n) log n) / log N` can become negative and drop strictly below `1` at `N`:
for `lam = fun _ ↦ 2` (`1 ≤ lam n` and `lam n ≤ lam (n + 1)` for `n ≥ 1`) and `N = 3`, its value
at `n = N ^ 2` equals `2 - 2 * Real.sqrt 2 < 0`, and at `n = N` it is strictly less than `1`. -/
theorem erratum_thm_2_7_proof_cutoff_negative :
    let lam : ℕ → ℝ := fun _ ↦ 2
    let N : ℕ := 3
    (∀ n ≥ 1, 1 ≤ lam n ∧ lam n ≤ lam (n + 1)) ∧
      (2 * Real.log (N : ℝ) - Real.sqrt (lam (N ^ 2)) * Real.log (N ^ 2 : ℕ)) /
          Real.log (N : ℝ) =
        2 - 2 * Real.sqrt 2 ∧
      (2 - 2 * Real.sqrt 2 : ℝ) < 0 ∧
      (2 * Real.log (N : ℝ) - Real.sqrt (lam N) * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 := by
  intro lam N
  have hlog3 : 0 < Real.log (N : ℝ) := Real.log_pos (by norm_num [N])
  have hsqrt2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨fun _ _ ↦ ⟨by norm_num [lam], le_rfl⟩, ?_, by linarith, ?_⟩
  · have hlog_sq : Real.log ((N ^ 2 : ℕ) : ℝ) = 2 * Real.log (N : ℝ) := by
      push_cast
      rw [Real.log_pow]
      norm_num
    rw [hlog_sq]
    dsimp [lam]
    field_simp [hlog3.ne']
  · have hval : (2 * Real.log (N : ℝ) - Real.sqrt (lam N) * Real.log (N : ℝ)) /
        Real.log (N : ℝ) = 2 - Real.sqrt 2 := by
      dsimp [lam]
      field_simp [hlog3.ne']
    rw [hval]
    linarith

/-- Counterexample showing that a weighted logarithmic difference bound reverses when `lam`
increases: for `lam n = (n : ℝ) ^ 2` (`1 ≤ lam n` and `lam n ≤ lam (n + 1)` for all `n ≥ 1`),
`√(3 * 2) * (log (3 / 2)) ^ 2` is strictly less than
`(1 / 3 ^ 2) * √(3 * 2) * (√(lam 2) * log 2 - √(lam 3) * log 3) ^ 2`. -/
theorem erratum_thm_2_7_proof_step_reversed :
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
    (∀ n ≥ 1, 1 ≤ lam n ∧ lam n ≤ lam (n + 1)) ∧
      Real.sqrt (3 * 2) * (Real.log (3 / 2)) ^ 2 <
        (1 / (3 : ℝ) ^ 2) * Real.sqrt (3 * 2) *
          (Real.sqrt (lam 2) * Real.log 2 - Real.sqrt (lam 3) * Real.log 3) ^ 2 := by
  intro lam
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    dsimp [lam]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hsqrt2 : Real.sqrt (lam 2) = 2 := by
      dsimp [lam]; exact Real.sqrt_sq (by norm_num)
    have hsqrt3 : Real.sqrt (lam 3) = 3 := by
      dsimp [lam]; exact Real.sqrt_sq (by norm_num)
    have hlog_div : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have hdiff_lt : (Real.log 3 - Real.log 2) ^ 2 <
        (1 / (3 : ℝ) ^ 2) * (2 * Real.log 2 - 3 * Real.log 3) ^ 2 := by
      nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
        Real.log_three_gt_d9, Real.log_three_lt_d9]
    have h6 : 0 < Real.sqrt (3 * 2) := Real.sqrt_pos.2 (by norm_num)
    calc Real.sqrt (3 * 2) * (Real.log (3 / 2)) ^ 2
        = Real.sqrt (3 * 2) * (Real.log 3 - Real.log 2) ^ 2 := by rw [hlog_div]
      _ < Real.sqrt (3 * 2) * ((1 / (3 : ℝ) ^ 2) * (2 * Real.log 2 - 3 * Real.log 3) ^ 2) :=
          mul_lt_mul_of_pos_left hdiff_lt h6
      _ = (1 / (3 : ℝ) ^ 2) * Real.sqrt (3 * 2) *
            (Real.sqrt (lam 2) * Real.log 2 - Real.sqrt (lam 3) * Real.log 3) ^ 2 := by
          rw [hsqrt2, hsqrt3]; ring

/-- Counterexample at `n = 3` showing that monotonicity of `k ↦ (2 * k / (k + 1)) ^ (1 / 4)`
reverses the logarithmic-difference inequality: since
`(2 * (3 - 1) / 3) ^ (1 / 4) < (2 * 3 / (3 + 1)) ^ (1 / 4)` and `0 < log 2 < log 3`,
`((2 * (3 - 1) / 3) ^ (1 / 4) * (log 3 - log 2)) ^ 2` is strictly less than
`((2 * (3 - 1) / 3) ^ (1 / 4) * log 2 - (2 * 3 / (3 + 1)) ^ (1 / 4) * log 3) ^ 2`. -/
theorem erratum_sec_3_proof_step_reversed :
    ((2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) * (Real.log 3 - Real.log 2)) ^ 2 <
      ((2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) * Real.log 2 -
        (2 * 3 / (3 + 1 : ℝ)) ^ (1 / 4 : ℝ) * Real.log 3) ^ 2 := by
  have hc_lt : (2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) < (2 * 3 / (3 + 1 : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hc_pos : 0 < (2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hpos_lhs : 0 < (2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) * (Real.log 3 - Real.log 2) :=
    mul_pos hc_pos (sub_pos.2 hlog23)
  have hlt : (2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) * (Real.log 3 - Real.log 2) <
      (2 * 3 / (3 + 1 : ℝ)) ^ (1 / 4 : ℝ) * Real.log 3 -
        (2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) * Real.log 2 := by
    nlinarith
  have hsq : ((2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) * (Real.log 3 - Real.log 2)) ^ 2 <
      ((2 * 3 / (3 + 1 : ℝ)) ^ (1 / 4 : ℝ) * Real.log 3 -
        (2 * ((3 - 1 : ℕ) : ℝ) / 3) ^ (1 / 4 : ℝ) * Real.log 2) ^ 2 := by
    nlinarith
  exact hsq.trans_eq (by ring)

/-- Witness showing that truncating `q` to zero breaks positivity and definiteness of the `Γ_2`
norm expression: with `γ n = (1 / 2 : ℝ) ^ (n + 1)` (`0 < γ n` for all `n` and `Summable γ`) and
`q = fun n ↦ if n = 0 then 1 else if n = 1 then 1 / 2 else 0`, we have `q 2 = 0`, `unitSeq 2 ≠ 0`,
and `∑' n, γ n * ‖∑ k ∈ Finset.range (n + 1), q k * (unitSeq 2 : ℕ → ℝ) k‖ ^ 2 = 0`. -/
theorem erratum_prop_4_4_b_proof_q_zero :
    let γ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    let q : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 / 2 else 0
    (∀ n, 0 < γ n) ∧
      Summable γ ∧
      q 2 = 0 ∧
      (unitSeq 2 : ℕ → ℝ) ≠ 0 ∧
      ∑' n : ℕ, γ n * ‖∑ k ∈ Finset.range (n + 1), q k * (unitSeq 2 : ℕ → ℝ) k‖ ^ 2 = 0 := by
  intro γ q
  refine ⟨fun n ↦ pow_pos (by norm_num) (n + 1), ?_, by simp [q], ?_, ?_⟩
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      |>.comp_injective Nat.succ_injective
  · intro hzero
    have h1 := congrFun hzero 2
    rw [unitSeq_self] at h1
    norm_num at h1
  · have hsum0 : ∀ n : ℕ,
        γ n * ‖∑ k ∈ Finset.range (n + 1), q k * (unitSeq 2 : ℕ → ℝ) k‖ ^ 2 = 0 := fun n ↦ by
      have hterm : ∀ k ∈ Finset.range (n + 1), q k * (unitSeq 2 : ℕ → ℝ) k = 0 := fun k _ ↦ by
        by_cases hk : k = 2
        · subst hk; simp [q]
        · rw [unitSeq_ne hk, mul_zero]
      rw [Finset.sum_eq_zero hterm, norm_zero, zero_pow (by norm_num), mul_zero]
    simp_rw [hsum0]
    exact tsum_zero

/-- Counterexample distinguishing the `Γ_2` partial-sum expression from the uncoupled coordinate
sum: for `γ = fun _ ↦ 1`, `q = fun _ ↦ 1`, `μ = fun _ ↦ 0`, and
`a = fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0`, we have `MemGammaSeq ℝ 2 γ q a`, and
`∑ k ∈ Finset.range 2, γ k * ‖∑ i ∈ Finset.range (k + 1), q i * (a i - μ i)‖ ^ 2 = 1`, whereas
`∑ k ∈ Finset.range 2, γ k * q k * ‖a k - μ k‖ ^ 2 = 2` (`1 ≠ 2`). -/
theorem erratum_thm_4_6_ii_proof_norm :
    let γ : ℕ → ℝ := fun _ ↦ 1
    let q : ℕ → ℝ := fun _ ↦ 1
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
    let μ : ℕ → ℝ := fun _ ↦ 0
    MemGammaSeq ℝ 2 γ q a ∧
      (∑ k ∈ Finset.range 2, γ k * ‖∑ i ∈ Finset.range (k + 1), q i * (a i - μ i)‖ ^ 2 = 1) ∧
      (∑ k ∈ Finset.range 2, γ k * q k * ‖a k - μ k‖ ^ 2 = 2) ∧
      (1 : ℝ) ≠ 2 := by
  intro γ q a μ
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [memGammaSeq_def]
    refine summable_of_ne_finset_zero (s := Finset.range 1) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsum0 : ∑ k ∈ Finset.range (m + 2), q k * a k = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range m, q (k + 1 + 1) * a (k + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [a]
      rw [htail]
      simp [q, a]
    simp [hsum0]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [γ, q, a, μ, Finset.sum_range_succ]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [γ, q, a, μ]
    norm_num

end ErratumProofSteps

end Papers.arxiv_2209_02612
