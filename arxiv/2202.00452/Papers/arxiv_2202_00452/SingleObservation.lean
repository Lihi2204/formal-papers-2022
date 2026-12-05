module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Ide, Masayuki Ohzeki, "Sparse Signal
   Reconstruction with QUBO Formulation in l0-regularized Linear Regression", arXiv:2202.00452,
   https://arxiv.org/abs/2202.00452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00452.QuboIsing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Observation Quantized $\ell_0$ Regression and QUBO Reduction (Section II.B)

This module formalizes Section II.B (Eqs. (5)–(11)) of Naoki Ide and Masayuki Ohzeki,
*"Sparse Signal Reconstruction with QUBO Formulation in $l_0$-regularized Linear Regression"*
(`arXiv:2202.00452`), under standard Lean axioms:

* **$K$-bit quantization weight properties (Eq. (5), line 80)**: uniform gap lower bound
  `abs_dotProduct_sub_ge_of_binary_weights` ($\ge 2^{-K}$), injectivity, unique zero
  representation (`unsignedWeights_hasUniqueZeroRep`, `signedWeights_hasUniqueZeroRep`), exact
  value ranges (`unsignedWeights_range_mem` in $[0, 1 - 2^{-K}] \subset [0, 1]$ and
  `signedWeights_range_mem` in $[-1/2, 1/2 - 2^{-K}] \subset [-1/2, 1/2]$), and grid cardinality
  $2^K$ (`unsignedWeights_grid_card`, `signedWeights_grid_card`).
* **Exact binary $\ell_0$-norm identity (Eq. (7))**: `vecL0_mulVec_le_binaryL0Formula`,
  `vecL0_mulVec_eq_binaryL0Formula` under `HasUniqueZeroRep`, corollaries for both unsigned and
  signed binary weights, and sharpness counterexample `exists_binaryL0Formula_ne_vecL0`.
* **Auxiliary product chain and Rosenberg penalty (Eqs. (8)–(10))**:
  `rosenbergPenalty_eq_sq_add_cubic_cancel` (the cubic-elimination identity in line 113),
  `rosenbergPenalty_nonneg`, `rosenbergPenalty_eq_zero_iff`, `rosenbergPenalty_ge_one_of_ne`,
  feasibility and uniqueness of `canonicalAuxC`, and `auxC_tail_eq_prod` (Eq. (8)).
* **Exact penalty equivalence & $\lambda_c$ threshold (Eq. (11))**:
  `singlePenaltyObj_eq_quantizedL0Obj_of_constraints`, counterexample
  `counterexample_singlePenaltyObj_of_lt_one` showing that $0 < \lambda_c < 1$ fails to enforce
  Eq. (9) or recover $L(B)$, sharp lower bound `quantizedL0Obj_le_singlePenaltyObj` for
  $\lambda_c \ge 1$, strict penalty separation for $\lambda_c > 1$, and global-minimizer
  equivalence `isMinOn_singlePenaltyObj_iff`.
* **Explicit QUBO matrix realization and end-to-end Ising reduction**:
  reusable binary quadratic builders (`quboProdAffineMat`, `quboRosenbergAffineMat`), explicit
  matrix `singleQuboMatrix` and offset `singleQuboConst` proving
  `singlePenaltyObj_eq_quboObj_add_const`, and composed Ising equivalence
  `isMinOn_quantizedL0Obj_iff_ising`.
* **Non-degenerate witness**: `singleObservation_witness` with $M = 2, N = 2, K = 4$ and
  $\lambda_c = 3/2$.
-/

public section

namespace Papers.arxiv_2202_00452

/-! ### 1. $K$-bit quantization weights: gap, range, injectivity, and grid size (Eq. (5)) -/

section QuantizationWeights

private lemma sum_inv_two_pow_tail (K j : ℕ) (hj : j ≤ K) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j ≤ k.1), (2 : ℝ)⁻¹ ^ (k.1 + 1) =
      (2 : ℝ)⁻¹ ^ j - (2 : ℝ)⁻¹ ^ K := by
  induction K with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp
  | succ K ih =>
    by_cases hjk : j = K + 1
    · subst hjk
      have hemp : Finset.univ.filter (fun k : Fin (K + 1) ↦ K + 1 ≤ k.1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, sub_self]
    · have hjle : j ≤ K := by omega
      rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hjle, ↓reduceIte]
      rw [← Finset.sum_filter, ih hjle]
      have hpow : (2 : ℝ)⁻¹ ^ K = 2 * (2 : ℝ)⁻¹ ^ (K + 1) := by
        rw [pow_succ]; ring
      linarith

/-- Entrywise absolute values of `unsignedWeights` equal $2^{-(k+1)}$. -/
lemma unsignedWeights_abs (K : ℕ) (k : Fin K) :
    |unsignedWeights K k| = (2 : ℝ)⁻¹ ^ (k.1 + 1) := by
  rw [unsignedWeights_apply, abs_of_nonneg (by positivity)]

/-- Entrywise absolute values of `signedWeights` equal $2^{-(k+1)}$. -/
lemma signedWeights_abs (K : ℕ) (k : Fin K) :
    |signedWeights K k| = (2 : ℝ)⁻¹ ^ (k.1 + 1) := by
  by_cases hk : k.1 = 0
  · have hKpos : 0 < K := by omega
    have hkeq : k = ⟨0, hKpos⟩ := Fin.ext hk
    rw [hkeq, signedWeights_zero hKpos]
    norm_num
  · rw [signedWeights_of_pos (Nat.pos_of_ne_zero hk), abs_of_nonneg (by positivity)]

/-- **Uniform quantization gap**: for any weight vector $w \in \mathbb{R}^K$ with
$|w_k| = 2^{-(k+1)}$ (covering both `unsignedWeights` and `signedWeights`) and any two distinct
binary vectors $b_1 \neq b_2 \in \{0, 1\}^K$, $|b_1 \cdot w - b_2 \cdot w| \ge 2^{-K}$. -/
theorem abs_dotProduct_sub_ge_of_binary_weights {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k : Fin K, |w k| = (2 : ℝ)⁻¹ ^ (k.1 + 1))
    {b₁ b₂ : Fin K → ℝ} (hb₁ : IsBinary b₁) (hb₂ : IsBinary b₂) (hne : b₁ ≠ b₂) :
    (2 : ℝ)⁻¹ ^ K ≤ |dotProduct b₁ w - dotProduct b₂ w| := by
  classical
  let S : Finset (Fin K) := Finset.univ.filter fun k ↦ b₁ k ≠ b₂ k
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext k
    by_contra hk
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [h] at hmem
    exact Finset.notMem_empty k hmem
  let j : Fin K := S.min' hS
  have hjS : j ∈ S := Finset.min'_mem S hS
  have hjne : b₁ j ≠ b₂ j := (Finset.mem_filter.mp hjS).2
  have hlt_eq : ∀ k : Fin K, k < j → b₁ k = b₂ k := by
    intro k hkj
    by_contra hkne
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
    exact not_lt_of_ge (Finset.min'_le S k hkS) hkj
  have hdiff : dotProduct b₁ w - dotProduct b₂ w =
      (b₁ j - b₂ j) * w j +
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (b₁ k - b₂ k) * w k := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    have hsplit : ∑ k : Fin K, (b₁ k * w k - b₂ k * w k) =
        ∑ k : Fin K, (b₁ k - b₂ k) * w k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have hpart : (Finset.univ : Finset (Fin K)) =
        insert j (Finset.univ.filter (fun k : Fin K ↦ k < j) ∪
          Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      have htri : k.1 < j.1 ∨ k.1 = j.1 ∨ j.1 + 1 ≤ k.1 := by omega
      rcases htri with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr h)
    have hjnot : j ∉ Finset.univ.filter (fun k : Fin K ↦ k < j) ∪
        Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1) := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor
      · exact lt_irrefl j
      · omega
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin K ↦ k < j))
        (Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      have : k.1 < j.1 := hk1
      omega
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k < j), (b₁ k - b₂ k) * w k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkeq := hlt_eq k (Finset.mem_filter.mp hk).2
      rw [hkeq, sub_self, zero_mul]
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hjnot, Finset.sum_union hdisj, hzero, zero_add]
  have hhead : |(b₁ j - b₂ j) * w j| = (2 : ℝ)⁻¹ ^ (j.1 + 1) := by
    rw [abs_mul, hw j]
    have habs : |b₁ j - b₂ j| = 1 := by
      rcases isBit_iff.mp ((isBinary_iff.mp hb₁) j) with h1 | h1 <;>
        rcases isBit_iff.mp ((isBinary_iff.mp hb₂) j) with h2 | h2
      · exact absurd (h1.trans h2.symm) hjne
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (h1.trans h2.symm) hjne
    rw [habs, one_mul]
  have htail : |∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (b₁ k - b₂ k) * w k| ≤
      (2 : ℝ)⁻¹ ^ (j.1 + 1) - (2 : ℝ)⁻¹ ^ K := by
    calc
      |∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (b₁ k - b₂ k) * w k|
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), |(b₁ k - b₂ k) * w k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (2 : ℝ)⁻¹ ^ (k.1 + 1) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, hw k]
          have habs : |b₁ k - b₂ k| ≤ 1 := by
            rcases isBit_iff.mp ((isBinary_iff.mp hb₁) k) with h1 | h1 <;>
              rcases isBit_iff.mp ((isBinary_iff.mp hb₂) k) with h2 | h2 <;>
              simp [h1, h2]
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k.1 + 1)]
      _ = (2 : ℝ)⁻¹ ^ (j.1 + 1) - (2 : ℝ)⁻¹ ^ K :=
          sum_inv_two_pow_tail K (j.1 + 1) (Nat.succ_le_of_lt j.2)
  have hrev : |(b₁ j - b₂ j) * w j| -
      |∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (b₁ k - b₂ k) * w k| ≤
      |(b₁ j - b₂ j) * w j +
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (b₁ k - b₂ k) * w k| := by
    have htri := abs_add_le
      ((b₁ j - b₂ j) * w j +
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (b₁ k - b₂ k) * w k)
      (-(∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 + 1 ≤ k.1), (b₁ k - b₂ k) * w k))
    rw [add_neg_cancel_right, abs_neg] at htri
    linarith
  rw [hdiff]
  linarith

/-- Any weight vector with $|w_k| = 2^{-(k+1)}$ is injective on binary vectors $\{0, 1\}^K$. -/
theorem dotProduct_inj_of_binary_weights {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k : Fin K, |w k| = (2 : ℝ)⁻¹ ^ (k.1 + 1))
    {b₁ b₂ : Fin K → ℝ} (hb₁ : IsBinary b₁) (hb₂ : IsBinary b₂)
    (heq : dotProduct b₁ w = dotProduct b₂ w) : b₁ = b₂ := by
  by_contra hne
  have hgap := abs_dotProduct_sub_ge_of_binary_weights hw hb₁ hb₂ hne
  rw [heq, sub_self, abs_zero] at hgap
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
  linarith

/-- Unsigned $K$-bit weights $w_k = 2^{-k}$ have unique zero representation. -/
theorem unsignedWeights_hasUniqueZeroRep (K : ℕ) : HasUniqueZeroRep (unsignedWeights K) := by
  rw [hasUniqueZeroRep_iff]
  intro b hb
  constructor
  · intro h
    exact dotProduct_inj_of_binary_weights (unsignedWeights_abs K) hb isBinary_zero
      (by simpa [dotProduct] using h)
  · intro h
    simp [h, dotProduct]

/-- Signed two's-complement $K$-bit weights ($w_1 = -2^{-1}, w_k = 2^{-k}$ for $k \ge 2$) have
unique zero representation. -/
theorem signedWeights_hasUniqueZeroRep (K : ℕ) : HasUniqueZeroRep (signedWeights K) := by
  rw [hasUniqueZeroRep_iff]
  intro b hb
  constructor
  · intro h
    exact dotProduct_inj_of_binary_weights (signedWeights_abs K) hb isBinary_zero
      (by simpa [dotProduct] using h)
  · intro h
    simp [h, dotProduct]

/-- Unsigned $K$-bit quantized values lie in $[0, 1 - 2^{-K}] \subseteq [0, 1]$
(Section II.B, line 80). -/
theorem unsignedWeights_range_mem {K : ℕ} {b : Fin K → ℝ} (hb : IsBinary b) :
    dotProduct b (unsignedWeights K) ∈ Set.Icc (0 : ℝ) (1 - (2 : ℝ)⁻¹ ^ K) := by
  constructor
  · exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg ((isBinary_iff.mp hb) k).nonneg (by rw [unsignedWeights_apply]; positivity)
  · have hsum : ∑ k : Fin K, (2 : ℝ)⁻¹ ^ (k.1 + 1) = 1 - (2 : ℝ)⁻¹ ^ K := by
      have h := sum_inv_two_pow_tail K 0 (Nat.zero_le K)
      simpa using h
    rw [← hsum, dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [unsignedWeights_apply]
    nlinarith [((isBinary_iff.mp hb) k).le_one,
      pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k.1 + 1)]

/-- Signed $K$-bit quantized values ($K \ge 1$) lie in $[-1/2, 1/2 - 2^{-K}] \subseteq [-0.5, 0.5]$
(Section II.B, line 80). -/
theorem signedWeights_range_mem {K : ℕ} (hK : 1 ≤ K) {b : Fin K → ℝ} (hb : IsBinary b) :
    dotProduct b (signedWeights K) ∈ Set.Icc (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹ - (2 : ℝ)⁻¹ ^ K) := by
  let z0 : Fin K := ⟨0, by omega⟩
  have hsplit : dotProduct b (signedWeights K) =
      -(2 : ℝ)⁻¹ * b z0 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ 1 ≤ k.1), b k * (2 : ℝ)⁻¹ ^ (k.1 + 1) := by
    rw [dotProduct]
    have huniv : (Finset.univ : Finset (Fin K)) =
        insert z0 (Finset.univ.filter (fun k : Fin K ↦ 1 ≤ k.1)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hk : k.1 = 0
      · exact Or.inl (Fin.ext hk)
      · exact Or.inr (by omega)
    have hznot : z0 ∉ Finset.univ.filter (fun k : Fin K ↦ 1 ≤ k.1) := by
      simp [z0]
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hznot, signedWeights_zero (by omega : 0 < K)]
    have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ 1 ≤ k.1), b k * signedWeights K k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ 1 ≤ k.1), b k * (2 : ℝ)⁻¹ ^ (k.1 + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : 0 < k.1 := (Finset.mem_filter.mp hk).2
      rw [signedWeights_of_pos hkpos]
    rw [hcongr]
    ring
  have htail_nonneg : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ 1 ≤ k.1),
      b k * (2 : ℝ)⁻¹ ^ (k.1 + 1) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg ((isBinary_iff.mp hb) k).nonneg (by positivity)
  have htail_le : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ 1 ≤ k.1),
      b k * (2 : ℝ)⁻¹ ^ (k.1 + 1) ≤ (2 : ℝ)⁻¹ - (2 : ℝ)⁻¹ ^ K := by
    have hsum := sum_inv_two_pow_tail K 1 hK
    rw [pow_one] at hsum
    rw [← hsum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    nlinarith [((isBinary_iff.mp hb) k).le_one,
      pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k.1 + 1)]
  rw [hsplit]
  have hb0_nonneg := ((isBinary_iff.mp hb) z0).nonneg
  have hb0_le := ((isBinary_iff.mp hb) z0).le_one
  constructor <;> linarith

/-- Both unsigned and signed $K$-bit weight vectors generate exactly $2^K$ distinct quantized grid
values over $\{0, 1\}^K$ (Section II.B, line 80). -/
theorem binary_weights_grid_card {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k : Fin K, |w k| = (2 : ℝ)⁻¹ ^ (k.1 + 1)) :
    (Finset.univ.image
      (fun f : Fin K → Bool ↦ dotProduct (fun k ↦ if f k then (1 : ℝ) else 0) w)).card =
      2 ^ K := by
  classical
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_bool, Fintype.card_fin]
  · intro f₁ f₂ h
    have hb₁ : IsBinary (fun k ↦ if f₁ k then (1 : ℝ) else 0) :=
      isBinary_iff.mpr fun k ↦ by cases f₁ k <;> simp
    have hb₂ : IsBinary (fun k ↦ if f₂ k then (1 : ℝ) else 0) :=
      isBinary_iff.mpr fun k ↦ by cases f₂ k <;> simp
    have heq := dotProduct_inj_of_binary_weights hw hb₁ hb₂ h
    ext k
    have hk := congr_fun heq k
    cases h1 : f₁ k <;> cases h2 : f₂ k <;> simp [h1, h2] at hk ⊢

/-- Unsigned $K$-bit weights produce exactly $2^K$ distinct grid points in $[0, 1)$. -/
theorem unsignedWeights_grid_card (K : ℕ) :
    (Finset.univ.image
      (fun f : Fin K → Bool ↦
        dotProduct (fun k ↦ if f k then (1 : ℝ) else 0) (unsignedWeights K))).card = 2 ^ K :=
  binary_weights_grid_card (unsignedWeights_abs K)

/-- Signed $K$-bit weights produce exactly $2^K$ distinct grid points in $[-1/2, 1/2)$. -/
theorem signedWeights_grid_card (K : ℕ) :
    (Finset.univ.image
      (fun f : Fin K → Bool ↦
        dotProduct (fun k ↦ if f k then (1 : ℝ) else 0) (signedWeights K))).card = 2 ^ K :=
  binary_weights_grid_card (signedWeights_abs K)

end QuantizationWeights

/-! ### 2. Exact binary $\ell_0$-norm identity (Eq. (7)) -/

section BinaryL0Identity

/-- For any binary vector $b \in \{0, 1\}^K$, $1 - \prod_{k=1}^K (1 - b_k)$ is the nonzero
indicator: $0$ if $b = 0$ and $1$ otherwise (Section II.B, line 90). -/
lemma one_sub_prod_one_sub_eq_ite {K : ℕ} {b : Fin K → ℝ} (hb : IsBinary b) :
    1 - ∏ k : Fin K, (1 - b k) = if b = 0 then (0 : ℝ) else 1 := by
  have hbits : ∀ k ∈ (Finset.univ : Finset (Fin K)), IsBit (1 - b k) :=
    fun k _ ↦ ((isBinary_iff.mp hb) k).one_sub
  have hprodBit := isBit_prod Finset.univ hbits
  split_ifs with h0
  · have hall : ∀ k ∈ (Finset.univ : Finset (Fin K)), 1 - b k = 1 := fun k _ ↦ by
      simp [h0]
    rw [(prod_eq_one_iff_of_isBit Finset.univ hbits).mpr hall, sub_self]
  · rcases isBit_iff.mp hprodBit with hp0 | hp1
    · rw [hp0, sub_zero]
    · exfalso
      apply h0
      ext k
      have hk := (prod_eq_one_iff_of_isBit Finset.univ hbits).mp hp1 k (Finset.mem_univ k)
      change b k = 0
      linarith

/-- For any weight vector $w \in \mathbb{R}^K$ and binary matrix $B \in \{0, 1\}^{M \times K}$,
$\|B w\|_0 \le \sum_{i=1}^M (1 - \prod_{k=1}^K (1 - b_{ik}))$. -/
theorem vecL0_mulVec_le_binaryL0Formula {M K : ℕ} (w : Fin K → ℝ)
    {B : Matrix (Fin M) (Fin K) ℝ} (hB : IsBinaryMat B) :
    (vecL0 (B.mulVec w) : ℝ) ≤ binaryL0Formula B := by
  classical
  rw [vecL0_eq_card, Finset.card_filter, Nat.cast_sum, binaryL0Formula_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : IsBinary (B i) := isBinary_iff.mpr fun k ↦ (isBinaryMat_iff.mp hB) i k
  rw [one_sub_prod_one_sub_eq_ite hrow]
  by_cases hbi : B i = 0
  · have hmv : B.mulVec w i = 0 := by
      simp [Matrix.mulVec, dotProduct, hbi]
    simp [hbi, hmv]
  · split_ifs <;> norm_num

/-- **Binary $\ell_0$-norm identity (Eq. (7))**: whenever $w \in \mathbb{R}^K$ has unique zero
representation (`HasUniqueZeroRep w`), for every binary matrix $B \in \{0, 1\}^{M \times K}$,
$$\|B w\|_0 = \sum_{i=1}^M \left(1 - \prod_{k=1}^K (1 - b_{ik})\right).$$ -/
theorem vecL0_mulVec_eq_binaryL0Formula {M K : ℕ} {w : Fin K → ℝ} (hw : HasUniqueZeroRep w)
    {B : Matrix (Fin M) (Fin K) ℝ} (hB : IsBinaryMat B) :
    (vecL0 (B.mulVec w) : ℝ) = binaryL0Formula B := by
  classical
  rw [vecL0_eq_card, Finset.card_filter, Nat.cast_sum, binaryL0Formula_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : IsBinary (B i) := isBinary_iff.mpr fun k ↦ (isBinaryMat_iff.mp hB) i k
  rw [one_sub_prod_one_sub_eq_ite hrow]
  have hiff : B.mulVec w i = 0 ↔ B i = 0 := by
    simpa [Matrix.mulVec] using (hasUniqueZeroRep_iff.mp hw) (B i) hrow
  by_cases hbi : B i = 0
  · simp [hbi, hiff.mpr hbi]
  · have hne : B.mulVec w i ≠ 0 := fun h ↦ hbi (hiff.mp h)
    simp [hbi, hne]

/-- Eq. (7) specialized to unsigned $K$-bit quantization weights $w_k = 2^{-k}$. -/
theorem vecL0_mulVec_eq_binaryL0Formula_unsigned {M K : ℕ}
    {B : Matrix (Fin M) (Fin K) ℝ} (hB : IsBinaryMat B) :
    (vecL0 (B.mulVec (unsignedWeights K)) : ℝ) = binaryL0Formula B :=
  vecL0_mulVec_eq_binaryL0Formula (unsignedWeights_hasUniqueZeroRep K) hB

/-- Eq. (7) specialized to signed two's-complement $K$-bit weights. -/
theorem vecL0_mulVec_eq_binaryL0Formula_signed {M K : ℕ}
    {B : Matrix (Fin M) (Fin K) ℝ} (hB : IsBinaryMat B) :
    (vecL0 (B.mulVec (signedWeights K)) : ℝ) = binaryL0Formula B :=
  vecL0_mulVec_eq_binaryL0Formula (signedWeights_hasUniqueZeroRep K) hB

/-- Sharpness of `HasUniqueZeroRep` in Eq. (7): for $w = (1, -1)$ and $B = [1, 1]$,
$\|B w\|_0 = 0 \neq 1 = \text{binaryL0Formula}(B)$. -/
theorem exists_binaryL0Formula_ne_vecL0 :
    ∃ (w : Fin 2 → ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      IsBinaryMat B ∧ (vecL0 (B.mulVec w) : ℝ) ≠ binaryL0Formula B := by
  let w : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else -1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨w, B, isBinaryMat_iff.mpr fun _ _ ↦ isBit_one, ?_⟩
  have hmv : B.mulVec w = 0 := by
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, B, w, Fin.sum_univ_two]
  have hbin : binaryL0Formula B = 1 := by
    rw [binaryL0Formula_eq]
    simp [B]
  rw [hmv, vecL0_zero, Nat.cast_zero, hbin]
  norm_num

end BinaryL0Identity

/-! ### 3. Rosenberg quadratic penalty and auxiliary product chain (Eqs. (8)–(10)) -/

section RosenbergAndAuxChain

/-- **Cubic-term cancellation identity (Section II.B, line 113)**: on binary variables
$a, b, c \in \{0, 1\}$, adding $2(1 - a)(1 - b)c$ to $(c - ab)^2$ eliminates the cubic term
$2abc$ and yields the Rosenberg penalty $p(a, b, c) = 3c + ab - 2ac - 2bc$. -/
theorem rosenbergPenalty_eq_sq_add_cubic_cancel {a b c : ℝ}
    (ha : IsBit a) (hb : IsBit b) (hc : IsBit c) :
    rosenbergPenalty a b c = (c - a * b) ^ 2 + 2 * (1 - a) * (1 - b) * c := by
  rw [rosenbergPenalty_eq]
  rcases isBit_iff.mp ha with rfl | rfl <;>
    rcases isBit_iff.mp hb with rfl | rfl <;>
    rcases isBit_iff.mp hc with rfl | rfl <;> norm_num

/-- Nonnegativity of `rosenbergPenalty` on $\{0, 1\}^3$ (Eq. (10)). -/
theorem rosenbergPenalty_nonneg {a b c : ℝ}
    (ha : IsBit a) (hb : IsBit b) (hc : IsBit c) :
    0 ≤ rosenbergPenalty a b c := by
  rw [rosenbergPenalty_eq]
  rcases isBit_iff.mp ha with rfl | rfl <;>
    rcases isBit_iff.mp hb with rfl | rfl <;>
    rcases isBit_iff.mp hc with rfl | rfl <;> norm_num

/-- Exact vanishing characterization of `rosenbergPenalty` on $\{0, 1\}^3$:
$p(a, b, c) = 0 \iff c = a b$ (Section II.B, Eq. (10)). -/
theorem rosenbergPenalty_eq_zero_iff {a b c : ℝ}
    (ha : IsBit a) (hb : IsBit b) (hc : IsBit c) :
    rosenbergPenalty a b c = 0 ↔ c = a * b := by
  rw [rosenbergPenalty_eq]
  rcases isBit_iff.mp ha with rfl | rfl <;>
    rcases isBit_iff.mp hb with rfl | rfl <;>
    rcases isBit_iff.mp hc with rfl | rfl <;> norm_num

/-- Unit lower bound on constraint violation: for $a, b, c \in \{0, 1\}$ with $c \neq a b$,
$p(a, b, c) \ge 1$. -/
theorem rosenbergPenalty_ge_one_of_ne {a b c : ℝ}
    (ha : IsBit a) (hb : IsBit b) (hc : IsBit c) (hne : c ≠ a * b) :
    1 ≤ rosenbergPenalty a b c := by
  rw [rosenbergPenalty_eq]
  rcases isBit_iff.mp ha with rfl | rfl <;>
    rcases isBit_iff.mp hb with rfl | rfl <;>
    rcases isBit_iff.mp hc with rfl | rfl <;>
    first | (norm_num; done) | exact absurd (by norm_num) hne

/-- `canonicalAuxC hK B` is binary whenever `B` is binary. -/
lemma canonicalAuxC_isBinaryMat {M K : ℕ} (hK : 2 ≤ K)
    {B : Matrix (Fin M) (Fin K) ℝ} (hB : IsBinaryMat B) :
    IsBinaryMat (canonicalAuxC hK B) := by
  rw [isBinaryMat_iff]
  intro i k
  rw [canonicalAuxC_apply]
  exact isBit_prod Finset.univ fun j _ ↦ ((isBinaryMat_iff.mp hB) i ⟨j.1, by omega⟩).one_sub

/-- `singleAuxVal` is binary whenever `B` and `C` are binary. -/
lemma singleAuxVal_isBit {M K : ℕ} (hK : 2 ≤ K)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hB : IsBinaryMat B) (hC : IsBinaryMat C) (i : Fin M) (k : Fin (K - 1)) :
    IsBit (singleAuxVal hK B C i k) := by
  by_cases hk : k.1 = 0
  · rw [singleAuxVal_of_eq_zero hK B C i hk]
    exact ((isBinaryMat_iff.mp hB) i ⟨0, by omega⟩).one_sub
  · rw [singleAuxVal_of_ne_zero hK B C i hk]
    exact (isBinaryMat_iff.mp hC) i ⟨k.1 - 1, by omega⟩

/-- `canonicalAuxC hK B` satisfies all auxiliary equality constraints (Eq. (9)). -/
theorem canonicalAuxC_satisfiesSingleConstraints {M K : ℕ} (hK : 2 ≤ K)
    (B : Matrix (Fin M) (Fin K) ℝ) :
    SatisfiesSingleConstraints hK B (canonicalAuxC hK B) := by
  rw [satisfiesSingleConstraints_iff]
  intro i k
  rw [canonicalAuxC_apply, Fin.prod_univ_castSucc]
  by_cases hk : k.1 = 0
  · rw [singleAuxVal_of_eq_zero hK B (canonicalAuxC hK B) i hk]
    have hprod : ∏ j : Fin (k.1 + 1), (1 - B i ⟨(Fin.castSucc j).1, by omega⟩) =
        1 - B i ⟨0, by omega⟩ := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hjne
        exfalso
        exact hjne (Fin.ext (by omega))
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hprod]
    simp [Fin.val_last]
  · rw [singleAuxVal_of_ne_zero hK B (canonicalAuxC hK B) i hk, canonicalAuxC_apply]
    have hprod : ∏ j : Fin (k.1 + 1), (1 - B i ⟨(Fin.castSucc j).1, by omega⟩) =
        ∏ j : Fin ((k.1 - 1) + 2), (1 - B i ⟨j.1, by omega⟩) := by
      refine Finset.prod_bij (fun j _ ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    rw [hprod]
    simp [Fin.val_last]

/-- **Uniqueness of feasible auxiliary variables (Eq. (9))**: if $C$ satisfies
`SatisfiesSingleConstraints hK B C`, then $C = \text{canonicalAuxC } hK\, B$. -/
theorem singleConstraints_unique {M K : ℕ} (hK : 2 ≤ K)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hcon : SatisfiesSingleConstraints hK B C) :
    C = canonicalAuxC hK B := by
  ext i k
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have hc := (satisfiesSingleConstraints_iff hK).mp hcon i ⟨0, hm⟩
    rw [hc, singleAuxVal_zero, canonicalAuxC_apply, Fin.prod_univ_two]
    rfl
  | succ m ih =>
    have hc := (satisfiesSingleConstraints_iff hK).mp hcon i ⟨m + 1, hm⟩
    have hmprev : m < K - 2 := by omega
    have hval : singleAuxVal hK B C i ⟨m + 1, by omega⟩ = C i ⟨m, hmprev⟩ :=
      singleAuxVal_of_ne_zero hK B C i (by simp)
    rw [hc, hval, ih hmprev, canonicalAuxC_apply, canonicalAuxC_apply]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

/-- **Auxiliary product reduction identity (Eq. (8))**: under Eq. (9), the quadratic tail
$c_{i, K-2} (1 - b_{i, K})$ equals $\prod_{k=1}^K (1 - b_{i, k})$. -/
theorem auxC_tail_eq_prod {M K : ℕ} (hK : 2 ≤ K)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hcon : SatisfiesSingleConstraints hK B C) (i : Fin M) :
    singleAuxVal hK B C i ⟨K - 2, by omega⟩ * (1 - B i ⟨K - 1, by omega⟩) =
      ∏ k : Fin K, (1 - B i k) := by
  rw [singleConstraints_unique hK hcon]
  by_cases hK2 : K = 2
  · subst hK2
    rw [singleAuxVal_zero, Fin.prod_univ_two]
    rfl
  · rw [singleAuxVal_of_ne_zero hK B (canonicalAuxC hK B) i (by simp; omega), canonicalAuxC_apply]
    have hsplit : ∏ k : Fin K, (1 - B i k) =
        (∏ j : Fin ((K - 2 - 1) + 2), (1 - B i ⟨j.1, by omega⟩)) *
          (1 - B i ⟨K - 1, by omega⟩) := by
      have h1 : ∏ k : Fin K, (1 - B i k) =
          ∏ k : Fin (((K - 2 - 1) + 2) + 1), (1 - B i ⟨k.1, by omega⟩) := by
        refine Finset.prod_bij (fun k _ ↦ ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro k _; rfl
      rw [h1, Fin.prod_univ_castSucc]
      congr 1
      refine congrArg (fun j : Fin K ↦ 1 - B i j) (Fin.ext ?_)
      simp only [Fin.val_last]
      omega
    exact hsplit.symm

end RosenbergAndAuxChain

/-! ### 4. Exact penalty equivalence and $\lambda_c$ threshold (Eq. (11)) -/

section SinglePenaltyEquivalence

/-- On any constraint-satisfying pair $(B, C)$ with binary $B$ and `HasUniqueZeroRep w`, the
penalized objective $L_p(B, C)$ (Eq. (11)) equals $L(B)$ (Eq. (6)) identically. -/
theorem singlePenaltyObj_eq_quantizedL0Obj_of_constraints {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ lamC : ℝ)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hB : IsBinaryMat B) (hcon : SatisfiesSingleConstraints hK B C) :
    singlePenaltyObj hK A x w γ₀ lamC B C = quantizedL0Obj A x w γ₀ B := by
  have hC : IsBinaryMat C := singleConstraints_unique hK hcon ▸ canonicalAuxC_isBinaryMat hK hB
  rw [singlePenaltyObj_eq, quantizedL0Obj_eq, vecL0_mulVec_eq_binaryL0Formula hw hB,
    binaryL0Formula_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [auxC_tail_eq_prod hK hcon i]
  have hpen : ∑ k : Fin (K - 2),
      lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
        (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
        (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) = 0 := by
      rw [rosenbergPenalty_eq_zero_iff
        ((isBinaryMat_iff.mp hB) i ⟨k.1 + 1, by omega⟩).one_sub
        (singleAuxVal_isBit hK hB hC i ⟨k.1, by omega⟩)
        ((isBinaryMat_iff.mp hC) i k)]
      rw [mul_comm]
      exact (satisfiesSingleConstraints_iff hK).mp hcon i k
    rw [h0, mul_zero]
  rw [hpen, add_zero]

/-- **Counterexample to the paper's stated $\lambda_c > 0$ sufficiency (Section II.B, Eq. (11))**:
for every $\lambda_c < 1$ (in particular every positive $\lambda_c \in (0, 1)$), there exist binary
$(B, C)$ with $K = 3, M = 1$ violating Eq. (9) such that $L_p(B, C) < L(B)$ strictly, demonstrating
that $\lambda_c \ge 1$ (and $\lambda_c > 1$ for strict constraint enforcement) is required. -/
theorem counterexample_singlePenaltyObj_of_lt_one {lamC : ℝ} (hlt : lamC < 1) :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 1 → ℝ)
      (B : Matrix (Fin 1) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ),
      A ≠ 0 ∧
      IsBinaryMat B ∧ IsBinaryMat C ∧
      ¬ SatisfiesSingleConstraints (by omega : 2 ≤ 3) B C ∧
      singlePenaltyObj (by omega : 2 ≤ 3) A x (unsignedWeights 3) 1 lamC B C <
        quantizedL0Obj A x (unsignedWeights 3) 1 B := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ k ↦ if k.1 = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hAne : A ≠ 0 := one_ne_zero
  have hB : IsBinaryMat B := isBinaryMat_iff.mpr fun _ k ↦ by
    fin_cases k <;> simp [B]
  have hC : IsBinaryMat C := isBinaryMat_iff.mpr fun _ _ ↦ isBit_one
  have hnotcon : ¬ SatisfiesSingleConstraints (by omega : 2 ≤ 3) B C := by
    intro hcon
    have h0 := (satisfiesSingleConstraints_iff (by omega : 2 ≤ 3)).mp hcon 0 ⟨0, by omega⟩
    rw [singleAuxVal_zero] at h0
    simp [B, C] at h0
  have hres : x - A.mulVec (fun i ↦ ((B.mulVec (unsignedWeights 3) i : ℝ) : ℝ)) = 0 := by
    ext i
    fin_cases i
    simp [A, x, B, Matrix.mulVec, dotProduct, unsignedWeights_apply]
  have hL : quantizedL0Obj A x (unsignedWeights 3) 1 B = 1 := by
    rw [quantizedL0Obj_eq, vecL0_mulVec_eq_binaryL0Formula_unsigned hB, binaryL0Formula_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hres, vecL2Sq_eq_sum]
    simp [B, Fin.prod_univ_three]
  have hLp : singlePenaltyObj (by omega : 2 ≤ 3) A x (unsignedWeights 3) 1 lamC B C = lamC := by
    rw [singlePenaltyObj_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hres, vecL2Sq_eq_sum]
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, zero_add]
    have htail : singleAuxVal (by omega : 2 ≤ 3) B C 0 ⟨1, by omega⟩ = 1 := by
      rw [singleAuxVal_of_ne_zero (by omega : 2 ≤ 3) B C 0 (by simp)]
      simp [C]
    have hpen : rosenbergPenalty (1 - B 0 ⟨1, by omega⟩)
        (singleAuxVal (by omega : 2 ≤ 3) B C 0 ⟨0, by omega⟩) (C 0 ⟨0, by omega⟩) = 1 := by
      rw [singleAuxVal_zero, rosenbergPenalty_eq]
      simp [B, C]
      norm_num
    simp only [Fin.sum_univ_one, Fin.isValue]
    have hsum1 : ∑ k : Fin (3 - 2),
        lamC * rosenbergPenalty (1 - B 0 ⟨k.1 + 1, by omega⟩)
          (singleAuxVal (by omega : 2 ≤ 3) B C 0 ⟨k.1, by omega⟩) (C 0 k) = lamC := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [hpen, mul_one]
      · intro k _ hk; exfalso; exact hk (Fin.ext (by omega))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hB2 : B 0 ⟨2, by omega⟩ = 0 := by simp [B]
    rw [htail, hB2, hsum1]
    ring
  exact ⟨A, x, B, C, hAne, hB, hC, hnotcon, by linarith⟩

/-- Concrete positive-parameter instance ($\lambda_c = 1/2 > 0$) of
`counterexample_singlePenaltyObj_of_lt_one`. -/
theorem counterexample_singlePenaltyObj_half :
    ∃ (lamC : ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 1 → ℝ)
      (B : Matrix (Fin 1) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ),
      0 < lamC ∧ A ≠ 0 ∧
      IsBinaryMat B ∧ IsBinaryMat C ∧
      ¬ SatisfiesSingleConstraints (by omega : 2 ≤ 3) B C ∧
      singlePenaltyObj (by omega : 2 ≤ 3) A x (unsignedWeights 3) 1 lamC B C <
        quantizedL0Obj A x (unsignedWeights 3) 1 B := by
  obtain ⟨A, x, B, C, hAne, hB, hC, hnotcon, hlt⟩ :=
    counterexample_singlePenaltyObj_of_lt_one (lamC := 1 / 2) (by norm_num)
  exact ⟨1 / 2, A, x, B, C, by norm_num, hAne, hB, hC, hnotcon, hlt⟩

private lemma row_penalty_ge_indicator {M K : ℕ} (hK : 2 ≤ K) {lamC : ℝ}
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hB : IsBinaryMat B) (hC : IsBinaryMat C) (hlam : 1 ≤ lamC) (i : Fin M) :
    1 - ∏ k : Fin K, (1 - B i k) ≤
      1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ * (1 - B i ⟨K - 1, by omega⟩) +
        ∑ k : Fin (K - 2),
          lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
            (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) := by
  have hlam0 : 0 ≤ lamC := by linarith
  by_cases hrow : ∀ k : Fin (K - 2),
      C i k = singleAuxVal hK B C i ⟨k.1, by omega⟩ * (1 - B i ⟨k.1 + 1, by omega⟩)
  · let C' : Matrix (Fin M) (Fin (K - 2)) ℝ :=
      Matrix.of fun r k ↦ if r = i then C i k else canonicalAuxC hK B r k
    have hcon' : SatisfiesSingleConstraints hK B C' := by
      rw [satisfiesSingleConstraints_iff]
      intro r k
      by_cases hri : r = i
      · subst hri
        have haux : singleAuxVal hK B C' r ⟨k.1, by omega⟩ =
            singleAuxVal hK B C r ⟨k.1, by omega⟩ := by
          by_cases hk0 : k.1 = 0
          · rw [singleAuxVal_of_eq_zero hK B C' r hk0, singleAuxVal_of_eq_zero hK B C r hk0]
          · rw [singleAuxVal_of_ne_zero hK B C' r hk0, singleAuxVal_of_ne_zero hK B C r hk0]
            simp [C']
        simpa [C', haux] using hrow k
      · have haux : singleAuxVal hK B C' r ⟨k.1, by omega⟩ =
            singleAuxVal hK B (canonicalAuxC hK B) r ⟨k.1, by omega⟩ := by
          by_cases hk0 : k.1 = 0
          · rw [singleAuxVal_of_eq_zero hK B C' r hk0,
              singleAuxVal_of_eq_zero hK B (canonicalAuxC hK B) r hk0]
          · rw [singleAuxVal_of_ne_zero hK B C' r hk0,
              singleAuxVal_of_ne_zero hK B (canonicalAuxC hK B) r hk0]
            simp [C', hri]
        simpa [C', hri, haux] using
          (satisfiesSingleConstraints_iff hK).mp (canonicalAuxC_satisfiesSingleConstraints hK B) r k
    have htail : singleAuxVal hK B C i ⟨K - 2, by omega⟩ =
        singleAuxVal hK B C' i ⟨K - 2, by omega⟩ := by
      by_cases hK2 : K = 2
      · rw [singleAuxVal_of_eq_zero hK B C i (by simp; omega),
          singleAuxVal_of_eq_zero hK B C' i (by simp; omega)]
      · rw [singleAuxVal_of_ne_zero hK B C i (by simp; omega),
          singleAuxVal_of_ne_zero hK B C' i (by simp; omega)]
        simp [C']
    rw [htail, auxC_tail_eq_prod hK hcon' i]
    have hpen_nonneg : 0 ≤ ∑ k : Fin (K - 2),
        lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
          (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg hlam0 (rosenbergPenalty_nonneg
          ((isBinaryMat_iff.mp hB) i ⟨k.1 + 1, by omega⟩).one_sub
          (singleAuxVal_isBit hK hB hC i ⟨k.1, by omega⟩)
          ((isBinaryMat_iff.mp hC) i k))
    linarith
  · push Not at hrow
    obtain ⟨k₀, hk₀⟩ := hrow
    have hpen_ge : lamC ≤ ∑ k : Fin (K - 2),
        lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
          (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) := by
      have hterm : lamC ≤ lamC * rosenbergPenalty (1 - B i ⟨k₀.1 + 1, by omega⟩)
          (singleAuxVal hK B C i ⟨k₀.1, by omega⟩) (C i k₀) := by
        have hp1 : 1 ≤ rosenbergPenalty (1 - B i ⟨k₀.1 + 1, by omega⟩)
            (singleAuxVal hK B C i ⟨k₀.1, by omega⟩) (C i k₀) :=
          rosenbergPenalty_ge_one_of_ne
            ((isBinaryMat_iff.mp hB) i ⟨k₀.1 + 1, by omega⟩).one_sub
            (singleAuxVal_isBit hK hB hC i ⟨k₀.1, by omega⟩)
            ((isBinaryMat_iff.mp hC) i k₀)
            (by rw [mul_comm]; exact hk₀)
        nlinarith
      refine hterm.trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg hlam0
        (rosenbergPenalty_nonneg
          ((isBinaryMat_iff.mp hB) i ⟨k.1 + 1, by omega⟩).one_sub
          (singleAuxVal_isBit hK hB hC i ⟨k.1, by omega⟩)
          ((isBinaryMat_iff.mp hC) i k))) (Finset.mem_univ k₀))
    have htail_nonneg : 0 ≤ 1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ *
        (1 - B i ⟨K - 1, by omega⟩) := by
      have hbit := (singleAuxVal_isBit hK hB hC i ⟨K - 2, by omega⟩).mul
        ((isBinaryMat_iff.mp hB) i ⟨K - 1, by omega⟩).one_sub
      linarith [hbit.le_one]
    have hind_le : 1 - ∏ k : Fin K, (1 - B i k) ≤ 1 := by
      have hbit := isBit_prod Finset.univ fun k (_ : k ∈ Finset.univ) ↦
        ((isBinaryMat_iff.mp hB) i k).one_sub
      linarith [hbit.nonneg]
    linarith

private lemma row_penalty_gt_indicator_of_violation {M K : ℕ} (hK : 2 ≤ K) {lamC : ℝ}
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hB : IsBinaryMat B) (hC : IsBinaryMat C) (hlam : 1 < lamC) (i : Fin M)
    (hviol : ∃ k : Fin (K - 2),
      C i k ≠ singleAuxVal hK B C i ⟨k.1, by omega⟩ * (1 - B i ⟨k.1 + 1, by omega⟩)) :
    1 - ∏ k : Fin K, (1 - B i k) <
      1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ * (1 - B i ⟨K - 1, by omega⟩) +
        ∑ k : Fin (K - 2),
          lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
            (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) := by
  have hlam0 : 0 ≤ lamC := by linarith
  obtain ⟨k₀, hk₀⟩ := hviol
  have hpen_ge : lamC ≤ ∑ k : Fin (K - 2),
      lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
        (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) := by
    have hterm : lamC ≤ lamC * rosenbergPenalty (1 - B i ⟨k₀.1 + 1, by omega⟩)
        (singleAuxVal hK B C i ⟨k₀.1, by omega⟩) (C i k₀) := by
      have hp1 : 1 ≤ rosenbergPenalty (1 - B i ⟨k₀.1 + 1, by omega⟩)
          (singleAuxVal hK B C i ⟨k₀.1, by omega⟩) (C i k₀) :=
        rosenbergPenalty_ge_one_of_ne
          ((isBinaryMat_iff.mp hB) i ⟨k₀.1 + 1, by omega⟩).one_sub
          (singleAuxVal_isBit hK hB hC i ⟨k₀.1, by omega⟩)
          ((isBinaryMat_iff.mp hC) i k₀)
          (by rw [mul_comm]; exact hk₀)
      nlinarith
    refine hterm.trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg hlam0
      (rosenbergPenalty_nonneg
        ((isBinaryMat_iff.mp hB) i ⟨k.1 + 1, by omega⟩).one_sub
        (singleAuxVal_isBit hK hB hC i ⟨k.1, by omega⟩)
        ((isBinaryMat_iff.mp hC) i k))) (Finset.mem_univ k₀))
  have htail_nonneg : 0 ≤ 1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ *
      (1 - B i ⟨K - 1, by omega⟩) := by
    have hbit := (singleAuxVal_isBit hK hB hC i ⟨K - 2, by omega⟩).mul
      ((isBinaryMat_iff.mp hB) i ⟨K - 1, by omega⟩).one_sub
    linarith [hbit.le_one]
  have hind_le : 1 - ∏ k : Fin K, (1 - B i k) ≤ 1 := by
    have hbit := isBit_prod Finset.univ fun k (_ : k ∈ Finset.univ) ↦
      ((isBinaryMat_iff.mp hB) i k).one_sub
    linarith [hbit.nonneg]
  linarith

/-- **Sharp lower bound (repaired Eq. (11) for $\lambda_c \ge 1$)**: whenever $\lambda_c \ge 1$
and `HasUniqueZeroRep w`, $L(B) \le L_p(B, C)$ for all binary $(B, C)$, with equality attained
at $C = \text{canonicalAuxC } hK\, B$. -/
theorem quantizedL0Obj_le_singlePenaltyObj {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC : ℝ} (hlam : 1 ≤ lamC)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hB : IsBinaryMat B) (hC : IsBinaryMat C) :
    quantizedL0Obj A x w γ₀ B ≤ singlePenaltyObj hK A x w γ₀ lamC B C := by
  rw [quantizedL0Obj_eq, singlePenaltyObj_eq, vecL0_mulVec_eq_binaryL0Formula hw hB,
    binaryL0Formula_eq]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
    fun i _ ↦ row_penalty_ge_indicator hK hB hC hlam i
  linarith

/-- **Strict penalty separation for $\lambda_c > 1$**: whenever $\lambda_c > 1$, any binary pair
$(B, C)$ violating Eq. (9) satisfies $L(B) < L_p(B, C)$ strictly. -/
theorem quantizedL0Obj_lt_singlePenaltyObj_of_not_constraints {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC : ℝ} (hlam : 1 < lamC)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hB : IsBinaryMat B) (hC : IsBinaryMat C)
    (hnotcon : ¬ SatisfiesSingleConstraints hK B C) :
    quantizedL0Obj A x w γ₀ B < singlePenaltyObj hK A x w γ₀ lamC B C := by
  rw [satisfiesSingleConstraints_iff] at hnotcon
  push Not at hnotcon
  obtain ⟨i₀, k₀, hk₀⟩ := hnotcon
  rw [quantizedL0Obj_eq, singlePenaltyObj_eq, vecL0_mulVec_eq_binaryL0Formula hw hB,
    binaryL0Formula_eq]
  have hsum := Finset.sum_lt_sum
    (fun (i : Fin M) _ ↦ row_penalty_ge_indicator hK hB hC (le_of_lt hlam) i)
    ⟨i₀, Finset.mem_univ i₀, row_penalty_gt_indicator_of_violation hK hB hC hlam i₀ ⟨k₀, hk₀⟩⟩
  linarith

/-- **Exact unconstrained-to-constrained minimizer equivalence (Eq. (11), $\lambda_c > 1$)**:
a binary pair $(B^*, C^*)$ minimizes $L_p$ over $\{0, 1\}^{M \times K} \times
\{0, 1\}^{M \times (K - 2)}$ if and only if $C^*$ satisfies the auxiliary constraints Eq. (9)
(equivalently $C^* = \text{canonicalAuxC } hK\, B^*$) and $B^*$ minimizes the quantized $\ell_0$
objective $L(B)$ over $\{0, 1\}^{M \times K}$. -/
theorem isMinOn_singlePenaltyObj_iff {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC : ℝ} (hlam : 1 < lamC)
    {BStar : Matrix (Fin M) (Fin K) ℝ} {CStar : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hBStar : IsBinaryMat BStar) (hCStar : IsBinaryMat CStar) :
    IsMinOn (fun p : Matrix (Fin M) (Fin K) ℝ × Matrix (Fin M) (Fin (K - 2)) ℝ ↦
        singlePenaltyObj hK A x w γ₀ lamC p.1 p.2)
      {p | IsBinaryMat p.1 ∧ IsBinaryMat p.2} (BStar, CStar) ↔
      SatisfiesSingleConstraints hK BStar CStar ∧
        IsMinOn (quantizedL0Obj A x w γ₀) {B | IsBinaryMat B} BStar := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin
    have hcon : SatisfiesSingleConstraints hK BStar CStar := by
      by_contra hnot
      have hlt := quantizedL0Obj_lt_singlePenaltyObj_of_not_constraints hK A x hw γ₀ hlam
        hBStar hCStar hnot
      have hle := hmin (BStar, canonicalAuxC hK BStar)
        ⟨hBStar, canonicalAuxC_isBinaryMat hK hBStar⟩
      have heq := singlePenaltyObj_eq_quantizedL0Obj_of_constraints hK A x hw γ₀ lamC
        hBStar (canonicalAuxC_satisfiesSingleConstraints hK BStar)
      linarith
    refine ⟨hcon, fun B hB ↦ ?_⟩
    have hle := hmin (B, canonicalAuxC hK B) ⟨hB, canonicalAuxC_isBinaryMat hK hB⟩
    have heq1 := singlePenaltyObj_eq_quantizedL0Obj_of_constraints hK A x hw γ₀ lamC hBStar hcon
    have heq2 := singlePenaltyObj_eq_quantizedL0Obj_of_constraints hK A x hw γ₀ lamC hB
      (canonicalAuxC_satisfiesSingleConstraints hK B)
    linarith
  · rintro ⟨hcon, hmin⟩ ⟨B, C⟩ ⟨hB, hC⟩
    have heq := singlePenaltyObj_eq_quantizedL0Obj_of_constraints hK A x hw γ₀ lamC hBStar hcon
    have hle1 := hmin B hB
    have hle2 := quantizedL0Obj_le_singlePenaltyObj hK A x hw γ₀ (le_of_lt hlam) hB hC
    linarith

end SinglePenaltyEquivalence

/-! ### 5. Explicit QUBO matrix realization and end-to-end Ising reduction -/

section QuboRealization

/-- Evaluating `quboObj` on a single-entry matrix `Matrix.single p q a` gives $a v_p v_q$. -/
lemma quboObj_single {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) (a : ℝ) (v : ι → ℝ) :
    quboObj (Matrix.single p q a) v = a * v p * v q := by
  rw [quboObj_eq_sum]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp [Matrix.single]
    · intro j _ hne
      simp [Matrix.single, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_univ q) hnot
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.single, Ne.symm hne]
  · intro hnot
    exact absurd (Finset.mem_univ p) hnot

/-- Evaluating `quboObj` on a diagonal single-entry matrix `Matrix.single p p a` at a binary vector
$v \in \{0, 1\}^\iota$ yields the linear term $a v_p$. -/
lemma quboObj_single_diag_of_isBinary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (a : ℝ) {v : ι → ℝ} (hv : IsBinary v) :
    quboObj (Matrix.single p p a) v = a * v p := by
  rw [quboObj_single, mul_assoc, ((isBinary_iff.mp hv) p).mul_self]

/-- Additivity of `quboObj` over finite sums of QUBO matrices. -/
lemma quboObj_sum {α ι : Type*} [Fintype ι] (s : Finset α) (Q : α → Matrix ι ι ℝ) (v : ι → ℝ) :
    quboObj (∑ a ∈ s, Q a) v = ∑ a ∈ s, quboObj (Q a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quboObj_eq_sum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, quboObj_add, ih, Finset.sum_insert ha]

/-- QUBO matrix encoding the product of two single-variable affine forms
$(\alpha_1 + \beta_1 v_p)(\alpha_2 + \beta_2 v_q)$ on binary $v \in \{0, 1\}^\iota$ (up to the
constant $\alpha_1 \alpha_2$). -/
def quboProdAffineMat {ι : Type*} [DecidableEq ι]
    (p q : ι) (α₁ β₁ α₂ β₂ : ℝ) : Matrix ι ι ℝ :=
  Matrix.single q q (α₁ * β₂) + Matrix.single p p (β₁ * α₂) + Matrix.single p q (β₁ * β₂)

/-- Exact binary evaluation of `quboProdAffineMat`. -/
lemma quboObj_prodAffineMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) (α₁ β₁ α₂ β₂ : ℝ) {v : ι → ℝ} (hv : IsBinary v) :
    quboObj (quboProdAffineMat p q α₁ β₁ α₂ β₂) v + α₁ * α₂ =
      (α₁ + β₁ * v p) * (α₂ + β₂ * v q) := by
  rw [quboProdAffineMat, quboObj_add, quboObj_add,
    quboObj_single_diag_of_isBinary q _ hv,
    quboObj_single_diag_of_isBinary p _ hv,
    quboObj_single]
  ring

/-- QUBO matrix encoding `rosenbergPenalty (α₁ + β₁ * v p) (α₂ + β₂ * v q) (v r)` on binary
$v \in \{0, 1\}^\iota$ (up to the constant `α₁ * α₂`). -/
def quboRosenbergAffineMat {ι : Type*} [DecidableEq ι]
    (p q r : ι) (α₁ β₁ α₂ β₂ : ℝ) : Matrix ι ι ℝ :=
  Matrix.single r r 3 +
    quboProdAffineMat p q α₁ β₁ α₂ β₂ +
    (-2 : ℝ) • quboProdAffineMat p r α₁ β₁ 0 1 +
    (-2 : ℝ) • quboProdAffineMat q r α₂ β₂ 0 1

/-- Exact binary evaluation of `quboRosenbergAffineMat`. -/
lemma quboObj_rosenbergAffineMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q r : ι) (α₁ β₁ α₂ β₂ : ℝ) {v : ι → ℝ} (hv : IsBinary v) :
    quboObj (quboRosenbergAffineMat p q r α₁ β₁ α₂ β₂) v + α₁ * α₂ =
      rosenbergPenalty (α₁ + β₁ * v p) (α₂ + β₂ * v q) (v r) := by
  rw [quboRosenbergAffineMat, quboObj_add, quboObj_add, quboObj_add,
    quboObj_smul, quboObj_smul, quboObj_single_diag_of_isBinary r 3 hv]
  have h1 := quboObj_prodAffineMat p q α₁ β₁ α₂ β₂ hv
  have h2 := quboObj_prodAffineMat p r α₁ β₁ 0 1 hv
  have h3 := quboObj_prodAffineMat q r α₂ β₂ 0 1 hv
  rw [rosenbergPenalty_eq]
  linarith

/-- Binary-variable index type for single-observation QUBO Eq. (11):
$B \in \{0, 1\}^{M \times K}$ and $C \in \{0, 1\}^{M \times (K - 2)}$. -/
abbrev SingleIdx (M K : ℕ) : Type := (Fin M × Fin K) ⊕ (Fin M × Fin (K - 2))

/-- Pack $(B, C)$ into a single vector on `SingleIdx M K`. -/
def packSingle {M K : ℕ} (B : Matrix (Fin M) (Fin K) ℝ) (C : Matrix (Fin M) (Fin (K - 2)) ℝ) :
    SingleIdx M K → ℝ :=
  Sum.elim (fun p ↦ B p.1 p.2) (fun p ↦ C p.1 p.2)

/-- Unpack a vector on `SingleIdx M K` into $(B, C)$. -/
def unpackSingle {M K : ℕ} (v : SingleIdx M K → ℝ) :
    Matrix (Fin M) (Fin K) ℝ × Matrix (Fin M) (Fin (K - 2)) ℝ :=
  (Matrix.of fun i k ↦ v (Sum.inl (i, k)), Matrix.of fun i k ↦ v (Sum.inr (i, k)))

/-- `packSingle` maps binary $(B, C)$ to a binary vector. -/
lemma isBinary_packSingle {M K : ℕ} {B : Matrix (Fin M) (Fin K) ℝ}
    {C : Matrix (Fin M) (Fin (K - 2)) ℝ} (hB : IsBinaryMat B) (hC : IsBinaryMat C) :
    IsBinary (packSingle B C) := by
  rw [isBinary_iff]
  rintro (⟨i, k⟩ | ⟨i, k⟩)
  · exact (isBinaryMat_iff.mp hB) i k
  · exact (isBinaryMat_iff.mp hC) i k

/-- `unpackSingle` maps a binary vector to binary $(B, C)$. -/
lemma isBinaryMat_unpackSingle {M K : ℕ} {v : SingleIdx M K → ℝ} (hv : IsBinary v) :
    IsBinaryMat (unpackSingle v).1 ∧ IsBinaryMat (unpackSingle v).2 :=
  ⟨isBinaryMat_iff.mpr fun i k ↦ (isBinary_iff.mp hv) (Sum.inl (i, k)),
   isBinaryMat_iff.mpr fun i k ↦ (isBinary_iff.mp hv) (Sum.inr (i, k))⟩

/-- `packSingle` and `unpackSingle` are mutually inverse. -/
@[simp] lemma packSingle_unpackSingle {M K : ℕ} (v : SingleIdx M K → ℝ) :
    packSingle (unpackSingle v).1 (unpackSingle v).2 = v := by
  ext (⟨i, k⟩ | ⟨i, k⟩) <;> rfl

/-- `unpackSingle` is left-inverse to `packSingle`. -/
@[simp] lemma unpackSingle_packSingle {M K : ℕ} (B : Matrix (Fin M) (Fin K) ℝ)
    (C : Matrix (Fin M) (Fin (K - 2)) ℝ) :
    unpackSingle (packSingle B C) = (B, C) := by
  ext i k <;> rfl

private lemma rclike_norm_sq_eq_re_star_mul {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ^ 2 = RCLike.re (star z * z) := by
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma rclike_re_mul_ofReal {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) (r : ℝ) :
    RCLike.re (z * (r : 𝕜)) = RCLike.re z * r := by
  rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]

/-- Quadratic expansion of `vecL2Sq (x - A *ᵥ (B *ᵥ w))` over `[RCLike 𝕜]` in terms of the real
entries of $B$. -/
lemma vecL2Sq_sub_mulVec_ofReal {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (w : Fin K → ℝ)
    (B : Matrix (Fin M) (Fin K) ℝ) :
    vecL2Sq (x - A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜))) =
      vecL2Sq x +
        ∑ i : Fin M, ∑ k : Fin K,
          (-2 * w k * ∑ r : Fin N, RCLike.re (star (x r) * A r i)) * B i k +
        ∑ i : Fin M, ∑ k : Fin K, ∑ j : Fin M, ∑ l : Fin K,
          (w k * w l * ∑ r : Fin N, RCLike.re (star (A r i) * A r j)) * B i k * B j l := by
  rw [vecL2Sq_eq_sum, vecL2Sq_eq_sum]
  have hcoord : ∀ r : Fin N,
      ‖(x - A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜))) r‖ ^ 2 =
        ‖x r‖ ^ 2 +
          ∑ i : Fin M, ∑ k : Fin K, (-2 * w k * RCLike.re (star (x r) * A r i)) * B i k +
          ∑ i : Fin M, ∑ k : Fin K, ∑ j : Fin M, ∑ l : Fin K,
            (w k * w l * RCLike.re (star (A r i) * A r j)) * B i k * B j l := by
    intro r
    let y : 𝕜 := A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜)) r
    have hnorm : ‖x r - y‖ ^ 2 = ‖x r‖ ^ 2 - 2 * RCLike.re (star (x r) * y) + ‖y‖ ^ 2 := by
      have h4 : RCLike.re (star y * x r) = RCLike.re (star (x r) * y) := by
        have hconj : starRingEnd 𝕜 (star (x r) * y) = star y * x r := by
          rw [← RCLike.star_def, star_mul, star_star]
        rw [← hconj, RCLike.conj_re]
      rw [rclike_norm_sq_eq_re_star_mul, rclike_norm_sq_eq_re_star_mul,
        rclike_norm_sq_eq_re_star_mul, star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub,
        map_sub, h4]
      ring
    have hy : y = ∑ i : Fin M, ∑ k : Fin K, A r i * ((B i k * w k : ℝ) : 𝕜) := by
      simp only [y, Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum]
    have hcross : -2 * RCLike.re (star (x r) * y) =
        ∑ i : Fin M, ∑ k : Fin K, (-2 * w k * RCLike.re (star (x r) * A r i)) * B i k := by
      rw [hy, Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hre : RCLike.re (star (x r) * (A r i * ((B i k * w k : ℝ) : 𝕜))) =
          RCLike.re (star (x r) * A r i) * (B i k * w k) := by
        rw [← mul_assoc, rclike_re_mul_ofReal]
      rw [hre]
      ring
    have hsq : ‖y‖ ^ 2 =
        ∑ i : Fin M, ∑ k : Fin K, ∑ j : Fin M, ∑ l : Fin K,
          (w k * w l * RCLike.re (star (A r i) * A r j)) * B i k * B j l := by
      rw [rclike_norm_sq_eq_re_star_mul, hy, star_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hre : RCLike.re (star (A r i * ((B i k * w k : ℝ) : 𝕜)) *
          (A r j * ((B j l * w l : ℝ) : 𝕜))) =
          RCLike.re (star (A r i) * A r j) * ((B i k * w k) * (B j l * w l)) := by
        have hsr : star ((B i k * w k : ℝ) : 𝕜) = ((B i k * w k : ℝ) : 𝕜) := by
          rw [RCLike.star_def, RCLike.conj_ofReal]
        rw [star_mul, hsr]
        have hcomm : ((B i k * w k : ℝ) : 𝕜) * star (A r i) *
            (A r j * ((B j l * w l : ℝ) : 𝕜)) =
            (star (A r i) * A r j) * (((B i k * w k) * (B j l * w l) : ℝ) : 𝕜) := by
          push_cast
          ring
        rw [hcomm, rclike_re_mul_ofReal]
      rw [hre]
      ring
    have hsub : (x - A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜))) r = x r - y := rfl
    rw [hsub, hnorm]
    linarith
  simp_rw [hcoord, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

private def singleAuxAffine {M K : ℕ} (hK : 2 ≤ K) (i : Fin M) (k : Fin (K - 1)) :
    SingleIdx M K × ℝ × ℝ :=
  if hk : k.1 = 0 then (Sum.inl (i, ⟨0, by omega⟩), 1, -1)
  else (Sum.inr (i, ⟨k.1 - 1, by omega⟩), 0, 1)

private lemma singleAuxAffine_eval {M K : ℕ} (hK : 2 ≤ K)
    (B : Matrix (Fin M) (Fin K) ℝ) (C : Matrix (Fin M) (Fin (K - 2)) ℝ)
    (i : Fin M) (k : Fin (K - 1)) :
    let a := singleAuxAffine hK i k
    a.2.1 + a.2.2 * packSingle B C a.1 = singleAuxVal hK B C i k := by
  dsimp only [singleAuxAffine]
  split_ifs with hk
  · rw [singleAuxVal_of_eq_zero hK B C i hk]
    simp [packSingle]
    ring
  · rw [singleAuxVal_of_ne_zero hK B C i hk]
    simp [packSingle]

/-- Explicit real QUBO matrix $Q \in \mathbb{R}^{I \times I}$ ($I = \text{SingleIdx } M\, K$)
realizing the single-observation penalized objective $L_p(B, C)$ of Eq. (11) (Section II.B,
line 129). -/
noncomputable def singleQuboMatrix {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (w : Fin K → ℝ) (γ₀ lamC : ℝ) :
    Matrix (SingleIdx M K) (SingleIdx M K) ℝ :=
  let qData : Matrix (SingleIdx M K) (SingleIdx M K) ℝ :=
    (1 / (2 * γ₀)) •
      ((∑ i : Fin M, ∑ k : Fin K,
          Matrix.single (Sum.inl (i, k)) (Sum.inl (i, k))
            (-2 * w k * ∑ r : Fin N, RCLike.re (star (x r) * A r i))) +
        ∑ i : Fin M, ∑ k : Fin K, ∑ j : Fin M, ∑ l : Fin K,
          Matrix.single (Sum.inl (i, k)) (Sum.inl (j, l))
            (w k * w l * ∑ r : Fin N, RCLike.re (star (A r i) * A r j)))
  let qPen : Matrix (SingleIdx M K) (SingleIdx M K) ℝ :=
    ∑ i : Fin M,
      let tailA := singleAuxAffine hK i ⟨K - 2, by omega⟩
      (-1 : ℝ) • quboProdAffineMat tailA.1 (Sum.inl (i, ⟨K - 1, by omega⟩))
          tailA.2.1 tailA.2.2 1 (-1) +
        ∑ k : Fin (K - 2),
          let prevA := singleAuxAffine hK i ⟨k.1, by omega⟩
          lamC • quboRosenbergAffineMat (Sum.inl (i, ⟨k.1 + 1, by omega⟩)) prevA.1
            (Sum.inr (i, k)) 1 (-1) prevA.2.1 prevA.2.2
  qData + qPen

/-- Constant offset accompanying `singleQuboMatrix` in the QUBO realization of Eq. (11). -/
noncomputable def singleQuboConst {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (x : Fin N → 𝕜) (γ₀ lamC : ℝ) : ℝ :=
  (1 / (2 * γ₀)) * vecL2Sq x +
    ∑ i : Fin M,
      let tailA := singleAuxAffine hK i ⟨K - 2, by omega⟩
      (1 - tailA.2.1 * 1) +
        ∑ k : Fin (K - 2),
          let prevA := singleAuxAffine hK i ⟨k.1, by omega⟩
          lamC * (1 * prevA.2.1)

/-- **Explicit QUBO realization of Eq. (11) (Section II.B, line 129)**: for every binary pair
$(B, C)$, $L_p(B, C) = v^T Q v + c_0$ with $v = \text{packSingle } B\, C$,
$Q = \text{singleQuboMatrix}$, and $c_0 = \text{singleQuboConst}$. -/
theorem singlePenaltyObj_eq_quboObj_add_const {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (w : Fin K → ℝ) (γ₀ lamC : ℝ)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hB : IsBinaryMat B) (hC : IsBinaryMat C) :
    singlePenaltyObj hK A x w γ₀ lamC B C =
      quboObj (singleQuboMatrix hK A x w γ₀ lamC) (packSingle B C) +
        singleQuboConst (N := N) (M := M) hK x γ₀ lamC := by
  have hv : IsBinary (packSingle B C) := isBinary_packSingle hB hC
  rw [singlePenaltyObj_eq, singleQuboMatrix, singleQuboConst, quboObj_add, quboObj_smul,
    quboObj_add]
  have hData :
      (1 / (2 * γ₀)) * vecL2Sq (x - A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜))) =
      (1 / (2 * γ₀)) *
        (quboObj (∑ i : Fin M, ∑ k : Fin K,
            Matrix.single (Sum.inl (i, k)) (Sum.inl (i, k))
              (-2 * w k * ∑ r : Fin N, RCLike.re (star (x r) * A r i))) (packSingle B C) +
          quboObj (∑ i : Fin M, ∑ k : Fin K, ∑ j : Fin M, ∑ l : Fin K,
            Matrix.single (Sum.inl (i, k)) (Sum.inl (j, l))
              (w k * w l * ∑ r : Fin N, RCLike.re (star (A r i) * A r j))) (packSingle B C)) +
        (1 / (2 * γ₀)) * vecL2Sq x := by
    rw [vecL2Sq_sub_mulVec_ofReal]
    simp_rw [quboObj_sum, quboObj_single_diag_of_isBinary _ _ hv, quboObj_single]
    simp only [packSingle, Sum.elim_inl]
    ring
  have hPen :
      ∑ i : Fin M,
        (1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ * (1 - B i ⟨K - 1, by omega⟩) +
          ∑ k : Fin (K - 2),
            lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
              (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k)) =
      quboObj (∑ i : Fin M,
        ((-1 : ℝ) • quboProdAffineMat (singleAuxAffine hK i ⟨K - 2, by omega⟩).1
              (Sum.inl (i, ⟨K - 1, by omega⟩))
              (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.1
              (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.2 1 (-1) +
          ∑ k : Fin (K - 2),
            lamC • quboRosenbergAffineMat (Sum.inl (i, ⟨k.1 + 1, by omega⟩))
              (singleAuxAffine hK i ⟨k.1, by omega⟩).1 (Sum.inr (i, k)) 1 (-1)
              (singleAuxAffine hK i ⟨k.1, by omega⟩).2.1
              (singleAuxAffine hK i ⟨k.1, by omega⟩).2.2)) (packSingle B C) +
      ∑ i : Fin M,
        ((1 - (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.1 * 1) +
          ∑ k : Fin (K - 2), lamC * (1 * (singleAuxAffine hK i ⟨k.1, by omega⟩).2.1)) := by
    rw [quboObj_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quboObj_add, quboObj_smul, quboObj_sum]
    have htail_ev := singleAuxAffine_eval hK B C i ⟨K - 2, by omega⟩
    have htail_q := quboObj_prodAffineMat (singleAuxAffine hK i ⟨K - 2, by omega⟩).1
      (Sum.inl (i, ⟨K - 1, by omega⟩))
      (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.1
      (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.2 1 (-1) hv
    have htail_eq :
        1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ * (1 - B i ⟨K - 1, by omega⟩) =
        (-1 : ℝ) * quboObj (quboProdAffineMat (singleAuxAffine hK i ⟨K - 2, by omega⟩).1
          (Sum.inl (i, ⟨K - 1, by omega⟩))
          (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.1
          (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.2 1 (-1)) (packSingle B C) +
        (1 - (singleAuxAffine hK i ⟨K - 2, by omega⟩).2.1 * 1) := by
      have hB1 : 1 + -1 * packSingle B C (Sum.inl (i, ⟨K - 1, by omega⟩)) =
          1 - B i ⟨K - 1, by omega⟩ := by simp [packSingle]; ring
      rw [← htail_ev, ← hB1, ← htail_q]
      ring
    have hsum_eq :
        ∑ k : Fin (K - 2),
          lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
            (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k) =
        (∑ k : Fin (K - 2), quboObj (lamC • quboRosenbergAffineMat
          (Sum.inl (i, ⟨k.1 + 1, by omega⟩))
          (singleAuxAffine hK i ⟨k.1, by omega⟩).1 (Sum.inr (i, k)) 1 (-1)
          (singleAuxAffine hK i ⟨k.1, by omega⟩).2.1
          (singleAuxAffine hK i ⟨k.1, by omega⟩).2.2) (packSingle B C)) +
        ∑ k : Fin (K - 2), lamC * (1 * (singleAuxAffine hK i ⟨k.1, by omega⟩).2.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [quboObj_smul]
      have hprev_ev := singleAuxAffine_eval hK B C i ⟨k.1, by omega⟩
      have hros_q := quboObj_rosenbergAffineMat (Sum.inl (i, ⟨k.1 + 1, by omega⟩))
        (singleAuxAffine hK i ⟨k.1, by omega⟩).1 (Sum.inr (i, k)) 1 (-1)
        (singleAuxAffine hK i ⟨k.1, by omega⟩).2.1
        (singleAuxAffine hK i ⟨k.1, by omega⟩).2.2 hv
      have hB1 : 1 + -1 * packSingle B C (Sum.inl (i, ⟨k.1 + 1, by omega⟩)) =
          1 - B i ⟨k.1 + 1, by omega⟩ := by simp [packSingle]; ring
      have hC1 : packSingle B C (Sum.inr (i, k)) = C i k := rfl
      rw [← hprev_ev, ← hB1, ← hC1, ← hros_q]
      ring
    linarith
  linarith

/-- **End-to-end equivalence from quantized $\ell_0$ regression (Eq. (6)) to the Ising Hamiltonian
(Eq. (3))**: for $\lambda_c > 1$, `HasUniqueZeroRep w`, and any index bijection
`e : SingleIdx M K ≃ Fin n`, a binary pair $(B^*, C^*)$ minimizes the Ising Hamiltonian associated
to `singleQuboMatrix` (at $s^* = \text{spinOfBit}(\text{packSingle } B^*\, C^* \circ e^{-1})$) iff
$C^* = \text{canonicalAuxC } hK\, B^*$ and $B^*$ minimizes `quantizedL0Obj`. -/
theorem isMinOn_quantizedL0Obj_iff_ising {N M K n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (e : SingleIdx M K ≃ Fin n)
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC : ℝ} (hlam : 1 < lamC)
    {BStar : Matrix (Fin M) (Fin K) ℝ} {CStar : Matrix (Fin M) (Fin (K - 2)) ℝ}
    (hBStar : IsBinaryMat BStar) (hCStar : IsBinaryMat CStar) :
    IsMinOn
      (isingObj (isingCouplingOfQubo (Matrix.reindex e e (singleQuboMatrix hK A x w γ₀ lamC)))
        (isingFieldOfQubo (Matrix.reindex e e (singleQuboMatrix hK A x w γ₀ lamC))))
      {s | IsSpin s} (spinOfBit (packSingle BStar CStar ∘ e.symm)) ↔
      SatisfiesSingleConstraints hK BStar CStar ∧
        IsMinOn (quantizedL0Obj A x w γ₀) {B | IsBinaryMat B} BStar := by
  have hvStar : IsBinary (packSingle BStar CStar) := isBinary_packSingle hBStar hCStar
  rw [← isMinOn_quboObj_iff_isMinOn_isingObj_equiv e (singleQuboMatrix hK A x w γ₀ lamC) hvStar,
    ← isMinOn_singlePenaltyObj_iff hK A x hw γ₀ hlam hBStar hCStar, isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin ⟨B, C⟩ ⟨hB, hC⟩
    have hle := hmin (packSingle B C) (isBinary_packSingle hB hC)
    have h1 := singlePenaltyObj_eq_quboObj_add_const hK A x w γ₀ lamC hBStar hCStar
    have h2 := singlePenaltyObj_eq_quboObj_add_const hK A x w γ₀ lamC hB hC
    linarith
  · intro hmin v hv
    have hBC := isBinaryMat_unpackSingle hv
    have hle := hmin (unpackSingle v) hBC
    have h1 := singlePenaltyObj_eq_quboObj_add_const hK A x w γ₀ lamC hBStar hCStar
    have h2 := singlePenaltyObj_eq_quboObj_add_const hK A x w γ₀ lamC hBC.1 hBC.2
    rw [packSingle_unpackSingle] at h2
    linarith

end QuboRealization

/-! ### 6. Non-degenerate $M = 2, N = 2, K = 4, \lambda_c = 3/2$ witness -/

section Witness

/-- Non-degenerate joint witness matching the paper's $K = 4, \lambda_c = 1.5$ setting on $M = 2$
variables and $N = 2$ observations: verifies `HasUniqueZeroRep`, Eq. (7), Eq. (9), exact penalty
agreement Eq. (11), QUBO identity, and global minimality of a genuinely sparse $1$-nonzero
reconstruction. -/
theorem singleObservation_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ)
      (BStar : Matrix (Fin 2) (Fin 4) ℝ) (CStar : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧
      HasUniqueZeroRep (unsignedWeights 4) ∧
      IsBinaryMat BStar ∧ IsBinaryMat CStar ∧
      vecL0 (BStar.mulVec (unsignedWeights 4)) = 1 ∧
      SatisfiesSingleConstraints (by omega : 2 ≤ 4) BStar CStar ∧
      singlePenaltyObj (by omega : 2 ≤ 4) A x (unsignedWeights 4) (1 / 100) (3 / 2) BStar CStar =
        quboObj (singleQuboMatrix (by omega : 2 ≤ 4) A x (unsignedWeights 4) (1 / 100) (3 / 2))
          (packSingle BStar CStar) +
          singleQuboConst (N := 2) (M := 2) (by omega : 2 ≤ 4) x (1 / 100) (3 / 2) ∧
      IsMinOn (quantizedL0Obj A x (unsignedWeights 4) (1 / 100)) {B | IsBinaryMat B} BStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then (2 : ℝ)⁻¹ else 0
  let BStar : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun i k ↦ if i = 0 ∧ k.1 = 0 then 1 else 0
  let CStar := canonicalAuxC (by omega : 2 ≤ 4) BStar
  have hAne : A ≠ 0 := one_ne_zero
  have hBStar : IsBinaryMat BStar := isBinaryMat_iff.mpr fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [BStar]
  have hCStar : IsBinaryMat CStar := canonicalAuxC_isBinaryMat (by omega) hBStar
  have hcon : SatisfiesSingleConstraints (by omega : 2 ≤ 4) BStar CStar :=
    canonicalAuxC_satisfiesSingleConstraints (by omega) BStar
  have hmvStar : BStar.mulVec (unsignedWeights 4) = x := by
    ext i
    fin_cases i <;>
      simp [BStar, x, Matrix.mulVec, dotProduct, unsignedWeights_apply]
  have hl0Star : vecL0 (BStar.mulVec (unsignedWeights 4)) = 1 := by
    have h1 : (vecL0 (BStar.mulVec (unsignedWeights 4)) : ℝ) = 1 := by
      rw [vecL0_mulVec_eq_binaryL0Formula_unsigned hBStar, binaryL0Formula_eq]
      simp [BStar, Fin.prod_univ_four]
    exact_mod_cast h1
  have hmin : IsMinOn (quantizedL0Obj A x (unsignedWeights 4) (1 / 100))
      {B | IsBinaryMat B} BStar := by
    rw [isMinOn_iff]
    intro B _
    have hvalStar : quantizedL0Obj A x (unsignedWeights 4) (1 / 100) BStar = 1 := by
      rw [quantizedL0Obj_eq]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [hmvStar]
      have hres : x - A.mulVec x = 0 := by simp [A]
      rw [hres, vecL2Sq_eq_sum, ← hmvStar, hl0Star]
      simp
    rw [hvalStar, quantizedL0Obj_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    by_cases h0 : vecL0 (B.mulVec (unsignedWeights 4)) = 0
    · have hBz : B.mulVec (unsignedWeights 4) = 0 := vecL0_eq_zero_iff.mp h0
      rw [hBz, Matrix.mulVec_zero, sub_zero, vecL2Sq_eq_sum]
      simp [x]
      norm_num
    · have h1 : (1 : ℝ) ≤ (vecL0 (B.mulVec (unsignedWeights 4)) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hnn : 0 ≤ (1 / (2 * (1 / 100 : ℝ))) *
          vecL2Sq (x - A.mulVec (B.mulVec (unsignedWeights 4))) :=
        mul_nonneg (by norm_num) (vecL2Sq_nonneg _)
      linarith
  exact ⟨A, x, BStar, CStar, hAne, unsignedWeights_hasUniqueZeroRep 4, hBStar, hCStar, hl0Star,
    hcon, singlePenaltyObj_eq_quboObj_add_const (by omega) A x (unsignedWeights 4) (1 / 100)
      (3 / 2) hBStar hCStar, hmin⟩

end Witness

end Papers.arxiv_2202_00452
