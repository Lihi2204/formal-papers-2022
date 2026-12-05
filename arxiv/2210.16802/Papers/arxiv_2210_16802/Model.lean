module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.MarkovProcess.MarkovChainRule
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2210_16802.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Nominal and Augmented State-Space Models and Non-Degeneracy

This module formalizes Section 2 and Lemma 3 of
Shenglun Yi and Mattia Zorzi, *Robust fixed-lag smoothing under model perturbations*
(`arXiv:2210.16802v1`), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`EuclideanSpace`, `Matrix`, `Matrix.PosDef`, `ProbabilityTheory.multivariateGaussian`,
`ProbabilityTheory.Kernel`, and `InformationTheory.klDiv`) together with the shared carriers from
`Papers.arxiv_2210_16802.Defs`, the single-step Kalman filter operators from
`PaperLib.Probability.Filtering.KalmanRecursion`, and the finite-horizon chain rule from
`PaperLib.Probability.MarkovProcess.MarkovChainRule`.

## Main declarations

* `Papers.arxiv_2210_16802.blockOf`, `Papers.arxiv_2210_16802.ofBlocks`,
  `Papers.arxiv_2210_16802.blockVec`: block-indexed coordinate operations for the lag-$L$
  augmented state $\xi_t \in \mathbb{R}^{(L+1)n}$.
* `Papers.arxiv_2210_16802.augA`, `augB`, `augC`, `augD`, `augH`: augmented state-space
  matrices $\tilde A, \tilde B, \tilde C, \tilde D, \tilde H$.
* `Papers.arxiv_2210_16802.transMean`, `transCov`, `nominalTransitionKernel`,
  `nominalStepKernel`, `rank_transCov`, `support_nominalTransitionKernel`: degenerate nominal
  transition density $\phi_t(z_t \mid \xi_t)$ of rank $n + m$ supported on the affine subspace
  $\mathcal{A}_t$.
* `Papers.arxiv_2210_16802.horizonMarginal`, `Papers.arxiv_2210_16802.fullHorizonMeasure`,
  `Papers.arxiv_2210_16802.map_last_fullHorizonMeasure`,
  `Papers.arxiv_2210_16802.klDiv_fullHorizonMeasure_eq_sum`,
  `Papers.arxiv_2210_16802.klDiv_nominalFullHorizon_eq_sum`:
  finite-horizon joint distribution and additive KL-divergence decomposition over $[0, N]$
  specialized to `nominalStepKernel`.
* `Papers.arxiv_2210_16802.jointMean`, `jointCov`, `nominalGain`, `nominalRiccatiCov`,
  `snd_compProd_nominalTransitionKernel`: marginal Gaussian law $\bar f_t(z_t \mid Y_{t-1})$.
* `Papers.arxiv_2210_16802.nominalRiccatiCov_eq_woodbury`,
  `Papers.arxiv_2210_16802.posDef_nominalRiccatiCov`,
  `Papers.arxiv_2210_16802.posDef_jointCov`: Lemma 3, establishing positive definiteness of
  $\tilde P_{t+1}$ and $K_{z_t \mid Y_{t-1}}$, together with the block UDL factorization and
  Joseph form of $\tilde P_{t+1}$.

## Source correspondence

* `\label{model}` (`Final-FI-D-21-01970.tex:183-189`): `augA`, `augB`, `augC`, `augD`, `augH`.
* Transition density and support (`Final-FI-D-21-01970.tex:189-200`): `transMean`, `transCov`,
  `nominalTransitionKernel`, `rank_transCov`, `support_nominalTransitionKernel`.
* `\label{f(T)}` and `\label{D}` (`Final-FI-D-21-01970.tex:202-233`):
  `fullHorizonMeasure`, `klDiv_fullHorizonMeasure_eq_sum`, `nominalStepKernel`,
  `klDiv_nominalFullHorizon_eq_sum`.
* `\label{barf}` (`Final-FI-D-21-01970.tex:359-368`): `jointMean`, `jointCov`,
  `snd_compProd_nominalTransitionKernel`.
* `\label{lemma3}` (`Final-FI-D-21-01970.tex:378-405`): `nominalRiccatiCov_eq_woodbury`,
  `posDef_nominalRiccatiCov`, `posDef_jointCov`.
* `\label{K}` and `\label{inverseK}` (`Final-FI-D-21-01970.tex:522-529`):
  `jointCov_eq_udl`, `jointCov_inv_eq_udl`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped MatrixOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2210_16802

private lemma posSemidef_mul_transpose_self {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) : (A * Aᵀ).PosSemidef := by
  classical
  have h1 : (1 : Matrix κ κ ℝ).PosSemidef := Matrix.PosSemidef.one
  simpa [Matrix.mul_one] using h1.mul_mul_conjTranspose_same A

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hHerm : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    ext i j
    cases i <;> cases j
    · simpa using hA.isHermitian.apply _ _
    · simp
    · simp
    · simpa using hD.isHermitian.apply _ _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  set v₁ : ι → ℝ := v ∘ Sum.inl
  set v₂ : κ → ℝ := v ∘ Sum.inr
  have hq : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ v =
      star v₁ ⬝ᵥ A *ᵥ v₁ + star v₂ ⬝ᵥ D *ᵥ v₂ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v₁, v₂,
      Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
  rw [hq]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg v₁) (hD.dotProduct_mulVec_nonneg v₂)

private lemma posDef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hHerm : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    ext i j
    cases i <;> cases j
    · simpa using hA.isHermitian.apply _ _
    · simp
    · simp
    · simpa using hD.isHermitian.apply _ _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  set v₁ : ι → ℝ := v ∘ Sum.inl
  set v₂ : κ → ℝ := v ∘ Sum.inr
  have hq : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ v =
      star v₁ ⬝ᵥ A *ᵥ v₁ + star v₂ ⬝ᵥ D *ᵥ v₂ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v₁, v₂,
      Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
  rw [hq]
  have h1 : 0 ≤ star v₁ ⬝ᵥ A *ᵥ v₁ := hA.posSemidef.dotProduct_mulVec_nonneg v₁
  have h2 : 0 ≤ star v₂ ⬝ᵥ D *ᵥ v₂ := hD.posSemidef.dotProduct_mulVec_nonneg v₂
  by_cases hv1 : v₁ = 0
  · have hv2 : v₂ ≠ 0 := by
      intro h0
      apply hv
      funext x
      cases x with
      | inl i => exact congrFun hv1 i
      | inr j => exact congrFun h0 j
    linarith [hD.dotProduct_mulVec_pos hv2]
  · linarith [hA.dotProduct_mulVec_pos hv1]

/-! ### 2. Block-Indexed Augmented Coordinates and Matrices -/

/-- Extract the `(j, k)` `n × n` block of an augmented matrix. -/
def blockOf {L n : ℕ} (M : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j k : Fin (L + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ M (j, a) (k, b)

/-- Defining equation for `blockOf`. -/
theorem blockOf_def {L n : ℕ} (M : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j k : Fin (L + 1)) : blockOf M j k = fun a b ↦ M (j, a) (k, b) := by rfl

/-- Entrywise evaluation of `blockOf`. -/
@[simp]
theorem blockOf_apply {L n : ℕ} (M : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j k : Fin (L + 1)) (a b : Fin n) : blockOf M j k a b = M (j, a) (k, b) := by rfl

/-- Assemble an augmented matrix from its `(L + 1) × (L + 1)` grid of `n × n` blocks. -/
def ofBlocks {L n : ℕ} (B : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  fun p q ↦ B p.1 q.1 p.2 q.2

/-- Defining equation for `ofBlocks`. -/
theorem ofBlocks_def {L n : ℕ} (B : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    ofBlocks B = fun p q ↦ B p.1 q.1 p.2 q.2 := by rfl

/-- Entrywise evaluation of `ofBlocks`. -/
@[simp]
theorem ofBlocks_apply {L n : ℕ} (B : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ)
    (p q : AugIdx L n) : ofBlocks B p q = B p.1 q.1 p.2 q.2 := by rfl

/-- Extracting a block from `ofBlocks` recovers the block. -/
@[simp]
theorem blockOf_ofBlocks {L n : ℕ} (B : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ)
    (j k : Fin (L + 1)) : blockOf (ofBlocks B) j k = B j k := by rfl

/-- Reassembling the blocks of a matrix recovers the matrix. -/
@[simp]
theorem ofBlocks_blockOf {L n : ℕ} (M : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    ofBlocks (blockOf M) = M := by rfl

/-- Blockwise transpose identity. -/
@[simp]
theorem blockOf_transpose {L n : ℕ} (M : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j k : Fin (L + 1)) : blockOf Mᵀ j k = (blockOf M k j)ᵀ := by rfl

/-- Blockwise addition identity. -/
@[simp]
theorem blockOf_add {L n : ℕ} (M N : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j k : Fin (L + 1)) : blockOf (M + N) j k = blockOf M j k + blockOf N j k := by rfl

/-- Blockwise subtraction identity. -/
@[simp]
theorem blockOf_sub {L n : ℕ} (M N : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j k : Fin (L + 1)) : blockOf (M - N) j k = blockOf M j k - blockOf N j k := by rfl

/-- Blockwise matrix multiplication identity. -/
theorem blockOf_mul {L n : ℕ} (M N : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j k : Fin (L + 1)) :
    blockOf (M * N) j k = ∑ r : Fin (L + 1), blockOf M j r * blockOf N r k := by
  ext a b
  simp only [blockOf_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Extract the `j`-th `ℝ^n` block of an augmented vector. -/
def blockVec {L n : ℕ} (v : AugIdx L n → ℝ) (j : Fin (L + 1)) : Fin n → ℝ :=
  fun a ↦ v (j, a)

/-- Entrywise evaluation of `blockVec`. -/
@[simp]
theorem blockVec_apply {L n : ℕ} (v : AugIdx L n → ℝ) (j : Fin (L + 1)) (a : Fin n) :
    blockVec v j a = v (j, a) := by rfl

/-- Augmented state transition matrix `Ã` of size `(L + 1)n × (L + 1)n`. -/
def augA {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  fun p q ↦
    if p.1.val = 0 then
      if q.1.val = 0 then A p.2 q.2 else 0
    else
      if q.1.val + 1 = p.1.val ∧ p.2 = q.2 then 1 else 0

/-- Augmented process noise matrix `B̃` of size `(L + 1)n × (m + n)`. -/
def augB {n m : ℕ} (L : ℕ) (B : Matrix (Fin n) (Fin (m + n)) ℝ) :
    Matrix (AugIdx L n) (Fin (m + n)) ℝ :=
  fun p r ↦ if p.1.val = 0 then B p.2 r else 0

/-- Augmented observation matrix `C̃` of size `m × (L + 1)n`. -/
def augC {n m : ℕ} (L : ℕ) (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (AugIdx L n) ℝ :=
  fun i q ↦ if q.1.val = 0 then C i q.2 else 0

/-- Augmented measurement noise matrix `D̃ = D` of size `m × (m + n)`. -/
def augD {n m : ℕ} (D : Matrix (Fin m) (Fin (m + n)) ℝ) :
    Matrix (Fin m) (Fin (m + n)) ℝ := D

/-- Lag-`L` extraction matrix `H̃ = [0, ..., 0, I_n]` of size `n × (L + 1)n`. -/
def augH (L n : ℕ) : Matrix (Fin n) (AugIdx L n) ℝ :=
  fun a q ↦ if q.1 = Fin.last L ∧ a = q.2 then 1 else 0

/-- Entrywise evaluation of `augA`. -/
@[simp]
theorem augA_apply {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p q : AugIdx L n) :
    augA L A p q =
      if p.1.val = 0 then (if q.1.val = 0 then A p.2 q.2 else 0)
      else if q.1.val + 1 = p.1.val ∧ p.2 = q.2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `augB`. -/
@[simp]
theorem augB_apply {n m : ℕ} (L : ℕ) (B : Matrix (Fin n) (Fin (m + n)) ℝ)
    (p : AugIdx L n) (r : Fin (m + n)) :
    augB L B p r = if p.1.val = 0 then B p.2 r else 0 := by rfl

/-- Entrywise evaluation of `augC`. -/
@[simp]
theorem augC_apply {n m : ℕ} (L : ℕ) (C : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (q : AugIdx L n) :
    augC L C i q = if q.1.val = 0 then C i q.2 else 0 := by rfl

/-- Defining equation for `augD`. -/
@[simp]
theorem augD_eq {n m : ℕ} (D : Matrix (Fin m) (Fin (m + n)) ℝ) : augD D = D := by rfl

/-- Entrywise evaluation of `augH`. -/
@[simp]
theorem augH_apply (L n : ℕ) (a : Fin n) (q : AugIdx L n) :
    augH L n a q = if q.1 = Fin.last L ∧ a = q.2 then 1 else 0 := by rfl

/-- Top-row block of `augA L A`. -/
@[simp]
theorem blockOf_augA_zero_zero {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    blockOf (augA L A) 0 0 = A := by
  ext a b; simp

/-- Off-diagonal top-row blocks of `augA L A` vanish. -/
@[simp]
theorem blockOf_augA_zero_succ {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin L) :
    blockOf (augA L A) 0 k.succ = 0 := by
  ext a b; simp

/-- Subdiagonal blocks of `augA L A` equal `1` on the shift diagonal and `0` elsewhere. -/
@[simp]
theorem blockOf_augA_succ {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin L) (k : Fin (L + 1)) :
    blockOf (augA L A) j.succ k = if k = j.castSucc then 1 else 0 := by
  ext a b
  by_cases hk : k = j.castSucc
  · subst hk
    simp [Matrix.one_apply]
  · have hval : k.val ≠ j.val := fun h ↦ hk (Fin.ext (by simpa [Fin.val_castSucc] using h))
    simp [hk, hval]

/-- Action of `augA` on block `0` of a vector. -/
@[simp]
theorem blockVec_augA_mulVec_zero {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : AugIdx L n → ℝ) :
    blockVec (augA L A *ᵥ v) 0 = A *ᵥ blockVec v 0 := by
  ext a
  simp only [blockVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · simp
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `augA` on block `j.succ` shifts block `j.castSucc` down. -/
@[simp]
theorem blockVec_augA_mulVec_succ {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : AugIdx L n → ℝ) (j : Fin L) :
    blockVec (augA L A *ᵥ v) j.succ = blockVec v j.castSucc := by
  ext a
  simp only [blockVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j.castSucc]
  · simp [Fin.val_castSucc]
  · intro k _ hk
    have hval : k.val ≠ j.val := fun h ↦ hk (Fin.ext (by simpa [Fin.val_castSucc] using h))
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `augAᵀ` on a vector whose top block vanishes shifts lower blocks up. -/
theorem blockVec_augA_transpose_mulVec_of_zero {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    {v : AugIdx L n → ℝ} (hv0 : blockVec v 0 = 0) (j : Fin L) :
    blockVec ((augA L A)ᵀ *ᵥ v) j.castSucc = blockVec v j.succ := by
  ext b
  simp only [blockVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.transpose_apply]
  rw [Finset.sum_eq_single j.succ]
  · simp [Fin.val_castSucc]
  · intro k _ hk
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      have h0 : ∀ a, v (0, a) = 0 := fun a ↦ congrFun hv0 a
      simp [h0]
    · have hval : j.val + 1 ≠ k.val := fun h ↦
        hk (Fin.ext (by simpa [Fin.val_succ] using h.symm))
      simp [hk0, hval]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `augH` extracts the last block `Fin.last L`. -/
@[simp]
theorem augH_mulVec (L n : ℕ) (v : AugIdx L n → ℝ) :
    augH L n *ᵥ v = blockVec v (Fin.last L) := by
  ext a
  simp only [blockVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, augH_apply]
  rw [Finset.sum_eq_single (Fin.last L)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `augH * augHᵀ = 1`. -/
@[simp]
theorem augH_mul_transpose (L n : ℕ) : augH L n * (augH L n)ᵀ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, augH_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.last L)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `augH * M * augHᵀ` extracts the `(L, L)` block of `M`. -/
@[simp]
theorem augH_mul_mul_transpose {L n : ℕ} (M : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    augH L n * M * (augH L n)ᵀ = blockOf M (Fin.last L) (Fin.last L) := by
  ext a b
  have h1 : (augH L n * M) a (Fin.last L, b) = M (Fin.last L, a) (Fin.last L, b) := by
    simp only [Matrix.mul_apply, augH_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Fin.last L)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, augH_apply, blockOf_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.last L)]
  · simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa [Matrix.mul_apply, augH_apply, Fintype.sum_prod_type] using h1
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `(augH L n)ᵀ * (augH L n)` places `I_n` in block `(L, L)` and `0` elsewhere. -/
@[simp]
theorem blockOf_augH_transpose_mul_augH (L n : ℕ) (j k : Fin (L + 1)) :
    blockOf ((augH L n)ᵀ * augH L n) j k =
      if j = Fin.last L ∧ k = Fin.last L then 1 else 0 := by
  ext a b
  by_cases hj : j = Fin.last L
  · by_cases hk : k = Fin.last L
    · subst hj; subst hk
      simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
    · simp [hj, hk, Matrix.mul_apply]
  · simp [hj, Matrix.mul_apply]

/-- Orthogonality of augmented noise channels: `B̃ D̃ᵀ = 0`. -/
theorem StateSpaceModel.augB_mul_augD_transpose {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    augB L M.B * (augD M.D)ᵀ = 0 := by
  ext p i
  simp only [Matrix.mul_apply, augB_apply, augD_eq, Matrix.transpose_apply, Matrix.zero_apply]
  by_cases hp : p.1.val = 0
  · simp only [hp, ↓reduceIte]
    simpa [Matrix.mul_apply] using congrFun (congrFun M.mul_transpose_eq_zero p.2) i
  · simp [hp]

/-- Transpose of augmented noise orthogonality: `D̃ B̃ᵀ = 0`. -/
theorem StateSpaceModel.augD_mul_augB_transpose {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    augD M.D * (augB L M.B)ᵀ = 0 := by
  have h := congrArg Matrix.transpose (M.augB_mul_augD_transpose L)
  simpa [Matrix.transpose_mul] using h

/-- Quadratic form of `B̃ B̃ᵀ` depends only on the top block `v_0`. -/
theorem dotProduct_augB_mul_transpose_mulVec {n m : ℕ} (L : ℕ)
    (B : Matrix (Fin n) (Fin (m + n)) ℝ) (v : AugIdx L n → ℝ) :
    v ⬝ᵥ (augB L B * (augB L B)ᵀ) *ᵥ v = blockVec v 0 ⬝ᵥ (B * Bᵀ) *ᵥ blockVec v 0 := by
  have h1 : (augB L B)ᵀ *ᵥ v = Bᵀ *ᵥ blockVec v 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, augB_apply, blockVec_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · simp
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc v ⬝ᵥ (augB L B * (augB L B)ᵀ) *ᵥ v
      = v ⬝ᵥ augB L B *ᵥ ((augB L B)ᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = (v ᵥ* augB L B) ⬝ᵥ ((augB L B)ᵀ *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
    _ = ((augB L B)ᵀ *ᵥ v) ⬝ᵥ ((augB L B)ᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
    _ = (Bᵀ *ᵥ blockVec v 0) ⬝ᵥ (Bᵀ *ᵥ blockVec v 0) := by rw [h1]
    _ = (blockVec v 0 ᵥ* B) ⬝ᵥ (Bᵀ *ᵥ blockVec v 0) := by rw [Matrix.mulVec_transpose]
    _ = blockVec v 0 ⬝ᵥ B *ᵥ (Bᵀ *ᵥ blockVec v 0) := by rw [← Matrix.dotProduct_mulVec]
    _ = blockVec v 0 ⬝ᵥ (B * Bᵀ) *ᵥ blockVec v 0 := by rw [← Matrix.mulVec_mulVec]

/-- Block `(0, 0)` of `B̃ B̃ᵀ` is `B Bᵀ`, and all other blocks vanish. -/
@[simp]
theorem blockOf_augB_mul_transpose {n m : ℕ} (L : ℕ) (B : Matrix (Fin n) (Fin (m + n)) ℝ)
    (j k : Fin (L + 1)) :
    blockOf (augB L B * (augB L B)ᵀ) j k = if j = 0 ∧ k = 0 then B * Bᵀ else 0 := by
  ext a b
  by_cases hj : j = 0
  · by_cases hk : k = 0
    · subst hj; subst hk; simp [Matrix.mul_apply]
    · have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hj, hk, hk0, Matrix.mul_apply]
  · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj, hj0, Matrix.mul_apply]

/-- Block `j` of `M * C̃ᵀ` equals `blockOf M j 0 * Cᵀ`. -/
theorem mul_augC_transpose_apply {n m : ℕ} (L : ℕ)
    (M : Matrix (AugIdx L n) (AugIdx L n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin (L + 1)) (a : Fin n) (i : Fin m) :
    (M * (augC L C)ᵀ) (j, a) i = (blockOf M j 0 * Cᵀ) a i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, augC_apply, blockOf_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · simp
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `C̃ * M * C̃ᵀ = C * blockOf M 0 0 * Cᵀ`. -/
@[simp]
theorem augC_mul_mul_transpose {n m : ℕ} (L : ℕ)
    (M : Matrix (AugIdx L n) (AugIdx L n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    augC L C * M * (augC L C)ᵀ = C * blockOf M 0 0 * Cᵀ := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, augC_apply, blockOf_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · simp only [Fin.val_zero, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · simp
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 3. Nominal Transition Kernel, Degenerate Support, and KL Chain Rule -/

/-- Stacked augmented dynamics matrix `[Ã; C̃]` mapping `ξ_t` to `m_{z_t}`. -/
def stackedAC {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    Matrix (JointIdx L n m) (AugIdx L n) ℝ :=
  Matrix.fromRows (augA L M.A) (augC L M.C)

/-- Defining equation for `stackedAC`. -/
theorem stackedAC_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    stackedAC M L = Matrix.fromRows (augA L M.A) (augC L M.C) := by rfl

/-- Stacked augmented noise matrix `[B̃; D̃]` mapping `v_t` to `[B̃ v_t; D̃ v_t]`. -/
def stackedBD {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    Matrix (JointIdx L n m) (Fin (m + n)) ℝ :=
  Matrix.fromRows (augB L M.B) (augD M.D)

/-- Defining equation for `stackedBD`. -/
theorem stackedBD_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    stackedBD M L = Matrix.fromRows (augB L M.B) (augD M.D) := by rfl

/-- Conditional mean `m_{z_t} = [Ã; C̃] ξ_t` of the nominal transition density `φ_t(z_t | ξ_t)`. -/
noncomputable def transMean {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξ : EuclideanSpace ℝ (AugIdx L n)) : EuclideanSpace ℝ (JointIdx L n m) :=
  (stackedAC M L).toEuclideanLin ξ

/-- Defining equation for `transMean`. -/
theorem transMean_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξ : EuclideanSpace ℝ (AugIdx L n)) :
    transMean M L ξ = (stackedAC M L).toEuclideanLin ξ := by rfl

/-- Conditional covariance `K_{z_t} = diag(B̃ B̃ᵀ, D̃ D̃ᵀ)` of `φ_t(z_t | ξ_t)`. -/
def transCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    Matrix (JointIdx L n m) (JointIdx L n m) ℝ :=
  Matrix.fromBlocks (augB L M.B * (augB L M.B)ᵀ) 0 0 (augD M.D * (augD M.D)ᵀ)

/-- Defining equation for `transCov`. -/
theorem transCov_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    transCov M L =
      Matrix.fromBlocks (augB L M.B * (augB L M.B)ᵀ) 0 0 (augD M.D * (augD M.D)ᵀ) := by rfl

/-- Because `B Dᵀ = 0`, `K_{z_t} = [B̃; D̃] [B̃ᵀ, D̃ᵀ]`. -/
theorem transCov_eq_stackedBD_mul_transpose {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    transCov M L = stackedBD M L * (stackedBD M L)ᵀ := by
  ext i j
  cases i <;> cases j
  · simp [transCov, stackedBD, Matrix.mul_apply]
  · simp only [transCov, stackedBD, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    symm
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun (M.augB_mul_augD_transpose L) _) _
  · simp only [transCov, stackedBD, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    symm
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun (M.augD_mul_augB_transpose L) _) _
  · simp [transCov, stackedBD, Matrix.mul_apply]

/-- `K_{z_t}` is positive semidefinite. -/
theorem posSemidef_transCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    (transCov M L).PosSemidef := by
  rw [transCov_eq_stackedBD_mul_transpose]
  exact posSemidef_mul_transpose_self (stackedBD M L)

/-- Rank of `B̃ B̃ᵀ` equals `n`. -/
theorem StateSpaceModel.rank_augB_mul_transpose {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    (augB L M.B * (augB L M.B)ᵀ).rank = n := by
  have hB : (M.B * M.Bᵀ).rank = n := by
    rw [Matrix.rank_of_isUnit _ M.posDef_BBt.isUnit, Fintype.card_fin]
  have hmul : (augB L M.B * (augB L M.B)ᵀ).rank = (M.B * M.Bᵀ).rank := by
    let ι₀ : Matrix (AugIdx L n) (Fin n) ℝ :=
      Matrix.of fun p b ↦ if p.1 = 0 ∧ p.2 = b then 1 else 0
    have hι₀_apply : ∀ p b, ι₀ p b = if p.1 = 0 ∧ p.2 = b then 1 else 0 := fun _ _ ↦ rfl
    have hfac : augB L M.B * (augB L M.B)ᵀ = ι₀ * (M.B * M.Bᵀ) * ι₀ᵀ := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hι₀_apply, augB_apply]
      by_cases hp : p.1 = 0
      · by_cases hq : q.1 = 0
        · simp [hp, hq]
        · have hq0 : q.1.val ≠ 0 := fun h ↦ hq (Fin.ext h)
          simp [hq, hq0]
      · have hp0 : p.1.val ≠ 0 := fun h ↦ hp (Fin.ext h)
        simp [hp, hp0]
    have hι : ι₀ᵀ * ι₀ = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hι₀_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Fin (L + 1))]
      · simp [eq_comm]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle1 : (augB L M.B * (augB L M.B)ᵀ).rank ≤ (M.B * M.Bᵀ).rank := by
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hle2 : (M.B * M.Bᵀ).rank ≤ (augB L M.B * (augB L M.B)ᵀ).rank := by
      have hrec : M.B * M.Bᵀ = ι₀ᵀ * (augB L M.B * (augB L M.B)ᵀ) * ι₀ := by
        rw [hfac, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hι, Matrix.one_mul,
          Matrix.mul_assoc, hι, Matrix.mul_one]
      rw [hrec]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact le_antisymm hle1 hle2
  rw [hmul, hB]

/-- Exact rank of the degenerate nominal transition covariance: `rank(K_{z_t}) = n + m`. -/
theorem rank_transCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    (transCov M L).rank = n + m := by
  rw [transCov_def, Matrix.rank_fromBlocks_zero, M.rank_augB_mul_transpose L]
  have hD : (augD M.D * (augD M.D)ᵀ).rank = m := by
    rw [augD_eq, Matrix.rank_of_isUnit _ M.posDef_DDt.isUnit, Fintype.card_fin]
  rw [hD]

/-- Nominal Markov transition kernel `φ_t(z_t | ξ_t) = N(m_{z_t}(ξ_t), K_{z_t})`. -/
noncomputable def nominalTransitionKernel {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    Kernel (EuclideanSpace ℝ (AugIdx L n)) (EuclideanSpace ℝ (JointIdx L n m)) where
  toFun ξ := multivariateGaussian (transMean M L ξ) (transCov M L)
  measurable' := by
    let f : EuclideanSpace ℝ (AugIdx L n) → EuclideanSpace ℝ (JointIdx L n m) :=
      fun ξ ↦ transMean M L ξ
    have hf : Measurable f :=
      (Matrix.toEuclideanLin (stackedAC M L)).continuous_of_finiteDimensional.measurable
    have hmeas : Measurable
        (fun ξ ↦ (multivariateGaussian 0 (transCov M L)).map (fun w ↦ w + f ξ)) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hmap : ∀ ξ, (multivariateGaussian 0 (transCov M L)).map (fun w ↦ w + f ξ) s =
          ∫⁻ w, s.indicator 1 (w + f ξ) ∂(multivariateGaussian 0 (transCov M L)) := by
        intro ξ
        have hadd : Measurable (fun w : EuclideanSpace ℝ (JointIdx L n m) ↦ w + f ξ) :=
          measurable_id.add_const (f ξ)
        rw [Measure.map_apply hadd hs, ← lintegral_indicator_one (hadd hs)]
        rfl
      simp_rw [hmap]
      have hind : Measurable
          (fun p : EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m) ↦
            s.indicator (1 : EuclideanSpace ℝ (JointIdx L n m) → ℝ≥0∞) (p.2 + f p.1)) :=
        (measurable_const.indicator hs).comp (measurable_snd.add (hf.comp measurable_fst))
      exact Measurable.lintegral_prod_right' hind
    have heq : (fun ξ ↦ multivariateGaussian (transMean M L ξ) (transCov M L)) =
        fun ξ ↦ (multivariateGaussian 0 (transCov M L)).map (fun w ↦ w + f ξ) := by
      ext ξ : 1
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (AugIdx L n ⊕ Fin m)) (posSemidef_transCov M L) 1 (f ξ)
      simpa [f, transMean] using h.symm
    rw [heq]
    exact hmeas

/-- Evaluation of `nominalTransitionKernel`. -/
@[simp]
theorem nominalTransitionKernel_apply {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξ : EuclideanSpace ℝ (AugIdx L n)) :
    nominalTransitionKernel M L ξ =
      multivariateGaussian (transMean M L ξ) (transCov M L) := by rfl

/-- `nominalTransitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelNominalTransitionKernel {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    IsMarkovKernel (nominalTransitionKernel M L) :=
  ⟨fun ξ ↦ by rw [nominalTransitionKernel_apply]; infer_instance⟩

/-- Support of `φ_t(z_t | ξ_t)` is the affine subspace `A_t = {m_{z_t} + v : v ∈ Im(K_{z_t})}`. -/
theorem support_nominalTransitionKernel {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξ : EuclideanSpace ℝ (AugIdx L n)) :
    (nominalTransitionKernel M L ξ).support =
      (AffineSubspace.mk' (transMean M L ξ)
        (LinearMap.range (Matrix.toEuclideanLin (transCov M L))) :
          Set (EuclideanSpace ℝ (JointIdx L n m))) :=
  TauCeti.Probability.support_multivariateGaussian (posSemidef_transCov M L) (transMean M L ξ)

/-! ### 4. Finite-Horizon Joint Law and Additive KL Decomposition (Eq. (3)–(4)) -/

/-- Step-wise marginal state law at time `t` along a sequence of Markov transition kernels. -/
noncomputable abbrev horizonMarginal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure X) (κ : ℕ → Kernel X (X × Y)) : ℕ → Measure X :=
  ProbabilityTheory.horizonMarginal μ₀ κ

/-- Recursive finite-horizon joint distribution (Eq. (`\ref{f(T)}`)) over
`(ξ₀, (z_0, ..., z_N))` generated by an initial state law `μ₀` and Markov transition kernels
`κ_t : X → Measure (X × Y)`. -/
noncomputable abbrev fullHorizonMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure X) (κ : ℕ → Kernel X (X × Y)) :
    (N : ℕ) → Measure (X × (Fin (N + 1) → X × Y)) :=
  ProbabilityTheory.fullHorizonMeasure μ₀ κ

/-- The state at step `N + 1` in `fullHorizonMeasure μ₀ κ N` has law `horizonMarginal μ₀ κ (N + 1)`.
-/
theorem map_last_fullHorizonMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X (X × Y)) [∀ t, IsMarkovKernel (κ t)] (N : ℕ) :
    (fullHorizonMeasure μ₀ κ N).map
      (fun p : X × (Fin (N + 1) → X × Y) ↦ (p.2 (Fin.last N)).1) =
        horizonMarginal μ₀ κ (N + 1) :=
  ProbabilityTheory.map_last_fullHorizonMeasure μ₀ κ N

/-- Additive KL-divergence decomposition (Eq. (`\ref{D}`)) over a finite horizon `[0, N]`:
when nominal and actual Markov models share the initial law `μ₀`,
`D(f̃_{0:N}, f_{0:N}) = ∑_{t=0}^N ∫ D(κ'_t(· | ξ_t) ‖ κ_t(· | ξ_t)) d(f̃_t(ξ_t))`. -/
theorem klDiv_fullHorizonMeasure_eq_sum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ' κ : ℕ → Kernel X (X × Y)) [∀ t, IsMarkovKernel (κ' t)] [∀ t, IsMarkovKernel (κ t)]
    (N : ℕ) :
    klDiv (fullHorizonMeasure μ₀ κ' N) (fullHorizonMeasure μ₀ κ N) =
      ∑ t ∈ Finset.range (N + 1),
        ∫⁻ ξ, klDiv (κ' t ξ) (κ t ξ) ∂(horizonMarginal μ₀ κ' t) :=
  ProbabilityTheory.klDiv_fullHorizonMeasure_eq_sum μ₀ κ' κ N

/-- Nominal one-step Markov kernel `φ_t((ξ_{t+1}, y_t) | ξ_t)` valued in product coordinates
`ℝ^{(L+1)n} × ℝ^m` (Eq. (`\ref{f(T)}`)). -/
noncomputable def nominalStepKernel {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    Kernel (EuclideanSpace ℝ (AugIdx L n))
      (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (Fin m)) :=
  (nominalTransitionKernel M L).map EuclideanSpace.sumEquivProd

/-- `nominalStepKernel` is a Markov kernel. -/
instance instIsMarkovKernelNominalStepKernel {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) :
    IsMarkovKernel (nominalStepKernel M L) :=
  Kernel.IsMarkovKernel.map (nominalTransitionKernel M L)
    EuclideanSpace.sumEquivProd.continuous.measurable

/-- Additive KL-divergence decomposition (Eqs. (`\ref{f(T)}`) and (`\ref{D}`)) comparing a
time-varying perturbed Markov transition sequence `κ'` against the stationary nominal kernel
`nominalStepKernel M L` under a shared initial state law `μ₀`. -/
theorem klDiv_nominalFullHorizon_eq_sum {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μ₀ : Measure (EuclideanSpace ℝ (AugIdx L n))) [IsProbabilityMeasure μ₀]
    (κ' : ℕ → Kernel (EuclideanSpace ℝ (AugIdx L n))
      (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (Fin m)))
    [∀ t, IsMarkovKernel (κ' t)] (N : ℕ) :
    klDiv (fullHorizonMeasure μ₀ κ' N) (fullHorizonMeasure μ₀ (fun _ ↦ nominalStepKernel M L) N) =
      ∑ t ∈ Finset.range (N + 1),
        ∫⁻ ξ, klDiv (κ' t ξ) (nominalStepKernel M L ξ) ∂(horizonMarginal μ₀ κ' t) :=
  ProbabilityTheory.klDiv_fullHorizonMeasure_eq_sum μ₀ κ' (fun _ ↦ nominalStepKernel M L) N

/-! ### 5. Marginal Joint Gaussian, Riccati Operator, and Lemma 3 -/

/-- Marginal mean `m_{z_t | Y_{t-1}} = [Ã; C̃] ξ̂_t` of `f̄_t(z_t | Y_{t-1})`. -/
noncomputable def jointMean {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) : EuclideanSpace ℝ (JointIdx L n m) :=
  (stackedAC M L).toEuclideanLin ξHat

/-- Defining equation for `jointMean`. -/
theorem jointMean_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) :
    jointMean M L ξHat = (stackedAC M L).toEuclideanLin ξHat := by rfl

/-- Upper block of `jointMean`: `m_{ξ_{t+1} | Y_{t-1}} = Ã ξ̂_t`. -/
@[simp]
theorem jointMean_inl {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (p : AugIdx L n) :
    jointMean M L ξHat (Sum.inl p) = (augA L M.A).toEuclideanLin ξHat p := by
  change (stackedAC M L *ᵥ ξHat.ofLp) (Sum.inl p) = (augA L M.A *ᵥ ξHat.ofLp) p
  rfl

/-- Lower block of `jointMean`: `m_{y_t | Y_{t-1}} = C̃ ξ̂_t`. -/
@[simp]
theorem jointMean_inr {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (i : Fin m) :
    jointMean M L ξHat (Sum.inr i) = (augC L M.C).toEuclideanLin ξHat i := by
  change (stackedAC M L *ᵥ ξHat.ofLp) (Sum.inr i) = (augC L M.C *ᵥ ξHat.ofLp) i
  rfl

/-- Marginal covariance `K_{z_t | Y_{t-1}} = [Ã; C̃] Ṽ_t [Ãᵀ, C̃ᵀ] + [B̃; D̃] [B̃ᵀ, D̃ᵀ]`. -/
def jointCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Matrix (JointIdx L n m) (JointIdx L n m) ℝ :=
  stackedAC M L * V * (stackedAC M L)ᵀ + stackedBD M L * (stackedBD M L)ᵀ

/-- Defining equation for `jointCov`. -/
theorem jointCov_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    jointCov M L V =
      stackedAC M L * V * (stackedAC M L)ᵀ + stackedBD M L * (stackedBD M L)ᵀ := by rfl

/-- Block form of `K_{z_t | Y_{t-1}}` using `B̃ D̃ᵀ = 0`. -/
theorem jointCov_eq_fromBlocks {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    jointCov M L V =
      Matrix.fromBlocks
        (augA L M.A * V * (augA L M.A)ᵀ + augB L M.B * (augB L M.B)ᵀ)
        (augA L M.A * V * (augC L M.C)ᵀ)
        (augC L M.C * V * (augA L M.A)ᵀ)
        (augC L M.C * V * (augC L M.C)ᵀ + augD M.D * (augD M.D)ᵀ) := by
  rw [jointCov_def, ← transCov_eq_stackedBD_mul_transpose, transCov_def]
  ext i j
  cases i <;> cases j
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₁, stackedAC, Matrix.fromRows_apply_inl]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, add_zero, stackedAC,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, add_zero, stackedAC,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₂₂, stackedAC, Matrix.fromRows_apply_inr]

/-- Innovation covariance `S_t = C̃ Ṽ_t C̃ᵀ + D̃ D̃ᵀ`. -/
def innovCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ProbabilityTheory.kalmanInnovCov (augC L M.C) (augD M.D * (augD M.D)ᵀ) V

/-- Defining equation for `innovCov`. -/
theorem innovCov_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    innovCov M L V = augC L M.C * V * (augC L M.C)ᵀ + augD M.D * (augD M.D)ᵀ := by rfl

/-- `innovCov` equals the `(2, 2)` block of `jointCov`. -/
@[simp]
theorem jointCov_toBlocks₂₂ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    (jointCov M L V).toBlocks₂₂ = innovCov M L V := by
  rw [jointCov_eq_fromBlocks, Matrix.toBlocks_fromBlocks₂₂, innovCov_def]

/-- `innovCov` equals `C * blockOf V 0 0 * Cᵀ + D * Dᵀ`. -/
theorem innovCov_eq_block {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    innovCov M L V = M.C * blockOf V 0 0 * M.Cᵀ + M.D * M.Dᵀ := by
  rw [innovCov_def, augC_mul_mul_transpose, augD_eq]

/-- Innovation covariance `C̃ Ṽ_t C̃ᵀ + D̃ D̃ᵀ` is positive definite whenever `Ṽ_t` is PSD. -/
theorem posDef_innovCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    (innovCov M L V).PosDef :=
  ProbabilityTheory.posDef_kalmanInnovCov (augC L M.C) hV M.posDef_DDt

/-- Kalman predictor gain `G̃_t = Ã Ṽ_t C̃ᵀ (C̃ Ṽ_t C̃ᵀ + D̃ D̃ᵀ)⁻¹`. -/
noncomputable def nominalGain {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Matrix (AugIdx L n) (Fin m) ℝ :=
  augA L M.A * ProbabilityTheory.kalmanFilterGain (augC L M.C) (augD M.D * (augD M.D)ᵀ) V

/-- Defining equation for `nominalGain`. -/
theorem nominalGain_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    nominalGain M L V = augA L M.A * V * (augC L M.C)ᵀ * (innovCov M L V)⁻¹ := by
  simp only [nominalGain, ProbabilityTheory.kalmanFilterGain_def, innovCov_def, Matrix.mul_assoc]

/-- Nominal Riccati error covariance
`P̃_{t+1} = Ã Ṽ_t Ãᵀ - Ã Ṽ_t C̃ᵀ (C̃ Ṽ_t C̃ᵀ + D̃ D̃ᵀ)⁻¹ C̃ Ṽ_t Ãᵀ + B̃ B̃ᵀ`. -/
noncomputable def nominalRiccatiCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  ProbabilityTheory.kalmanCovarianceStep
    (augA L M.A) (augC L M.C) (augB L M.B * (augB L M.B)ᵀ) (augD M.D * (augD M.D)ᵀ) V

/-- Defining equation for `nominalRiccatiCov`. -/
theorem nominalRiccatiCov_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    nominalRiccatiCov M L V =
      augA L M.A * V * (augA L M.A)ᵀ -
        augA L M.A * V * (augC L M.C)ᵀ * (innovCov M L V)⁻¹ * augC L M.C * V * (augA L M.A)ᵀ +
        augB L M.B * (augB L M.B)ᵀ := by
  rw [nominalRiccatiCov, ProbabilityTheory.kalmanCovarianceStep_def, innovCov_def]
  abel

/-- Gain-form formula for `P̃_{t+1}` (as in Theorem 2 and Algorithm 1 Step 5):
`P̃_{t+1} = Ã Ṽ_t Ãᵀ - G̃_t (C̃ Ṽ_t C̃ᵀ + D̃ D̃ᵀ) G̃_tᵀ + B̃ B̃ᵀ`. -/
theorem nominalRiccatiCov_eq_gain_form {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    nominalRiccatiCov M L V =
      augA L M.A * V * (augA L M.A)ᵀ -
        nominalGain M L V * innovCov M L V * (nominalGain M L V)ᵀ +
        augB L M.B * (augB L M.B)ᵀ := by
  have hDD : (augD M.D * (augD M.D)ᵀ).PosDef := by simpa [augD_eq] using M.posDef_DDt
  rw [nominalRiccatiCov, ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_sub_quad (augC L M.C) hV hDD,
    nominalGain, innovCov]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Joseph form of `P̃_{t+1}`:
`P̃_{t+1} = (Ã - G̃_t C̃) Ṽ_t (Ã - G̃_t C̃)ᵀ + (B̃ - G̃_t D̃) (B̃ - G̃_t D̃)ᵀ`. -/
theorem nominalRiccatiCov_eq_joseph {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    nominalRiccatiCov M L V =
      (augA L M.A - nominalGain M L V * augC L M.C) * V *
          (augA L M.A - nominalGain M L V * augC L M.C)ᵀ +
        (augB L M.B - nominalGain M L V * augD M.D) *
          (augB L M.B - nominalGain M L V * augD M.D)ᵀ := by
  have hDD : (augD M.D * (augD M.D)ᵀ).PosDef := by simpa [augD_eq] using M.posDef_DDt
  rw [nominalRiccatiCov, ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph (augC L M.C) hV hDD, nominalGain]
  have ht1 : augB L M.B * ((augD M.D)ᵀ * ((ProbabilityTheory.kalmanFilterGain
      (augC L M.C) (augD M.D * (augD M.D)ᵀ) V)ᵀ * (augA L M.A)ᵀ)) = 0 := by
    rw [← Matrix.mul_assoc, M.augB_mul_augD_transpose L, Matrix.zero_mul]
  have ht2 : augA L M.A * (ProbabilityTheory.kalmanFilterGain (augC L M.C)
      (augD M.D * (augD M.D)ᵀ) V * (augD M.D * (augB L M.B)ᵀ)) = 0 := by
    rw [M.augD_mul_augB_transpose L, Matrix.mul_zero, Matrix.mul_zero]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.mul_assoc, ht1, ht2, sub_zero]
  abel

/-- Woodbury reformulation of `P̃_{t+1}` (proof of Lemma 3):
`P̃_{t+1} = Ã (Ṽ_t⁻¹ + C̃ᵀ (D̃ D̃ᵀ)⁻¹ C̃)⁻¹ Ãᵀ + B̃ B̃ᵀ`. -/
theorem nominalRiccatiCov_eq_woodbury {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    nominalRiccatiCov M L V =
      augA L M.A * (V⁻¹ + (augC L M.C)ᵀ * (augD M.D * (augD M.D)ᵀ)⁻¹ * augC L M.C)⁻¹ *
          (augA L M.A)ᵀ +
        augB L M.B * (augB L M.B)ᵀ := by
  have hDD : (augD M.D * (augD M.D)ᵀ).PosDef := by simpa [augD_eq] using M.posDef_DDt
  rw [nominalRiccatiCov, ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision (augC L M.C) hV hDD]

/-- **Lemma 3 (Part 1)**: If `Ṽ_t > 0`, then the nominal Riccati error covariance `P̃_{t+1}`
is positive definite. -/
theorem posDef_nominalRiccatiCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    (nominalRiccatiCov M L V).PosDef := by
  rw [nominalRiccatiCov, ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov]
  set Q : Matrix (AugIdx L n) (AugIdx L n) ℝ :=
    ProbabilityTheory.kalmanMeasUpdateCov (augC L M.C) (augD M.D * (augD M.D)ᵀ) V
  have hQ : Q.PosDef :=
    ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef (augC L M.C) hV M.posDef_DDt
  have hP1 : (augA L M.A * Q * (augA L M.A)ᵀ).PosSemidef :=
    hQ.posSemidef.mul_mul_conjTranspose_same (augA L M.A)
  have hP2 : (augB L M.B * (augB L M.B)ᵀ).PosSemidef :=
    posSemidef_mul_transpose_self (augB L M.B)
  have hHerm : (augA L M.A * Q * (augA L M.A)ᵀ + augB L M.B * (augB L M.B)ᵀ).IsHermitian :=
    (hP1.add hP2).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hterm1 : 0 ≤ star v ⬝ᵥ (augA L M.A * Q * (augA L M.A)ᵀ) *ᵥ v :=
    hP1.dotProduct_mulVec_nonneg v
  have hterm2 : 0 ≤ star v ⬝ᵥ (augB L M.B * (augB L M.B)ᵀ) *ᵥ v :=
    hP2.dotProduct_mulVec_nonneg v
  have hsum : star v ⬝ᵥ (augA L M.A * Q * (augA L M.A)ᵀ + augB L M.B * (augB L M.B)ᵀ) *ᵥ v =
      star v ⬝ᵥ (augA L M.A * Q * (augA L M.A)ᵀ) *ᵥ v +
        star v ⬝ᵥ (augB L M.B * (augB L M.B)ᵀ) *ᵥ v := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hsum]
  by_contra hle
  push Not at hle
  have h01 : star v ⬝ᵥ (augA L M.A * Q * (augA L M.A)ᵀ) *ᵥ v = 0 := by linarith
  have h02 : star v ⬝ᵥ (augB L M.B * (augB L M.B)ᵀ) *ᵥ v = 0 := by linarith
  have hv0 : blockVec v 0 = 0 := by
    by_contra hne
    have hpos := M.posDef_BBt.dotProduct_mulVec_pos hne
    have heq := dotProduct_augB_mul_transpose_mulVec L M.B v
    simp only [star_trivial] at h02 hpos
    linarith
  have hAtv : (augA L M.A)ᵀ *ᵥ v = 0 := by
    by_contra hne
    have hpos := hQ.dotProduct_mulVec_pos hne
    have hrew : star v ⬝ᵥ (augA L M.A * Q * (augA L M.A)ᵀ) *ᵥ v =
        star ((augA L M.A)ᵀ *ᵥ v) ⬝ᵥ Q *ᵥ ((augA L M.A)ᵀ *ᵥ v) := by
      calc star v ⬝ᵥ (augA L M.A * Q * (augA L M.A)ᵀ) *ᵥ v
          = v ⬝ᵥ (augA L M.A * (Q * (augA L M.A)ᵀ)) *ᵥ v := by
            rw [star_trivial, Matrix.mul_assoc]
        _ = v ⬝ᵥ augA L M.A *ᵥ (Q *ᵥ ((augA L M.A)ᵀ *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (v ᵥ* augA L M.A) ⬝ᵥ (Q *ᵥ ((augA L M.A)ᵀ *ᵥ v)) := by rw [Matrix.dotProduct_mulVec]
        _ = star ((augA L M.A)ᵀ *ᵥ v) ⬝ᵥ Q *ᵥ ((augA L M.A)ᵀ *ᵥ v) := by
            rw [star_trivial, Matrix.mulVec_transpose]
    linarith
  apply hv
  funext ⟨k, a⟩
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · exact congrFun hv0 a
  · have hj := blockVec_augA_transpose_mulVec_of_zero L M.A hv0 j
    have := congrFun hj a
    rw [hAtv] at this
    simpa [blockVec_apply] using this.symm

/-- Block UDL factorization of `K_{z_t | Y_{t-1}}` (Eq. (\ref{K})). -/
theorem jointCov_eq_udl {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    jointCov M L V =
      Matrix.blockUpperShear (nominalGain M L V) *
        Matrix.fromBlocks (nominalRiccatiCov M L V) 0 0 (innovCov M L V) *
        Matrix.blockLowerShear (nominalGain M L V)ᵀ := by
  have hDD : (augD M.D * (augD M.D)ᵀ).PosDef := by simpa [augD_eq] using M.posDef_DDt
  have hS := ProbabilityTheory.isUnit_kalmanInnovCov (augC L M.C) hV hDD
  have hGS : nominalGain M L V * innovCov M L V = augA L M.A * V * (augC L M.C)ᵀ := by
    rw [nominalGain, innovCov, Matrix.mul_assoc,
      ProbabilityTheory.kalmanFilterGain_mul_kalmanInnovCov (augC L M.C) hS, Matrix.mul_assoc]
  have hSGT : innovCov M L V * (nominalGain M L V)ᵀ = augC L M.C * V * (augA L M.A)ᵀ := by
    rw [nominalGain, innovCov, Matrix.transpose_mul, ← Matrix.mul_assoc,
      ProbabilityTheory.kalmanInnovCov_mul_transpose_kalmanFilterGain (augC L M.C)
        hV.isHermitian.isSymm hDD.isHermitian.isSymm hS]
  rw [Matrix.blockUpperShear_def, Matrix.blockLowerShear_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, jointCov_eq_fromBlocks,
    nominalRiccatiCov_eq_gain_form M L hV]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  congr 1
  · abel
  · exact hGS.symm
  · exact hSGT.symm

/-- **Lemma 3 (Part 2)**: If `Ṽ_t > 0`, then `K_{z_t | Y_{t-1}}` is positive definite, so
`f̄_t(z_t | Y_{t-1})` is a non-degenerate multivariate Gaussian measure. -/
theorem posDef_jointCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    (jointCov M L V).PosDef := by
  rw [jointCov_eq_udl M L hV.posSemidef]
  have hP := posDef_nominalRiccatiCov M L hV
  have hS := posDef_innovCov M L hV.posSemidef
  have hdiag : (Matrix.fromBlocks (nominalRiccatiCov M L V) 0 0 (innovCov M L V)).PosDef :=
    posDef_fromBlocks_zero hP hS
  have hU_inj : Function.Injective (Matrix.blockUpperShear (nominalGain M L V)).vecMul := by
    intro x y hxy
    have hmul := congrArg (· ᵥ* Matrix.blockUpperShear (-nominalGain M L V)) hxy
    simpa only [Matrix.vecMul_vecMul, ← Matrix.blockUpperShear_add, add_neg_cancel,
      Matrix.blockUpperShear_zero, Matrix.vecMul_one] using hmul
  have hconj : Matrix.blockLowerShear (nominalGain M L V)ᵀ =
      (Matrix.blockUpperShear (nominalGain M L V))ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_blockUpperShear]
  rw [hconj]
  exact hdiag.mul_mul_conjTranspose_same hU_inj

/-- Block UDL factorization of `K_{z_t | Y_{t-1}}⁻¹` (Eq. (\ref{inverseK})). -/
theorem jointCov_inv_eq_udl {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    (jointCov M L V)⁻¹ =
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
        Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹ *
        Matrix.blockUpperShear (-nominalGain M L V) := by
  have hP := posDef_nominalRiccatiCov M L hV
  have hS := posDef_innovCov M L hV.posSemidef
  have hP_det : IsUnit (nominalRiccatiCov M L V).det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hS_det : IsUnit (innovCov M L V).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [jointCov_eq_udl M L hV.posSemidef]
  have hL : Matrix.blockLowerShear (nominalGain M L V)ᵀ *
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) = 1 := by
    rw [← Matrix.blockLowerShear_add, add_neg_cancel, Matrix.blockLowerShear_zero]
  have hU : Matrix.blockUpperShear (nominalGain M L V) *
      Matrix.blockUpperShear (-nominalGain M L V) = 1 := by
    rw [← Matrix.blockUpperShear_add, add_neg_cancel, Matrix.blockUpperShear_zero]
  have hD : Matrix.fromBlocks (nominalRiccatiCov M L V) 0 0 (innovCov M L V) *
      Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹ = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ hP_det, Matrix.mul_nonsing_inv _ hS_det]
    exact Matrix.fromBlocks_one
  calc Matrix.blockUpperShear (nominalGain M L V) *
        Matrix.fromBlocks (nominalRiccatiCov M L V) 0 0 (innovCov M L V) *
        Matrix.blockLowerShear (nominalGain M L V)ᵀ *
        (Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
          Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹ *
          Matrix.blockUpperShear (-nominalGain M L V))
      = Matrix.blockUpperShear (nominalGain M L V) *
        Matrix.fromBlocks (nominalRiccatiCov M L V) 0 0 (innovCov M L V) *
        (Matrix.blockLowerShear (nominalGain M L V)ᵀ *
          Matrix.blockLowerShear (-(nominalGain M L V)ᵀ)) *
        Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹ *
        Matrix.blockUpperShear (-nominalGain M L V) := by simp only [Matrix.mul_assoc]
    _ = Matrix.blockUpperShear (nominalGain M L V) *
        (Matrix.fromBlocks (nominalRiccatiCov M L V) 0 0 (innovCov M L V) *
          Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹) *
        Matrix.blockUpperShear (-nominalGain M L V) := by
          rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, hU]

/-- The `z_t`-marginal of the Gaussian prior `N(ξ̂_t, Ṽ_t)` composed with the nominal
transition kernel `φ_t(z_t | ξ_t)` is
`f̄_t(z_t | Y_{t-1}) = N(m_{z_t | Y_{t-1}}, K_{z_t | Y_{t-1}})` (Eq. (\ref{barf})). -/
theorem snd_compProd_nominalTransitionKernel {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    (multivariateGaussian ξHat V ⊗ₘ nominalTransitionKernel M L).snd =
      multivariateGaussian (jointMean M L ξHat) (jointCov M L V) := by
  let μξ := multivariateGaussian ξHat V
  let μv := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (m + n)))
    (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
  let Φ : EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (Fin (m + n)) →
      EuclideanSpace ℝ (JointIdx L n m) :=
    fun p ↦ (stackedAC M L).toEuclideanLin p.1 + (stackedBD M L).toEuclideanLin p.2
  have hAC_meas : Measurable (stackedAC M L).toEuclideanLin :=
    (stackedAC M L).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hBD_meas : Measurable (stackedBD M L).toEuclideanLin :=
    (stackedBD M L).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hΦ_meas : Measurable Φ := (hAC_meas.comp measurable_fst).add (hBD_meas.comp measurable_snd)
  have hstep1 : (μξ ⊗ₘ nominalTransitionKernel M L).snd = (μξ.prod μv).map Φ := by
    ext s hs
    rw [Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs),
      Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs)]
    refine lintegral_congr fun ξ ↦ ?_
    have hk : nominalTransitionKernel M L ξ = μv.map (fun v ↦ Φ (ξ, v)) := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin (m + n)))
        (Matrix.PosSemidef.one (n := Fin (m + n))) (stackedBD M L) (transMean M L ξ)
      have hcomm : (fun v ↦ (stackedBD M L).toEuclideanLin v + transMean M L ξ) =
          fun v ↦ Φ (ξ, v) := by
        funext v
        exact add_comm _ _
      rw [hcomm, map_zero, zero_add, Matrix.mul_one, ← transCov_eq_stackedBD_mul_transpose] at h
      rw [nominalTransitionKernel_apply, ← h]
    have hpre : Prod.mk ξ ⁻¹' (Φ ⁻¹' s) = (fun v ↦ Φ (ξ, v)) ⁻¹' s := rfl
    have hsec : Prod.mk ξ ⁻¹' (Prod.snd ⁻¹' s) = s := rfl
    have hmξ : Measurable (fun v ↦ Φ (ξ, v)) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
    rw [hsec, hk, Measure.map_apply hmξ hs, hpre]
  rw [hstep1]
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := AugIdx L n) (κ := Fin (m + n))
  let Lmat : Matrix (JointIdx L n m) (AugIdx L n ⊕ Fin (m + n)) ℝ :=
    Matrix.fromCols (stackedAC M L) (stackedBD M L)
  let Sjoint : Matrix (AugIdx L n ⊕ Fin (m + n)) (AugIdx L n ⊕ Fin (m + n)) ℝ :=
    Matrix.fromBlocks V 0 0 (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
  let μjoint := multivariateGaussian (e.symm (ξHat, 0)) Sjoint
  have hjoint_psd : Sjoint.PosSemidef :=
    posSemidef_fromBlocks_zero hV Matrix.PosSemidef.one
  have hprod : μξ.prod μv = μjoint.map e := by
    have h1 := TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (e.symm (ξHat, 0)) hjoint_psd
    have hzero : Sjoint.submatrix Sum.inl Sum.inr = 0 := by ext i j; rfl
    have hind : IndepFun (fun x ↦ (e x).1) (fun x ↦ (e x).2) μjoint := h1.mpr hzero
    have hLawProd := (indepFun_iff_map_prod_eq_prod_map_map
      (e.continuous.measurable.fst.aemeasurable)
      (e.continuous.measurable.snd.aemeasurable)).mp hind
    have hfst : μjoint.map (fun x ↦ (e x).1) = μξ := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian (e.symm (ξHat, 0))
        hjoint_psd (Sum.inl : AugIdx L n → AugIdx L n ⊕ Fin (m + n))
      have heq1 : (fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k)) = fun x ↦ (e x).1 := rfl
      have heq2 : WithLp.toLp 2 (fun k ↦ (e.symm (ξHat, 0)) (Sum.inl k)) = ξHat := by
        ext k; simp [e]
      have heq3 : Sjoint.submatrix Sum.inl Sum.inl = V := rfl
      rw [heq1, heq2, heq3] at hm
      exact hm
    have hsnd : μjoint.map (fun x ↦ (e x).2) = μv := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian (e.symm (ξHat, 0))
        hjoint_psd (Sum.inr : Fin (m + n) → AugIdx L n ⊕ Fin (m + n))
      have heq1 : (fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inr k)) = fun x ↦ (e x).2 := rfl
      have heq2 : WithLp.toLp 2 (fun k ↦ (e.symm (ξHat, 0)) (Sum.inr k)) = 0 := by
        ext k; simp [e]
      have heq3 : Sjoint.submatrix Sum.inr Sum.inr = 1 := rfl
      rw [heq1, heq2, heq3] at hm
      exact hm
    rw [hfst, hsnd] at hLawProd
    exact hLawProd.symm
  rw [hprod, Measure.map_map hΦ_meas e.continuous.measurable]
  have hcomp : Φ ∘ e = fun x ↦ Lmat.toEuclideanLin x + 0 := by
    ext x i
    change (stackedAC M L *ᵥ (e x).1.ofLp) i + (stackedBD M L *ᵥ (e x).2.ofLp) i =
      (Lmat *ᵥ x.ofLp) i + 0
    simp only [add_zero, Lmat, Matrix.fromCols_mulVec, Pi.add_apply]
    rfl
  rw [hcomp]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian (e.symm (ξHat, 0)) hjoint_psd
    Lmat 0
  rw [haff]
  congr 1
  · ext i
    change (Lmat *ᵥ (e.symm (ξHat, 0)).ofLp) i + 0 = (stackedAC M L *ᵥ ξHat.ofLp) i
    simp only [add_zero, Lmat, Matrix.fromCols_mulVec, Pi.add_apply]
    have h0 : (e.symm (ξHat, (0 : EuclideanSpace ℝ (Fin (m + n))))).ofLp ∘ Sum.inr = 0 :=
      funext fun _ ↦ rfl
    have h1 : (e.symm (ξHat, (0 : EuclideanSpace ℝ (Fin (m + n))))).ofLp ∘ Sum.inl = ξHat.ofLp :=
      funext fun _ ↦ rfl
    rw [h0, h1, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
  · have hmul : Lmat * Sjoint = Matrix.fromCols (stackedAC M L * V) (stackedBD M L) := by
      ext i j
      cases j with
      | inl p =>
        simp only [Lmat, Sjoint, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      | inr r =>
        simp only [Lmat, Sjoint, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hmul, jointCov_def]
    ext i j
    simp only [Lmat, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.add_apply]

end Papers.arxiv_2210_16802
