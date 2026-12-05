module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xie Xie, Chen He, Feifei Gao, Zhu Han, and Z. Jane Wang, "Joint Precoding for Active Intelligent
Transmitting Surface Empowered Outdoor-to-Indoor Communication in mmWave Cellular Networks",
arXiv:2206.13801 (v1), https://arxiv.org/abs/2206.13801. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2206_13801.ChannelAndSystem

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Block-Amplifying Active-ITS Architecture and Joint Non-Vacuity

Formalizes the block-amplifying active intelligent transmitting surface (active-ITS) architecture
for millimeter-wave downlink communication: circuit power comparison against element-amplifying
active-ITS, block partition carrier and uniform / element-wise specializations, block-structured
amplification vectors and transmissive matrices, the block-partitioned quadratic subproblem
reformulation `\mathcal{P}_5` with closed-form optimal updates, and an intended-domain joint
non-vacuity witness.

## Main declarations

* `elementAmpCircuitPower`, `blockAmpCircuitPower`,
  `blockAmpCircuitPower_le_elementAmpCircuitPower`,
  `blockAmpCircuitPower_lt_elementAmpCircuitPower`,
  `blockAmpCircuitPower_eq_elementAmpCircuitPower`,
  `blockAmpResidualBudget_ge_elementAmpResidualBudget`,
  `blockAmpResidualBudget_gt_elementAmpResidualBudget`: circuit power models `N (P_SW + P_DC)` and
  `N P_SW + R P_DC` and residual amplification budget comparisons (`R ≤ N`, `0 ≤ P_DC`).
* `BlockPartition`, `BlockPartition.blockElements`, `BlockPartition.blockSize`,
  `BlockPartition.sum_blockSize_eq`, `uniformBlockPartition`, `elementWisePartition`: assignment of
  `N` transmissive elements into `R` amplifier blocks, `∑_r N̂_r = N`, uniform (`R * N_B`) and
  element-wise (`R = N`) partitions.
* `blockAmpVector`, `blockTransmissiveMatrix`, `frobeniusNormSq_blockTransmissiveMatrix`:
  block-structured gain vector, Hadamard matrix `Φ = diag(a_{P(n)} exp(i φ_n))`, and Frobenius
  norm identity `‖Φ‖_F^2 = ∑_r a_r^2 N̂_r`.
* `activeItsPhaseObj`, `blockQuadCoeff`, `blockQuadCoeff_nonneg`, `blockLinearCoeff`,
  `blockPowerCoeff`, `blockPowerCoeff_nonneg`, `blockResidualPowerBudget`, `blockConstTerm`,
  `blockObj_eq_quad_subproblem`, `blockPowerConstraint_iff`: exact quadratic decomposition of the
  active-ITS objective and power constraint with respect to block `r` in `\mathcal{P}_5`.
* `optBlockAmp`, `optBlockAmp_global_min`, `optBlockAmpConstrained`,
  `optBlockAmpConstrained_global_min`, `blockSubproblem_elementWise_specialization`: closed-form
  penalized and box-constrained optimal block amplification updates and Remark 2 (`R = N`).
* `intendedDomain_joint_nonvacuity`: concrete non-degenerate multi-user active-ITS witness
  simultaneously satisfying BS and ITS power budgets, positive-definite interference-plus-noise
  and total signal covariances, strictly positive weighted sum-rate, and circuit power savings.

## Source correspondence

Corresponds to `2022June11Arxiv.tex` (`arXiv:2206.13801v1`),
Section IV (`\label{sec3block}`, lines 669--849):
* Circuit power comparison (lines 673--675): `elementAmpCircuitPower`, `blockAmpCircuitPower`,
  `blockAmpCircuitPower_le_elementAmpCircuitPower`,
  `blockAmpResidualBudget_ge_elementAmpResidualBudget`.
* Block partition and Remark 2 (line 700): `BlockPartition`, `uniformBlockPartition`,
  `elementWisePartition`, `blockSubproblem_elementWise_specialization`.
* Block gain vector, transmissive matrix, and trace identity (`\eqref{hata}`, `\eqref{b2b}`,
  line 773): `blockAmpVector`, `blockTransmissiveMatrix`, `frobeniusNormSq_blockTransmissiveMatrix`.
* Block subproblem `\mathcal{P}_5` (`\eqref{psa}`--`\eqref{psa1}`, lines 710--846):
  `blockQuadCoeff`, `blockLinearCoeff`, `blockPowerCoeff`, `blockResidualPowerBudget`,
  `blockConstTerm`, `blockObj_eq_quad_subproblem`, `blockPowerConstraint_iff`, `optBlockAmp`,
  `optBlockAmpConstrained`.

## Formalization notes

In `arXiv:2206.13801v1`, Section IV contains minor typographical slips in the intermediate
derivation of `\mathcal{P}_5`:
1. In lines 715 and 737, cross-block Hermitian symmetry is written
   `\mathbf{\Omega}_{i,r} = \mathbf{\Omega}_{i,r}^H` instead of
   `\mathbf{\Omega}_{r,i} = \mathbf{\Omega}_{i,r}^H` (`\mathbf{\Omega}_{i,r}` is rectangular when
   `\hat N_i ≠ \hat N_r`).
2. In `\chi_r` (line 842), the double summation index `j` runs over `1, …, R` without excluding
   `j = r` (which would double-count terms already in `2 Re{a_r z_r}`), and the sign before
   `2 Re{∑_{i ≠ r} a_i \boldsymbol{\theta}_i^H \mathbf{c}_i}` is written `+` instead of `-` from
   `\eqref{p31}`.
Using exact Hermitian symmetry `\Omega_{n', n} = \overline{\Omega_{n, n'}}` and excluding `j = r`
with the `-` sign in `blockConstTerm`, `blockObj_eq_quad_subproblem` holds as an exact identity.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2206_13801

/-! ### 1. Circuit power consumption comparison -/

/-- Circuit power consumption `N (P_SW + P_DC)` of the element-amplifying active-ITS. -/
def elementAmpCircuitPower (N : ℕ) (P_SW P_DC : ℝ) : ℝ := (N : ℝ) * (P_SW + P_DC)

/-- Definitional equation for `elementAmpCircuitPower`. -/
theorem elementAmpCircuitPower_def (N : ℕ) (P_SW P_DC : ℝ) :
    elementAmpCircuitPower N P_SW P_DC = (N : ℝ) * (P_SW + P_DC) := rfl

/-- Circuit power consumption `N P_SW + R P_DC` of the block-amplifying active-ITS with `R`
amplifier blocks. -/
def blockAmpCircuitPower (N R : ℕ) (P_SW P_DC : ℝ) : ℝ := (N : ℝ) * P_SW + (R : ℝ) * P_DC

/-- Definitional equation for `blockAmpCircuitPower`. -/
theorem blockAmpCircuitPower_def (N R : ℕ) (P_SW P_DC : ℝ) :
    blockAmpCircuitPower N R P_SW P_DC = (N : ℝ) * P_SW + (R : ℝ) * P_DC := rfl

/-- For `R ≤ N` and `0 ≤ P_DC`, block-amplifying circuit power is at most element-amplifying
circuit power. -/
theorem blockAmpCircuitPower_le_elementAmpCircuitPower {N R : ℕ} (hRN : R ≤ N)
    (P_SW : ℝ) {P_DC : ℝ} (hPDC : 0 ≤ P_DC) :
    blockAmpCircuitPower N R P_SW P_DC ≤ elementAmpCircuitPower N P_SW P_DC := by
  rw [blockAmpCircuitPower_def, elementAmpCircuitPower_def, mul_add]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hRN : (R : ℝ) ≤ N) hPDC]

/-- For `R < N` and `0 < P_DC`, block-amplifying circuit power is strictly less than
element-amplifying circuit power. -/
theorem blockAmpCircuitPower_lt_elementAmpCircuitPower {N R : ℕ} (hRN : R < N)
    (P_SW : ℝ) {P_DC : ℝ} (hPDC : 0 < P_DC) :
    blockAmpCircuitPower N R P_SW P_DC < elementAmpCircuitPower N P_SW P_DC := by
  rw [blockAmpCircuitPower_def, elementAmpCircuitPower_def, mul_add]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hRN : (R : ℝ) < N) hPDC]

/-- When `R = N`, block-amplifying circuit power equals element-amplifying circuit power. -/
theorem blockAmpCircuitPower_eq_elementAmpCircuitPower (N : ℕ) (P_SW P_DC : ℝ) :
    blockAmpCircuitPower N N P_SW P_DC = elementAmpCircuitPower N P_SW P_DC := by
  rw [blockAmpCircuitPower_def, elementAmpCircuitPower_def, mul_add]

/-- Under a shared budget `P_ITS_max`, residual amplification power under block amplification
(`R ≤ N`, `0 ≤ P_DC`) is at least that under element-wise amplification. -/
theorem blockAmpResidualBudget_ge_elementAmpResidualBudget {N R : ℕ} (hRN : R ≤ N)
    (P_ITS_max P_SW : ℝ) {P_DC : ℝ} (hPDC : 0 ≤ P_DC) :
    P_ITS_max - elementAmpCircuitPower N P_SW P_DC ≤
      P_ITS_max - blockAmpCircuitPower N R P_SW P_DC :=
  sub_le_sub_left (blockAmpCircuitPower_le_elementAmpCircuitPower hRN P_SW hPDC) P_ITS_max

/-- Under a shared budget `P_ITS_max`, strict block grouping (`R < N`, `0 < P_DC`) leaves
strictly more residual amplification power than element-wise amplification. -/
theorem blockAmpResidualBudget_gt_elementAmpResidualBudget {N R : ℕ} (hRN : R < N)
    (P_ITS_max P_SW : ℝ) {P_DC : ℝ} (hPDC : 0 < P_DC) :
    P_ITS_max - elementAmpCircuitPower N P_SW P_DC <
      P_ITS_max - blockAmpCircuitPower N R P_SW P_DC :=
  sub_lt_sub_left (blockAmpCircuitPower_lt_elementAmpCircuitPower hRN P_SW hPDC) P_ITS_max

/-! ### 2. Block-amplifying partition structure -/

/-- Assignment of `N` transmissive elements (TEs) of an active-ITS into `R` amplifier blocks. -/
@[ext]
structure BlockPartition (N R : ℕ) where
  /-- Index `blockOf n : Fin R` of the amplifier block containing the `n`-th TE. -/
  blockOf : Fin N → Fin R

/-- Finset of TE indices belonging to block `r : Fin R`. -/
def BlockPartition.blockElements {N R : ℕ} (P : BlockPartition N R) (r : Fin R) :
    Finset (Fin N) :=
  Finset.univ.filter (fun n ↦ P.blockOf n = r)

/-- Definitional equation for `BlockPartition.blockElements`. -/
theorem BlockPartition.blockElements_def {N R : ℕ} (P : BlockPartition N R) (r : Fin R) :
    P.blockElements r = Finset.univ.filter (fun n ↦ P.blockOf n = r) := rfl

@[simp, grind =]
theorem BlockPartition.mem_blockElements {N R : ℕ} (P : BlockPartition N R) (r : Fin R)
    (n : Fin N) :
    n ∈ P.blockElements r ↔ P.blockOf n = r := by
  simp [BlockPartition.blockElements_def]

/-- Number of transmissive elements `N̂_r` in the `r`-th amplifier block. -/
def BlockPartition.blockSize {N R : ℕ} (P : BlockPartition N R) (r : Fin R) : ℕ :=
  (P.blockElements r).card

/-- Definitional equation for `BlockPartition.blockSize`. -/
theorem BlockPartition.blockSize_def {N R : ℕ} (P : BlockPartition N R) (r : Fin R) :
    P.blockSize r = (P.blockElements r).card := rfl

/-- Distinct amplifier blocks have disjoint sets of transmissive elements. -/
theorem BlockPartition.pairwiseDisjoint_blockElements {N R : ℕ} (P : BlockPartition N R) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R))) P.blockElements := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro n hn₁ hn₂
  rw [P.mem_blockElements] at hn₁ hn₂
  exact hne (hn₁.symm.trans hn₂)

/-- The union of all `R` amplifier blocks covers every transmissive element `Fin N`. -/
theorem BlockPartition.biUnion_blockElements {N R : ℕ} (P : BlockPartition N R) :
    (Finset.univ : Finset (Fin R)).biUnion P.blockElements = Finset.univ := by
  ext n; simp

/-- Summing a function over each amplifier block and across all blocks equals summing over
`Fin N`. -/
theorem BlockPartition.sum_blockElements {N R : ℕ} {M : Type*} [AddCommMonoid M]
    (P : BlockPartition N R) (f : Fin N → M) :
    ∑ r : Fin R, ∑ n ∈ P.blockElements r, f n = ∑ n : Fin N, f n := by
  rw [← Finset.sum_biUnion P.pairwiseDisjoint_blockElements, P.biUnion_blockElements]

/-- The block sizes `N̂_r` partition the total element count: `∑_r N̂_r = N`. -/
theorem BlockPartition.sum_blockSize_eq {N R : ℕ} (P : BlockPartition N R) :
    ∑ r : Fin R, P.blockSize r = N := by
  have h := P.sum_blockElements (fun _ : Fin N ↦ (1 : ℕ))
  simpa [BlockPartition.blockSize_def] using h

/-- Uniform partition of `R * N_B` TEs into `R` contiguous blocks of equal size `N_B` (`0 < R`). -/
def uniformBlockPartition (N_B R : ℕ) (hR : 0 < R) : BlockPartition (R * N_B) R where
  blockOf n :=
    ⟨n.val / N_B,
      if hNB : N_B = 0 then hNB ▸ (Nat.div_zero n.val).symm ▸ hR
      else Nat.div_lt_of_lt_mul (Nat.mul_comm R N_B ▸ n.isLt)⟩

/-- Definitional equation for `(uniformBlockPartition N_B R hR).blockOf`. -/
theorem uniformBlockPartition_blockOf (N_B R : ℕ) (hR : 0 < R) (n : Fin (R * N_B)) :
    (uniformBlockPartition N_B R hR).blockOf n =
      ⟨n.val / N_B,
        if hNB : N_B = 0 then hNB ▸ (Nat.div_zero n.val).symm ▸ hR
        else Nat.div_lt_of_lt_mul (Nat.mul_comm R N_B ▸ n.isLt)⟩ := rfl

/-- Each block `r` of `uniformBlockPartition N_B R hR` consists of `{r * N_B + m | m < N_B}`. -/
theorem uniformBlockPartition_blockElements (N_B R : ℕ) (hR : 0 < R) (r : Fin R) :
    (uniformBlockPartition N_B R hR).blockElements r =
      (Finset.univ : Finset (Fin N_B)).image
        (fun m : Fin N_B ↦ ⟨r.val * N_B + m.val, by nlinarith [r.isLt, m.isLt]⟩) := by
  ext n
  simp only [BlockPartition.mem_blockElements, uniformBlockPartition_blockOf, Fin.ext_iff,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hdiv
    rcases Nat.eq_zero_or_pos N_B with rfl | hNB
    · exact Fin.elim0 n
    · refine ⟨⟨n.val % N_B, Nat.mod_lt _ hNB⟩, ?_⟩
      rw [← hdiv, Nat.mul_comm]; exact Nat.div_add_mod n.val N_B
  · rintro ⟨m, hval⟩
    rcases Nat.eq_zero_or_pos N_B with rfl | hNB
    · exact Fin.elim0 m
    · rw [← hval, Nat.mul_comm r.val N_B, Nat.mul_add_div hNB, Nat.div_eq_of_lt m.isLt,
        add_zero]

/-- Every block in `uniformBlockPartition N_B R hR` has cardinality `N_B`. -/
theorem uniformBlockPartition_blockSize (N_B R : ℕ) (hR : 0 < R) (r : Fin R) :
    (uniformBlockPartition N_B R hR).blockSize r = N_B := by
  rw [BlockPartition.blockSize_def, uniformBlockPartition_blockElements,
    Finset.card_image_of_injective]
  · simp
  · intro m₁ m₂ h
    simp only [Fin.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Fin.ext h

/-- Element-wise partition (`R = N`), assigning each TE `n : Fin N` to its own singleton block
(Remark 2 of Section IV). -/
def elementWisePartition (N : ℕ) : BlockPartition N N where
  blockOf := id

/-- Definitional equation for `(elementWisePartition N).blockOf`. -/
theorem elementWisePartition_blockOf (N : ℕ) (n : Fin N) :
    (elementWisePartition N).blockOf n = n := rfl

/-- Each block `r` of `elementWisePartition N` is the singleton `{r}`. -/
@[simp, grind =]
theorem elementWisePartition_blockElements (N : ℕ) (r : Fin N) :
    (elementWisePartition N).blockElements r = {r} := by
  ext n; simp [elementWisePartition_blockOf]

/-- Every block of `elementWisePartition N` has cardinality `1`. -/
@[simp, grind =]
theorem elementWisePartition_blockSize (N : ℕ) (r : Fin N) :
    (elementWisePartition N).blockSize r = 1 := by
  simp [BlockPartition.blockSize_def]

/-! ### 3. Block-amplifying gain vector and transmissive matrix -/

/-- Full `N`-element amplification factor vector `a = [a_1 1_{N̂_1}^T, …, a_R 1_{N̂_R}^T]^T`
induced by a block partition `P` and block gain vector `a_blk : Fin R → ℝ` (`\eqref{hata}`). -/
def blockAmpVector {N R : ℕ} (P : BlockPartition N R) (a_blk : Fin R → ℝ) : Fin N → ℝ :=
  fun n ↦ a_blk (P.blockOf n)

/-- Definitional equation for `blockAmpVector`. -/
theorem blockAmpVector_def {N R : ℕ} (P : BlockPartition N R) (a_blk : Fin R → ℝ) :
    blockAmpVector P a_blk = fun n ↦ a_blk (P.blockOf n) := rfl

@[simp, grind =]
theorem blockAmpVector_apply {N R : ℕ} (P : BlockPartition N R) (a_blk : Fin R → ℝ) (n : Fin N) :
    blockAmpVector P a_blk n = a_blk (P.blockOf n) := rfl

/-- Block-amplifying transmissive coefficient matrix `Φ = diag(a_{P(n)} exp(i φ_n))`. -/
noncomputable def blockTransmissiveMatrix {N R : ℕ} (P : BlockPartition N R)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  transmissiveCoeffMatrix (blockAmpVector P a_blk) φ

/-- Definitional equation for `blockTransmissiveMatrix`. -/
theorem blockTransmissiveMatrix_def {N R : ℕ} (P : BlockPartition N R)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) :
    blockTransmissiveMatrix P a_blk φ =
      transmissiveCoeffMatrix (blockAmpVector P a_blk) φ := rfl

@[simp, grind =]
theorem blockTransmissiveMatrix_apply {N R : ℕ} (P : BlockPartition N R)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) (i j : Fin N) :
    blockTransmissiveMatrix P a_blk φ i j =
      if i = j then (a_blk (P.blockOf i) : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I) else 0 :=
  transmissiveCoeffMatrix_apply (blockAmpVector P a_blk) φ i j

/-- Trace norm identity (`\eqref{b2b}`, line 773): `‖Φ‖_F^2 = ∑_{r=1}^R a_r^2 N̂_r`. -/
theorem frobeniusNormSq_blockTransmissiveMatrix {N R : ℕ} (P : BlockPartition N R)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) :
    frobeniusNormSq (blockTransmissiveMatrix P a_blk φ) =
      ∑ r : Fin R, (a_blk r) ^ 2 * (P.blockSize r : ℝ) := by
  rw [blockTransmissiveMatrix_def, frobeniusNormSq_transmissiveCoeffMatrix, ← P.sum_blockElements]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∀ n ∈ P.blockElements r, (blockAmpVector P a_blk n) ^ 2 = (a_blk r) ^ 2 := by
    intro n hn; rw [P.mem_blockElements] at hn; simp [hn]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm,
    BlockPartition.blockSize_def]

/-- Under `elementWisePartition N`, `blockAmpVector` reduces to `a`. -/
@[simp, grind =]
theorem blockAmpVector_elementWise {N : ℕ} (a : Fin N → ℝ) :
    blockAmpVector (elementWisePartition N) a = a := rfl

/-- Under `elementWisePartition N`, `blockTransmissiveMatrix` reduces to
`transmissiveCoeffMatrix a φ`. -/
@[simp, grind =]
theorem blockTransmissiveMatrix_elementWise {N : ℕ} (a φ : Fin N → ℝ) :
    blockTransmissiveMatrix (elementWisePartition N) a φ = transmissiveCoeffMatrix a φ := rfl

/-! ### 4. Block-partitioned reformulation `\mathcal{P}_5` and closed-form update -/

private lemma finsupp_sum_quad_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    ((Finsupp.equivFunOnFinite.symm v).sum fun i xi ↦
      (Finsupp.equivFunOnFinite.symm v).sum fun j xj ↦ star xi * M i j * xj) =
      star v ⬝ᵥ (M *ᵥ v) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : (Finsupp.equivFunOnFinite.symm v) i = v i := rfl
  have hj : (Finsupp.equivFunOnFinite.symm v) j = v j := rfl
  rw [hi, hj, mul_assoc]

/-- Objective function `f(a, φ)` of problem `\mathcal{P}_{4-1}` (`\eqref{p31}`) for active-ITS
amplification vector `a` and phase shifts `φ`. -/
noncomputable def activeItsPhaseObj {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (κ δ : ℝ) (a φ : Fin N → ℝ) : ℝ :=
  let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
  (∑ n : Fin N, ∑ n' : Fin N, (a n : ℂ) * star (θ n) * Ω n n' * (a n' : ℂ) * θ n').re +
    δ ^ 2 * κ ^ 2 * ∑ n : Fin N, (a n) ^ 2 * (D n n).re -
    2 * (∑ n : Fin N, (a n : ℂ) * star (θ n) * c n).re

/-- Definitional equation for `activeItsPhaseObj`. -/
theorem activeItsPhaseObj_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (κ δ : ℝ) (a φ : Fin N → ℝ) :
    activeItsPhaseObj Ω c D κ δ a φ =
      let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
      (∑ n : Fin N, ∑ n' : Fin N, (a n : ℂ) * star (θ n) * Ω n n' * (a n' : ℂ) * θ n').re +
        δ ^ 2 * κ ^ 2 * ∑ n : Fin N, (a n) ^ 2 * (D n n).re -
        2 * (∑ n : Fin N, (a n : ℂ) * star (θ n) * c n).re := rfl

/-- Quadratic coefficient `m_r = Re(θ_r^H Ω_{r,r} θ_r) + δ^2 κ^2 ∑_{p ∈ B_r} Re(D_{p,p})` for
block `r` in problem `\mathcal{P}_5`. -/
noncomputable def blockQuadCoeff {N R : ℕ} (P : BlockPartition N R)
    (Ω D : Matrix (Fin N) (Fin N) ℂ) (κ δ : ℝ) (φ : Fin N → ℝ) (r : Fin R) : ℝ :=
  let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
  (∑ n ∈ P.blockElements r, ∑ n' ∈ P.blockElements r, star (θ n) * Ω n n' * θ n').re +
    δ ^ 2 * κ ^ 2 * ∑ n ∈ P.blockElements r, (D n n).re

/-- Definitional equation for `blockQuadCoeff`. -/
theorem blockQuadCoeff_def {N R : ℕ} (P : BlockPartition N R)
    (Ω D : Matrix (Fin N) (Fin N) ℂ) (κ δ : ℝ) (φ : Fin N → ℝ) (r : Fin R) :
    blockQuadCoeff P Ω D κ δ φ r =
      let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
      (∑ n ∈ P.blockElements r, ∑ n' ∈ P.blockElements r, star (θ n) * Ω n n' * θ n').re +
        δ ^ 2 * κ ^ 2 * ∑ n ∈ P.blockElements r, (D n n).re := rfl

/-- `m_r ≥ 0` whenever `Ω` is positive semidefinite and `D` has nonnegative diagonal real parts. -/
theorem blockQuadCoeff_nonneg {N R : ℕ} (P : BlockPartition N R)
    {Ω : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ω.PosSemidef)
    {D : Matrix (Fin N) (Fin N) ℂ} (hD : ∀ n, 0 ≤ (D n n).re)
    (κ δ : ℝ) (φ : Fin N → ℝ) (r : Fin R) :
    0 ≤ blockQuadCoeff P Ω D κ δ φ r := by
  classical
  rw [blockQuadCoeff_def]
  dsimp only
  let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
  let v : Fin N → ℂ := fun n ↦ if n ∈ P.blockElements r then θ n else 0
  have hquad_eq :
      (∑ n ∈ P.blockElements r, ∑ n' ∈ P.blockElements r, star (θ n) * Ω n n' * θ n') =
        star v ⬝ᵥ (Ω *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, v]
    rw [← Finset.sum_subset (Finset.subset_univ (P.blockElements r))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ (P.blockElements r))]
      · refine Finset.sum_congr rfl fun n' hn' ↦ ?_
        simp [hn, hn', mul_assoc]
      · intro n' _ hn'; simp [hn']
    · intro n _ hn; simp [hn]
  have hquad_nonneg :
      0 ≤ (∑ n ∈ P.blockElements r, ∑ n' ∈ P.blockElements r, star (θ n) * Ω n n' * θ n').re := by
    rw [hquad_eq, ← finsupp_sum_quad_eq]
    exact (Complex.nonneg_iff.mp (hΩ.2 (Finsupp.equivFunOnFinite.symm v))).1
  exact add_nonneg hquad_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ hD n))

/-- Complex linear coefficient `z_r = ∑_{i ≠ r} a_i θ_r^H Ω_{r,i} θ_i - θ_r^H c_r` for block `r`
in problem `\mathcal{P}_5`. -/
noncomputable def blockLinearCoeff {N R : ℕ} (P : BlockPartition N R)
    (Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) (r : Fin R) : ℂ :=
  let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
  (∑ i ∈ Finset.univ.erase r,
    ((a_blk i : ℂ) * ∑ n ∈ P.blockElements r, ∑ n' ∈ P.blockElements i,
      star (θ n) * Ω n n' * θ n')) -
    ∑ n ∈ P.blockElements r, star (θ n) * c n

/-- Definitional equation for `blockLinearCoeff`. -/
theorem blockLinearCoeff_def {N R : ℕ} (P : BlockPartition N R)
    (Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) (r : Fin R) :
    blockLinearCoeff P Ω c a_blk φ r =
      let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
      (∑ i ∈ Finset.univ.erase r,
        ((a_blk i : ℂ) * ∑ n ∈ P.blockElements r, ∑ n' ∈ P.blockElements i,
          star (θ n) * Ω n n' * θ n')) -
        ∑ n ∈ P.blockElements r, star (θ n) * c n := rfl

/-- Power constraint coefficient `g_r = ∑_{p ∈ B_r} Re(T_{p,p}) + κ^2 δ^2 N̂_r` for block `r` in
problem `\mathcal{P}_5`. -/
noncomputable def blockPowerCoeff {N R : ℕ} (P : BlockPartition N R)
    (T : Matrix (Fin N) (Fin N) ℂ) (κ δ : ℝ) (r : Fin R) : ℝ :=
  (∑ n ∈ P.blockElements r, (T n n).re) + κ ^ 2 * δ ^ 2 * (P.blockSize r : ℝ)

/-- Definitional equation for `blockPowerCoeff`. -/
theorem blockPowerCoeff_def {N R : ℕ} (P : BlockPartition N R)
    (T : Matrix (Fin N) (Fin N) ℂ) (κ δ : ℝ) (r : Fin R) :
    blockPowerCoeff P T κ δ r =
      (∑ n ∈ P.blockElements r, (T n n).re) + κ ^ 2 * δ ^ 2 * (P.blockSize r : ℝ) := rfl

/-- `g_r ≥ 0` whenever `T` has nonnegative diagonal real parts. -/
theorem blockPowerCoeff_nonneg {N R : ℕ} (P : BlockPartition N R)
    {T : Matrix (Fin N) (Fin N) ℂ} (hT : ∀ n, 0 ≤ (T n n).re) (κ δ : ℝ) (r : Fin R) :
    0 ≤ blockPowerCoeff P T κ δ r := by
  rw [blockPowerCoeff_def]
  exact add_nonneg (Finset.sum_nonneg fun n _ ↦ hT n) (by positivity)

/-- Residual active-ITS amplification power budget
`P̂_ITS^max = P_ITS^max - ∑_{i ≠ r} a_i^2 g_i` available for block `r`. -/
noncomputable def blockResidualPowerBudget {N R : ℕ} (P : BlockPartition N R)
    (T : Matrix (Fin N) (Fin N) ℂ) (κ δ P_ITS_max : ℝ)
    (a_blk : Fin R → ℝ) (r : Fin R) : ℝ :=
  P_ITS_max - ∑ i ∈ Finset.univ.erase r, (a_blk i) ^ 2 * blockPowerCoeff P T κ δ i

/-- Definitional equation for `blockResidualPowerBudget`. -/
theorem blockResidualPowerBudget_def {N R : ℕ} (P : BlockPartition N R)
    (T : Matrix (Fin N) (Fin N) ℂ) (κ δ P_ITS_max : ℝ)
    (a_blk : Fin R → ℝ) (r : Fin R) :
    blockResidualPowerBudget P T κ δ P_ITS_max a_blk r =
      P_ITS_max - ∑ i ∈ Finset.univ.erase r, (a_blk i) ^ 2 * blockPowerCoeff P T κ δ i := rfl

/-- Remainder term `χ_r` in `\mathcal{P}_5` independent of the `r`-th block gain `a_blk r`. -/
noncomputable def blockConstTerm {N R : ℕ} (P : BlockPartition N R)
    (Ω D : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) (κ δ : ℝ)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) (r : Fin R) : ℝ :=
  let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
  (∑ j ∈ Finset.univ.erase r, ∑ i ∈ Finset.univ.erase r,
    (a_blk j : ℂ) * (a_blk i : ℂ) *
      ∑ n ∈ P.blockElements j, ∑ n' ∈ P.blockElements i, star (θ n) * Ω n n' * θ n').re +
    δ ^ 2 * κ ^ 2 * ∑ i ∈ Finset.univ.erase r,
      (a_blk i) ^ 2 * ∑ n ∈ P.blockElements i, (D n n).re -
    2 * (∑ i ∈ Finset.univ.erase r,
      (a_blk i : ℂ) * ∑ n ∈ P.blockElements i, star (θ n) * c n).re

/-- Definitional equation for `blockConstTerm`. -/
theorem blockConstTerm_def {N R : ℕ} (P : BlockPartition N R)
    (Ω D : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) (κ δ : ℝ)
    (a_blk : Fin R → ℝ) (φ : Fin N → ℝ) (r : Fin R) :
    blockConstTerm P Ω D c κ δ a_blk φ r =
      let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
      (∑ j ∈ Finset.univ.erase r, ∑ i ∈ Finset.univ.erase r,
        (a_blk j : ℂ) * (a_blk i : ℂ) *
          ∑ n ∈ P.blockElements j, ∑ n' ∈ P.blockElements i, star (θ n) * Ω n n' * θ n').re +
        δ ^ 2 * κ ^ 2 * ∑ i ∈ Finset.univ.erase r,
          (a_blk i) ^ 2 * ∑ n ∈ P.blockElements i, (D n n).re -
        2 * (∑ i ∈ Finset.univ.erase r,
          (a_blk i : ℂ) * ∑ n ∈ P.blockElements i, star (θ n) * c n).re := rfl

private theorem blockQuadForm_hermitian_symm {N R : ℕ} (P : BlockPartition N R)
    {Ω : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ω.IsHermitian) (θ : Fin N → ℂ) (r i : Fin R) :
    (∑ n ∈ P.blockElements i, ∑ n' ∈ P.blockElements r, star (θ n) * Ω n n' * θ n') =
      star (∑ n ∈ P.blockElements r, ∑ n' ∈ P.blockElements i, star (θ n) * Ω n n' * θ n') := by
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  have hEntry : star (Ω n n') = Ω n' n := congrFun (congrFun hΩ.eq n') n
  rw [star_mul', star_mul', star_star, hEntry, mul_comm (star (θ n')), mul_right_comm,
    mul_comm (Ω n' n)]

private theorem sum_quad_partition {N R : ℕ} (P : BlockPartition N R)
    (Ω : Matrix (Fin N) (Fin N) ℂ) (a_blk : Fin R → ℝ) (θ : Fin N → ℂ) :
    (∑ n : Fin N, ∑ n' : Fin N,
      (blockAmpVector P a_blk n : ℂ) * star (θ n) * Ω n n' *
        (blockAmpVector P a_blk n' : ℂ) * θ n') =
      ∑ j : Fin R, ∑ i : Fin R,
        (a_blk j : ℂ) * (a_blk i : ℂ) *
          ∑ n ∈ P.blockElements j, ∑ n' ∈ P.blockElements i, star (θ n) * Ω n n' * θ n' := by
  rw [← P.sum_blockElements]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner :
      ∀ n ∈ P.blockElements j,
        (∑ n' : Fin N,
          (blockAmpVector P a_blk n : ℂ) * star (θ n) * Ω n n' *
            (blockAmpVector P a_blk n' : ℂ) * θ n') =
        ∑ i : Fin R, (a_blk j : ℂ) * (a_blk i : ℂ) *
          ∑ n' ∈ P.blockElements i, star (θ n) * Ω n n' * θ n' := by
    intro n hn; rw [P.mem_blockElements] at hn; rw [← P.sum_blockElements]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    rw [P.mem_blockElements] at hn'; simp only [blockAmpVector_apply, hn, hn']; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Block-partitioned objective reformulation (`\eqref{psa}`)**: when `Ω` is Hermitian, the
active-ITS objective `f(blockAmpVector P a_blk, φ)` expands as
`(a_blk r)^2 m_r + 2 Re(a_blk r z_r) + χ_r` in the `r`-th block amplification factor `a_blk r`. -/
theorem blockObj_eq_quad_subproblem {N R : ℕ} (P : BlockPartition N R)
    {Ω : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ω.IsHermitian) (c : Fin N → ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (κ δ : ℝ) (a_blk : Fin R → ℝ) (φ : Fin N → ℝ)
    (r : Fin R) :
    activeItsPhaseObj Ω c D κ δ (blockAmpVector P a_blk) φ =
      (a_blk r) ^ 2 * blockQuadCoeff P Ω D κ δ φ r +
        2 * (a_blk r * (blockLinearCoeff P Ω c a_blk φ r).re) +
        blockConstTerm P Ω D c κ δ a_blk φ r := by
  let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
  let S : Fin R → Fin R → ℂ := fun j i ↦
    ∑ n ∈ P.blockElements j, ∑ n' ∈ P.blockElements i, star (θ n) * Ω n n' * θ n'
  have hQ_split :
      (∑ n : Fin N, ∑ n' : Fin N,
        (blockAmpVector P a_blk n : ℂ) * star (θ n) * Ω n n' *
          (blockAmpVector P a_blk n' : ℂ) * θ n').re =
      (a_blk r) ^ 2 * (S r r).re +
        2 * (a_blk r * (∑ i ∈ Finset.univ.erase r, (a_blk i : ℂ) * S r i).re) +
        (∑ j ∈ Finset.univ.erase r, ∑ i ∈ Finset.univ.erase r,
          (a_blk j : ℂ) * (a_blk i : ℂ) * S j i).re := by
    rw [sum_quad_partition P Ω a_blk θ]
    change (∑ j : Fin R, ∑ i : Fin R, (a_blk j : ℂ) * (a_blk i : ℂ) * S j i).re = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hinner_split :
        (∑ j ∈ Finset.univ.erase r, ∑ i : Fin R, (a_blk j : ℂ) * (a_blk i : ℂ) * S j i) =
          (∑ j ∈ Finset.univ.erase r, (a_blk j : ℂ) * (a_blk r : ℂ) * S j r) +
            (∑ j ∈ Finset.univ.erase r, ∑ i ∈ Finset.univ.erase r,
              (a_blk j : ℂ) * (a_blk i : ℂ) * S j i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    rw [hinner_split, Complex.add_re, Complex.add_re, Complex.add_re]
    have hdiag : ((a_blk r : ℂ) * (a_blk r : ℂ) * S r r).re = (a_blk r) ^ 2 * (S r r).re := by
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    have hcross :
        (∑ i ∈ Finset.univ.erase r, (a_blk r : ℂ) * (a_blk i : ℂ) * S r i).re +
          (∑ j ∈ Finset.univ.erase r, (a_blk j : ℂ) * (a_blk r : ℂ) * S j r).re =
        2 * (a_blk r * (∑ i ∈ Finset.univ.erase r, (a_blk i : ℂ) * S r i).re) := by
      rw [← Complex.add_re, ← Finset.sum_add_distrib]
      have hterm :
          ∀ i ∈ Finset.univ.erase r,
            ((a_blk r : ℂ) * (a_blk i : ℂ) * S r i + (a_blk i : ℂ) * (a_blk r : ℂ) * S i r).re =
              2 * (a_blk r * ((a_blk i : ℂ) * S r i).re) := by
        intro i _
        have hsymm : S i r = star (S r i) := blockQuadForm_hermitian_symm P hΩ θ r i
        have hre_symm : (S i r).re = (S r i).re := by rw [hsymm, Complex.star_def, Complex.conj_re]
        rw [Complex.add_re, show (a_blk r : ℂ) * (a_blk i : ℂ) * S r i =
            (a_blk r : ℂ) * ((a_blk i : ℂ) * S r i) by ring,
          show (a_blk i : ℂ) * (a_blk r : ℂ) * S i r =
            (a_blk r : ℂ) * ((a_blk i : ℂ) * S i r) by ring,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul, hre_symm]
        ring
      rw [Complex.re_sum, Finset.sum_congr rfl hterm, Complex.re_sum, Finset.mul_sum,
        Finset.mul_sum]
    linarith
  have hD_split :
      (∑ n : Fin N, (blockAmpVector P a_blk n) ^ 2 * (D n n).re) =
        (a_blk r) ^ 2 * (∑ n ∈ P.blockElements r, (D n n).re) +
          ∑ i ∈ Finset.univ.erase r, (a_blk i) ^ 2 * ∑ n ∈ P.blockElements i, (D n n).re := by
    rw [← P.sum_blockElements, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [P.mem_blockElements] at hn; simp [hn]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [P.mem_blockElements] at hn; simp [hn]
  have hC_split :
      (∑ n : Fin N, (blockAmpVector P a_blk n : ℂ) * star (θ n) * c n).re =
        a_blk r * (∑ n ∈ P.blockElements r, star (θ n) * c n).re +
          (∑ i ∈ Finset.univ.erase r,
            (a_blk i : ℂ) * ∑ n ∈ P.blockElements i, star (θ n) * c n).re := by
    rw [← P.sum_blockElements, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      Complex.add_re]
    congr 1
    · have hsum :
          (∑ n ∈ P.blockElements r, (blockAmpVector P a_blk n : ℂ) * star (θ n) * c n) =
            (a_blk r : ℂ) * ∑ n ∈ P.blockElements r, star (θ n) * c n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [P.mem_blockElements] at hn; simp [hn, mul_assoc]
      rw [hsum, Complex.re_ofReal_mul]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [P.mem_blockElements] at hn; simp [hn, mul_assoc]
  rw [activeItsPhaseObj_def, blockQuadCoeff_def, blockLinearCoeff_def, blockConstTerm_def]
  dsimp only
  dsimp only [θ, S] at hQ_split hC_split
  rw [hQ_split, hD_split, hC_split, Complex.sub_re]
  ring

/-- **Block-partitioned amplification power constraint (`\eqref{psa1}`)**: the active-ITS
amplification power constraint holds iff `(a_blk r)^2 g_r ≤ P̂_ITS^max`. -/
theorem blockPowerConstraint_iff {N R : ℕ} (P : BlockPartition N R)
    (T : Matrix (Fin N) (Fin N) ℂ) (κ δ P_ITS_max : ℝ)
    (a_blk : Fin R → ℝ) (r : Fin R) :
    (∑ n : Fin N, (blockAmpVector P a_blk n) ^ 2 * ((T n n).re + δ ^ 2 * κ ^ 2)) ≤ P_ITS_max ↔
      (a_blk r) ^ 2 * blockPowerCoeff P T κ δ r ≤
        blockResidualPowerBudget P T κ δ P_ITS_max a_blk r := by
  have hsum :
      (∑ n : Fin N, (blockAmpVector P a_blk n) ^ 2 * ((T n n).re + δ ^ 2 * κ ^ 2)) =
        (a_blk r) ^ 2 * blockPowerCoeff P T κ δ r +
          ∑ i ∈ Finset.univ.erase r, (a_blk i) ^ 2 * blockPowerCoeff P T κ δ i := by
    rw [← P.sum_blockElements, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hblk :
        ∀ i : Fin R,
          (∑ n ∈ P.blockElements i,
            (blockAmpVector P a_blk n) ^ 2 * ((T n n).re + δ ^ 2 * κ ^ 2)) =
          (a_blk i) ^ 2 * blockPowerCoeff P T κ δ i := by
      intro i
      have hconst :
          ∀ n ∈ P.blockElements i,
            (blockAmpVector P a_blk n) ^ 2 * ((T n n).re + δ ^ 2 * κ ^ 2) =
              (a_blk i) ^ 2 * ((T n n).re + δ ^ 2 * κ ^ 2) := by
        intro n hn; rw [P.mem_blockElements] at hn; simp [hn]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_comm (P.blockElements i).card.cast,
        ← BlockPartition.blockSize_def, blockPowerCoeff_def]
      ring
    rw [hblk r]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hblk i
  rw [hsum, blockResidualPowerBudget_def]
  exact le_sub_iff_add_le.symm

/-- Closed-form penalized optimal block amplification factor `a_r^⋆ = -Re(z_r) / (m_r + η g_r)`
for price multiplier `η ≥ 0`. -/
noncomputable def optBlockAmp (m_r g_r η : ℝ) (z_r : ℂ) : ℝ :=
  -(z_r).re / (m_r + η * g_r)

/-- Definitional equation for `optBlockAmp`. -/
theorem optBlockAmp_def (m_r g_r η : ℝ) (z_r : ℂ) :
    optBlockAmp m_r g_r η z_r = -(z_r).re / (m_r + η * g_r) := rfl

/-- **Global unconstrained quadratic optimality**: whenever `0 < m_r + η g_r`, `optBlockAmp`
globally minimizes `x^2 (m_r + η g_r) + 2 x Re(z_r) + χ_r` over all `x : ℝ`. -/
theorem optBlockAmp_global_min {m_r g_r η : ℝ} (hpos : 0 < m_r + η * g_r)
    (z_r : ℂ) (χ_r x : ℝ) :
    (optBlockAmp m_r g_r η z_r) ^ 2 * (m_r + η * g_r) +
        2 * (optBlockAmp m_r g_r η z_r * (z_r).re) + χ_r ≤
      x ^ 2 * (m_r + η * g_r) + 2 * (x * (z_r).re) + χ_r := by
  have hne : m_r + η * g_r ≠ 0 := hpos.ne'
  have hsq :
      x ^ 2 * (m_r + η * g_r) + 2 * (x * (z_r).re) + χ_r -
        ((optBlockAmp m_r g_r η z_r) ^ 2 * (m_r + η * g_r) +
          2 * (optBlockAmp m_r g_r η z_r * (z_r).re) + χ_r) =
      (m_r + η * g_r) * (x - optBlockAmp m_r g_r η z_r) ^ 2 := by
    rw [optBlockAmp_def]; field_simp [hne]; ring
  linarith [mul_nonneg hpos.le (sq_nonneg (x - optBlockAmp m_r g_r η z_r))]

/-- Closed-form constrained optimal block amplification factor for `\mathcal{P}_5`, clamping
`-Re(z_r) / m_r` to `[1, √(P̂_ITS^max / g_r)]`. -/
noncomputable def optBlockAmpConstrained (m_r g_r P_hat : ℝ) (z_r : ℂ) : ℝ :=
  min (max 1 (-(z_r).re / m_r)) (Real.sqrt (P_hat / g_r))

/-- Definitional equation for `optBlockAmpConstrained`. -/
theorem optBlockAmpConstrained_def (m_r g_r P_hat : ℝ) (z_r : ℂ) :
    optBlockAmpConstrained m_r g_r P_hat z_r =
      min (max 1 (-(z_r).re / m_r)) (Real.sqrt (P_hat / g_r)) := rfl

/-- When `0 < g_r`, `0 ≤ P_hat`, and `1 ≤ √(P_hat / g_r)`, `optBlockAmpConstrained` satisfies
`1 ≤ a_r` and `a_r^2 g_r ≤ P_hat`. -/
theorem optBlockAmpConstrained_feasible {m_r g_r P_hat : ℝ} (hg : 0 < g_r) (hP : 0 ≤ P_hat)
    (hub : 1 ≤ Real.sqrt (P_hat / g_r)) (z_r : ℂ) :
    1 ≤ optBlockAmpConstrained m_r g_r P_hat z_r ∧
      (optBlockAmpConstrained m_r g_r P_hat z_r) ^ 2 * g_r ≤ P_hat := by
  rw [optBlockAmpConstrained_def]
  have hge1 : 1 ≤ min (max 1 (-(z_r).re / m_r)) (Real.sqrt (P_hat / g_r)) :=
    le_min (le_max_left 1 _) hub
  have hleu : min (max 1 (-(z_r).re / m_r)) (Real.sqrt (P_hat / g_r)) ≤ Real.sqrt (P_hat / g_r) :=
    min_le_right _ _
  refine ⟨hge1, (le_div_iff₀ hg).mp ?_⟩
  calc (min (max 1 (-(z_r).re / m_r)) (Real.sqrt (P_hat / g_r))) ^ 2
      ≤ (Real.sqrt (P_hat / g_r)) ^ 2 := pow_le_pow_left₀ (by linarith) hleu 2
    _ = P_hat / g_r := Real.sq_sqrt (div_nonneg hP hg.le)

/-- **Global constrained optimality for `\mathcal{P}_5`**: when `0 < m_r`, `0 < g_r`, and
`1 ≤ √(P_hat / g_r)`, `optBlockAmpConstrained` globally minimizes `x^2 m_r + 2 x Re(z_r) + χ_r`
over all `x` with `1 ≤ x` and `x^2 g_r ≤ P_hat`. -/
theorem optBlockAmpConstrained_global_min {m_r g_r P_hat : ℝ} (hm : 0 < m_r) (hg : 0 < g_r)
    (hub : 1 ≤ Real.sqrt (P_hat / g_r)) (z_r : ℂ) (χ_r x : ℝ)
    (hx1 : 1 ≤ x) (hx2 : x ^ 2 * g_r ≤ P_hat) :
    (optBlockAmpConstrained m_r g_r P_hat z_r) ^ 2 * m_r +
        2 * (optBlockAmpConstrained m_r g_r P_hat z_r * (z_r).re) + χ_r ≤
      x ^ 2 * m_r + 2 * (x * (z_r).re) + χ_r := by
  let x₀ := -(z_r).re / m_r
  let u := Real.sqrt (P_hat / g_r)
  let xOpt := optBlockAmpConstrained m_r g_r P_hat z_r
  have hxu : x ≤ u := by
    calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (P_hat / g_r) := Real.sqrt_le_sqrt ((le_div_iff₀ hg).mpr hx2)
  have hdiff :
      x ^ 2 * m_r + 2 * (x * (z_r).re) + χ_r -
        (xOpt ^ 2 * m_r + 2 * (xOpt * (z_r).re) + χ_r) =
      m_r * ((x - xOpt) * (x + xOpt - 2 * x₀)) := by
    have hzr : (z_r).re = -m_r * x₀ := by dsimp only [x₀]; field_simp [hm.ne']
    rw [hzr]; ring
  have hprod_nonneg : 0 ≤ (x - xOpt) * (x + xOpt - 2 * x₀) := by
    rcases le_or_gt x₀ 1 with hx₀_le1 | hx₀_gt1
    · have hxOpt_eq : xOpt = 1 := by
        dsimp only [xOpt, u, x₀]
        rw [optBlockAmpConstrained_def, max_eq_left hx₀_le1, min_eq_left hub]
      rw [hxOpt_eq]; exact mul_nonneg (by linarith) (by linarith)
    · rcases le_or_gt x₀ u with hx₀_leu | hx₀_gtu
      · have hxOpt_eq : xOpt = x₀ := by
          dsimp only [xOpt, u, x₀]
          rw [optBlockAmpConstrained_def, max_eq_right hx₀_gt1.le, min_eq_left hx₀_leu]
        rw [hxOpt_eq, show x + x₀ - 2 * x₀ = x - x₀ by ring, ← sq]; exact sq_nonneg _
      · have hxOpt_eq : xOpt = u := by
          dsimp only [xOpt, u, x₀]
          rw [optBlockAmpConstrained_def, max_eq_right hx₀_gt1.le, min_eq_right hx₀_gtu.le]
        rw [hxOpt_eq]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith [mul_nonneg hm.le hprod_nonneg]

/-- **Remark 2 specialization (`R = N`)**: under `elementWisePartition N`, block `r` has size `1`,
`m_r = Re(Ω_{r,r}) + δ^2 κ^2 Re(D_{r,r})`, `z_r = ∑_{i ≠ r} a_i θ_r^* Ω_{r,i} θ_i - θ_r^* c_r`,
and `g_r = Re(T_{r,r}) + κ^2 δ^2`. -/
theorem blockSubproblem_elementWise_specialization {N : ℕ}
    (Ω D T : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ)
    (κ δ : ℝ) (a φ : Fin N → ℝ) (r : Fin N) :
    let θ : Fin N → ℂ := fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)
    (elementWisePartition N).blockSize r = 1 ∧
      blockQuadCoeff (elementWisePartition N) Ω D κ δ φ r =
        (Ω r r).re + δ ^ 2 * κ ^ 2 * (D r r).re ∧
      blockLinearCoeff (elementWisePartition N) Ω c a φ r =
        (∑ i ∈ Finset.univ.erase r, (a i : ℂ) * (star (θ r) * Ω r i * θ i)) -
          star (θ r) * c r ∧
      blockPowerCoeff (elementWisePartition N) T κ δ r =
        (T r r).re + κ ^ 2 * δ ^ 2 := by
  intro θ
  have hunit : star (θ r) * Ω r r * θ r = Ω r r := by
    dsimp only [θ]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  refine ⟨elementWisePartition_blockSize N r, ?_, ?_, ?_⟩
  · simp only [blockQuadCoeff_def, elementWisePartition_blockElements, Finset.sum_singleton]
    change (star (θ r) * Ω r r * θ r).re + δ ^ 2 * κ ^ 2 * (D r r).re = _
    rw [hunit]
  · simp only [blockLinearCoeff_def, elementWisePartition_blockElements, Finset.sum_singleton]
    rfl
  · simp [blockPowerCoeff_def]

/-! ### 5. Intended-domain joint non-vacuity witness -/

private lemma posDef_re_diag_nonneg {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.PosSemidef) (i : Fin m) : 0 ≤ (B i i).re := by
  simpa using (Complex.nonneg_iff.mp (hB.2 (Finsupp.single i 1))).1

private lemma posDef_re_quad_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosDef) {v : Fin m → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (M *ᵥ v)).re := by
  have hne : Finsupp.equivFunOnFinite.symm v ≠ 0 := fun hzero ↦
    hv (by ext i; exact congrFun (congrArg DFunLike.coe hzero) i)
  rw [← finsupp_sum_quad_eq]
  exact (Complex.pos_iff.mp (hM.2 hne)).1

private lemma posDef_one_add_det_fin2_gt_one {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.PosSemidef) (htr : 0 < B.trace.re) :
    1 < ((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det.re := by
  have hdet_eq : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det = 1 + B.trace + B.det := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Fin.isValue, zero_ne_one,
      ↓reduceIte, one_ne_zero, zero_add, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    ring
  have hdet_nonneg : 0 ≤ B.det.re := (Complex.nonneg_iff.mp hB.det_nonneg).1
  rw [hdet_eq, Complex.add_re, Complex.add_re, Complex.one_re]
  linarith

private lemma upa_two_two_broadside_apply (m : Fin 4) :
    upaArrayResponseVec 2 2 (1 / 2) 1 0 (Real.pi / 2) m = (1 / 2 : ℂ) := by
  rw [upaArrayResponseVec_def, upaArrayResponse_halfWavelength 2 2 one_ne_zero rfl 0 (Real.pi / 2)]
  simp

private lemma upa_two_one_broadside_apply (m : Fin 2) :
    upaArrayResponseVec 2 1 (1 / 2) 1 0 (Real.pi / 2) m = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [upaArrayResponseVec_def, upaArrayResponse_halfWavelength 2 1 one_ne_zero rfl 0 (Real.pi / 2)]
  simp

private lemma witness_G_apply (i j : Fin 4) :
    bsToItsChannel 2 2 2 2 1 (1 / 2) 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)
      (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) i j = 1 := by
  rw [bsToItsChannel_def, salehValenzuelaChannel_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, upa_two_two_broadside_apply,
    smul_eq_mul]
  have hsqrt : Real.sqrt (((2 * 2 : ℕ) * (2 * 2 : ℕ) : ℝ) / (1 : ℕ)) = 4 := by
    rw [show (((2 * 2 : ℕ) * (2 * 2 : ℕ) : ℝ) / (1 : ℕ)) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

private lemma witness_H0_apply (i : Fin 2) (j : Fin 4) :
    itsToUeChannel 2 2 2 1 1 (1 / 2) 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)
      (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) i j = 1 := by
  rw [itsToUeChannel_def, salehValenzuelaChannel_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, upa_two_one_broadside_apply,
    upa_two_two_broadside_apply, smul_eq_mul]
  have hsqrt : Real.sqrt (((2 * 1 : ℕ) * (2 * 2 : ℕ) : ℝ) / (1 : ℕ)) = 2 * Real.sqrt 2 := by
    rw [show (((2 * 1 : ℕ) * (2 * 2 : ℕ) : ℝ) / (1 : ℕ)) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; push_cast
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; norm_num

/-- **Intended-domain joint non-vacuity witness**: constructs a concrete non-degenerate
multi-user block-amplifying active-ITS downlink system (`M_t = 4`, `M_r = 2`, `N = 4`, `K = 2`,
`s = 2`, `R = 2`) with uniform block partition (`N_B = 2`), amplification gain `a_r = 2 > 1`,
Saleh--Valenzuela mmWave channels `G` and `H`, nonzero precoding matrices `W`, and positive power
budgets `P_BS_max = 10`, `P_ITS_max = 100`, simultaneously verifying BS and ITS power feasibility,
positive definiteness of `interferenceNoiseCov` and `totalSignalCov` for all users, strictly
positive weighted sum-rate `0 < weightedSumRate`, and strict circuit power savings over
element-wise amplification. -/
theorem intendedDomain_joint_nonvacuity :
    ∃ (P : BlockPartition 4 2) (a_blk : Fin 2 → ℝ) (φ : Fin 4 → ℝ)
      (G : Matrix (Fin 4) (Fin 4) ℂ) (H : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ)
      (W : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ),
      let Φ := blockTransmissiveMatrix P a_blk φ
      let κ : ℝ := 4 / 5
      let δ : ℝ := 1 / 10
      let σSq : Fin 2 → ℝ := fun _ ↦ 1 / 100
      let α : Fin 2 → ℝ := fun _ ↦ 1
      let P_BS_max : ℝ := 10
      let P_ITS_max : ℝ := 100
      let P_SW : ℝ := 1 / 10
      let P_DC : ℝ := 3 / 10
      (∀ n : Fin 4, 1 < blockAmpVector P a_blk n) ∧
      bsPowerUsed W ≤ P_BS_max ∧
      itsPowerUsed κ δ G Φ W ≤ P_ITS_max ∧
      (∀ k : Fin 2,
        (interferenceNoiseCov κ δ (σSq k) G (H k) Φ W k).PosDef ∧
        (totalSignalCov κ δ (σSq k) G (H k) Φ W k).PosDef) ∧
      0 < weightedSumRate κ δ σSq α G H Φ W ∧
      blockAmpCircuitPower 4 2 P_SW P_DC < elementAmpCircuitPower 4 P_SW P_DC := by
  let P : BlockPartition 4 2 := uniformBlockPartition 2 2 (by decide)
  let a_blk : Fin 2 → ℝ := fun _ ↦ 2
  let φ : Fin 4 → ℝ := fun _ ↦ 0
  let G : Matrix (Fin 4) (Fin 4) ℂ :=
    bsToItsChannel 2 2 2 2 1 (1 / 2) 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)
      (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)
  let H : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun k ↦
    (itsToUeChannel 2 2 2 1 1 (1 / 2) 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ if k = 0 then Real.pi / 2 else 0) (fun _ ↦ 0) (fun _ ↦ Real.pi / 2))ᴴ
  let W : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun k ↦
    Matrix.of fun i j ↦
      if k = 0 then (if i = 0 ∧ j = 0 then 1 else 0)
      else (if i = 1 ∧ j = 0 then 1 else 0)
  refine ⟨P, a_blk, φ, G, H, W, ?_⟩
  dsimp only
  let Φ := blockTransmissiveMatrix P a_blk φ
  have hΦ_eq : Φ = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    simp only [Φ, blockTransmissiveMatrix_apply, a_blk, φ, Matrix.smul_apply, Matrix.one_apply,
      Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul]
    split_ifs <;> simp
  have ha_gt : ∀ n : Fin 4, 1 < blockAmpVector P a_blk n := fun n ↦ by
    simp [blockAmpVector_apply, a_blk]
  have hBS : bsPowerUsed W ≤ 10 := by
    rw [bsPowerUsed_def, Fin.sum_univ_two]
    have hW : ∀ k : Fin 2, frobeniusNormSq (W k) = 1 := fun k ↦ by
      fin_cases k <;> simp [frobeniusNormSq_def, Fin.sum_univ_four, Fin.sum_univ_two, W]
    rw [hW 0, hW 1]; norm_num
  have hITS : itsPowerUsed (4 / 5) (1 / 10) G Φ W ≤ 100 := by
    rw [itsPowerUsed_def, Fin.sum_univ_two]
    have hΦ_norm : frobeniusNormSq Φ = 16 := by
      rw [frobeniusNormSq_blockTransmissiveMatrix]
      simp [P, uniformBlockPartition_blockSize, a_blk]; norm_num
    have hGW : ∀ k : Fin 2, frobeniusNormSq (Φ * G * W k) = 16 := fun k ↦ by
      rw [hΦ_eq, Matrix.smul_mul, Matrix.smul_mul, frobeniusNormSq_smul, Matrix.one_mul]
      have hG : frobeniusNormSq (G * W k) = 4 := by
        fin_cases k <;>
          (simp only [frobeniusNormSq_def, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply,
            G, witness_G_apply, W]; norm_num)
      rw [hG]; norm_num
    rw [hΦ_norm, hGW 0, hGW 1]; norm_num
  have hcov : ∀ k : Fin 2,
      (interferenceNoiseCov (4 / 5) (1 / 10) (1 / 100) G (H k) Φ W k).PosDef ∧
      (totalSignalCov (4 / 5) (1 / 10) (1 / 100) G (H k) Φ W k).PosDef := fun k ↦
    ⟨interferenceNoiseCov_posDef (4 / 5) (1 / 10) (by norm_num) G (H k) Φ W k,
      totalSignalCov_posDef (4 / 5) (1 / 10) (by norm_num) G (H k) Φ W k⟩
  have hrate : 0 < weightedSumRate (4 / 5) (1 / 10) (fun _ ↦ 1 / 100) (fun _ ↦ 1) G H Φ W := by
    rw [weightedSumRate_def, Fin.sum_univ_two]
    simp only [one_mul]
    have hr1 : 0 ≤ achievableRate (4 / 5) (1 / 10) (1 / 100) G (H 1) Φ W 1 :=
      achievableRate_nonneg (4 / 5) (1 / 10) (by norm_num) G (H 1) Φ W 1
    have hr0 : 0 < achievableRate (4 / 5) (1 / 10) (1 / 100) G (H 0) Φ W 0 := by
      rw [achievableRate_def, det_one_add_sinrMatrix_eq]
      let S₀ := desiredChannelMatrix (4 / 5) G (H 0) Φ (W 0)
      let V₀ := interferenceNoiseCov (4 / 5) (1 / 10) (1 / 100) G (H 0) Φ W 0
      let B := S₀ᴴ * V₀⁻¹ * S₀
      have hB_psd : B.PosSemidef := (hcov 0).1.inv.posSemidef.conjTranspose_mul_mul_same S₀
      let v : Fin 2 → ℂ := S₀ *ᵥ ![1, 0]
      have hv0 : v 0 = (32 / 5 : ℂ) := by
        simp only [v, S₀, desiredChannelMatrix_def, hΦ_eq, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two, Matrix.smul_apply, Matrix.mul_apply, H,
          Matrix.conjTranspose_conjTranspose, ↓reduceIte, witness_H0_apply, G, witness_G_apply,
          Matrix.one_apply, W]
        norm_num
      have hv_ne : v ≠ 0 := fun hzero ↦ by
        have h0 := congrFun hzero 0
        rw [hv0, Pi.zero_apply] at h0; norm_num at h0
      have hB00_pos : 0 < (B 0 0).re := by
        have hB00_eq : B 0 0 = star v ⬝ᵥ (V₀⁻¹ *ᵥ v) := by
          simp only [B, v, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one, mul_zero, add_zero]
          ring
        rw [hB00_eq]; exact posDef_re_quad_pos (hcov 0).1.inv hv_ne
      have hB_tr_pos : 0 < B.trace.re := by
        rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Complex.add_re]
        linarith [posDef_re_diag_nonneg hB_psd 1]
      exact Real.log_pos (posDef_one_add_det_fin2_gt_one hB_psd hB_tr_pos)
    linarith
  have hcirc : blockAmpCircuitPower 4 2 (1 / 10) (3 / 10) <
      elementAmpCircuitPower 4 (1 / 10) (3 / 10) := by
    rw [blockAmpCircuitPower_def, elementAmpCircuitPower_def]; norm_num
  exact ⟨ha_gt, hBS, hITS, hcov, hrate, hcirc⟩

end Papers.arxiv_2206_13801
