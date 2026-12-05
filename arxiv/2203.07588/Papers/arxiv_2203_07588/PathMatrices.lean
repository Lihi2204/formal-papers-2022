module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou, "When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case",
arXiv:2203.07588 (v1), https://arxiv.org/abs/2203.07588. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07588.OtfsTransforms
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Vectorized Delay-Doppler Path Matrices, Unitary Identities, and Signal Models

This module formalizes the vectorized delay-Doppler (DD) single-path basis matrices
$\mathbf{T}_{pq}^{(i)} = (\mathbf{F}_N \otimes \mathbf{I}_M) \boldsymbol{\Pi}^{\ell_{pq,i}}
\boldsymbol{\Delta}^{\nu_{pq,i}} (\mathbf{F}_N^\dagger \otimes \mathbf{I}_M)$, their unitarity,
off-delay diagonal vanishing, and row-sum/row-$\ell^2$ norm identities, the path-overlap
coefficients $\chi_{pq,ij}(r)$, $\kappa_{pq,ij}(r)$, and $\tilde{\kappa}_{pq,ij}(r)$, the
effective DD channel matrix $\mathbf{H}_{pq}$, and the vectorized uplink and downlink cell-free
massive MIMO signal models from Sections II-A, II-B, III, and IV of arXiv:2203.07588v1 under
standard Lean axioms.

## Main declarations

* `otfsKronDft`: Kronecker-product unitary DFT matrix $\mathbf{F}_N \otimes \mathbf{I}_M$ on
  `Fin (N * M)` built from canonical `Matrix.dftMatrix`.
* `cyclicShiftPerm`, `permToMatrix`, `otfsPermMatrix`, `otfsDopplerMatrix`, `otfsPathMatrix`:
  cyclic delay-shift permutation matrix $\boldsymbol{\Pi}$, diagonal Doppler modulation matrix
  $\boldsymbol{\Delta}^\nu$, and single-path basis matrix $\mathbf{T}_{pq}^{(i)}$.
* `otfsPathMatrix_mul_conjTranspose`, `conjTranspose_mul_otfsPathMatrix`: two-sided unitarity
  $\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq}^{(i)})^\dagger = \mathbf{I}_{NM} =
  (\mathbf{T}_{pq}^{(i)})^\dagger \mathbf{T}_{pq}^{(i)}$.
* `otfsPathMatrix_mul_conjTranspose_diag_eq_zero`: diagonal vanishing of
  $\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq'}^{(j)})^\dagger$ when $\ell_1 \not\equiv \ell_2 \pmod M$.
* `norm_sum_otfsPathMatrix_mul_conjTranspose_sq_eq_one`,
  `sum_norm_sq_otfsPathMatrix_mul_conjTranspose_eq_one`: unit row-sum modulus squared and unit
  row-$\ell^2$ energy of $\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq'}^{(j)})^\dagger$.
* `otfsChi`, `otfsKappa`, `otfsKappaRowL2`: diagonal and off-diagonal path-overlap coefficients
  $\chi_{pq,ij}(r)$, $\kappa_{pq,ij}(r)$, and $\tilde{\kappa}_{pq,ij}(r)$ with partition identities.
* `otfsChannelMatrix`, `OtfsPath.basisMatrix`, `uplinkReceivedVec`, `downlinkTransmitVec`,
  `downlinkReceivedVec`, `downlinkReceivedVec_eq_desired_add_interUser`: effective DD channel
  matrix and vectorized uplink/downlink signal models.
* `trace_conjTranspose_mul_otfsPathMatrix`: Gram-matrix trace identity
  $\mathrm{tr}((\mathbf{T}_{pq}^{(i)})^\dagger \mathbf{T}_{pq}^{(i)}) = NM$.

## Source correspondence

* `ICC-2022_CameraReady.tex` (arXiv:2203.07588v1):
  - Eq. (8) & Eq. (9): `otfsKronDft`, `otfsPermMatrix`, `otfsDopplerMatrix`, `otfsPathMatrix`,
    `otfsChannelMatrix`, `OtfsPath.basisMatrix`, `otfsChannelMatrix_eq_sum_paths`,
    `uplinkReceivedVec`.
  -  (Lemma 1): `otfsPathMatrix_mul_conjTranspose`,
    `conjTranspose_mul_otfsPathMatrix`, `trace_conjTranspose_mul_otfsPathMatrix`.
  -  (Lemma 2): `otfsPathMatrix_mul_conjTranspose_diag_eq_zero`.
  -  (Lemma 3): `norm_sum_otfsPathMatrix_mul_conjTranspose_sq_eq_one`,
    `sum_norm_sq_otfsPathMatrix_mul_conjTranspose_eq_one`.
  - Eq. (19) & : `downlinkTransmitVec`, `downlinkReceivedVec`,
    `downlinkReceivedVec_eq_desired_add_interUser`.
  - Theorem 1: `otfsChi`, `otfsKappa`, `otfsKappaRowL2`,
    `otfsChannelMatrix_mul_conjTranspose_apply`,
    `otfsChannelMatrix_mul_conjTranspose_diag_eq_self_add_offDiag`,
    `otfsChi_add_otfsKappa_eq_one_of_pairwise_ne_delay`, `otfsChi_add_otfsKappaRowL2_eq_one`.

## Formalization notes

None in this module (see `Papers/arxiv_2203_07588/README.md` under `## Formalization Notes`).
-/

public section

open scoped BigOperators Matrix Kronecker

namespace Papers.arxiv_2203_07588

/-! ### Private Modular Arithmetic Helpers -/

private lemma finEquiv_apply_eq_natCast_val (X : ℕ) [NeZero X] (k : Fin X) :
    ZMod.finEquiv X k = (k.val : ZMod X) := by
  cases X with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) k)).symm

private lemma mul_natCast_finEquiv_symm_add (N M : ℕ) [NeZero N] (a b : ℕ) :
    (M : ZMod (N * M)) *
        (((ZMod.finEquiv N).symm ((a : ZMod N) + (b : ZMod N))).val : ZMod (N * M)) =
      (M : ZMod (N * M)) * ((a + b : ℕ) : ZMod (N * M)) := by
  let u : Fin N := (ZMod.finEquiv N).symm ((a : ZMod N) + (b : ZMod N))
  have hu : (u.val : ZMod N) = ((a + b : ℕ) : ZMod N) := by
    rw [← finEquiv_apply_eq_natCast_val]
    dsimp [u]
    rw [RingEquiv.apply_symm_apply, Nat.cast_add]
  have hval : u.val = (a + b) % N := by
    have hv := congrArg ZMod.val hu
    rwa [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast] at hv
  have hdiv : M * (a + b) = M * u.val + (N * M) * ((a + b) / N) := by
    have h1 := (Nat.mod_add_div (a + b) N).symm
    rw [← hval] at h1
    calc
      M * (a + b) = M * (u.val + N * ((a + b) / N)) := by rw [← h1]
      _ = M * u.val + (N * M) * ((a + b) / N) := by ring
  have hcast := congrArg (fun t : ℕ ↦ (t : ZMod (N * M))) hdiv
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul (N * M),
    ZMod.natCast_self (N * M), zero_mul, add_zero] at hcast
  exact hcast.symm

/-! ### Kronecker DFT, Delay-Shift Permutation, and Doppler Phase Matrices -/

/-- The vectorized Kronecker-product DFT matrix
$\mathbf{F}_N \otimes \mathbf{I}_M \in \mathbb{C}^{(NM) \times (NM)}$, indexed on `Fin (N * M)`
via `finProdFinEquiv : Fin N × Fin M ≃ Fin (N * M)`. -/
noncomputable def otfsKronDft (N M : ℕ) : Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.dftMatrix N ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ))

/-- Definitional formula for `otfsKronDft`. -/
theorem otfsKronDft_def (N M : ℕ) :
    otfsKronDft N M =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.dftMatrix N ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) := by rfl

/-- Evaluation of `otfsKronDft` at product indices `finProdFinEquiv (n₁, m₁)` and
`finProdFinEquiv (n₂, m₂)`. -/
@[simp]
theorem otfsKronDft_finProdFinEquiv (N M : ℕ) (n₁ n₂ : Fin N) (m₁ m₂ : Fin M) :
    otfsKronDft N M (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (n₂, m₂)) =
      Matrix.dftMatrix N n₁ n₂ * (if m₁ = m₂ then 1 else 0) := by
  simp [otfsKronDft_def, Matrix.one_apply]

/-- Evaluation of `(otfsKronDft N M)ᴴ` at product indices `finProdFinEquiv (n₁, m₁)` and
`finProdFinEquiv (n₂, m₂)`. -/
theorem otfsKronDft_conjTranspose_finProdFinEquiv (N M : ℕ) (n₁ n₂ : Fin N) (m₁ m₂ : Fin M) :
    (otfsKronDft N M)ᴴ (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (n₂, m₂)) =
      (Matrix.dftMatrix N)ᴴ n₁ n₂ * (if m₁ = m₂ then 1 else 0) := by
  rw [Matrix.conjTranspose_apply, otfsKronDft_finProdFinEquiv, star_mul',
    ← Matrix.conjTranspose_apply]
  congr 1
  by_cases h : m₁ = m₂
  · subst h; simp
  · have h' : m₂ ≠ m₁ := Ne.symm h
    simp [h, h']

/-- Right unitarity of $\mathbf{F}_N \otimes \mathbf{I}_M$:
$(\mathbf{F}_N \otimes \mathbf{I}_M)(\mathbf{F}_N \otimes \mathbf{I}_M)^\dagger =
\mathbf{I}_{NM}$. -/
@[simp]
theorem otfsKronDft_mul_conjTranspose (N M : ℕ) [NeZero N] :
    otfsKronDft N M * (otfsKronDft N M)ᴴ = 1 := by
  rw [otfsKronDft_def, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, dftMatrix_mul_conjTranspose, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Left unitarity of $\mathbf{F}_N \otimes \mathbf{I}_M$:
$(\mathbf{F}_N \otimes \mathbf{I}_M)^\dagger(\mathbf{F}_N \otimes \mathbf{I}_M) =
\mathbf{I}_{NM}$. -/
@[simp]
theorem conjTranspose_mul_otfsKronDft (N M : ℕ) [NeZero N] :
    (otfsKronDft N M)ᴴ * otfsKronDft N M = 1 := by
  rw [otfsKronDft_def, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.dftMatrix_conjTranspose_mul_self, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Cyclic shift permutation $r \mapsto (r + 1) \bmod n$ on `Fin n`, realized via addition by
$1$ on `ZMod n` when $n > 0$. -/
def cyclicShiftPerm : ∀ n : ℕ, Equiv.Perm (Fin n)
  | 0 => Equiv.refl (Fin 0)
  | m + 1 =>
    ((ZMod.finEquiv (m + 1)).toEquiv.trans (Equiv.addRight (1 : ZMod (m + 1)))).trans
      (ZMod.finEquiv (m + 1)).toEquiv.symm

/-- For nonzero $n$, `cyclicShiftPerm n` is conjugate to `Equiv.addRight (1 : ZMod n)` via
`ZMod.finEquiv n`. -/
theorem cyclicShiftPerm_eq (n : ℕ) [NeZero n] :
    cyclicShiftPerm n =
      ((ZMod.finEquiv n).toEquiv.trans (Equiv.addRight (1 : ZMod n))).trans
        (ZMod.finEquiv n).toEquiv.symm := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- Action of `cyclicShiftPerm n` in `ZMod n` coordinates:
$\mathrm{finEquiv}(n)(\sigma(r)) = \mathrm{finEquiv}(n)(r) + 1$. -/
@[simp]
theorem finEquiv_cyclicShiftPerm_apply (n : ℕ) [NeZero n] (r : Fin n) :
    ZMod.finEquiv n (cyclicShiftPerm n r) = (r.val : ZMod n) + 1 := by
  rw [cyclicShiftPerm_eq]
  change ZMod.finEquiv n ((ZMod.finEquiv n).symm (ZMod.finEquiv n r + 1)) = (r.val : ZMod n) + 1
  rw [RingEquiv.apply_symm_apply, finEquiv_apply_eq_natCast_val]

/-- Action of the $\ell$-th power of `cyclicShiftPerm n` in `ZMod n` coordinates:
$\mathrm{finEquiv}(n)(\sigma^\ell(r)) = r + \ell \pmod n$. -/
@[simp]
theorem finEquiv_cyclicShiftPerm_pow_apply (n : ℕ) [NeZero n] (ℓ : ℕ) (r : Fin n) :
    ZMod.finEquiv n (((cyclicShiftPerm n) ^ ℓ) r) = (r.val : ZMod n) + (ℓ : ZMod n) := by
  induction ℓ generalizing r with
  | zero => simp [finEquiv_apply_eq_natCast_val]
  | succ ℓ ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finEquiv_cyclicShiftPerm_apply,
      ← finEquiv_apply_eq_natCast_val, ih, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Action of the inverse $\ell$-th power `((cyclicShiftPerm n) ^ ℓ)⁻¹` in `ZMod n` coordinates:
$\mathrm{finEquiv}(n)(\sigma^{-\ell}(r)) = r - \ell \pmod n$. -/
theorem finEquiv_cyclicShiftPerm_pow_inv_apply (n : ℕ) [NeZero n] (ℓ : ℕ) (r : Fin n) :
    ZMod.finEquiv n (((cyclicShiftPerm n) ^ ℓ)⁻¹ r) = (r.val : ZMod n) - (ℓ : ZMod n) := by
  have h := finEquiv_cyclicShiftPerm_pow_apply n ℓ (((cyclicShiftPerm n) ^ ℓ)⁻¹ r)
  have hcancel : ((cyclicShiftPerm n) ^ ℓ) (((cyclicShiftPerm n) ^ ℓ)⁻¹ r) = r :=
    Equiv.apply_symm_apply ((cyclicShiftPerm n) ^ ℓ) r
  rw [hcancel, finEquiv_apply_eq_natCast_val n r,
    ← finEquiv_apply_eq_natCast_val n (((cyclicShiftPerm n) ^ ℓ)⁻¹ r)] at h
  exact eq_sub_of_add_eq h.symm

/-- The $n \times n$ complex permutation matrix associated with a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\;n)$, with $(r, r')$-entry equal to $1$ if
$\sigma(r') = r$ and $0$ otherwise. -/
def permToMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r r' ↦ if σ r' = r then 1 else 0

/-- Definitional formula for `permToMatrix`. -/
theorem permToMatrix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permToMatrix σ = Matrix.of fun r r' ↦ if σ r' = r then 1 else 0 := by rfl

/-- Entrywise evaluation of `permToMatrix`. -/
@[simp, grind =]
theorem permToMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (r r' : Fin n) :
    permToMatrix σ r r' = if σ r' = r then 1 else 0 := by rfl

/-- The identity permutation maps to the identity matrix under `permToMatrix`. -/
@[simp]
theorem permToMatrix_one {n : ℕ} : permToMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext r r'; simp [permToMatrix_apply, Matrix.one_apply, eq_comm]

/-- `permToMatrix` is a multiplicative homomorphism from `Equiv.Perm (Fin n)` to
`Matrix (Fin n) (Fin n) ℂ`. -/
theorem permToMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permToMatrix σ * permToMatrix τ = permToMatrix (σ * τ) := by
  ext r r'
  simp only [Matrix.mul_apply, permToMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- Powers of a permutation matrix coincide with the permutation matrix of the power:
$(\mathbf{P}_\sigma)^\ell = \mathbf{P}_{\sigma^\ell}$. -/
theorem permToMatrix_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    (permToMatrix σ) ^ ℓ = permToMatrix (σ ^ ℓ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [pow_succ, pow_succ, ih, permToMatrix_mul]

/-- The conjugate transpose of a permutation matrix is the permutation matrix of the inverse
permutation: $\mathbf{P}_\sigma^\dagger = \mathbf{P}_{\sigma^{-1}}$. -/
@[simp]
theorem permToMatrix_conjTranspose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToMatrix σ)ᴴ = permToMatrix (σ⁻¹) := by
  ext r r'
  rw [Matrix.conjTranspose_apply, permToMatrix_apply, permToMatrix_apply]
  have hiff : σ r = r' ↔ σ⁻¹ r' = r := by
    change σ r = r' ↔ σ.symm r' = r; rw [Equiv.symm_apply_eq, eq_comm]
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · exact star_zero ℂ

/-- Explicit entrywise evaluation of a permutation-conjugated diagonal matrix
$\mathbf{P}_\sigma \mathrm{diag}(d) \mathbf{P}_\tau^\dagger$. -/
theorem permToMatrix_mul_diagonal_mul_conjTranspose {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (s₁ s₂ : Fin n) :
    (permToMatrix σ * Matrix.diagonal d * (permToMatrix τ)ᴴ) s₁ s₂ =
      if σ⁻¹ s₁ = τ⁻¹ s₂ then d (σ⁻¹ s₁) else 0 := by
  rw [Matrix.mul_apply]
  have hleft : ∀ u : Fin n,
      (permToMatrix σ * Matrix.diagonal d) s₁ u = if u = σ⁻¹ s₁ then d (σ⁻¹ s₁) else 0 := by
    intro u
    simp only [Matrix.mul_apply, permToMatrix_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hiff : σ u = s₁ ↔ u = σ⁻¹ s₁ := by
      change σ u = s₁ ↔ u = σ.symm s₁; rw [Equiv.eq_symm_apply]
    split_ifs with h1 h2 h2
    · rw [h2, one_mul]
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · exact zero_mul _
  simp only [hleft, permToMatrix_conjTranspose, permToMatrix_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (σ⁻¹ s₁)]
  simp only [Finset.mem_univ, ↓reduceIte]
  split_ifs with h1 h2 h2
  · exact mul_one _
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · exact mul_zero _

/-- The $NM \times NM$ delay-shift permutation matrix $\boldsymbol{\Pi}$ representing a single
cyclic delay shift on `Fin (N * M)`. -/
def otfsPermMatrix (N M : ℕ) : Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
  permToMatrix (cyclicShiftPerm (N * M))

/-- Definitional formula for `otfsPermMatrix`. -/
theorem otfsPermMatrix_def (N M : ℕ) :
    otfsPermMatrix N M = permToMatrix (cyclicShiftPerm (N * M)) := by rfl

/-- The $NM \times NM$ diagonal Doppler phase-modulation matrix
$\boldsymbol{\Delta}^\nu = \mathrm{diag}\bigl(e^{j 2\pi r \nu / (NM)}\bigr)_{r=0,\dots,NM-1}$. -/
noncomputable def otfsDopplerMatrix (N M : ℕ) (ν : ℝ) :
    Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
  Matrix.diagonal fun r : Fin (N * M) ↦
    Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (ν : ℂ) / ((N * M : ℕ) : ℂ))

/-- Definitional formula for `otfsDopplerMatrix`. -/
theorem otfsDopplerMatrix_def (N M : ℕ) (ν : ℝ) :
    otfsDopplerMatrix N M ν =
      Matrix.diagonal fun r : Fin (N * M) ↦
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (ν : ℂ) / ((N * M : ℕ) : ℂ)) := by
  rfl

/-- At zero Doppler shift $\nu = 0$, $\boldsymbol{\Delta}^0 = \mathbf{I}_{NM}$. -/
@[simp]
theorem otfsDopplerMatrix_zero (N M : ℕ) : otfsDopplerMatrix N M 0 = 1 := by
  rw [otfsDopplerMatrix_def]; simp

/-- Every diagonal phase factor of `otfsDopplerMatrix` has unit complex norm. -/
theorem norm_otfsDopplerMatrix_diag (N M : ℕ) (ν : ℝ) (r : Fin (N * M)) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (ν : ℂ) / ((N * M : ℕ) : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (r.val : ℂ) * (ν : ℂ) / ((N * M : ℕ) : ℂ) =
      (((2 * Real.pi * (r.val : ℝ) * ν / ((N * M : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Conjugate-transpose product law for Doppler diagonal matrices:
$\boldsymbol{\Delta}^{\nu_1} (\boldsymbol{\Delta}^{\nu_2})^\dagger =
\boldsymbol{\Delta}^{\nu_1 - \nu_2}$. -/
theorem otfsDopplerMatrix_mul_conjTranspose (N M : ℕ) (ν₁ ν₂ : ℝ) :
    otfsDopplerMatrix N M ν₁ * (otfsDopplerMatrix N M ν₂)ᴴ =
      otfsDopplerMatrix N M (ν₁ - ν₂) := by
  rw [otfsDopplerMatrix_def, otfsDopplerMatrix_def, otfsDopplerMatrix_def,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; ext r
  change
    Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (ν₁ : ℂ) / ((N * M : ℕ) : ℂ)) *
      starRingEnd ℂ
        (Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (ν₂ : ℂ) / ((N * M : ℕ) : ℂ))) =
      Complex.exp
        (2 * Real.pi * Complex.I * (r.val : ℂ) * ((ν₁ - ν₂ : ℝ) : ℂ) / ((N * M : ℕ) : ℂ))
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Complex.ofReal_sub]
  ring

/-- Right unitarity of `otfsDopplerMatrix`:
$\boldsymbol{\Delta}^\nu (\boldsymbol{\Delta}^\nu)^\dagger = \mathbf{I}_{NM}$. -/
@[simp]
theorem otfsDopplerMatrix_mul_conjTranspose_self (N M : ℕ) (ν : ℝ) :
    otfsDopplerMatrix N M ν * (otfsDopplerMatrix N M ν)ᴴ = 1 := by
  rw [otfsDopplerMatrix_mul_conjTranspose, sub_self, otfsDopplerMatrix_zero]

/-- Left unitarity of `otfsDopplerMatrix`:
$(\boldsymbol{\Delta}^\nu)^\dagger \boldsymbol{\Delta}^\nu = \mathbf{I}_{NM}$. -/
@[simp]
theorem conjTranspose_mul_otfsDopplerMatrix_self (N M : ℕ) (ν : ℝ) :
    (otfsDopplerMatrix N M ν)ᴴ * otfsDopplerMatrix N M ν = 1 := by
  have hcomm : (otfsDopplerMatrix N M ν)ᴴ * otfsDopplerMatrix N M ν =
      otfsDopplerMatrix N M ν * (otfsDopplerMatrix N M ν)ᴴ := by
    rw [otfsDopplerMatrix_def, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext r; exact mul_comm _ _
  rw [hcomm, otfsDopplerMatrix_mul_conjTranspose_self]

/-! ### Single-Path Basis Matrix and Unitary / Structural Identities -/

/-- Single-path effective delay-Doppler basis matrix
$\mathbf{T}_{pq}^{(i)} = (\mathbf{F}_N \otimes \mathbf{I}_M) \boldsymbol{\Pi}^\ell
\boldsymbol{\Delta}^\nu (\mathbf{F}_N^\dagger \otimes \mathbf{I}_M) \in
\mathbb{C}^{(NM) \times (NM)}$ for integer delay tap $\ell$ and total normalized Doppler shift
$\nu = k_{pq,i} + \kappa_{pq,i}$. -/
noncomputable def otfsPathMatrix (N M : ℕ) (ℓ : ℕ) (ν : ℝ) :
    Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
  otfsKronDft N M * (otfsPermMatrix N M) ^ ℓ * otfsDopplerMatrix N M ν * (otfsKronDft N M)ᴴ

/-- Definitional formula for `otfsPathMatrix`. -/
theorem otfsPathMatrix_def (N M : ℕ) (ℓ : ℕ) (ν : ℝ) :
    otfsPathMatrix N M ℓ ν =
      otfsKronDft N M * (otfsPermMatrix N M) ^ ℓ * otfsDopplerMatrix N M ν *
        (otfsKronDft N M)ᴴ := by rfl

/-- Product formula for two single-path delay-Doppler basis matrices
$\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq'}^{(j)})^\dagger$. -/
theorem otfsPathMatrix_mul_conjTranspose_eq (N M : ℕ) [NeZero N]
    (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) :
    otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ =
      otfsKronDft N M *
        (permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ₁) *
          otfsDopplerMatrix N M (ν₁ - ν₂) *
          (permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ₂))ᴴ) *
        (otfsKronDft N M)ᴴ := by
  rw [otfsPathMatrix_def, otfsPathMatrix_def, otfsPermMatrix_def, permToMatrix_pow,
    permToMatrix_pow]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hassoc :
      otfsKronDft N M * permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ₁) *
          otfsDopplerMatrix N M ν₁ * (otfsKronDft N M)ᴴ *
          (otfsKronDft N M * ((otfsDopplerMatrix N M ν₂)ᴴ *
            ((permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ₂))ᴴ * (otfsKronDft N M)ᴴ))) =
        otfsKronDft N M * (permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ₁) *
          (otfsDopplerMatrix N M ν₁ *
            (((otfsKronDft N M)ᴴ * otfsKronDft N M) * (otfsDopplerMatrix N M ν₂)ᴴ)) *
          (permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ₂))ᴴ) * (otfsKronDft N M)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, conjTranspose_mul_otfsKronDft, Matrix.one_mul, otfsDopplerMatrix_mul_conjTranspose]

/-- Right unitarity of the single-path basis matrix:
$\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq}^{(i)})^\dagger = \mathbf{I}_{NM}$. -/
@[simp]
theorem otfsPathMatrix_mul_conjTranspose (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ) :
    otfsPathMatrix N M ℓ ν * (otfsPathMatrix N M ℓ ν)ᴴ = 1 := by
  rw [otfsPathMatrix_mul_conjTranspose_eq, sub_self, otfsDopplerMatrix_zero, Matrix.mul_one,
    permToMatrix_conjTranspose, permToMatrix_mul, mul_inv_cancel, permToMatrix_one,
    Matrix.mul_one, otfsKronDft_mul_conjTranspose]

/-- Left unitarity of the single-path basis matrix:
$(\mathbf{T}_{pq}^{(i)})^\dagger \mathbf{T}_{pq}^{(i)} = \mathbf{I}_{NM}$. -/
@[simp]
theorem conjTranspose_mul_otfsPathMatrix (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ) :
    (otfsPathMatrix N M ℓ ν)ᴴ * otfsPathMatrix N M ℓ ν = 1 := by
  rw [otfsPathMatrix_def, otfsPermMatrix_def, permToMatrix_pow]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h1 :
      otfsKronDft N M * ((otfsDopplerMatrix N M ν)ᴴ *
          ((permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ))ᴴ * (otfsKronDft N M)ᴴ)) *
        (otfsKronDft N M * permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ) *
          otfsDopplerMatrix N M ν * (otfsKronDft N M)ᴴ) =
      otfsKronDft N M * ((otfsDopplerMatrix N M ν)ᴴ *
        ((permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ))ᴴ *
          (((otfsKronDft N M)ᴴ * otfsKronDft N M) *
            permToMatrix ((cyclicShiftPerm (N * M)) ^ ℓ))) *
        otfsDopplerMatrix N M ν) * (otfsKronDft N M)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, conjTranspose_mul_otfsKronDft, Matrix.one_mul, permToMatrix_conjTranspose,
    permToMatrix_mul, inv_mul_cancel, permToMatrix_one, Matrix.mul_one,
    conjTranspose_mul_otfsDopplerMatrix_self, Matrix.mul_one, otfsKronDft_mul_conjTranspose]

/-- The matrix trace of $(\mathbf{T}_{pq}^{(i)})^\dagger \mathbf{T}_{pq}^{(i)}$ equals $NM$. -/
theorem trace_conjTranspose_mul_otfsPathMatrix (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ) :
    Matrix.trace ((otfsPathMatrix N M ℓ ν)ᴴ * otfsPathMatrix N M ℓ ν) = ((N * M : ℕ) : ℂ) := by
  rw [conjTranspose_mul_otfsPathMatrix, Matrix.trace_one, Fintype.card_fin]

/-- Entrywise expansion of the Kronecker-DFT conjugation
$(\mathbf{F}_N \otimes \mathbf{I}_M) \mathbf{W} (\mathbf{F}_N \otimes \mathbf{I}_M)^\dagger$
at product indices `finProdFinEquiv (k₁, m₁)` and `finProdFinEquiv (k₂, m₂)`. -/
theorem otfsKronDft_mul_mul_conjTranspose_apply (N M : ℕ)
    (W : Matrix (Fin (N * M)) (Fin (N * M)) ℂ) (k₁ k₂ : Fin N) (m₁ m₂ : Fin M) :
    (otfsKronDft N M * W * (otfsKronDft N M)ᴴ)
        (finProdFinEquiv (k₁, m₁)) (finProdFinEquiv (k₂, m₂)) =
      ∑ n₁ : Fin N, ∑ n₂ : Fin N,
        Matrix.dftMatrix N k₁ n₁ *
          W (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (n₂, m₂)) *
          (Matrix.dftMatrix N)ᴴ n₂ k₂ := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, otfsKronDft_conjTranspose_finProdFinEquiv,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hleft : ∀ n₂ : Fin N,
      (otfsKronDft N M * W) (finProdFinEquiv (k₁, m₁)) (finProdFinEquiv (n₂, m₂)) =
        ∑ n₁ : Fin N, Matrix.dftMatrix N k₁ n₁ *
          W (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (n₂, m₂)) := by
    intro n₂
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type, otfsKronDft_finProdFinEquiv, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hleft, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Row-sum reduction for the Kronecker-DFT conjugation
$(\mathbf{F}_N \otimes \mathbf{I}_M) \mathbf{W} (\mathbf{F}_N \otimes \mathbf{I}_M)^\dagger$
along row `finProdFinEquiv (k₁, m₁)`. -/
theorem sum_row_otfsKronDft_mul_mul_conjTranspose (N M : ℕ) [NeZero N]
    (W : Matrix (Fin (N * M)) (Fin (N * M)) ℂ) (k₁ : Fin N) (m₁ : Fin M) :
    ∑ r' : Fin (N * M),
        (otfsKronDft N M * W * (otfsKronDft N M)ᴴ) (finProdFinEquiv (k₁, m₁)) r' =
      (Real.sqrt N : ℂ) *
        ∑ n₁ : Fin N, Matrix.dftMatrix N k₁ n₁ *
          ∑ m₂ : Fin M, W (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (0, m₂)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [otfsKronDft_mul_mul_conjTranspose_apply]
  rw [Finset.sum_comm]
  have hstep : ∀ m₂ : Fin M,
      (∑ x : Fin N, ∑ n₁ : Fin N, ∑ n₂ : Fin N, Matrix.dftMatrix N k₁ n₁ *
          W (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (n₂, m₂)) * (Matrix.dftMatrix N)ᴴ n₂ x) =
        ∑ n₁ : Fin N, (Real.sqrt N : ℂ) *
          (Matrix.dftMatrix N k₁ n₁ * W (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (0, m₂))) := by
    intro m₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ n₂ : Fin N,
        (∑ x : Fin N, Matrix.dftMatrix N k₁ n₁ *
            W (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (n₂, m₂)) * (Matrix.dftMatrix N)ᴴ n₂ x) =
          if n₂ = 0 then
            (Real.sqrt N : ℂ) *
              (Matrix.dftMatrix N k₁ n₁ * W (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (0, m₂)))
          else 0 := by
      intro n₂
      rw [← Finset.mul_sum, sum_conjTranspose_dftMatrix_row]
      have hn₂ : n₂.val = 0 ↔ n₂ = 0 := by rw [Fin.ext_iff, Fin.val_zero]
      split_ifs with h1 h2 h2
      · subst h2; ring
      · exact (h2 (hn₂.mp h1)).elim
      · exact (h1 (hn₂.mpr h2)).elim
      · ring
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hstep]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- For any two paths whose integer delay indices $\ell_1, \ell_2$ are distinct modulo $M$,
every diagonal entry of $\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq'}^{(j)})^\dagger$ vanishes:
$\bigl[\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq'}^{(j)})^\dagger\bigr]_{(r,r)} = 0$. -/
theorem otfsPathMatrix_mul_conjTranspose_diag_eq_zero (N M : ℕ) [NeZero N] [NeZero M]
    (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (hℓ : (ℓ₁ : ZMod M) ≠ (ℓ₂ : ZMod M)) (r : Fin (N * M)) :
    (otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r = 0 := by
  have : NeZero (N * M) := NeZero.mul
  obtain ⟨⟨k, m⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [otfsPathMatrix_mul_conjTranspose_eq, otfsKronDft_mul_mul_conjTranspose_apply]
  refine Finset.sum_eq_zero fun n₁ _ ↦ Finset.sum_eq_zero fun n₂ _ ↦ ?_
  rw [otfsDopplerMatrix_def, permToMatrix_mul_diagonal_mul_conjTranspose]
  have hne : ((cyclicShiftPerm (N * M)) ^ ℓ₁)⁻¹ (finProdFinEquiv (n₁, m)) ≠
      ((cyclicShiftPerm (N * M)) ^ ℓ₂)⁻¹ (finProdFinEquiv (n₂, m)) := by
    intro heq
    have h1 := congrArg (ZMod.finEquiv (N * M)) heq
    rw [finEquiv_cyclicShiftPerm_pow_inv_apply, finEquiv_cyclicShiftPerm_pow_inv_apply] at h1
    have h2 := congrArg (ZMod.castHom (dvd_mul_left M N) (ZMod M)) h1
    simp only [finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, map_sub, map_add, map_mul,
      map_natCast, ZMod.natCast_self, zero_mul, add_zero] at h2
    exact hℓ (by linear_combination -h2)
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, zero_mul]

/-- For any two single-path delay-Doppler basis matrices $\mathbf{T}_{pq}^{(i)}$ and
$\mathbf{T}_{pq'}^{(j)}$ and any row $r$, the squared modulus of the $r$-th row sum of
$\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq'}^{(j)})^\dagger$ equals $1$:
$\bigl|\sum_{r'=0}^{NM-1} \bigl[\mathbf{T}_{pq}^{(i)}
(\mathbf{T}_{pq'}^{(j)})^\dagger\bigr]_{(r,r')}\bigr|^2 = 1$. -/
theorem norm_sum_otfsPathMatrix_mul_conjTranspose_sq_eq_one (N M : ℕ) [NeZero N] [NeZero M]
    (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    ‖∑ r' : Fin (N * M),
        (otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r'‖ ^ 2 = 1 := by
  have : NeZero (N * M) := NeZero.mul
  obtain ⟨⟨k₁, m₁⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp_rw [otfsPathMatrix_mul_conjTranspose_eq]
  rw [sum_row_otfsKronDft_mul_mul_conjTranspose]
  let σ : Equiv.Perm (Fin (N * M)) := (cyclicShiftPerm (N * M)) ^ ℓ₁
  let τ : Equiv.Perm (Fin (N * M)) := (cyclicShiftPerm (N * M)) ^ ℓ₂
  let d : Fin (N * M) → ℂ := fun u ↦
    Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * ((ν₁ - ν₂ : ℝ) : ℂ) / ((N * M : ℕ) : ℂ))
  let δ : ZMod (N * M) := -(ℓ₁ : ZMod (N * M)) + (ℓ₂ : ZMod (N * M))
  let c₀ : Fin (N * M) := (ZMod.finEquiv (N * M)).symm ((m₁.val : ZMod (N * M)) + δ)
  let n₀ : Fin N := (finProdFinEquiv.symm c₀).1
  let m₀ : Fin M := (finProdFinEquiv.symm c₀).2
  let n₁_star : Fin N := (ZMod.finEquiv N).symm (-(n₀.val : ZMod N))
  have hc₀ : finProdFinEquiv (n₀, m₀) = c₀ := finProdFinEquiv.apply_symm_apply c₀
  have hshift : ∀ n₁ : Fin N, τ (σ⁻¹ (finProdFinEquiv (n₁, m₁))) =
      finProdFinEquiv ((ZMod.finEquiv N).symm ((n₀.val : ZMod N) + (n₁.val : ZMod N)), m₀) := by
    intro n₁
    apply (ZMod.finEquiv (N * M)).injective
    rw [finEquiv_cyclicShiftPerm_pow_apply, ← finEquiv_apply_eq_natCast_val,
      finEquiv_cyclicShiftPerm_pow_inv_apply, finEquiv_apply_eq_natCast_val,
      finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul, mul_natCast_finEquiv_symm_add, Nat.cast_add]
    have hc₀_val : (m₁.val : ZMod (N * M)) + δ =
        (m₀.val : ZMod (N * M)) + (M : ZMod (N * M)) * (n₀.val : ZMod (N * M)) := by
      have h1 : ZMod.finEquiv (N * M) c₀ = (m₁.val : ZMod (N * M)) + δ :=
        RingEquiv.apply_symm_apply (ZMod.finEquiv (N * M)) _
      rw [← h1, ← hc₀, finEquiv_apply_eq_natCast_val, finProdFinEquiv_apply_val,
        Nat.cast_add, Nat.cast_mul]
    calc
      ((m₁.val : ZMod (N * M)) + (M : ZMod (N * M)) * (n₁.val : ZMod (N * M))) -
          (ℓ₁ : ZMod (N * M)) + (ℓ₂ : ZMod (N * M)) =
        ((m₁.val : ZMod (N * M)) + δ) + (M : ZMod (N * M)) * (n₁.val : ZMod (N * M)) := by
        dsimp [δ]; ring
      _ = (m₀.val : ZMod (N * M)) +
          (M : ZMod (N * M)) * ((n₀.val : ZMod (N * M)) + (n₁.val : ZMod (N * M))) := by
        rw [hc₀_val]; ring
  have hcond : ∀ (n₁ : Fin N) (m₂ : Fin M),
      (σ⁻¹ (finProdFinEquiv (n₁, m₁)) = τ⁻¹ (finProdFinEquiv (0, m₂))) ↔
        (n₁ = n₁_star ∧ m₂ = m₀) := by
    intro n₁ m₂
    have hτ : (σ⁻¹ (finProdFinEquiv (n₁, m₁)) = τ⁻¹ (finProdFinEquiv (0, m₂))) ↔
        τ (σ⁻¹ (finProdFinEquiv (n₁, m₁))) = finProdFinEquiv (0, m₂) := by
      change σ⁻¹ (finProdFinEquiv (n₁, m₁)) = τ.symm (finProdFinEquiv (0, m₂)) ↔ _
      rw [Equiv.eq_symm_apply]
    rw [hτ, hshift n₁, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, @eq_comm _ m₀ m₂]
    refine and_congr_left' ⟨fun h0 ↦ ?_, ?_⟩
    · apply (ZMod.finEquiv N).injective
      have h1 := congrArg (ZMod.finEquiv N) h0
      rw [RingEquiv.apply_symm_apply, finEquiv_apply_eq_natCast_val, Fin.val_zero,
        Nat.cast_zero] at h1
      dsimp [n₁_star]
      rw [RingEquiv.apply_symm_apply, finEquiv_apply_eq_natCast_val,
        eq_neg_of_add_eq_zero_right h1]
    · rintro rfl
      apply (ZMod.finEquiv N).injective
      rw [RingEquiv.apply_symm_apply, ← finEquiv_apply_eq_natCast_val N n₁_star]
      dsimp [n₁_star]
      rw [RingEquiv.apply_symm_apply, add_neg_cancel, finEquiv_apply_eq_natCast_val,
        Fin.val_zero, Nat.cast_zero]
  have hinner : ∀ n₁ : Fin N,
      (∑ m₂ : Fin M,
          (permToMatrix σ * otfsDopplerMatrix N M (ν₁ - ν₂) * (permToMatrix τ)ᴴ)
            (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (0, m₂))) =
        if n₁ = n₁_star then d (σ⁻¹ (finProdFinEquiv (n₁_star, m₁))) else 0 := by
    intro n₁
    have hterm : ∀ m₂ : Fin M,
        (permToMatrix σ * otfsDopplerMatrix N M (ν₁ - ν₂) * (permToMatrix τ)ᴴ)
            (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (0, m₂)) =
          if m₂ = m₀ then
            (if n₁ = n₁_star then d (σ⁻¹ (finProdFinEquiv (n₁_star, m₁))) else 0)
          else 0 := by
      intro m₂
      rw [otfsDopplerMatrix_def, permToMatrix_mul_diagonal_mul_conjTranspose]
      change (if σ⁻¹ (finProdFinEquiv (n₁, m₁)) = τ⁻¹ (finProdFinEquiv (0, m₂)) then
          d (σ⁻¹ (finProdFinEquiv (n₁, m₁))) else 0) = _
      have hc := hcond n₁ m₂
      by_cases h1 : σ⁻¹ (finProdFinEquiv (n₁, m₁)) = τ⁻¹ (finProdFinEquiv (0, m₂))
      · obtain ⟨rfl, rfl⟩ := hc.mp h1; simp [h1]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
        symm
        split_ifs with hm hn
        · exact (h1 (hc.mpr ⟨hn, hm⟩)).elim
        · rfl
        · rfl
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_n₁ :
      (∑ n₁ : Fin N, Matrix.dftMatrix N k₁ n₁ *
          ∑ m₂ : Fin M, (permToMatrix σ * otfsDopplerMatrix N M (ν₁ - ν₂) * (permToMatrix τ)ᴴ)
            (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (0, m₂))) =
        Matrix.dftMatrix N k₁ n₁_star * d (σ⁻¹ (finProdFinEquiv (n₁_star, m₁))) := by
    have h1 : ∀ n₁ : Fin N,
        Matrix.dftMatrix N k₁ n₁ *
          (∑ m₂ : Fin M, (permToMatrix σ * otfsDopplerMatrix N M (ν₁ - ν₂) * (permToMatrix τ)ᴴ)
            (finProdFinEquiv (n₁, m₁)) (finProdFinEquiv (0, m₂))) =
          if n₁ = n₁_star then
            Matrix.dftMatrix N k₁ n₁_star * d (σ⁻¹ (finProdFinEquiv (n₁_star, m₁)))
          else 0 := by
      intro n₁
      rw [hinner n₁]
      split_ifs with h
      · rw [h]
      · exact mul_zero _
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum_n₁, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_dftMatrix_apply, norm_otfsDopplerMatrix_diag, mul_one,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))), one_pow]

/-- Unitary row $\ell^2$-norm identity for the product of two single-path delay-Doppler basis
matrices:
$\sum_{r'=0}^{NM-1} \bigl|\bigl[\mathbf{T}_{pq}^{(i)}
(\mathbf{T}_{pq'}^{(j)})^\dagger\bigr]_{(r,r')}\bigr|^2 = 1$. -/
theorem sum_norm_sq_otfsPathMatrix_mul_conjTranspose_eq_one (N M : ℕ) [NeZero N]
    (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    ∑ r' : Fin (N * M),
        ‖(otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r'‖ ^ 2 = 1 := by
  let A : Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
    otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ
  have hunit : A * Aᴴ = 1 := by
    dsimp [A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ *
          (otfsPathMatrix N M ℓ₂ ν₂ * (otfsPathMatrix N M ℓ₁ ν₁)ᴴ) =
        otfsPathMatrix N M ℓ₁ ν₁ * ((otfsPathMatrix N M ℓ₂ ν₂)ᴴ * otfsPathMatrix N M ℓ₂ ν₂) *
          (otfsPathMatrix N M ℓ₁ ν₁)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [conjTranspose_mul_otfsPathMatrix, Matrix.mul_one, otfsPathMatrix_mul_conjTranspose]
  have hrr : Complex.re ((A * Aᴴ) r r) = 1 := by rw [hunit, Matrix.one_apply_eq, Complex.one_re]
  rw [Matrix.mul_apply, Complex.re_sum] at hrr
  have hterm : ∀ r' : Fin (N * M), Complex.re (A r r' * Aᴴ r' r) = ‖A r r'‖ ^ 2 := by
    intro r'
    rw [Matrix.conjTranspose_apply]
    change Complex.re (A r r' * starRingEnd ℂ (A r r')) = ‖A r r'‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at hrr
  exact hrr

/-! ### Path-Overlap Coefficients $\chi_{pq,ij}(r)$, $\kappa_{pq,ij}(r)$, and
$\tilde{\kappa}_{pq,ij}(r)$ -/

/-- Diagonal path-overlap coefficient
$\chi_{pq,ij}(r) = \bigl|\bigl[\mathbf{T}_{pq}^{(i)}
(\mathbf{T}_{pq}^{(j)})^\dagger\bigr]_{(r,r)}\bigr|^2$. -/
noncomputable def otfsChi (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) : ℝ :=
  ‖(otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r‖ ^ 2

/-- Definitional formula for `otfsChi`. -/
theorem otfsChi_def (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    otfsChi N M ℓ₁ ℓ₂ ν₁ ν₂ r =
      ‖(otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r‖ ^ 2 := by rfl

/-- `otfsChi` is always nonnegative. -/
theorem otfsChi_nonneg (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    0 ≤ otfsChi N M ℓ₁ ℓ₂ ν₁ ν₂ r := sq_nonneg _

/-- For identical path parameters ($i = j$), $\chi_{pq,ii}(r) = 1$. -/
@[simp]
theorem otfsChi_self_eq_one (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ) (r : Fin (N * M)) :
    otfsChi N M ℓ ℓ ν ν r = 1 := by
  rw [otfsChi_def, otfsPathMatrix_mul_conjTranspose, Matrix.one_apply_eq, norm_one, one_pow]

/-- When two paths have distinct delay taps modulo $M$, $\chi_{pq,ij}(r) = 0$. -/
theorem otfsChi_eq_zero_of_ne_delay (N M : ℕ) [NeZero N] [NeZero M] (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ)
    (hℓ : (ℓ₁ : ZMod M) ≠ (ℓ₂ : ZMod M)) (r : Fin (N * M)) :
    otfsChi N M ℓ₁ ℓ₂ ν₁ ν₂ r = 0 := by
  rw [otfsChi_def, otfsPathMatrix_mul_conjTranspose_diag_eq_zero N M ℓ₁ ℓ₂ ν₁ ν₂ hℓ r,
    norm_zero, sq, zero_mul]

/-- Off-diagonal row-sum path-overlap coefficient
$\kappa_{pq,ij}(r) = \bigl|\sum_{r' \neq r} \bigl[\mathbf{T}_{pq}^{(i)}
(\mathbf{T}_{pq}^{(j)})^\dagger\bigr]_{(r,r')}\bigr|^2$. -/
noncomputable def otfsKappa (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) : ℝ :=
  ‖∑ r' ∈ Finset.univ.erase r, (otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r'‖ ^ 2

/-- Definitional formula for `otfsKappa`. -/
theorem otfsKappa_def (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    otfsKappa N M ℓ₁ ℓ₂ ν₁ ν₂ r =
      ‖∑ r' ∈ Finset.univ.erase r,
        (otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r'‖ ^ 2 := by rfl

/-- `otfsKappa` is always nonnegative. -/
theorem otfsKappa_nonneg (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    0 ≤ otfsKappa N M ℓ₁ ℓ₂ ν₁ ν₂ r := sq_nonneg _

/-- For identical path parameters ($i = j$), $\kappa_{pq,ii}(r) = 0$. -/
@[simp]
theorem otfsKappa_self_eq_zero (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ) (r : Fin (N * M)) :
    otfsKappa N M ℓ ℓ ν ν r = 0 := by
  rw [otfsKappa_def, otfsPathMatrix_mul_conjTranspose]
  have hsum : (∑ r' ∈ Finset.univ.erase r, (1 : Matrix (Fin (N * M)) (Fin (N * M)) ℂ) r r') = 0 :=
    Finset.sum_eq_zero fun r' hr' ↦ Matrix.one_apply_ne (Finset.ne_of_mem_erase hr').symm
  rw [hsum, norm_zero, sq, zero_mul]

/-- When two paths have distinct delay taps modulo $M$, $\kappa_{pq,ij}(r) = 1$. -/
theorem otfsKappa_eq_one_of_ne_delay (N M : ℕ) [NeZero N] [NeZero M] (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ)
    (hℓ : (ℓ₁ : ZMod M) ≠ (ℓ₂ : ZMod M)) (r : Fin (N * M)) :
    otfsKappa N M ℓ₁ ℓ₂ ν₁ ν₂ r = 1 := by
  rw [otfsKappa_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun r' ↦ (otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r') (Finset.mem_univ r)
  rw [otfsPathMatrix_mul_conjTranspose_diag_eq_zero N M ℓ₁ ℓ₂ ν₁ ν₂ hℓ r, zero_add] at hsplit
  rw [hsplit]
  exact norm_sum_otfsPathMatrix_mul_conjTranspose_sq_eq_one N M ℓ₁ ℓ₂ ν₁ ν₂ r

/-- For identical path parameters ($i = j$), $\chi_{pq,ii}(r) + \kappa_{pq,ii}(r) = 1$. -/
theorem otfsChi_add_otfsKappa_self_eq_one (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ) (r : Fin (N * M)) :
    otfsChi N M ℓ ℓ ν ν r + otfsKappa N M ℓ ℓ ν ν r = 1 := by
  rw [otfsChi_self_eq_one, otfsKappa_self_eq_zero, add_zero]

/-- For distinct delay taps modulo $M$, $\chi_{pq,ij}(r) + \kappa_{pq,ij}(r) = 1$. -/
theorem otfsChi_add_otfsKappa_eq_one_of_ne_delay (N M : ℕ) [NeZero N] [NeZero M] (ℓ₁ ℓ₂ : ℕ)
    (ν₁ ν₂ : ℝ) (hℓ : (ℓ₁ : ZMod M) ≠ (ℓ₂ : ZMod M)) (r : Fin (N * M)) :
    otfsChi N M ℓ₁ ℓ₂ ν₁ ν₂ r + otfsKappa N M ℓ₁ ℓ₂ ν₁ ν₂ r = 1 := by
  rw [otfsChi_eq_zero_of_ne_delay N M ℓ₁ ℓ₂ ν₁ ν₂ hℓ r,
    otfsKappa_eq_one_of_ne_delay N M ℓ₁ ℓ₂ ν₁ ν₂ hℓ r, zero_add]

/-- If a family of paths has pairwise distinct delay taps modulo $M$, then
$\chi_{pq,ij}(r) + \kappa_{pq,ij}(r) = 1$ holds for all pairs $(i, j)$. -/
theorem otfsChi_add_otfsKappa_eq_one_of_pairwise_ne_delay {N M L_pq : ℕ} [NeZero N] [NeZero M]
    (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ)
    (hℓ : ∀ i j : Fin L_pq, i ≠ j → (ℓ_pq i : ZMod M) ≠ (ℓ_pq j : ZMod M))
    (i j : Fin L_pq) (r : Fin (N * M)) :
    otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r +
      otfsKappa N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r = 1 := by
  by_cases hij : i = j
  · subst hij; exact otfsChi_add_otfsKappa_self_eq_one N M (ℓ_pq i) (ν_pq i) r
  · exact otfsChi_add_otfsKappa_eq_one_of_ne_delay N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j)
      (hℓ i j hij) r

/-- Off-diagonal row-$\ell^2$ energy
$\tilde{\kappa}_{pq,ij}(r) = \sum_{r' \neq r} \bigl|\bigl[\mathbf{T}_{pq}^{(i)}
(\mathbf{T}_{pq}^{(j)})^\dagger\bigr]_{(r,r')}\bigr|^2$. -/
noncomputable def otfsKappaRowL2 (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) : ℝ :=
  ∑ r' ∈ Finset.univ.erase r,
    ‖(otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r'‖ ^ 2

/-- Definitional formula for `otfsKappaRowL2`. -/
theorem otfsKappaRowL2_def (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    otfsKappaRowL2 N M ℓ₁ ℓ₂ ν₁ ν₂ r =
      ∑ r' ∈ Finset.univ.erase r,
        ‖(otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r'‖ ^ 2 := by rfl

/-- `otfsKappaRowL2` is always nonnegative. -/
theorem otfsKappaRowL2_nonneg (N M : ℕ) (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ) (r : Fin (N * M)) :
    0 ≤ otfsKappaRowL2 N M ℓ₁ ℓ₂ ν₁ ν₂ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For identical path parameters ($i = j$), $\tilde{\kappa}_{pq,ii}(r) = 0$. -/
@[simp]
theorem otfsKappaRowL2_self_eq_zero (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ) (r : Fin (N * M)) :
    otfsKappaRowL2 N M ℓ ℓ ν ν r = 0 := by
  rw [otfsKappaRowL2_def, otfsPathMatrix_mul_conjTranspose]
  exact Finset.sum_eq_zero fun r' hr' ↦ by
    rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hr').symm, norm_zero, sq, zero_mul]

/-- Unconditional unitary row-$\ell^2$ partition of energy:
$\chi_{pq,ij}(r) + \tilde{\kappa}_{pq,ij}(r) = 1$. -/
theorem otfsChi_add_otfsKappaRowL2_eq_one (N M : ℕ) [NeZero N] (ℓ₁ ℓ₂ : ℕ) (ν₁ ν₂ : ℝ)
    (r : Fin (N * M)) :
    otfsChi N M ℓ₁ ℓ₂ ν₁ ν₂ r + otfsKappaRowL2 N M ℓ₁ ℓ₂ ν₁ ν₂ r = 1 := by
  rw [otfsChi_def, otfsKappaRowL2_def, Finset.add_sum_erase Finset.univ
    (fun r' ↦ ‖(otfsPathMatrix N M ℓ₁ ν₁ * (otfsPathMatrix N M ℓ₂ ν₂)ᴴ) r r'‖ ^ 2)
    (Finset.mem_univ r)]
  exact sum_norm_sq_otfsPathMatrix_mul_conjTranspose_eq_one N M ℓ₁ ℓ₂ ν₁ ν₂ r

/-! ### Effective Delay-Doppler Channel Matrix and Uplink/Downlink Vector Signal Models -/

/-- Effective delay-Doppler domain channel matrix
$\mathbf{H}_{pq} = \sum_{i=1}^{L_{pq}} h_{pq,i} \mathbf{T}_{pq}^{(i)} \in
\mathbb{C}^{(NM) \times (NM)}$ between user $q$ and access point $p$. -/
noncomputable def otfsChannelMatrix (N M L : ℕ) (h : Fin L → ℂ) (ℓ : Fin L → ℕ)
    (ν : Fin L → ℝ) : Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
  ∑ i : Fin L, h i • otfsPathMatrix N M (ℓ i) (ν i)

/-- Definitional formula for `otfsChannelMatrix`. -/
theorem otfsChannelMatrix_def (N M L : ℕ) (h : Fin L → ℂ) (ℓ : Fin L → ℕ) (ν : Fin L → ℝ) :
    otfsChannelMatrix N M L h ℓ ν = ∑ i : Fin L, h i • otfsPathMatrix N M (ℓ i) (ν i) := by rfl

/-- The single-path effective delay-Doppler basis matrix $\mathbf{T}_{pq}^{(i)}$ associated with an
`OtfsPath` $\pi_{\mathrm{path}}$. -/
noncomputable def OtfsPath.basisMatrix {N M : ℕ} (π_path : OtfsPath N M) :
    Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
  otfsPathMatrix N M π_path.delayIdx π_path.totalDoppler

/-- Definitional formula for `OtfsPath.basisMatrix`. -/
@[simp, grind =]
theorem OtfsPath.basisMatrix_def {N M : ℕ} (π_path : OtfsPath N M) :
    π_path.basisMatrix = otfsPathMatrix N M π_path.delayIdx π_path.totalDoppler := by rfl

/-- For a family of `OtfsPath`s `π_paths : Fin L → OtfsPath N M` with complex gains `h : Fin L → ℂ`,
the effective delay-Doppler channel matrix `otfsChannelMatrix` decomposes as the gain-weighted sum
of the path basis matrices `(π_paths i).basisMatrix`. -/
theorem otfsChannelMatrix_eq_sum_paths (N M L : ℕ) (h : Fin L → ℂ)
    (π_paths : Fin L → OtfsPath N M) :
    otfsChannelMatrix N M L h (fun i ↦ (π_paths i).delayIdx)
        (fun i ↦ (π_paths i).totalDoppler) =
      ∑ i : Fin L, h i • (π_paths i).basisMatrix := by rfl

/-- Multipath expansion of $[\mathbf{H}_{pq} \hat{\mathbf{H}}_{pq'}^\dagger]_{(r,r')}$ for
`otfsChannelMatrix`. -/
theorem otfsChannelMatrix_mul_conjTranspose_apply {N M L₁ L₂ : ℕ}
    (h₁ : Fin L₁ → ℂ) (ℓ₁ : Fin L₁ → ℕ) (ν₁ : Fin L₁ → ℝ)
    (h₂ : Fin L₂ → ℂ) (ℓ₂ : Fin L₂ → ℕ) (ν₂ : Fin L₂ → ℝ) (r r' : Fin (N * M)) :
    (otfsChannelMatrix N M L₁ h₁ ℓ₁ ν₁ * (otfsChannelMatrix N M L₂ h₂ ℓ₂ ν₂)ᴴ) r r' =
      ∑ i : Fin L₁, ∑ j : Fin L₂,
        h₁ i * star (h₂ j) *
          (otfsPathMatrix N M (ℓ₁ i) (ν₁ i) * (otfsPathMatrix N M (ℓ₂ j) (ν₂ j))ᴴ) r r' := by
  rw [otfsChannelMatrix_def, otfsChannelMatrix_def, Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp only [Matrix.conjTranspose_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Diagonal ($r' = r$, $q' = q$) multipath decomposition of
$[\mathbf{H}_{pq} \hat{\mathbf{H}}_{pq}^\dagger]_{(r,r)}$, separating the $i = j$ self-path sum
from the $j \neq i$ cross-path sum. -/
theorem otfsChannelMatrix_mul_conjTranspose_diag_eq_self_add_offDiag {N M L_pq : ℕ} [NeZero N]
    (h_pq h_hat_pq : Fin L_pq → ℂ) (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ)
    (r : Fin (N * M)) :
    (otfsChannelMatrix N M L_pq h_pq ℓ_pq ν_pq *
        (otfsChannelMatrix N M L_pq h_hat_pq ℓ_pq ν_pq)ᴴ) r r =
      (∑ i : Fin L_pq, h_pq i * star (h_hat_pq i)) +
        ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
          (otfsPathMatrix N M (ℓ_pq i) (ν_pq i) * (otfsPathMatrix N M (ℓ_pq j) (ν_pq j))ᴴ) r r *
            (h_pq i * star (h_hat_pq j)) := by
  rw [otfsChannelMatrix_mul_conjTranspose_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ h_pq i * star (h_hat_pq j) *
      (otfsPathMatrix N M (ℓ_pq i) (ν_pq i) * (otfsPathMatrix N M (ℓ_pq j) (ν_pq j))ᴴ) r r)
    (Finset.mem_univ i),
    otfsPathMatrix_mul_conjTranspose, Matrix.one_apply_eq, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vector-form uplink received delay-Doppler signal at access point $p$:
$\mathbf{y}_p = \sum_{q=1}^{K_u} \sqrt{\rho_u \eta_q} \mathbf{H}_{pq} \mathbf{x}_q +
\mathbf{w}_p \in \mathbb{C}^{NM}$. -/
noncomputable def uplinkReceivedVec {N M K_u : ℕ} (ρ_u : ℝ) (η : Fin K_u → ℝ)
    (H_p : Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (x : Fin K_u → (Fin (N * M) → ℂ)) (w_p : Fin (N * M) → ℂ) : Fin (N * M) → ℂ :=
  (∑ q : Fin K_u, ((Real.sqrt (ρ_u * η q) : ℂ) • (H_p q).mulVec (x q))) + w_p

/-- Definitional formula for `uplinkReceivedVec`. -/
theorem uplinkReceivedVec_def {N M K_u : ℕ} (ρ_u : ℝ) (η : Fin K_u → ℝ)
    (H_p : Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (x : Fin K_u → (Fin (N * M) → ℂ)) (w_p : Fin (N * M) → ℂ) :
    uplinkReceivedVec ρ_u η H_p x w_p =
      (∑ q : Fin K_u, ((Real.sqrt (ρ_u * η q) : ℂ) • (H_p q).mulVec (x q))) + w_p := by rfl

/-- Downlink conjugate-beamforming transmit signal vector from access point $p$:
$\mathbf{x}_{d,p} = \sqrt{\rho_d} \sum_{q=1}^{K_u} \eta_{pq}^{1/2}
\hat{\mathbf{H}}_{pq}^\dagger \mathbf{s}_q \in \mathbb{C}^{NM}$. -/
noncomputable def downlinkTransmitVec {N M K_u : ℕ} (ρ_d : ℝ) (η_p : Fin K_u → ℝ)
    (H_hat_p : Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) : Fin (N * M) → ℂ :=
  (Real.sqrt ρ_d : ℂ) • ∑ q : Fin K_u, (Real.sqrt (η_p q) : ℂ) • (H_hat_p q)ᴴ.mulVec (s q)

/-- Definitional formula for `downlinkTransmitVec`. -/
theorem downlinkTransmitVec_def {N M K_u : ℕ} (ρ_d : ℝ) (η_p : Fin K_u → ℝ)
    (H_hat_p : Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) :
    downlinkTransmitVec ρ_d η_p H_hat_p s =
      (Real.sqrt ρ_d : ℂ) •
        ∑ q : Fin K_u, (Real.sqrt (η_p q) : ℂ) • (H_hat_p q)ᴴ.mulVec (s q) := by rfl

/-- Downlink received delay-Doppler signal vector at user $q$ from $M_a$ access points:
$\mathbf{z}_{d,q} = \sum_{p=1}^{M_a} \mathbf{H}_{pq} \mathbf{x}_{d,p} + \mathbf{w}_{d,q} \in
\mathbb{C}^{NM}$. -/
noncomputable def downlinkReceivedVec {N M M_a K_u : ℕ} (ρ_d : ℝ)
    (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (w_dq : Fin (N * M) → ℂ) (q : Fin K_u) :
    Fin (N * M) → ℂ :=
  (∑ p : Fin M_a, (H p q).mulVec (downlinkTransmitVec ρ_d (η p) (H_hat p) s)) + w_dq

/-- Definitional formula for `downlinkReceivedVec`. -/
theorem downlinkReceivedVec_def {N M M_a K_u : ℕ} (ρ_d : ℝ)
    (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (w_dq : Fin (N * M) → ℂ) (q : Fin K_u) :
    downlinkReceivedVec ρ_d η H H_hat s w_dq q =
      (∑ p : Fin M_a, (H p q).mulVec (downlinkTransmitVec ρ_d (η p) (H_hat p) s)) + w_dq := by rfl

/-- Decomposition of the downlink received vector $\mathbf{z}_{d,q}$ into the desired user-$q$
beamformed signal, inter-user interference from $q' \neq q$, and receiver noise
$\mathbf{w}_{d,q}$:
$\mathbf{z}_{d,q} = \sqrt{\rho_d} \sum_{p=1}^{M_a} \eta_{pq}^{1/2} \mathbf{H}_{pq}
\hat{\mathbf{H}}_{pq}^\dagger \mathbf{s}_q + \sqrt{\rho_d} \sum_{p=1}^{M_a} \sum_{q' \neq q}
\eta_{pq'}^{1/2} \mathbf{H}_{pq} \hat{\mathbf{H}}_{pq'}^\dagger \mathbf{s}_{q'} +
\mathbf{w}_{d,q}$. -/
theorem downlinkReceivedVec_eq_desired_add_interUser {N M M_a K_u : ℕ} (ρ_d : ℝ)
    (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (w_dq : Fin (N * M) → ℂ) (q : Fin K_u) :
    downlinkReceivedVec ρ_d η H H_hat s w_dq q =
      (Real.sqrt ρ_d : ℂ) •
        (∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) • ((H p q) * (H_hat p q)ᴴ).mulVec (s q)) +
      (Real.sqrt ρ_d : ℂ) •
        (∑ p : Fin M_a, ∑ q' ∈ Finset.univ.erase q,
          (Real.sqrt (η p q') : ℂ) • ((H p q) * (H_hat p q')ᴴ).mulVec (s q')) + w_dq := by
  rw [downlinkReceivedVec_def]
  congr 1
  have hterm : ∀ p : Fin M_a,
      (H p q).mulVec (downlinkTransmitVec ρ_d (η p) (H_hat p) s) =
        (Real.sqrt ρ_d : ℂ) •
          ((Real.sqrt (η p q) : ℂ) • ((H p q) * (H_hat p q)ᴴ).mulVec (s q) +
            ∑ q' ∈ Finset.univ.erase q,
              (Real.sqrt (η p q') : ℂ) • ((H p q) * (H_hat p q')ᴴ).mulVec (s q')) := by
    intro p
    rw [downlinkTransmitVec_def, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    have hinner : ∀ q' : Fin K_u,
        (H p q).mulVec ((Real.sqrt (η p q') : ℂ) • (H_hat p q')ᴴ.mulVec (s q')) =
          (Real.sqrt (η p q') : ℂ) • ((H p q) * (H_hat p q')ᴴ).mulVec (s q') := fun q' ↦ by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    simp_rw [hinner]
    exact (Finset.add_sum_erase Finset.univ
      (fun q' ↦ (Real.sqrt (η p q') : ℂ) • ((H p q) * (H_hat p q')ᴴ).mulVec (s q'))
      (Finset.mem_univ q)).symm
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, smul_add]

end Papers.arxiv_2203_07588
