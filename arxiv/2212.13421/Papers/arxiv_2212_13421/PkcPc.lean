module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hooshmand, Farhad Naserizadeh, Jalil
   Mazloum, "Hardware Implementation of a Polar Code-based Public Key Cryptosystem",
   arXiv:2212.13421, https://arxiv.org/abs/2212.13421. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Papers.arxiv_2212_13421.SuccessiveCancellation
public import TauCeti.InformationTheory.Coding.Equivalence

import CslibFrontier.Languages.Probabilistic.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Section 3: The Polar Code-Based Public Key Cryptosystem (PKC-PC)

This module formalizes the complete algebraic and probabilistic construction of the polar
code-based public key cryptosystem (PKC-PC) from Section 3 (`paper.md`, lines 101–207) of
Hooshmand, Naserizadeh, and Mazloum (`arXiv:2212.13421`), including Algorithm 1 (Key Generation),
Algorithm 2 (Encryption), Algorithm 2/3 (Decryption), systematic public-key equivalence,
public syndrome invariance via `Cslib.Code.syndrome`, successive-cancellation decryption failure
rate (DFR) bounds over $\mathrm{BSC}(p)$, and a probabilistic `Cslib.Crypto.PKE` instantiation
with proven correctness (`Cslib.Crypto.PKE.Correct`), all under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_13421.frozenOrderEmb`, `Papers.arxiv_2212_13421.pkcPermEquiv`,
  `Papers.arxiv_2212_13421.pkcPermLeft`, `Papers.arxiv_2212_13421.pkcPermRight`,
  `Papers.arxiv_2212_13421.pkcPermMatrix`: submatrices $P_1, P_2$ and permutation matrix
  $P = [P_1 \mid P_2]$ from Algorithm 1 Steps 7–9 (`paper.md:129–131`).
* `Papers.arxiv_2212_13421.pkcSecretGen`, `Papers.arxiv_2212_13421.pkcScrambleMatrix`,
  `Papers.arxiv_2212_13421.pkcPublicKey`, `Papers.arxiv_2212_13421.pkcEncMatrix`,
  `Papers.arxiv_2212_13421.pkcPublicParityCheck`: secret generator matrix $G_{\mathcal{A}}$,
  nonsingular scrambler $S = (G_n)_{\mathcal{A}, \mathcal{A}}$, public key $Q = S^{-1}
  (G_n)_{\mathcal{A}, \mathcal{A}^c}$, systematic encryption matrix $G' = [I_k \mid Q]$, and
  systematic public parity-check matrix $H' = [Q^T \mid I_{n-k}]$ (Algorithm 1 Steps 6–11,
  `paper.md:128–133`).
* `Papers.arxiv_2212_13421.pkcEncrypt`: PKC-PC encryption $c = m G' + e$ (Algorithm 2,
  `paper.md:149–158`).
* `Papers.arxiv_2212_13421.pkcUnpermute`, `Papers.arxiv_2212_13421.pkcEncoderInput`,
  `Papers.arxiv_2212_13421.pkcRecoverMessage`, `Papers.arxiv_2212_13421.pkcDecryptSC`,
  `Papers.arxiv_2212_13421.pkcSCDecryptionFailureRate`,
  `Papers.arxiv_2212_13421.pkcDecryptMinDist`: PKC-PC decryption pipeline (Section 3.3,
  `paper.md:166–181`) with both successive-cancellation and bounded-distance polar decoders.
* `Papers.arxiv_2212_13421.pkcPKE`: instantiation of PKC-PC as a canonical `Cslib.Crypto.PKE`
  public-key encryption scheme.

## Main results

* `Papers.arxiv_2212_13421.pkcPermMatrix_inv_eq_transpose`,
  `Papers.arxiv_2212_13421.hammingNorm_vecMul_pkcPermMatrix_inv`: orthogonality of $P$ and
  exact Hamming-weight preservation $w_H(e P^{-1}) = w_H(e)$ (`paper.md:168`).
* `Papers.arxiv_2212_13421.pkcKeyGen_systematic_form`: exact systematic key-generation identity
  $S^{-1} G_{\mathcal{A}} P = [I_k \mid Q]$ (Algorithm 1 Step 11, `paper.md:133`).
* `Papers.arxiv_2212_13421.isPermutationEquivalent_pkcPublicCode`,
  `Papers.arxiv_2212_13421.hammingMinDist_pkcPublicCode`,
  `Papers.arxiv_2212_13421.isParityCheckMatrix_pkcPublicParityCheck`,
  `Papers.arxiv_2212_13421.pkcPublicSyndrome_encrypt`: permutation equivalence between the
  public code and `polarCode m A`, preservation of minimum distance, systematic parity-check
  characterization, and public syndrome invariance.
* `Papers.arxiv_2212_13421.pkcUnpermute_encrypt`,
  `Papers.arxiv_2212_13421.pkcRecoverMessage_encoderInput`,
  `Papers.arxiv_2212_13421.pkcDecryptSC_encrypt_zero_err`,
  `Papers.arxiv_2212_13421.pkcSCDecryptionFailureRate_le_sum_bhattacharyya`: algebraic decryption
  identity $c P^{-1} = m S^{-1} G_{\mathcal{A}} + e P^{-1}$, exact zero-error SC recovery, and
  Bhattacharyya upper bound on PKC-PC's SC decryption failure rate over $\mathrm{BSC}(p)$.
* `Papers.arxiv_2212_13421.pkcDecryptMinDist_encrypt_eq_some`,
  `Papers.arxiv_2212_13421.pkcPKE_correct`: exact bounded-weight decryption recovery and full
  `Cslib.Crypto.PKE.Correct` proof when $2 t < \min_{i \in \mathcal{A}} 2^{w_2(i)}$.
-/

public section

noncomputable section

open Cslib Cslib.Crypto Finset Matrix TauCeti
open scoped BigOperators

namespace Papers.arxiv_2212_13421

/-! ### 1. Algorithm 1: Key Generation (`KeyGen`) — Permutation, Scrambler, and Public Key -/

private lemma card_infoSet_le {m : ℕ} (A : Finset (Fin (2 ^ m))) : A.card ≤ 2 ^ m :=
  (Finset.card_le_univ A).trans_eq (Fintype.card_fin (2 ^ m))

/-- Ordered embedding of the frozen set $\mathcal{A}^c$ into `Fin (2 ^ m)`. -/
def frozenOrderEmb {m : ℕ} (A : Finset (Fin (2 ^ m))) : Fin (2 ^ m - A.card) ↪o Fin (2 ^ m) :=
  Aᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])

/-- Every value of `frozenOrderEmb A` lies outside `A`. -/
theorem frozenOrderEmb_notMem {m : ℕ} (A : Finset (Fin (2 ^ m))) (i : Fin (2 ^ m - A.card)) :
    frozenOrderEmb A i ∉ A := by
  have h := Finset.orderEmbOfFin_mem Aᶜ (by rw [Finset.card_compl, Fintype.card_fin]) i
  exact Finset.mem_compl.mp h

/-- Equivalence decomposing `Fin (2 ^ m)` into the ordered information set `Fin A.card` and the
ordered frozen set `Fin (2 ^ m - A.card)`. -/
def pkcSplitEquiv {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Fin A.card ⊕ Fin (2 ^ m - A.card) ≃ Fin (2 ^ m) where
  toFun
    | Sum.inl r => infoOrderEmb A r
    | Sum.inr c => frozenOrderEmb A c
  invFun j :=
    if hj : j ∈ A then
      Sum.inl ((A.orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else
      Sum.inr ((Aᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])).symm
        ⟨j, Finset.mem_compl.mpr hj⟩)
  left_inv x := by
    cases x with
    | inl r =>
      dsimp only
      have hm : infoOrderEmb A r ∈ A := infoOrderEmb_mem A r
      rw [dite_eq_left hm]
      congr 1
      have hsub : (⟨infoOrderEmb A r, hm⟩ : A) = A.orderIsoOfFin rfl r :=
        Subtype.ext (infoOrderEmb_eq_orderIsoOfFin A r)
      rw [hsub, OrderIso.symm_apply_apply]
    | inr c =>
      dsimp only
      have hm : frozenOrderEmb A c ∉ A := frozenOrderEmb_notMem A c
      rw [dite_eq_right hm]
      congr 1
      have hsub : (⟨frozenOrderEmb A c, Finset.mem_compl.mpr hm⟩ : ↥(Aᶜ)) =
          Aᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin]) c := Subtype.ext rfl
      rw [hsub, OrderIso.symm_apply_apply]
  right_inv j := by
    dsimp only
    by_cases hj : j ∈ A
    · rw [dite_eq_left hj]
      dsimp only
      rw [infoOrderEmb_eq_orderIsoOfFin]
      simp
    · rw [dite_eq_right hj]
      dsimp only
      change (Aᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])
        ((Aᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])).symm
          ⟨j, Finset.mem_compl.mpr hj⟩)).1 = j
      simp

/-- Coordinate permutation $\sigma_{\mathcal{A}} \in S_{2^m}$ induced by $P = [P_1 \mid P_2]$:
columns $0, \dots, k - 1$ select indices in $\mathcal{A}$ and columns $k, \dots, 2^m - 1$ select
indices in $\mathcal{A}^c$ (Algorithm 1 Steps 7–9, `paper.md:129–131`). -/
def pkcPermEquiv {m : ℕ} (A : Finset (Fin (2 ^ m))) : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
  ((finCongr (by have := card_infoSet_le A; omega : 2 ^ m = A.card + (2 ^ m - A.card))).trans
    finSumFinEquiv.symm).trans (pkcSplitEquiv A)

/-- Evaluation of `pkcPermEquiv A` on the first $k = |\mathcal{A}|$ columns. -/
theorem pkcPermEquiv_apply_lt {m : ℕ} (A : Finset (Fin (2 ^ m))) (c : Fin (2 ^ m))
    (hc : c.val < A.card) :
    pkcPermEquiv A c = infoOrderEmb A ⟨c.val, hc⟩ := by
  simp only [pkcPermEquiv, Equiv.trans_apply, finCongr_apply]
  have hcast :
      (Fin.cast (by have := card_infoSet_le A; omega : 2 ^ m = A.card + (2 ^ m - A.card)) c) =
        finSumFinEquiv (Sum.inl ⟨c.val, hc⟩) := by
    ext; simp [finSumFinEquiv_apply_left]
  rw [hcast, Equiv.symm_apply_apply]
  rfl

/-- Evaluation of `pkcPermEquiv A` on the last $2^m - |\mathcal{A}|$ columns. -/
theorem pkcPermEquiv_apply_ge {m : ℕ} (A : Finset (Fin (2 ^ m))) (c : Fin (2 ^ m))
    (hc : ¬ c.val < A.card) :
    pkcPermEquiv A c = frozenOrderEmb A ⟨c.val - A.card, by have := c.isLt; omega⟩ := by
  simp only [pkcPermEquiv, Equiv.trans_apply, finCongr_apply]
  have hcast :
      (Fin.cast (by have := card_infoSet_le A; omega : 2 ^ m = A.card + (2 ^ m - A.card)) c) =
        finSumFinEquiv (Sum.inr ⟨c.val - A.card, by
          have := c.isLt; have := card_infoSet_le A; omega⟩) := by
    ext; simp [finSumFinEquiv_apply_right]; omega
  rw [hcast, Equiv.symm_apply_apply]
  rfl

/-- The $n \times k$ submatrix $P_1$ whose $c$-th column has a single `1` in row
`infoOrderEmb A c` (Algorithm 1 Step 7, `paper.md:129`). -/
def pkcPermLeft {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin (2 ^ m)) (Fin A.card) (ZMod 2) :=
  Matrix.of fun r c ↦ if r = infoOrderEmb A c then 1 else 0

/-- The $n \times (n - k)$ submatrix $P_2$ whose $c$-th column has a single `1` in row
`frozenOrderEmb A c` (Algorithm 1 Step 8, `paper.md:130`). -/
def pkcPermRight {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m - A.card)) (ZMod 2) :=
  Matrix.of fun r c ↦ if r = frozenOrderEmb A c then 1 else 0

/-- The $n \times n$ permutation matrix $P = [P_1 \mid P_2]$ formed by concatenating `pkcPermLeft`
and `pkcPermRight` (Algorithm 1 Step 9, `paper.md:131`). -/
def pkcPermMatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun r c ↦
    if h : c.val < A.card then
      pkcPermLeft A r ⟨c.val, h⟩
    else
      pkcPermRight A r ⟨c.val - A.card, by have := c.isLt; have := card_infoSet_le A; omega⟩

/-- Entrywise characterization of `pkcPermMatrix A` via the bijection `pkcPermEquiv A`. -/
theorem pkcPermMatrix_apply {m : ℕ} (A : Finset (Fin (2 ^ m))) (r c : Fin (2 ^ m)) :
    pkcPermMatrix A r c = if r = pkcPermEquiv A c then 1 else 0 := by
  by_cases h : c.val < A.card
  · rw [pkcPermMatrix, Matrix.of_apply, dite_eq_left h, pkcPermEquiv_apply_lt A c h]
    rfl
  · rw [pkcPermMatrix, Matrix.of_apply, dite_eq_right h, pkcPermEquiv_apply_ge A c h]
    rfl

/-- Right orthogonality of the permutation matrix $P$: $P P^T = I_n$. -/
@[simp]
theorem pkcPermMatrix_mul_transpose {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    pkcPermMatrix A * (pkcPermMatrix A)ᵀ = 1 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pkcPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((pkcPermEquiv A).symm r)]
  · simp [Equiv.apply_symm_apply, eq_comm]
  · intro j _ hj
    have hne : r ≠ pkcPermEquiv A j := fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm
    exact (hm (Finset.mem_univ _)).elim

/-- Left orthogonality of the permutation matrix $P$: $P^T P = I_n$. -/
@[simp]
theorem pkcPermMatrix_transpose_mul {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (pkcPermMatrix A)ᵀ * pkcPermMatrix A = 1 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pkcPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (pkcPermEquiv A r)]
  · simp [(pkcPermEquiv A).injective.eq_iff]
  · intro j _ hj
    simp [hj]
  · intro hm
    exact (hm (Finset.mem_univ _)).elim

/-- The permutation matrix $P = [P_1 \mid P_2]$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_pkcPermMatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    IsUnit (pkcPermMatrix A) :=
  ⟨⟨pkcPermMatrix A, (pkcPermMatrix A)ᵀ, pkcPermMatrix_mul_transpose A,
    pkcPermMatrix_transpose_mul A⟩, rfl⟩

/-- The determinant of `pkcPermMatrix A` over $\mathbb{F}_2$ equals $1$. -/
@[simp]
theorem pkcPermMatrix_det {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (pkcPermMatrix A).det = 1 := by
  have hu : IsUnit (pkcPermMatrix A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pkcPermMatrix A)
  have hne : (pkcPermMatrix A).det ≠ 0 := hu.ne_zero
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases (pkcPermMatrix A).det with h | h
  · exact (hne h).elim
  · exact h

/-- The inverse of the permutation matrix $P$ equals its transpose $P^T$. -/
theorem pkcPermMatrix_inv_eq_transpose {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (pkcPermMatrix A)⁻¹ = (pkcPermMatrix A)ᵀ := by
  calc
    (pkcPermMatrix A)⁻¹ = (pkcPermMatrix A)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (pkcPermMatrix A)⁻¹ * (pkcPermMatrix A * (pkcPermMatrix A)ᵀ) := by
          rw [pkcPermMatrix_mul_transpose]
    _ = ((pkcPermMatrix A)⁻¹ * pkcPermMatrix A) * (pkcPermMatrix A)ᵀ := by
          rw [Matrix.mul_assoc]
    _ = 1 * (pkcPermMatrix A)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ (by rw [pkcPermMatrix_det]; exact isUnit_one)]
    _ = (pkcPermMatrix A)ᵀ := Matrix.one_mul _

/-- Right-multiplying a row vector $v$ by $P$ permutes its coordinates via `pkcPermEquiv A`. -/
theorem vecMul_pkcPermMatrix_apply {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (v : Fin (2 ^ m) → ZMod 2) (c : Fin (2 ^ m)) :
    (v ᵥ* pkcPermMatrix A) c = v (pkcPermEquiv A c) := by
  simp only [Matrix.vecMul, dotProduct, pkcPermMatrix_apply]
  rw [Finset.sum_eq_single (pkcPermEquiv A c)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Right-multiplying a row vector $v$ by $P^{-1}$ applies the inverse permutation
`(pkcPermEquiv A).symm`. -/
theorem vecMul_pkcPermMatrix_inv_apply {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (v : Fin (2 ^ m) → ZMod 2) (r : Fin (2 ^ m)) :
    (v ᵥ* (pkcPermMatrix A)⁻¹) r = v ((pkcPermEquiv A).symm r) := by
  rw [pkcPermMatrix_inv_eq_transpose]
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, pkcPermMatrix_apply]
  rw [Finset.sum_eq_single ((pkcPermEquiv A).symm r)]
  · simp [Equiv.apply_symm_apply]
  · intro j _ hj
    have hne : r ≠ pkcPermEquiv A j := fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma hammingNorm_comp_equiv_aux {α β : Type*} [Fintype α] [Fintype β]
    (v : β → ZMod 2) (e : α ≃ β) : hammingNorm (v ∘ e) = hammingNorm v := by
  simp only [hammingNorm, Function.comp_apply]
  exact Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩)

/-- Right-multiplication by $P$ preserves Hamming weight: $w_H(v P) = w_H(v)$. -/
theorem hammingNorm_vecMul_pkcPermMatrix {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (v : Fin (2 ^ m) → ZMod 2) :
    hammingNorm (v ᵥ* pkcPermMatrix A) = hammingNorm v := by
  have heq : v ᵥ* pkcPermMatrix A = v ∘ pkcPermEquiv A := funext (vecMul_pkcPermMatrix_apply A v)
  rw [heq]
  exact hammingNorm_comp_equiv_aux v (pkcPermEquiv A)

/-- Right-multiplication by $P^{-1}$ preserves Hamming weight: $w_H(e P^{-1}) = w_H(e)$
(Section 3.3, `paper.md:168`). -/
theorem hammingNorm_vecMul_pkcPermMatrix_inv {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (e : Fin (2 ^ m) → ZMod 2) :
    hammingNorm (e ᵥ* (pkcPermMatrix A)⁻¹) = hammingNorm e := by
  have heq : e ᵥ* (pkcPermMatrix A)⁻¹ = e ∘ (pkcPermEquiv A).symm :=
    funext (vecMul_pkcPermMatrix_inv_apply A e)
  rw [heq]
  exact hammingNorm_comp_equiv_aux e (pkcPermEquiv A).symm

/-- The $k \times n$ secret generator matrix $G_{\mathcal{A}}$ indexed by `Fin A.card` in
increasing order of $\mathcal{A}$ (Algorithm 1 Step 6, `paper.md:128`). -/
def pkcSecretGen {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin A.card) (Fin (2 ^ m)) (ZMod 2) :=
  (polarTransformMatrix m).submatrix (infoOrderEmb A) id

/-- Entrywise evaluation of `pkcSecretGen`. -/
@[simp]
theorem pkcSecretGen_apply {m : ℕ} (A : Finset (Fin (2 ^ m))) (r : Fin A.card) (c : Fin (2 ^ m)) :
    pkcSecretGen A r c = polarTransformMatrix m (infoOrderEmb A r) c := (rfl)

/-- The row space of `pkcSecretGen A` coincides with `polarCode m A`. -/
theorem generatedBy_pkcSecretGen {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (pkcSecretGen A).generatedBy = polarCode m A := by
  let eIso : Fin A.card ≃ A := (A.orderIsoOfFin rfl).toEquiv
  have heIso_val : ∀ r : Fin A.card, (eIso r).1 = infoOrderEmb A r :=
    fun r ↦ (infoOrderEmb_eq_orderIsoOfFin A r).symm
  have hgen : polarCode m A = (polarGeneratorMatrix A).generatedBy :=
    ((LinearCode.isGeneratorMatrix_def _ _).mp (isGeneratorMatrix_polarGeneratorMatrix m A)).symm
  ext x
  rw [hgen, mem_generatedBy_iff, mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun r : A ↦ a (eIso.symm r), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, pkcSecretGen_apply, polarGeneratorMatrix_apply]
    refine (Fintype.sum_equiv eIso _ _ fun r ↦ ?_).symm
    rw [Equiv.symm_apply_apply, heIso_val r]
  · rintro ⟨a, rfl⟩
    refine ⟨fun r : Fin A.card ↦ a (eIso r), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, pkcSecretGen_apply, polarGeneratorMatrix_apply]
    refine Fintype.sum_equiv eIso _ _ fun r ↦ ?_
    rw [heIso_val r]

/-- The $k \times k$ nonsingular scrambling matrix $S = (G_n)_{\mathcal{A}, \mathcal{A}}$
(Algorithm 1 Step 10, `paper.md:132`). -/
def pkcScrambleMatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin A.card) (Fin A.card) (ZMod 2) :=
  polarPrincipalSubmatrix A

/-- The PKC-PC scrambling matrix $S = (G_n)_{\mathcal{A}, \mathcal{A}}$ is invertible over
$\mathbb{F}_2$ (Algorithm 1 Step 10, `paper.md:132`). -/
theorem isUnit_pkcScrambleMatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    IsUnit (pkcScrambleMatrix A) :=
  isUnit_polarPrincipalSubmatrix A

/-- The $k \times (n - k)$ frozen-column submatrix $(G_n)_{\mathcal{A}, \mathcal{A}^c}$. -/
def pkcRightSubmatrix {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin A.card) (Fin (2 ^ m - A.card)) (ZMod 2) :=
  (polarTransformMatrix m).submatrix (infoOrderEmb A) (frozenOrderEmb A)

/-- The $k \times (n - k)$ public key matrix $Q = S^{-1} (G_n)_{\mathcal{A}, \mathcal{A}^c}$
extracted from $G' = S^{-1} G_{\mathcal{A}} P = [I_k \mid Q]$ (Algorithm 1 Step 11,
`paper.md:133`). -/
def pkcPublicKey {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Matrix (Fin A.card) (Fin (2 ^ m - A.card)) (ZMod 2) :=
  (pkcScrambleMatrix A)⁻¹ * pkcRightSubmatrix A

/-- The $k \times n$ systematic encryption matrix $G' = [I_k \mid Q]$ reconstructed from the
public key $Q$ (Algorithm 1 Step 11, `paper.md:133`; Algorithm 2 Step 1, `paper.md:155`). -/
def pkcEncMatrix {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) :
    Matrix (Fin k) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun r c ↦
    if h : c.val < k then
      (1 : Matrix (Fin k) (Fin k) (ZMod 2)) r ⟨c.val, h⟩
    else
      Q r ⟨c.val - k, by have := c.isLt; omega⟩

/-- Entrywise evaluation of `pkcEncMatrix` on the identity prefix $c < k$. -/
theorem pkcEncMatrix_apply_lt {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) (r : Fin k) (c : Fin (2 ^ m))
    (hc : c.val < k) :
    pkcEncMatrix hk Q r c = if r.val = c.val then 1 else 0 := by
  simp only [pkcEncMatrix, Matrix.of_apply, dite_eq_left hc, Matrix.one_apply, Fin.ext_iff]

/-- Entrywise evaluation of `pkcEncMatrix` on the parity suffix $c \ge k$. -/
theorem pkcEncMatrix_apply_ge {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) (r : Fin k) (c : Fin (2 ^ m))
    (hc : ¬ c.val < k) :
    pkcEncMatrix hk Q r c = Q r ⟨c.val - k, by have := c.isLt; omega⟩ := by
  simp only [pkcEncMatrix, Matrix.of_apply, dite_eq_right hc]

/-- **Algorithm 1 Step 11 (`paper.md:133`)**: The scrambled and permuted polar generator matrix
$G' = S^{-1} G_{\mathcal{A}} P$ equals the systematic matrix $[I_k \mid Q]$ where
$Q = S^{-1} (G_n)_{\mathcal{A}, \mathcal{A}^c}$. -/
theorem pkcKeyGen_systematic_form {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    (pkcScrambleMatrix A)⁻¹ * pkcSecretGen A * pkcPermMatrix A =
      pkcEncMatrix ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _)) (pkcPublicKey A) := by
  have hGP : ∀ r : Fin A.card, ∀ c : Fin (2 ^ m),
      (pkcSecretGen A * pkcPermMatrix A) r c =
        polarTransformMatrix m (infoOrderEmb A r) (pkcPermEquiv A c) := by
    intro r c
    simp only [Matrix.mul_apply, pkcSecretGen_apply, pkcPermMatrix_apply]
    rw [Finset.sum_eq_single (pkcPermEquiv A c)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Matrix.mul_assoc]
  ext r c
  simp only [Matrix.mul_apply, hGP]
  by_cases hc : c.val < A.card
  · rw [pkcPermEquiv_apply_lt A c hc, pkcEncMatrix, Matrix.of_apply, dite_eq_left hc]
    have hmul := congrFun (congrFun (polarPrincipalSubmatrix_inv_mul A) r) ⟨c.val, hc⟩
    simpa [pkcScrambleMatrix, Matrix.mul_apply, polarPrincipalSubmatrix_apply] using hmul
  · rw [pkcPermEquiv_apply_ge A c hc, pkcEncMatrix, Matrix.of_apply, dite_eq_right hc]
    rfl

/-- The rows of any systematic encryption matrix $G' = [I_k \mid Q]$ are linearly independent over
$\mathbb{F}_2$. -/
theorem pkcEncMatrix_row_linearIndependent {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) :
    LinearIndependent (ZMod 2) (pkcEncMatrix hk Q).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hc := congrFun hg ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hc
  rw [Finset.sum_eq_single r] at hc
  · rw [pkcEncMatrix_apply_lt hk Q r ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ r.isLt, ite_eq_left rfl,
      mul_one] at hc
    exact hc
  · intro s _ hs
    rw [pkcEncMatrix_apply_lt hk Q s ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ r.isLt,
      ite_eq_right (fun h ↦ hs (Fin.ext h)), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ r)).elim

/-- The public linear code generated by $G' = [I_k \mid Q]$ is permutation-equivalent
(`TauCeti.IsPermutationEquivalent`) to `polarCode m A`. -/
theorem isPermutationEquivalent_pkcPublicCode {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    IsPermutationEquivalent (polarCode m A)
      (pkcEncMatrix ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
        (pkcPublicKey A)).generatedBy := by
  rw [isPermutationEquivalent_iff]
  refine ⟨(pkcPermEquiv A).symm, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
    Equiv.symm_symm, ← generatedBy_pkcSecretGen A, mem_generatedBy_iff]
  constructor
  · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
    refine ⟨u ᵥ* pkcScrambleMatrix A, ?_⟩
    rw [← pkcKeyGen_systematic_form A, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc (pkcScrambleMatrix A), ← Matrix.mul_assoc (pkcScrambleMatrix A),
      pkcScrambleMatrix, polarPrincipalSubmatrix_mul_inv A, Matrix.one_mul,
      ← Matrix.vecMul_vecMul]
    ext c
    exact vecMul_pkcPermMatrix_apply A (u ᵥ* pkcSecretGen A) c
  · rintro ⟨msg, rfl⟩
    refine ⟨(msg ᵥ* (pkcScrambleMatrix A)⁻¹) ᵥ* pkcSecretGen A,
      ⟨msg ᵥ* (pkcScrambleMatrix A)⁻¹, rfl⟩, ?_⟩
    rw [← pkcKeyGen_systematic_form A, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    ext c
    exact (vecMul_pkcPermMatrix_apply A
      ((msg ᵥ* (pkcScrambleMatrix A)⁻¹) ᵥ* pkcSecretGen A) c).symm

/-- The public code generated by $G' = [I_k \mid Q]$ has the same dimension $|\mathcal{A}|$ as
`polarCode m A`. -/
theorem finrank_pkcPublicCode {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Module.finrank (ZMod 2)
      (pkcEncMatrix ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
        (pkcPublicKey A)).generatedBy = A.card := by
  rw [← (isPermutationEquivalent_pkcPublicCode A).finrank_eq, finrank_polarCode]

/-- The public code generated by $G' = [I_k \mid Q]$ has the exact same minimum Hamming distance
$\min_{i \in \mathcal{A}} 2^{w_2(i)}$ as `polarCode m A`. -/
theorem hammingMinDist_pkcPublicCode {m : ℕ} {A : Finset (Fin (2 ^ m))} (hA : A.Nonempty) :
    Set.hammingMinDist
        ((pkcEncMatrix ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
          (pkcPublicKey A)).generatedBy : Set (Fin (2 ^ m) → ZMod 2)) =
      A.inf' hA (fun i ↦ 2 ^ indexBitWeight m i) := by
  rw [← (isPermutationEquivalent_pkcPublicCode A).hammingMinDist_eq,
    hammingMinDist_polarCode_eq_inf' hA]

/-- Systematic public parity-check matrix $H' = [Q^T \mid I_{n-k}]$ associated with the public key
$Q$ of PKC-PC. -/
def pkcPublicParityCheck {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) :
    Matrix (Fin (2 ^ m - k)) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun r c ↦
    if h : c.val < k then
      Q ⟨c.val, h⟩ r
    else
      (1 : Matrix (Fin (2 ^ m - k)) (Fin (2 ^ m - k)) (ZMod 2)) r
        ⟨c.val - k, by have := c.isLt; omega⟩

/-- Orthogonality of systematic public matrices over $\mathbb{F}_2$:
$G' (H')^T = [I_k \mid Q] \begin{bmatrix} Q \\ I_{n-k} \end{bmatrix} = Q + Q = 0$. -/
theorem pkcEncMatrix_mul_publicParityCheck_transpose_eq_zero {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) :
    pkcEncMatrix hk Q * (pkcPublicParityCheck hk Q)ᵀ = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hsplit :=
    Fintype.sum_equiv
      ((finCongr (by omega : 2 ^ m = k + (2 ^ m - k))).trans finSumFinEquiv.symm)
      (fun j : Fin (2 ^ m) ↦ pkcEncMatrix hk Q r j * pkcPublicParityCheck hk Q c j)
      (fun s : Fin k ⊕ Fin (2 ^ m - k) ↦
        match s with
        | Sum.inl i =>
            pkcEncMatrix hk Q r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ *
              pkcPublicParityCheck hk Q c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        | Sum.inr j =>
            pkcEncMatrix hk Q r ⟨k + j.val, by have := j.isLt; omega⟩ *
              pkcPublicParityCheck hk Q c ⟨k + j.val, by have := j.isLt; omega⟩)
      (fun j ↦ by
        simp only [Equiv.trans_apply, finCongr_apply]
        by_cases hj : j.val < k
        · have hcast : Fin.cast (by omega : 2 ^ m = k + (2 ^ m - k)) j =
              finSumFinEquiv (Sum.inl ⟨j.val, hj⟩) := by
            ext; simp [finSumFinEquiv_apply_left]
          rw [hcast, Equiv.symm_apply_apply]
        · have hcast : Fin.cast (by omega : 2 ^ m = k + (2 ^ m - k)) j =
              finSumFinEquiv (Sum.inr ⟨j.val - k, by have := j.isLt; omega⟩) := by
            ext; simp [finSumFinEquiv_apply_right]; omega
          rw [hcast, Equiv.symm_apply_apply]
          dsimp only
          have hsub : k + (j.val - k) = j.val := by omega
          have hfin : (⟨k + (j.val - k), by have := j.isLt; omega⟩ : Fin (2 ^ m)) = j :=
            Fin.ext hsub
          rw [hfin])
  rw [hsplit, Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin k,
          pkcEncMatrix hk Q r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ *
            pkcPublicParityCheck hk Q c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = Q r c := by
    rw [Finset.sum_eq_single r]
    · rw [pkcEncMatrix_apply_lt hk Q r ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ r.isLt,
        ite_eq_left rfl, one_mul, pkcPublicParityCheck, Matrix.of_apply, dite_eq_left r.isLt]
    · intro i _ hi
      rw [pkcEncMatrix_apply_lt hk Q r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ i.isLt,
        ite_eq_right (fun h ↦ hi (Fin.ext h.symm)), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  have hright :
      (∑ j : Fin (2 ^ m - k),
          pkcEncMatrix hk Q r ⟨k + j.val, by have := j.isLt; omega⟩ *
            pkcPublicParityCheck hk Q c ⟨k + j.val, by have := j.isLt; omega⟩) = Q r c := by
    rw [Finset.sum_eq_single c]
    · have hnot : ¬ k + c.val < k := by omega
      have hidx : (⟨(⟨k + c.val, by have := c.isLt; omega⟩ : Fin (2 ^ m)).val - k,
          by have := c.isLt; dsimp; omega⟩ : Fin (2 ^ m - k)) = c := Fin.ext (by dsimp; omega)
      rw [pkcEncMatrix_apply_ge hk Q r ⟨k + c.val, by have := c.isLt; omega⟩ hnot,
        pkcPublicParityCheck, Matrix.of_apply, dite_eq_right hnot, hidx, Matrix.one_apply_eq,
        mul_one]
    · intro j _ hj
      have hnot : ¬ k + j.val < k := by omega
      have hidx : (⟨(⟨k + j.val, by have := j.isLt; omega⟩ : Fin (2 ^ m)).val - k,
          by have := j.isLt; dsimp; omega⟩ : Fin (2 ^ m - k)) = j := Fin.ext (by dsimp; omega)
      rw [pkcPublicParityCheck, Matrix.of_apply, dite_eq_right hnot, hidx,
        Matrix.one_apply_ne (Ne.symm hj), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ c)).elim
  rw [hleft, hright]
  exact CharTwo.add_self_eq_zero (Q r c)

/-- The rows of `pkcPublicParityCheck hk Q` are linearly independent over $\mathbb{F}_2$. -/
theorem pkcPublicParityCheck_row_linearIndependent {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) :
    LinearIndependent (ZMod 2) (pkcPublicParityCheck hk Q).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hnot : ¬ k + r.val < k := by omega
  have hidx : (⟨(⟨k + r.val, by have := r.isLt; omega⟩ : Fin (2 ^ m)).val - k,
      by have := r.isLt; dsimp; omega⟩ : Fin (2 ^ m - k)) = r := Fin.ext (by dsimp; omega)
  have hc := congrFun hg ⟨k + r.val, by have := r.isLt; omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hc
  rw [Finset.sum_eq_single r] at hc
  · rw [pkcPublicParityCheck, Matrix.of_apply, dite_eq_right hnot, hidx, Matrix.one_apply_eq,
      mul_one] at hc
    exact hc
  · intro s _ hs
    rw [pkcPublicParityCheck, Matrix.of_apply, dite_eq_right hnot, hidx, Matrix.one_apply_ne hs,
      mul_zero]
  · intro hm; exact (hm (Finset.mem_univ r)).elim

/-- `pkcPublicParityCheck hk Q` is an exact parity-check matrix for the systematic public code
generated by $G' = [I_k \mid Q]$. -/
theorem isParityCheckMatrix_pkcPublicParityCheck {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)) :
    (pkcEncMatrix hk Q).generatedBy.IsParityCheckMatrix (pkcPublicParityCheck hk Q) := by
  have hle : (pkcEncMatrix hk Q).generatedBy ≤ (pkcPublicParityCheck hk Q).checkedBy := by
    rw [generatedBy_le_iff]
    intro r
    rw [mem_checkedBy_iff]
    ext c
    have h0 := congrFun (congrFun (pkcEncMatrix_mul_publicParityCheck_transpose_eq_zero hk Q) r) c
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row_apply, mul_comm] using h0
  have hdim_gen : Module.finrank (ZMod 2) (pkcEncMatrix hk Q).generatedBy = k := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (isGeneratorMatrix_generatedBy (pkcEncMatrix hk Q))
      (pkcEncMatrix_row_linearIndependent hk Q)
    simpa using hcard.symm
  have hdim_chk : Module.finrank (ZMod 2) (pkcPublicParityCheck hk Q).checkedBy = k := by
    have hcard := LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
      (isParityCheckMatrix_checkedBy (pkcPublicParityCheck hk Q))
      (pkcPublicParityCheck_row_linearIndependent hk Q)
    simp only [Fintype.card_fin] at hcard
    have hle_dim : Module.finrank (ZMod 2) (pkcPublicParityCheck hk Q).checkedBy ≤ 2 ^ m := by
      have h1 := Submodule.finrank_le (pkcPublicParityCheck hk Q).checkedBy
      simp only [Module.finrank_pi, Fintype.card_fin] at h1
      exact h1
    omega
  have heq : (pkcEncMatrix hk Q).generatedBy = (pkcPublicParityCheck hk Q).checkedBy :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_gen, hdim_chk])
  rw [heq]
  exact isParityCheckMatrix_checkedBy (pkcPublicParityCheck hk Q)

/-! ### 2. Algorithm 2: Encryption (`Enc`) -/

/-- PKC-PC encryption (Algorithm 2, `paper.md:149–158`): given public key $Q$, plaintext
`msg : Fin k → ZMod 2`, and error vector `err : Fin (2 ^ m) → ZMod 2`, outputs the ciphertext
$c = m G' + e$ where $G' = [I_k \mid Q]$. -/
def pkcEncrypt {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2))
    (msg : Fin k → ZMod 2) (err : Fin (2 ^ m) → ZMod 2) : Fin (2 ^ m) → ZMod 2 :=
  msg ᵥ* pkcEncMatrix hk Q + err

/-- On the systematic message coordinates $c < k$, `pkcEncrypt` outputs $m_c + e_c$. -/
theorem pkcEncrypt_apply_lt {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2))
    (msg : Fin k → ZMod 2) (err : Fin (2 ^ m) → ZMod 2) (c : Fin (2 ^ m)) (hc : c.val < k) :
    pkcEncrypt hk Q msg err c = msg ⟨c.val, hc⟩ + err c := by
  simp only [pkcEncrypt, Pi.add_apply, Matrix.vecMul, dotProduct]
  congr 1
  rw [Finset.sum_eq_single ⟨c.val, hc⟩]
  · rw [pkcEncMatrix_apply_lt hk Q ⟨c.val, hc⟩ c hc, ite_eq_left rfl, mul_one]
  · intro r _ hr
    rw [pkcEncMatrix_apply_lt hk Q r c hc, ite_eq_right (fun h ↦ hr (Fin.ext h)), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- On the parity coordinates $c \ge k$, `pkcEncrypt` outputs $(m Q)_{c - k} + e_c$. -/
theorem pkcEncrypt_apply_ge {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2))
    (msg : Fin k → ZMod 2) (err : Fin (2 ^ m) → ZMod 2) (c : Fin (2 ^ m)) (hc : ¬ c.val < k) :
    pkcEncrypt hk Q msg err c = (msg ᵥ* Q) ⟨c.val - k, by have := c.isLt; omega⟩ + err c := by
  simp only [pkcEncrypt, Pi.add_apply, Matrix.vecMul, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pkcEncMatrix_apply_ge hk Q r c hc]

/-- Public syndrome invariance (`Cslib.Code.syndrome`): the syndrome of any PKC-PC ciphertext
$c = m G' + e$ with respect to $H' = [Q^T \mid I_{n-k}]$ depends only on the perturbation error
vector $e$ (and vanishes iff $e$ is a public codeword). -/
theorem pkcPublicSyndrome_encrypt {m k : ℕ} (hk : k ≤ 2 ^ m)
    (Q : Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2))
    (msg : Fin k → ZMod 2) (err : Fin (2 ^ m) → ZMod 2) :
    Cslib.Code.syndrome (pkcPublicParityCheck hk Q) (pkcEncrypt hk Q msg err) =
      Cslib.Code.syndrome (pkcPublicParityCheck hk Q) err := by
  rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq]
  have hcode : msg ᵥ* pkcEncMatrix hk Q ∈ (pkcEncMatrix hk Q).generatedBy :=
    mem_generatedBy_iff.mpr ⟨msg, rfl⟩
  have hzero : pkcPublicParityCheck hk Q *ᵥ (msg ᵥ* pkcEncMatrix hk Q) = 0 :=
    ((LinearCode.isParityCheckMatrix_iff_mem.mp
      (isParityCheckMatrix_pkcPublicParityCheck hk Q)) _).mp hcode
  rw [pkcEncrypt, Matrix.mulVec_add, hzero, zero_add]

/-! ### 3. Algorithm 2 (Dec): Decryption, SC Recovery, DFR Bound, and `Cslib.Crypto.PKE` -/

/-- Step 1 of PKC-PC decryption (Section 3.3, `paper.md:168,177`): unpermute the ciphertext via
$c' = c P^{-1}$. -/
def pkcUnpermute {m : ℕ} (A : Finset (Fin (2 ^ m))) (c : Fin (2 ^ m) → ZMod 2) :
    Fin (2 ^ m) → ZMod 2 :=
  c ᵥ* (pkcPermMatrix A)⁻¹

/-- **Section 3.3 Step 1 Identity (`paper.md:168,177`)**: unpermuting an encrypted ciphertext yields
$c' = c P^{-1} = m S^{-1} G_{\mathcal{A}} + e P^{-1}$. -/
theorem pkcUnpermute_encrypt {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (msg : Fin A.card → ZMod 2) (err : Fin (2 ^ m) → ZMod 2) :
    pkcUnpermute A
        (pkcEncrypt ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
          (pkcPublicKey A) msg err) =
      (msg ᵥ* (pkcScrambleMatrix A)⁻¹) ᵥ* pkcSecretGen A + err ᵥ* (pkcPermMatrix A)⁻¹ := by
  rw [pkcUnpermute, pkcEncrypt, Matrix.add_vecMul, ← pkcKeyGen_systematic_form A]
  congr 1
  rw [Matrix.vecMul_vecMul, Matrix.mul_assoc ((pkcScrambleMatrix A)⁻¹ * pkcSecretGen A),
    Matrix.mul_nonsing_inv _ (by rw [pkcPermMatrix_det]; exact isUnit_one), Matrix.mul_one,
    Matrix.vecMul_vecMul]

/-- The full-length polar encoder input $u = (u_{\mathcal{A}}, u_{\mathcal{A}^c}) =
(m S^{-1}, 0)$ corresponding to plaintext $m$ (Section 3.3, `paper.md:168`). -/
def pkcEncoderInput {m : ℕ} (A : Finset (Fin (2 ^ m))) (msg : Fin A.card → ZMod 2) :
    Fin (2 ^ m) → ZMod 2 :=
  fun j ↦
    if hj : j ∈ A then
      (msg ᵥ* (pkcScrambleMatrix A)⁻¹) ((A.orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else
      0

/-- Frozen coordinates of `pkcEncoderInput A msg` vanish (`u_i = 0` for $i \in \mathcal{A}^c$). -/
theorem pkcEncoderInput_eq_zero_of_notMem {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (msg : Fin A.card → ZMod 2) {i : Fin (2 ^ m)} (hi : i ∉ A) :
    pkcEncoderInput A msg i = 0 :=
  dite_eq_right hi

/-- Information coordinates of `pkcEncoderInput A msg` equal $m S^{-1}$. -/
theorem pkcEncoderInput_infoOrderEmb {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (msg : Fin A.card → ZMod 2) (r : Fin A.card) :
    pkcEncoderInput A msg (infoOrderEmb A r) = (msg ᵥ* (pkcScrambleMatrix A)⁻¹) r := by
  have hm : infoOrderEmb A r ∈ A := infoOrderEmb_mem A r
  rw [pkcEncoderInput, dite_eq_left hm]
  congr 1
  have hsub : (⟨infoOrderEmb A r, hm⟩ : A) = A.orderIsoOfFin rfl r :=
    Subtype.ext (infoOrderEmb_eq_orderIsoOfFin A r)
  rw [hsub, OrderIso.symm_apply_apply]

/-- Polar encoding `pkcEncoderInput A msg` by $G_{2^m}$ equals $(m S^{-1}) G_{\mathcal{A}}$. -/
theorem pkcEncoderInput_vecMul_polarTransform {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (msg : Fin A.card → ZMod 2) :
    pkcEncoderInput A msg ᵥ* polarTransformMatrix m =
      (msg ᵥ* (pkcScrambleMatrix A)⁻¹) ᵥ* pkcSecretGen A := by
  let eIso : Fin A.card ≃ A := (A.orderIsoOfFin rfl).toEquiv
  have heIso_val : ∀ r : Fin A.card, (eIso r).1 = infoOrderEmb A r :=
    fun r ↦ (infoOrderEmb_eq_orderIsoOfFin A r).symm
  ext j
  simp only [Matrix.vecMul, dotProduct, pkcSecretGen_apply]
  calc
    ∑ i : Fin (2 ^ m), pkcEncoderInput A msg i * polarTransformMatrix m i j
      = ∑ i ∈ A, pkcEncoderInput A msg i * polarTransformMatrix m i j := by
          refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
          intro i _ hi
          rw [pkcEncoderInput_eq_zero_of_notMem A msg hi, zero_mul]
    _ = ∑ s : A, pkcEncoderInput A msg s.1 * polarTransformMatrix m s.1 j :=
          (Finset.sum_coe_sort A
            (fun i ↦ pkcEncoderInput A msg i * polarTransformMatrix m i j)).symm
    _ = ∑ r : Fin A.card,
          pkcEncoderInput A msg (infoOrderEmb A r) *
            polarTransformMatrix m (infoOrderEmb A r) j :=
          (Fintype.sum_equiv eIso _ _ fun r ↦ by rw [heIso_val r]).symm
    _ = ∑ r : Fin A.card,
          (msg ᵥ* (pkcScrambleMatrix A)⁻¹) r * polarTransformMatrix m (infoOrderEmb A r) j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pkcEncoderInput_infoOrderEmb]

/-- Unpermuted ciphertext expressed directly as a noisy polar codeword
$c' = u G_{2^m} + e P^{-1}$ with $u = \mathrm{pkcEncoderInput}\;A\;m$ (Section 3.3,
`paper.md:168`). -/
theorem pkcUnpermute_encrypt_eq_polarEncode_add {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (msg : Fin A.card → ZMod 2) (err : Fin (2 ^ m) → ZMod 2) :
    pkcUnpermute A
        (pkcEncrypt ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
          (pkcPublicKey A) msg err) =
      polarEncodeEquiv m (pkcEncoderInput A msg) + err ᵥ* (pkcPermMatrix A)⁻¹ := by
  rw [pkcUnpermute_encrypt, polarEncodeEquiv_apply, pkcEncoderInput_vecMul_polarTransform]

/-- Secret polar syndrome invariance: after unpermuting $c' = c P^{-1}$, multiplying by the polar
parity-check matrix $H_P$ (Section 2.1 Step 6) yields $H_P (e P^{-1})^T$. -/
theorem pkcSecretSyndrome_unpermute_encrypt {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (msg : Fin A.card → ZMod 2) (err : Fin (2 ^ m) → ZMod 2) :
    Cslib.Code.syndrome (polarParityCheckMatrix A)
        (pkcUnpermute A
          (pkcEncrypt ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
            (pkcPublicKey A) msg err)) =
      Cslib.Code.syndrome (polarParityCheckMatrix A) (err ᵥ* (pkcPermMatrix A)⁻¹) := by
  rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq, pkcUnpermute_encrypt_eq_polarEncode_add,
    Matrix.mulVec_add]
  have hcode : polarEncodeEquiv m (pkcEncoderInput A msg) ∈ polarCode m A := by
    rw [mem_polarCode_iff_exists_vecMul]
    exact ⟨pkcEncoderInput A msg, fun i hi ↦ pkcEncoderInput_eq_zero_of_notMem A msg hi,
      (polarEncodeEquiv_apply m _).symm⟩
  have hzero : polarParityCheckMatrix A *ᵥ polarEncodeEquiv m (pkcEncoderInput A msg) = 0 :=
    ((LinearCode.isParityCheckMatrix_iff_mem.mp
      (isParityCheckMatrix_polarParityCheckMatrix m A)) _).mp hcode
  rw [hzero, zero_add]

/-- Steps 3–4 of PKC-PC decryption (Section 3.3, `paper.md:168,179–180`): extract the information
subvector $u_{\mathcal{A}}$ from $\hat{u}$ and recover $m = u_{\mathcal{A}} S$. -/
def pkcRecoverMessage {m : ℕ} (A : Finset (Fin (2 ^ m))) (uHat : Fin (2 ^ m) → ZMod 2) :
    Fin A.card → ZMod 2 :=
  (fun r : Fin A.card ↦ uHat (infoOrderEmb A r)) ᵥ* pkcScrambleMatrix A

/-- Exact algebraic message recovery (Section 3.3 Step 4, `paper.md:168,180`): whenever the polar
decoder recovers $\hat{u} = \mathrm{pkcEncoderInput}\;A\;m$, multiplying $u_{\mathcal{A}}$ by $S$
recovers $m$. -/
theorem pkcRecoverMessage_encoderInput {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (msg : Fin A.card → ZMod 2) :
    pkcRecoverMessage A (pkcEncoderInput A msg) = msg := by
  unfold pkcRecoverMessage
  have hsub : (fun r : Fin A.card ↦ pkcEncoderInput A msg (infoOrderEmb A r)) =
      msg ᵥ* (pkcScrambleMatrix A)⁻¹ :=
    funext (pkcEncoderInput_infoOrderEmb A msg)
  rw [hsub, Matrix.vecMul_vecMul, pkcScrambleMatrix, polarPrincipalSubmatrix_inv_mul,
    Matrix.vecMul_one]

/-- Full PKC-PC decryption using Arıkan's successive-cancellation polar decoder with all-zero
frozen vector $u_{\mathcal{A}^c} = 0$ (Section 3.3, Algorithm 2 Dec, `paper.md:168–181`). -/
def pkcDecryptSC {m : ℕ} (V : BDMC (ZMod 2))
    (A : Finset (Fin (2 ^ m))) (c : Fin (2 ^ m) → ZMod 2) : Fin A.card → ZMod 2 :=
  pkcRecoverMessage A (polarSCDecode V m A 0 (pkcUnpermute A c))

/-- **Exact Zero-Error SC Decryption of PKC-PC**: over $\mathrm{BSC}(p)$ ($0 \le p < 1/2$),
for every polarization depth $m$, every information set $\mathcal{A}$, and every plaintext $m$,
encrypting with zero perturbation error and applying `pkcDecryptSC` recovers $m$ identically. -/
theorem pkcDecryptSC_encrypt_zero_err (p : ℝ) (hp0 : 0 ≤ p) (hp_half : p < 1 / 2)
    {m : ℕ} (A : Finset (Fin (2 ^ m))) (msg : Fin A.card → ZMod 2) :
    pkcDecryptSC (bscZMod2 p hp0 (by linarith)) A
        (pkcEncrypt ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
          (pkcPublicKey A) msg 0) = msg := by
  rw [pkcDecryptSC, pkcUnpermute_encrypt_eq_polarEncode_add, Matrix.zero_vecMul, add_zero]
  rw [polarSCDecode_noiseless_bsc p hp0 hp_half m A 0 (pkcEncoderInput A msg)
    (fun i hi ↦ pkcEncoderInput_eq_zero_of_notMem A msg hi)]
  exact pkcRecoverMessage_encoderInput A msg

/-- Average decryption failure rate (DFR) of PKC-PC under SC decoding over uniform plaintexts
`msg : Fin A.card → ZMod 2` and i.i.d. $\mathrm{BSC}(p)$ perturbation error vectors
`e : Fin (2 ^ m) → ZMod 2` (Section 3.3–3.4, `paper.md:168,204`). -/
def pkcSCDecryptionFailureRate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (A : Finset (Fin (2 ^ m))) : ℝ :=
  (∑ msg : Fin A.card → ZMod 2, ∑ err : Fin (2 ^ m) → ZMod 2,
      if pkcDecryptSC (bscZMod2 p hp0 hp1) A
          (pkcEncrypt (card_infoSet_le A) (pkcPublicKey A) msg err) ≠ msg then
        (dmcExtend (2 ^ m) (bscZMod2 p hp0 hp1) 0 err).toReal
      else 0) /
    (2 : ℝ) ^ A.card

/-- **Exact DFR Reduction and Bhattacharyya Upper Bound for PKC-PC**: over $\mathrm{BSC}(p)$,
PKC-PC's SC decryption failure rate equals the zero-frozen SC block error probability of
`polarCode m A`, and is therefore upper bounded by
$\frac{1}{2} \sum_{i \in \mathcal{A}} Z(W_n^{(i)}) \le \sum_{i \in \mathcal{A}} Z(W_n^{(i)})$
(Equation (8) & Sections 3.3–3.4, `paper.md:90,168,204`). -/
theorem pkcSCDecryptionFailureRate_le_sum_bhattacharyya (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    pkcSCDecryptionFailureRate p hp0 hp1 A =
      polarSCBlockError (bscZMod2 p hp0 hp1) m A 0 ∧
    pkcSCDecryptionFailureRate p hp0 hp1 A ≤
      (1 / 2 : ℝ) *
        ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel (bscZMod2 p hp0 hp1) m i) ∧
    pkcSCDecryptionFailureRate p hp0 hp1 A ≤
      ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel (bscZMod2 p hp0 hp1) m i) := by
  let V := bscZMod2 p hp0 hp1
  let eIso : Fin A.card ≃ A := (A.orderIsoOfFin rfl).toEquiv
  have heIso_val : ∀ r : Fin A.card, (eIso r).1 = infoOrderEmb A r :=
    fun r ↦ (infoOrderEmb_eq_orderIsoOfFin A r).symm
  let eMsg : (Fin A.card → ZMod 2) ≃ (A → ZMod 2) :=
    { toFun := fun msg a ↦ (msg ᵥ* (pkcScrambleMatrix A)⁻¹) (eIso.symm a)
      invFun := fun uA ↦ (fun r : Fin A.card ↦ uA (eIso r)) ᵥ* pkcScrambleMatrix A
      left_inv := fun msg ↦ by
        dsimp only
        have h : (fun r : Fin A.card ↦ (msg ᵥ* (pkcScrambleMatrix A)⁻¹) (eIso.symm (eIso r))) =
            msg ᵥ* (pkcScrambleMatrix A)⁻¹ := by
          funext r; rw [Equiv.symm_apply_apply]
        rw [h, Matrix.vecMul_vecMul, pkcScrambleMatrix, polarPrincipalSubmatrix_inv_mul,
          Matrix.vecMul_one]
      right_inv := fun uA ↦ by
        funext a
        dsimp only
        rw [Matrix.vecMul_vecMul, pkcScrambleMatrix, polarPrincipalSubmatrix_mul_inv,
          Matrix.vecMul_one, Equiv.apply_symm_apply] }
  have hmerge_eq : ∀ msg : Fin A.card → ZMod 2,
      polarMergeBits A (eMsg msg) 0 = pkcEncoderInput A msg := by
    intro msg
    ext j
    by_cases hj : j ∈ A
    · rw [polarMergeBits_apply_mem A (eMsg msg) 0 hj, pkcEncoderInput, dite_eq_left hj]
      rfl
    · rw [polarMergeBits_apply_notMem A (eMsg msg) 0 hj, pkcEncoderInput, dite_eq_right hj]
      rfl
  have heq : pkcSCDecryptionFailureRate p hp0 hp1 A = polarSCBlockError V m A 0 := by
    rw [pkcSCDecryptionFailureRate, polarSCBlockError_zero_eq]
    congr 1
    refine Fintype.sum_equiv eMsg _ _ fun msg ↦ ?_
    let x := polarEncodeEquiv m (pkcEncoderInput A msg)
    let eErr : (Fin (2 ^ m) → ZMod 2) ≃ (Fin (2 ^ m) → ZMod 2) :=
      { toFun := fun err ↦ x + err ᵥ* (pkcPermMatrix A)⁻¹
        invFun := fun z ↦ (z + x) ᵥ* pkcPermMatrix A
        left_inv := fun err ↦ by
          dsimp only
          have hcancel : x + err ᵥ* (pkcPermMatrix A)⁻¹ + x = err ᵥ* (pkcPermMatrix A)⁻¹ := by
            ext j
            simp only [Pi.add_apply]
            have h2 : x j + x j = 0 := CharTwo.add_self_eq_zero (x j)
            calc
              x j + (err ᵥ* (pkcPermMatrix A)⁻¹) j + x j
                = (x j + x j) + (err ᵥ* (pkcPermMatrix A)⁻¹) j := by ring
              _ = (err ᵥ* (pkcPermMatrix A)⁻¹) j := by rw [h2, zero_add]
          rw [hcancel, Matrix.vecMul_vecMul,
            Matrix.nonsing_inv_mul _ (by rw [pkcPermMatrix_det]; exact isUnit_one),
            Matrix.vecMul_one]
        right_inv := fun z ↦ by
          dsimp only
          rw [Matrix.vecMul_vecMul,
            Matrix.mul_nonsing_inv _ (by rw [pkcPermMatrix_det]; exact isUnit_one),
            Matrix.vecMul_one]
          ext j
          simp only [Pi.add_apply]
          have h2 : x j + x j = 0 := CharTwo.add_self_eq_zero (x j)
          calc
            x j + (z j + x j) = (x j + x j) + z j := by ring
            _ = z j := by rw [h2, zero_add] }
    refine Fintype.sum_equiv eErr _ _ fun err ↦ ?_
    have hprob :
        (dmcExtend (2 ^ m) V 0 err).toReal =
          (dmcExtend (2 ^ m) V (polarEncodeEquiv m (polarMergeBits A (eMsg msg) 0))
            (eErr err)).toReal := by
      rw [hmerge_eq msg]
      change (dmcExtend (2 ^ m) V 0 err).toReal =
        (dmcExtend (2 ^ m) V x (x + err ᵥ* (pkcPermMatrix A)⁻¹)).toReal
      have hshift :
          (dmcExtend (2 ^ m) V x (x + err ᵥ* (pkcPermMatrix A)⁻¹)).toReal =
            (dmcExtend (2 ^ m) V 0 (err ᵥ* (pkcPermMatrix A)⁻¹)).toReal := by
        have h := toReal_dmcExtend_add_shift (toReal_bscZMod2_add p hp0 hp1)
          0 (err ᵥ* (pkcPermMatrix A)⁻¹) x
        simpa [add_comm] using h
      rw [hshift, toReal_dmcExtend_apply, toReal_dmcExtend_apply]
      refine (Fintype.prod_equiv (pkcPermEquiv A).symm _ _ fun j ↦ ?_).symm
      rw [vecMul_pkcPermMatrix_inv_apply]
      rfl
    have hcond :
        (pkcDecryptSC V A (pkcEncrypt (card_infoSet_le A) (pkcPublicKey A) msg err) ≠ msg) ↔
          (polarSCDecode V m A 0 (eErr err) ≠ polarMergeBits A (eMsg msg) 0) := by
      rw [hmerge_eq msg]
      have hdec_eq :
          pkcDecryptSC V A (pkcEncrypt (card_infoSet_le A) (pkcPublicKey A) msg err) =
            pkcRecoverMessage A (polarSCDecode V m A 0 (eErr err)) := by
        rw [pkcDecryptSC, pkcUnpermute_encrypt_eq_polarEncode_add]
        rfl
      rw [hdec_eq]
      constructor
      · intro h hEq
        apply h
        rw [hEq, pkcRecoverMessage_encoderInput]
      · intro h hEq
        apply h
        ext j
        by_cases hj : j ∈ A
        · let r := eIso.symm ⟨j, hj⟩
          have hr : infoOrderEmb A r = j := by
            rw [← heIso_val r]
            exact congrArg Subtype.val (Equiv.apply_symm_apply eIso ⟨j, hj⟩)
          have hmul : (fun t : Fin A.card ↦ polarSCDecode V m A 0 (eErr err) (infoOrderEmb A t)) =
              msg ᵥ* (pkcScrambleMatrix A)⁻¹ := by
            calc
              (fun t : Fin A.card ↦ polarSCDecode V m A 0 (eErr err) (infoOrderEmb A t))
                = pkcRecoverMessage A (polarSCDecode V m A 0 (eErr err)) ᵥ*
                    (pkcScrambleMatrix A)⁻¹ := by
                    rw [pkcRecoverMessage, Matrix.vecMul_vecMul, pkcScrambleMatrix,
                      polarPrincipalSubmatrix_mul_inv, Matrix.vecMul_one]
              _ = msg ᵥ* (pkcScrambleMatrix A)⁻¹ := by rw [hEq]
          have ht := congrFun hmul r
          rw [hr] at ht
          rw [ht, ← hr, pkcEncoderInput_infoOrderEmb]
        · rw [polarSCDecode_eq_frozen_of_notMem V m A 0 (eErr err) hj,
            pkcEncoderInput_eq_zero_of_notMem A msg hj]
          rfl
    by_cases h1 :
        pkcDecryptSC V A (pkcEncrypt (card_infoSet_le A) (pkcPublicKey A) msg err) ≠ msg
    · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1), hprob]
    · rw [ite_eq_right h1, ite_eq_right (mt hcond.mpr h1)]
  obtain ⟨hb1, hb2⟩ := sc_zeroFrozen_bsc_blockError_le_sum_bhattacharyya p hp0 hp1 m A
  exact ⟨heq, heq ▸ hb1, heq ▸ hb2⟩

/-- Bounded-distance polar decoder for PKC-PC: unpermutes $c' = c P^{-1}$, finds a polar codeword
$x \in \mathrm{polarCode}\;m\;A$ within Hamming distance $\le t$ of $c'$, applies $u = x G_{2^m}$,
and recovers $m = u_{\mathcal{A}} S$. Returns `none` if no codeword lies within radius $t$. -/
def pkcDecryptMinDist {m : ℕ} (A : Finset (Fin (2 ^ m))) (t : ℕ)
    (c : Fin (2 ^ m) → ZMod 2) : Option (Fin A.card → ZMod 2) := by
  classical
  let c' := pkcUnpermute A c
  exact if h : ∃ x : Fin (2 ^ m) → ZMod 2, x ∈ polarCode m A ∧ hammingDist c' x ≤ t then
    some (pkcRecoverMessage A (h.choose ᵥ* polarTransformMatrix m))
  else
    none

/-- **Bounded-Weight Exact Decryption Correctness**: whenever $\mathcal{A}$ is nonempty,
$2 t < \min_{i \in \mathcal{A}} 2^{w_2(i)}$ (i.e., $t$ is strictly below half the minimum Hamming
distance of `polarCode m A`), and $w_H(e) \le t$, `pkcDecryptMinDist` recovers every plaintext $m$
with zero error. -/
theorem pkcDecryptMinDist_encrypt_eq_some {m : ℕ} {A : Finset (Fin (2 ^ m))} (hA : A.Nonempty)
    {t : ℕ} (ht : 2 * t < A.inf' hA (fun i ↦ 2 ^ indexBitWeight m i))
    (msg : Fin A.card → ZMod 2) {err : Fin (2 ^ m) → ZMod 2} (herr : hammingNorm err ≤ t) :
    pkcDecryptMinDist A t
        (pkcEncrypt ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
          (pkcPublicKey A) msg err) = some msg := by
  classical
  let c' := pkcUnpermute A (pkcEncrypt (card_infoSet_le A) (pkcPublicKey A) msg err)
  let x₀ := polarEncodeEquiv m (pkcEncoderInput A msg)
  have hx₀_mem : x₀ ∈ polarCode m A := by
    rw [mem_polarCode_iff_exists_vecMul]
    exact ⟨pkcEncoderInput A msg, fun i hi ↦ pkcEncoderInput_eq_zero_of_notMem A msg hi,
      (polarEncodeEquiv_apply m _).symm⟩
  have hx₀_dist : hammingDist c' x₀ ≤ t := by
    have hsub : -c' + x₀ = err ᵥ* (pkcPermMatrix A)⁻¹ := by
      have heq : -c' + x₀ = c' - x₀ := by
        ext j
        simp [CharTwo.neg_eq, sub_eq_add_neg]
      rw [heq]
      dsimp only [c', x₀]
      rw [pkcUnpermute_encrypt_eq_polarEncode_add, add_sub_cancel_left]
    rw [hammingDist_eq_hammingNorm, hsub, hammingNorm_vecMul_pkcPermMatrix_inv]
    exact herr
  have hex : ∃ x : Fin (2 ^ m) → ZMod 2, x ∈ polarCode m A ∧ hammingDist c' x ≤ t :=
    ⟨x₀, hx₀_mem, hx₀_dist⟩
  have hdef : pkcDecryptMinDist A t (pkcEncrypt (card_infoSet_le A) (pkcPublicKey A) msg err) =
      some (pkcRecoverMessage A (hex.choose ᵥ* polarTransformMatrix m)) := by
    unfold pkcDecryptMinDist
    exact dite_eq_left hex
  rw [hdef]
  congr 1
  have huniq : hex.choose = x₀ := by
    by_contra hne
    have htri : hammingDist hex.choose x₀ ≤ hammingDist hex.choose c' + hammingDist c' x₀ :=
      hammingDist_triangle hex.choose c' x₀
    rw [hammingDist_comm hex.choose c'] at htri
    have hle2t : hammingDist hex.choose x₀ ≤ 2 * t := by
      have := hex.choose_spec.2
      omega
    have hmin_eq : Set.hammingMinDist (polarCode m A : Set (Fin (2 ^ m) → ZMod 2)) =
        A.inf' hA (fun i ↦ 2 ^ indexBitWeight m i) :=
      hammingMinDist_polarCode_eq_inf' hA
    have hmin_le : Set.hammingMinDist (polarCode m A : Set (Fin (2 ^ m) → ZMod 2)) ≤
        hammingDist hex.choose x₀ :=
      Set.hammingMinDist_le hex.choose_spec.1 hx₀_mem hne
    omega
  rw [huniq]
  dsimp only [x₀]
  rw [polarEncodeEquiv_apply, vecMul_polarTransformMatrix_vecMul]
  exact pkcRecoverMessage_encoderInput A msg

/-! ### 4. Probabilistic `Cslib.Crypto.PKE` Instantiation and Correctness -/

/-- Reindexed public key matrix `Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2)` for an information set
`A` of fixed cardinality `hA : A.card = k`. -/
def pkcPublicKeyOfCard {m k : ℕ} (A : Finset (Fin (2 ^ m))) (hA : A.card = k) :
    Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2) :=
  (pkcPublicKey A).submatrix (finCongr hA).symm
    (finCongr (by rw [hA] : 2 ^ m - A.card = 2 ^ m - k)).symm

/-- Reindexed bounded-distance decryption returning `Option (Fin k → ZMod 2)` for an information
set `A` of fixed cardinality `hA : A.card = k`. -/
def pkcDecryptMinDistOfCard {m k : ℕ} (A : Finset (Fin (2 ^ m))) (hA : A.card = k) (t : ℕ)
    (c : Fin (2 ^ m) → ZMod 2) : Option (Fin k → ZMod 2) :=
  (pkcDecryptMinDist A t c).map fun msg ↦ msg ∘ (finCongr hA).symm

/-- Instantiation of PKC-PC as a canonical `Cslib.Crypto.PKE` public-key encryption scheme over
fixed parameters `(m, k, t)` and a nonempty family `candidates` of $k$-element information sets
(modeling Algorithm 1 Step 5's uniform selection of $\mathcal{A}(s)$ from the $n R_0$ best
bit-channels and Algorithm 2 Step 2's uniform sampling of a weight-$\le t$ error vector). -/
def pkcPKE (m k : ℕ) (hk : k ≤ 2 ^ m) (t : ℕ)
    (candidates : Finset { A : Finset (Fin (2 ^ m)) // A.card = k })
    (hcand : candidates.Nonempty) :
    PKE (Matrix (Fin k) (Fin (2 ^ m - k)) (ZMod 2))
      { A : Finset (Fin (2 ^ m)) // A.card = k }
      (Fin k → ZMod 2)
      (Fin (2 ^ m) → ZMod 2) where
  keyGen :=
    let _ : Nonempty candidates := ⟨⟨hcand.choose, hcand.choose_spec⟩⟩
    do
      let chosen ← ProbComp.uniform candidates
      pure (pkcPublicKeyOfCard chosen.1.1 chosen.1.2, chosen.1)
  encrypt Q msg :=
    let _ : Nonempty { e : Fin (2 ^ m) → ZMod 2 // hammingNorm e ≤ t } :=
      ⟨⟨0, by simp⟩⟩
    do
      let err ← ProbComp.uniform { e : Fin (2 ^ m) → ZMod 2 // hammingNorm e ≤ t }
      pure (pkcEncrypt hk Q msg err.1)
  decrypt sk c := pkcDecryptMinDistOfCard sk.1 sk.2 t c

/-- **PKE Correctness (`Cslib.Crypto.PKE.Correct`) for PKC-PC**: if every candidate information set
$\mathcal{A}$ in `candidates` is nonempty and satisfies
$2 t < \min_{i \in \mathcal{A}} 2^{w_2(i)}$, then `pkcPKE` is a correct public-key encryption
scheme under `Cslib.Crypto.PKE.Correct`. -/
theorem pkcPKE_correct (m k : ℕ) (hk : k ≤ 2 ^ m) (t : ℕ)
    (candidates : Finset { A : Finset (Fin (2 ^ m)) // A.card = k })
    (hcand : candidates.Nonempty)
    (hdist : ∀ A ∈ candidates, ∃ hne : A.1.Nonempty,
      2 * t < A.1.inf' hne (fun i ↦ 2 ^ indexBitWeight m i)) :
    (pkcPKE m k hk t candidates hcand).Correct := by
  intro keys hkeys msg c hc
  dsimp only [pkcPKE] at hkeys hc ⊢
  rw [ProbComp.eval_bind, ProbComp.eval_uniform] at hkeys hc
  rw [PMF.mem_support_bind_iff] at hkeys hc
  rcases hkeys with ⟨chosen, _, hkey_eq⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkey_eq
  rcases hc with ⟨err, _, hc_eq⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc_eq
  subst hkey_eq
  subst hc_eq
  dsimp only
  obtain ⟨hne, ht⟩ := hdist chosen.1 chosen.2
  have hcard : chosen.1.1.card = k := chosen.1.2
  let msg' : Fin chosen.1.1.card → ZMod 2 := msg ∘ finCongr hcard
  have henc_eq :
      pkcEncrypt hk (pkcPublicKeyOfCard chosen.1.1 hcard) msg err.1 =
        pkcEncrypt (card_infoSet_le chosen.1.1) (pkcPublicKey chosen.1.1) msg' err.1 := by
    ext j
    by_cases hj : j.val < k
    · have hj' : j.val < chosen.1.1.card := by omega
      rw [pkcEncrypt_apply_lt hk _ msg err.1 j hj,
        pkcEncrypt_apply_lt (card_infoSet_le chosen.1.1) _ msg' err.1 j hj']
      rfl
    · have hj' : ¬ j.val < chosen.1.1.card := by omega
      rw [pkcEncrypt_apply_ge hk _ msg err.1 j hj,
        pkcEncrypt_apply_ge (card_infoSet_le chosen.1.1) _ msg' err.1 j hj']
      congr 1
      simp only [Matrix.vecMul, dotProduct, pkcPublicKeyOfCard, Matrix.submatrix_apply, msg',
        Function.comp_apply]
      refine (Fintype.sum_equiv (finCongr hcard) _ _ fun r ↦ ?_).symm
      congr 1
      rw [Equiv.symm_apply_apply]
      congr 1
      ext
      simp [hcard]
  rw [pkcDecryptMinDistOfCard, henc_eq,
    pkcDecryptMinDist_encrypt_eq_some hne ht msg' err.2]
  simp only [Option.map_some, Option.some.injEq]
  funext i
  simp [msg']

end Papers.arxiv_2212_13421
