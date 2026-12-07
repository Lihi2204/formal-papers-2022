module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Singal, Che Chiang, Eugene Hsu,
   Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh, "Counting stabiliser codes for arbitrary
   dimension", arXiv:2209.01449 (v2), https://arxiv.org/abs/2209.01449, DOI:
   https://doi.org/10.22331/q-2023-07-06-1048. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.SymplecticGroup.PrimePowerCard
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Papers.arxiv_2209_01449.StabilizerCodes
public import Papers.arxiv_2209_01449.SubgroupStructure

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.GeneralLinearGroup.ZModCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_01449.TnkDecomposition
import TauCeti.Data.ZMod.Divisibility

/-!
# Counting $[[n, k]]_d$ Stabilizer Codes (`arXiv:2209.01449v2`)

This module formalizes Section 5 (`sec:cardinality_nkd`) of "Counting stabiliser codes for
arbitrary dimension" (`arXiv:2209.01449v2`) under standard Lean axioms:

- **Counting quantities**: `nStab n k d`, `nStabSpaces n k d`, `nStabStates n d`, and
  `zetaFactor p n k`.
- **Coset bijection (`lem:count`)**: `stabilizerCodeEquivQuotient`,
  `nStab_mul_natCard_tnkSubgroup`, `nStab_eq_div`, `nStabSpaces_eq`, and `nStabStates_eq`.
- **Chinese remainder factorization (`thm:counting_general_d`, Eq. `eq:count_stab2`)**:
  `tnkSubgroupZModEquivPiPrimePow`, `natCard_tnkSubgroup_eq_prod_primeFactors`, and
  `nStab_eq_prod_primeFactors`.
- **Prime-power and prime formulas (`lem:stabiliser_codes`, `rem:d_prime_Gross`)**:
  `nStab_prime_pow`, `nStab_prime`, `nStabSpaces_prime`, and their `ℝ` casts.
- **General-$d$ product formula (`thm:counting_general_d`, Eqs. `eq:Gaussian_coeff`,
  `eq:count_stab2_1`)**: `qBinom_mul_prod_add_one_eq_zetaFactor`, `nStab_prime_pow_real`,
  `nStab_real`, `nStabSpaces_real`, and `nStabStates_real`.
- **Concrete evaluations**: `nStab 1 0 2 = 3`, `nStabStates 1 2 = 6`, `nStab 1 0 4 = 6`,
  `nStabStates 1 4 = 24`, `nStab 1 0 6 = 12`, and `nStabStates 1 6 = 72`.
-/

public section

namespace Papers.arxiv_2209_01449

/-! ### 1. Counting Definitions -/

/-- Number of $[[n, k]]_d$ stabilizer codes over $\mathbb{Z}_d$. -/
noncomputable def nStab (n k d : ℕ) : ℕ :=
  Nat.card (StabilizerCode d n k)

/-- Unapplied definitional equation for `nStab`. -/
theorem nStab_def : nStab = fun n k d ↦ Nat.card (StabilizerCode d n k) := by rfl

/-- Evaluation of `nStab`. -/
@[simp] theorem nStab_apply (n k d : ℕ) :
    nStab n k d = Nat.card (StabilizerCode d n k) := by rfl

/-- Number of $[[n, k]]_d$ stabilizer code subspaces in $(\mathbb{C}^d)^{\otimes n}$
(equal to `0` at the degenerate modulus `d = 0`). -/
noncomputable def nStabSpaces (n k d : ℕ) : ℕ :=
  if hd : d = 0 then 0 else
    let _ : NeZero d := ⟨hd⟩
    Nat.card (StabilizerCodeSpace d n k)

/-- Unapplied definitional equation for `nStabSpaces`. -/
theorem nStabSpaces_def :
    nStabSpaces = fun n k d ↦
      if hd : d = 0 then 0 else
        let _ : NeZero d := ⟨hd⟩
        Nat.card (StabilizerCodeSpace d n k) := by rfl

/-- At `d = 0`, `nStabSpaces n k 0 = 0`. -/
@[simp] theorem nStabSpaces_zero (n k : ℕ) : nStabSpaces n k 0 = 0 := by
  simp [nStabSpaces_def]

/-- Evaluation of `nStabSpaces` when `[NeZero d]` is available. -/
@[simp] theorem nStabSpaces_apply (n k d : ℕ) [NeZero d] :
    nStabSpaces n k d = Nat.card (StabilizerCodeSpace d n k) := by
  simp [nStabSpaces_def, NeZero.ne d]

/-- Number of $n$-qudit stabilizer states over $\mathbb{Z}_d$ (`k = 0`). -/
noncomputable def nStabStates (n d : ℕ) : ℕ :=
  nStabSpaces n 0 d

/-- Unapplied definitional equation for `nStabStates`. -/
theorem nStabStates_def : nStabStates = fun n d ↦ nStabSpaces n 0 d := by rfl

/-- Evaluation of `nStabStates`. -/
@[simp] theorem nStabStates_apply (n d : ℕ) :
    nStabStates n d = nStabSpaces n 0 d := by rfl

/-- Local Euler-type prime factor $\zeta_p(n, k)$ appearing in the general-$d$ counting
formula. -/
noncomputable def zetaFactor (p n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (n - k),
    (1 - (p : ℝ)⁻¹ ^ (2 * (n - j))) / (1 - (p : ℝ)⁻¹ ^ (n - k - j))

/-- Unapplied definitional equation for `zetaFactor`. -/
theorem zetaFactor_def :
    zetaFactor = fun (p n k : ℕ) ↦
      ∏ j ∈ Finset.range (n - k),
        (1 - (p : ℝ)⁻¹ ^ (2 * (n - j))) / (1 - (p : ℝ)⁻¹ ^ (n - k - j)) := by rfl

/-- Single-product definitional equation for `zetaFactor`. -/
theorem zetaFactor_eq_prod (p n k : ℕ) :
    zetaFactor p n k =
      ∏ j ∈ Finset.range (n - k),
        (1 - (p : ℝ)⁻¹ ^ (2 * (n - j))) / (1 - (p : ℝ)⁻¹ ^ (n - k - j)) := by rfl

/-- Evaluation of `zetaFactor` in `simp`-normal form. -/
@[simp] theorem zetaFactor_apply (p n k : ℕ) :
    zetaFactor p n k =
      (∏ j ∈ Finset.range (n - k), (1 - ((p : ℝ) ^ (2 * (n - j)))⁻¹)) /
        ∏ j ∈ Finset.range (n - k), (1 - ((p : ℝ) ^ (n - k - j))⁻¹) := by
  simp [zetaFactor_def]

/-! ### 2. Coset Bijection and Quotient Formula (`lem:count`) -/

private lemma ofCheckMatrix_checkColsBlock_eq_iff {d n k : ℕ} {hk : k ≤ n}
    (M₁ M₂ : Matrix.symplecticGroup (Fin n) (ZMod d)) :
    StabilizerCode.ofCheckMatrix (checkColsBlock_isCheckMatrix hk M₁) =
        StabilizerCode.ofCheckMatrix (checkColsBlock_isCheckMatrix hk M₂) ↔
      (QuotientGroup.mk M₁ :
          Matrix.symplecticGroup (Fin n) (ZMod d) ⧸ tnkSubgroup d n k hk) =
        QuotientGroup.mk M₂ := by
  rw [StabilizerCode.ext_iff, StabilizerCode.carrier_ofCheckMatrix,
    StabilizerCode.carrier_ofCheckMatrix, colSpan_eq_iff_exists_gl]
  simp only [checkColsBlock_isCheckMatrix_mat]
  rw [← mul_inv_mem_tnkSubgroup_iff_checkColsBlock, ← QuotientGroup.eq]

/-- **Lemma `lem:count` (bijection form)**: for `2 ≤ d` and `k ≤ n`, `[[n, k]]_d` stabilizer codes
are in explicit bijection with left cosets of `tnkSubgroup d n k hk` in
`Matrix.symplecticGroup (Fin n) (ZMod d)`. -/
noncomputable def stabilizerCodeEquivQuotient {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n) :
    StabilizerCode d n k ≃
      Matrix.symplecticGroup (Fin n) (ZMod d) ⧸ tnkSubgroup d n k hk where
  toFun V :=
    let H := Classical.choose V.exists_checkMatrix
    QuotientGroup.mk (Classical.choose (exists_symplectic_extending_checkMatrix hd hk H))
  invFun := Quotient.lift
    (fun M ↦ StabilizerCode.ofCheckMatrix (checkColsBlock_isCheckMatrix hk M))
    fun M₁ M₂ h ↦ (ofCheckMatrix_checkColsBlock_eq_iff M₁ M₂).mpr (Quotient.sound h)
  left_inv V := by
    let H := Classical.choose V.exists_checkMatrix
    have hH : V.carrier = H.colSpan := Classical.choose_spec V.exists_checkMatrix
    let M := Classical.choose (exists_symplectic_extending_checkMatrix hd hk H)
    have hM : checkColsBlock hk M.1 = H.mat :=
      Classical.choose_spec (exists_symplectic_extending_checkMatrix hd hk H)
    change StabilizerCode.ofCheckMatrix (checkColsBlock_isCheckMatrix hk M) = V
    refine StabilizerCode.ext ?_
    rw [StabilizerCode.carrier_ofCheckMatrix, hH, colSpan_eq_iff_exists_gl]
    exact ⟨1, by simp [hM]⟩
  right_inv q := Quotient.inductionOn q fun M₀ ↦ by
    let V := StabilizerCode.ofCheckMatrix (checkColsBlock_isCheckMatrix hk M₀)
    let H := Classical.choose V.exists_checkMatrix
    have hH : V.carrier = H.colSpan := Classical.choose_spec V.exists_checkMatrix
    let M := Classical.choose (exists_symplectic_extending_checkMatrix hd hk H)
    have hM : checkColsBlock hk M.1 = H.mat :=
      Classical.choose_spec (exists_symplectic_extending_checkMatrix hd hk H)
    change QuotientGroup.mk M = QuotientGroup.mk M₀
    rw [← ofCheckMatrix_checkColsBlock_eq_iff (hk := hk)]
    refine StabilizerCode.ext ?_
    rw [StabilizerCode.carrier_ofCheckMatrix, StabilizerCode.carrier_ofCheckMatrix,
      show (checkColsBlock_isCheckMatrix hk M).colSpan = H.colSpan from
        (colSpan_eq_iff_exists_gl _ _).mpr ⟨1, by simp [hM]⟩,
      ← hH, StabilizerCode.carrier_ofCheckMatrix]

/-- Inverse of `stabilizerCodeEquivQuotient` on a coset `QuotientGroup.mk M`. -/
@[simp] theorem stabilizerCodeEquivQuotient_symm_mk {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n)
    (M : Matrix.symplecticGroup (Fin n) (ZMod d)) :
    (stabilizerCodeEquivQuotient hd hk).symm (QuotientGroup.mk M) =
      StabilizerCode.ofCheckMatrix (checkColsBlock_isCheckMatrix hk M) := by rfl

/-- Evaluation of `stabilizerCodeEquivQuotient` on a code defined by `checkColsBlock`. -/
@[simp] theorem stabilizerCodeEquivQuotient_ofCheckMatrix {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n)
    (M : Matrix.symplecticGroup (Fin n) (ZMod d)) :
    stabilizerCodeEquivQuotient hd hk
        (StabilizerCode.ofCheckMatrix (checkColsBlock_isCheckMatrix hk M)) =
      QuotientGroup.mk M := by
  rw [← stabilizerCodeEquivQuotient_symm_mk hd hk M, Equiv.apply_symm_apply]

/-- Product identity for `lem:count`:
`nStab n k d * |tnkSubgroup d n k hk| = |Sp(2n, ZMod d)|`. -/
theorem nStab_mul_natCard_tnkSubgroup {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n) :
    nStab n k d * Nat.card (tnkSubgroup d n k hk) =
      Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d)) := by
  rw [nStab_apply, Nat.card_congr (stabilizerCodeEquivQuotient hd hk),
    ← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]

/-- **Lemma `lem:count` (`main.tex:600-610`)**:
`nStab n k d = |Sp(2n, ZMod d)| / |tnkSubgroup|`. -/
theorem nStab_eq_div {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n) :
    nStab n k d =
      Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d)) /
        Nat.card (tnkSubgroup d n k hk) := by
  rw [← nStab_mul_natCard_tnkSubgroup hd hk,
    Nat.mul_div_cancel _ (natCard_tnkSubgroup_pos (by omega) hk)]

/-- Exact relation between `nStabSpaces n k d` and `nStab n k d` for `d ≠ 0`. -/
theorem nStabSpaces_eq {d n k : ℕ} (hd : d ≠ 0) :
    nStabSpaces n k d = d ^ (n - k) * nStab n k d := by
  have : NeZero d := ⟨hd⟩
  rw [nStabSpaces_apply, nStab_apply, natCard_stabilizerCodeSpace_eq]

/-- Exact relation between `nStabStates n d` and `nStab n 0 d` for `d ≠ 0`. -/
theorem nStabStates_eq {d n : ℕ} (hd : d ≠ 0) :
    nStabStates n d = d ^ n * nStab n 0 d := by
  rw [nStabStates_apply, nStabSpaces_eq hd, Nat.sub_zero]

private def checkMatrixMulGL {d n k : ℕ} (H : CheckMatrix d n k)
    (A : GL (Fin (n - k)) (ZMod d)) : CheckMatrix d n k where
  mat := H.mat * A.1
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmul : Matrix.mulVec H.mat (Matrix.mulVec A.1 c) = 0 := by
      rw [Matrix.mulVec_mulVec]
      ext r
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc r
    have hAc : Matrix.mulVec A.1 c = 0 :=
      H.mulVec_injective (hmul.trans (Matrix.mulVec_zero H.mat).symm)
    have hc0 : c = 0 := by
      calc c = Matrix.mulVec ((A⁻¹ : GL (Fin (n - k)) (ZMod d)).1 * A.1) c := by simp
        _ = Matrix.mulVec (A⁻¹ : GL (Fin (n - k)) (ZMod d)).1 (Matrix.mulVec A.1 c) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hAc, Matrix.mulVec_zero]
    exact congrFun hc0 i
  isotropic := by
    calc (H.mat * A.1).transpose * paperLambda n (ZMod d) * (H.mat * A.1)
        = A.1.transpose * H.mat.transpose * paperLambda n (ZMod d) * (H.mat * A.1) := by
          rw [Matrix.transpose_mul]
      _ = A.1.transpose * (H.mat.transpose * paperLambda n (ZMod d) * H.mat) * A.1 := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [H.isotropic, Matrix.mul_zero, Matrix.zero_mul]

/-- **Appendix E (`app:sec:Gross_proof`, Eq. `eq:count_stab_ordered`)**: the number of ordered
check matrices (`n - k` linearly independent, symplectically orthogonal phase vectors) is
`|GL(n - k, ZMod d)| * nStab n k d`. -/
theorem natCard_checkMatrix {d n k : ℕ} (hd : d ≠ 0) :
    Nat.card (CheckMatrix d n k) = Nat.card (GL (Fin (n - k)) (ZMod d)) * nStab n k d := by
  have : NeZero d := ⟨hd⟩
  let f : (V : StabilizerCode d n k) × GL (Fin (n - k)) (ZMod d) → CheckMatrix d n k :=
    fun p ↦ checkMatrixMulGL (Classical.choose p.1.exists_checkMatrix) p.2
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨V₁, A₁⟩ ⟨V₂, A₂⟩ heq
      let H₁ := Classical.choose V₁.exists_checkMatrix
      have hH₁ : V₁.carrier = H₁.colSpan := Classical.choose_spec V₁.exists_checkMatrix
      let H₂ := Classical.choose V₂.exists_checkMatrix
      have hH₂ : V₂.carrier = H₂.colSpan := Classical.choose_spec V₂.exists_checkMatrix
      have hspan : H₁.colSpan = H₂.colSpan := by
        have h1 : H₁.colSpan = (f ⟨V₁, A₁⟩).colSpan := by
          rw [colSpan_eq_iff_exists_gl]; exact ⟨A₁, rfl⟩
        have h2 : H₂.colSpan = (f ⟨V₂, A₂⟩).colSpan := by
          rw [colSpan_eq_iff_exists_gl]; exact ⟨A₂, rfl⟩
        rw [h1, heq, ← h2]
      have hV : V₁ = V₂ := StabilizerCode.ext (hH₁.trans (hspan.trans hH₂.symm))
      subst hV
      have hmat : H₁.mat * A₁.1 = H₁.mat * A₂.1 := congrArg CheckMatrix.mat heq
      have hA : A₁ = A₂ := Units.ext <| Matrix.ext fun i j ↦ by
        have hvec : Matrix.mulVec H₁.mat (fun r ↦ A₁.1 r j) =
            Matrix.mulVec H₁.mat (fun r ↦ A₂.1 r j) := by
          ext r
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
            congrFun (congrFun hmat r) j
        exact congrFun (H₁.mulVec_injective hvec) i
      exact Sigma.ext rfl (by simpa using hA)
    · intro H
      let V : StabilizerCode d n k := StabilizerCode.ofCheckMatrix H
      let H₀ := Classical.choose V.exists_checkMatrix
      have hH₀ : H.colSpan = H₀.colSpan :=
        (StabilizerCode.carrier_ofCheckMatrix H).symm.trans
          (Classical.choose_spec V.exists_checkMatrix)
      obtain ⟨A, hA⟩ := (colSpan_eq_iff_exists_gl H₀ H).mp hH₀.symm
      exact ⟨⟨V, A⟩, CheckMatrix.ext hA.symm⟩
  have hfin : Fintype (StabilizerCode d n k) := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_sigma,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, nStab_apply,
    mul_comm]

/-- **Appendix E (`app:sec:Gross_proof`, Eq. `eq:count_stab_ordered`)**: ordered isotropic
`CheckMatrix` count expressed via `|Sp(2n, ZMod d)|` divided by
`|B_S| * |B_A| * |Sp(2k, ZMod d)|`. -/
theorem natCard_checkMatrix_mul_eq {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n) :
    Nat.card (CheckMatrix d n k) *
        (d ^ ((n - k) * (n - k + 1) / 2) * d ^ (2 * k * (n - k)) *
          Nat.card (Matrix.symplecticGroup (Fin k) (ZMod d))) =
      Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d)) := by
  have hd0 : d ≠ 0 := by omega
  rw [natCard_checkMatrix hd0, mul_comm (Nat.card (GL (Fin (n - k)) (ZMod d))), mul_assoc]
  calc nStab n k d * (Nat.card (GL (Fin (n - k)) (ZMod d)) *
          (d ^ ((n - k) * (n - k + 1) / 2) * d ^ (2 * k * (n - k)) *
            Nat.card (Matrix.symplecticGroup (Fin k) (ZMod d))))
      = nStab n k d * Nat.card (tnkSubgroup d n k hk) := by
          rw [natCard_tnkSubgroup hd0 hk]; ring
    _ = Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d)) := nStab_mul_natCard_tnkSubgroup hd hk

/-! ### 3. Chinese Remainder Factorization of `tnkSubgroup` and `nStab` -/

private lemma isTnkMatrix_castHom_of_isTnkMatrix {d m n k : ℕ} {hk : k ≤ n}
    (f : ZMod d →+* ZMod m) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)}
    (hM : IsTnkMatrix hk M) : IsTnkMatrix hk (M.map f) := by
  rw [isTnkMatrix_iff] at hM ⊢
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · have h0 : reindex4x4 hk M (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 := by
      rw [← block₁₃_apply, hM.1]; rfl
    rw [reindex4x4_apply] at h0
    rw [block₁₃_apply, reindex4x4_apply, Matrix.map_apply, h0, map_zero]; rfl
  · have h0 : reindex4x4 hk M (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0 := by
      rw [← block₂₃_apply, hM.2.1]; rfl
    rw [reindex4x4_apply] at h0
    rw [block₂₃_apply, reindex4x4_apply, Matrix.map_apply, h0, map_zero]; rfl
  · have h0 : reindex4x4 hk M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0 := by
      rw [← block₄₃_apply, hM.2.2]; rfl
    rw [reindex4x4_apply] at h0
    rw [block₄₃_apply, reindex4x4_apply, Matrix.map_apply, h0, map_zero]; rfl

private lemma entry_eq_zero_of_pi_primePow {d : ℕ} (hd : d ≠ 0) {n : ℕ}
    (M : Matrix.symplecticGroup (Fin n) (ZMod d)) (r c : Fin n ⊕ Fin n)
    (h : ∀ p : d.primeFactors,
      (Matrix.SymplecticGroup.zmodEquivPiPrimePow hd M p :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod ((p : ℕ) ^ d.factorization p))) r c = 0) :
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) r c = 0 := by
  apply (ZMod.equivPi d hd).injective
  rw [map_zero]
  funext p
  rw [ZMod.equivPi_apply]
  have hp := congrFun (congrFun (Matrix.SymplecticGroup.coe_zmodEquivPiPrimePow hd M p) r) c
  simpa using hp.symm.trans (h p)

/-- Chinese Remainder Theorem isomorphism for `tnkSubgroup d n k hk` (`d ≠ 0`). -/
noncomputable def tnkSubgroupZModEquivPiPrimePow {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n) :
    tnkSubgroup d n k hk ≃*
      ∀ p : d.primeFactors, tnkSubgroup ((p : ℕ) ^ d.factorization p) n k hk where
  toFun M p := ⟨Matrix.SymplecticGroup.zmodEquivPiPrimePow hd M.1 p, by
    rw [mem_tnkSubgroup_iff, Matrix.SymplecticGroup.coe_zmodEquivPiPrimePow]
    exact isTnkMatrix_castHom_of_isTnkMatrix _ ((mem_tnkSubgroup_iff M.1).mp M.2)⟩
  invFun B := ⟨(Matrix.SymplecticGroup.zmodEquivPiPrimePow hd).symm fun p ↦ (B p).1, by
    let A := (Matrix.SymplecticGroup.zmodEquivPiPrimePow hd).symm fun p ↦ (B p).1
    have hcomp (p : d.primeFactors) :
        Matrix.SymplecticGroup.zmodEquivPiPrimePow hd A p = (B p).1 :=
      congrFun
        ((Matrix.SymplecticGroup.zmodEquivPiPrimePow hd).apply_symm_apply fun q ↦ (B q).1) p
    have hT (p : d.primeFactors) :=
      (isTnkMatrix_iff hk _).mp ((mem_tnkSubgroup_iff (B p).1).mp (B p).2)
    rw [mem_tnkSubgroup_iff, isTnkMatrix_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j
    · rw [block₁₃_apply, reindex4x4_apply]
      refine entry_eq_zero_of_pi_primePow hd A _ _ fun p ↦ ?_
      have h0 : block₁₃ hk (B p).1.1 i j = 0 := by rw [(hT p).1]; rfl
      rw [block₁₃_apply, reindex4x4_apply] at h0
      rw [hcomp p]; exact h0
    · rw [block₂₃_apply, reindex4x4_apply]
      refine entry_eq_zero_of_pi_primePow hd A _ _ fun p ↦ ?_
      have h0 : block₂₃ hk (B p).1.1 i j = 0 := by rw [(hT p).2.1]; rfl
      rw [block₂₃_apply, reindex4x4_apply] at h0
      rw [hcomp p]; exact h0
    · rw [block₄₃_apply, reindex4x4_apply]
      refine entry_eq_zero_of_pi_primePow hd A _ _ fun p ↦ ?_
      have h0 : block₄₃ hk (B p).1.1 i j = 0 := by rw [(hT p).2.2]; rfl
      rw [block₄₃_apply, reindex4x4_apply] at h0
      rw [hcomp p]; exact h0⟩
  left_inv M := Subtype.ext ((Matrix.SymplecticGroup.zmodEquivPiPrimePow hd).symm_apply_apply M.1)
  right_inv B := funext fun p ↦ Subtype.ext (congrFun
    ((Matrix.SymplecticGroup.zmodEquivPiPrimePow hd).apply_symm_apply fun q ↦ (B q).1) p)
  map_mul' M N := funext fun p ↦ Subtype.ext (by
    change Matrix.SymplecticGroup.zmodEquivPiPrimePow hd (M.1 * N.1) p = _
    rw [map_mul, Pi.mul_apply]; rfl)

/-- Coercion of `tnkSubgroupZModEquivPiPrimePow` at factor `p`. -/
@[simp] theorem coe_tnkSubgroupZModEquivPiPrimePow {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n)
    (M : tnkSubgroup d n k hk) (p : d.primeFactors) :
    ((tnkSubgroupZModEquivPiPrimePow hd hk M p :
        Matrix.symplecticGroup (Fin n) (ZMod ((p : ℕ) ^ d.factorization p)))) =
      Matrix.SymplecticGroup.zmodEquivPiPrimePow hd M.1 p := by rfl

/-- Chinese Remainder factorization of `Nat.card (tnkSubgroup d n k hk)`. -/
theorem natCard_tnkSubgroup_eq_prod_primeFactors {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n) :
    Nat.card (tnkSubgroup d n k hk) =
      ∏ p ∈ d.primeFactors, Nat.card (tnkSubgroup (p ^ d.factorization p) n k hk) := by
  rw [Nat.card_congr (tnkSubgroupZModEquivPiPrimePow hd hk).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort d.primeFactors
    fun p ↦ Nat.card (tnkSubgroup (p ^ d.factorization p) n k hk)

/-- **Theorem `thm:counting_general_d` (`eq:count_stab2`)**: multiplicative factorization of
`nStab n k d` over the prime-power factors of `d`. -/
theorem nStab_eq_prod_primeFactors {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n) :
    nStab n k d = ∏ p ∈ d.primeFactors, nStab n k (p ^ d.factorization p) := by
  have hd0 : d ≠ 0 := by omega
  have hprod :
      (∏ p ∈ d.primeFactors, nStab n k (p ^ d.factorization p)) *
          Nat.card (tnkSubgroup d n k hk) =
        nStab n k d * Nat.card (tnkSubgroup d n k hk) := by
    rw [nStab_mul_natCard_tnkSubgroup hd hk,
      Matrix.SymplecticGroup.natCard_zmod_eq_prod_primeFactors (Fin n) hd0,
      natCard_tnkSubgroup_eq_prod_primeFactors hd0 hk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac : 1 ≤ d.factorization p :=
      hp_prime.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
    have hpm : 2 ≤ p ^ d.factorization p :=
      hp_prime.two_le.trans (Nat.le_self_pow (by omega) p)
    exact nStab_mul_natCard_tnkSubgroup hpm hk
  exact (Nat.mul_right_cancel (natCard_tnkSubgroup_pos hd0 hk) hprod).symm

/-! ### 4. Prime-Power and Prime Formulas (`lem:stabiliser_codes`, `rem:d_prime_Gross`) -/

/-- The integer product `(n - k) * (n + 3 * k + 1)` is always even. -/
theorem even_sub_mul_add_three_mul (n k : ℕ) : Even ((n - k) * (n + 3 * k + 1)) := by
  by_cases hk : k ≤ n
  · rcases Nat.even_or_odd (n - k) with h | h
    · exact h.mul_right _
    · rcases h with ⟨t, ht⟩
      exact Even.mul_left ⟨t + 2 * k + 1, by omega⟩ _
  · have h0 : n - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hk)
    simp [h0]

private lemma even_mul_succ (r : ℕ) : Even (r * (r + 1)) := by
  rcases Nat.even_or_odd r with h | ⟨t, rfl⟩
  · exact h.mul_right _
  · exact Even.mul_left ⟨t + 1, by omega⟩ _

private lemma even_mul_pred (r : ℕ) : Even (r * (r - 1)) := by
  cases r with
  | zero => simp
  | succ r => simpa [mul_comm] using even_mul_succ r

private lemma sum_range_id_eq_div (r : ℕ) : ∑ j ∈ Finset.range r, j = r * (r - 1) / 2 := by
  rw [Finset.sum_range_id]

private lemma sum_sub_range_eq (n k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ Finset.range (n - k), (n - j) =
      (n - k) * k + (n - k) * (n - k + 1) / 2 := by
  set r := n - k
  have hrefl : ∑ j ∈ Finset.range r, (n - j) = ∑ j ∈ Finset.range r, (k + (j + 1)) := by
    rw [← Finset.sum_range_reflect (fun j ↦ n - j) r]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j < r := Finset.mem_range.mp hj
    omega
  rw [hrefl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Finset.sum_range_id]
  obtain ⟨t, ht⟩ := even_mul_pred r
  obtain ⟨u, hu⟩ := even_mul_succ r
  have h1 : r * (r - 1) / 2 = t := by omega
  have h2 : r * (r + 1) / 2 = u := by omega
  have h3 : 2 * (t + r) = 2 * u := by
    rw [mul_add, show 2 * t = r * (r - 1) by omega, show 2 * u = r * (r + 1) by omega]
    cases r with
    | zero => simp
    | succ r' => simp only [Nat.add_sub_cancel]; ring
  omega

private lemma exponent_balance_prime_pow (n k m : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) :
    (m - 1) * ((n - k) * (n + 3 * k + 1) / 2) +
        (m * ((n - k) * (n - k + 1) / 2) + m * (2 * k * (n - k)) +
          ((m - 1) * (n - k) ^ 2 + (n - k) * (n - k - 1) / 2) +
          ((2 * m - 1) * k ^ 2 + (m - 1) * k)) =
      (2 * m - 1) * n ^ 2 + (m - 1) * n := by
  set r := n - k
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn : n = k + r := (Nat.add_sub_cancel' hk).symm
  obtain ⟨a, ha⟩ := even_sub_mul_add_three_mul n k
  obtain ⟨b, hb⟩ := even_mul_succ r
  obtain ⟨c, hc⟩ := even_mul_pred r
  have ha' : r * (n + 3 * k + 1) / 2 = a := by dsimp [r]; omega
  have hb' : r * (r + 1) / 2 = b := by omega
  have hc' : r * (r - 1) / 2 = c := by omega
  have h2a : 2 * a = r * (n + 3 * k + 1) := by dsimp [r]; omega
  have h2b : 2 * b = r * (r + 1) := by omega
  have h2c : 2 * c = r * (r - 1) := by omega
  have hab : a + b = 2 * k * r + r ^ 2 + r := by
    have : 2 * (a + b) = 2 * (2 * k * r + r ^ 2 + r) := by
      rw [mul_add, h2a, h2b, hn]; ring
    omega
  have hbc : b + c = r ^ 2 := by
    have hrc : r * (r + 1) + r * (r - 1) = 2 * r ^ 2 := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0]; simp
      · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        rw [hr', Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    have : 2 * (b + c) = 2 * r ^ 2 := by rw [mul_add, h2b, h2c, hrc]
    omega
  rw [ha', hb', hc']
  have hm1 : m₁ + 1 - 1 = m₁ := by omega
  have h2m : 2 * (m₁ + 1) - 1 = 2 * m₁ + 1 := by omega
  rw [hm1, h2m, hn]
  nlinarith [hab, hbc]

private lemma prod_gl_factors_real (p r : ℕ) (hp : p.Prime) :
    ((∏ j ∈ Finset.range r, (p ^ r - p ^ j) : ℕ) : ℝ) =
      (p : ℝ) ^ (r * (r - 1) / 2) * ∏ j ∈ Finset.range r, ((p : ℝ) ^ (j + 1) - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcast :
      ((∏ j ∈ Finset.range r, (p ^ r - p ^ j) : ℕ) : ℝ) =
        ∏ j ∈ Finset.range r, ((p : ℝ) ^ r - (p : ℝ) ^ j) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjr : j < r := Finset.mem_range.mp hj
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos hjr.le), Nat.cast_pow, Nat.cast_pow]
  have hfac :
      ∏ j ∈ Finset.range r, ((p : ℝ) ^ r - (p : ℝ) ^ j) =
        (∏ j ∈ Finset.range r, (p : ℝ) ^ j) *
          ∏ j ∈ Finset.range r, ((p : ℝ) ^ (r - j) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjr : j < r := Finset.mem_range.mp hj
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hjr.le]
  rw [hcast, hfac, Finset.prod_pow_eq_pow_sum, sum_range_id_eq_div,
    ← Finset.prod_range_reflect (fun j ↦ (p : ℝ) ^ (j + 1) - 1) r]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjr : j < r := Finset.mem_range.mp hj
  rw [show r - 1 - j + 1 = r - j by omega]

private lemma prod_icc_split_real (p n k : ℕ) (hk : k ≤ n) (hp0 : p ≠ 0) :
    ((∏ j ∈ Finset.Icc 1 n, (p ^ (2 * j) - 1) : ℕ) : ℝ) =
      ((∏ j ∈ Finset.Icc 1 k, (p ^ (2 * j) - 1) : ℕ) : ℝ) *
        (∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) - 1)) *
        (∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1)) := by
  have hIcc (m : ℕ) :
      ((∏ j ∈ Finset.Icc 1 m, (p ^ (2 * j) - 1) : ℕ) : ℝ) =
        ∏ j ∈ Finset.range m, ((p : ℝ) ^ (2 * (j + 1)) - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, Nat.cast_mul, ih]
      have hle : 1 ≤ p ^ (2 * (m + 1)) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp0)
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
  have hn : k + (n - k) = n := Nat.add_sub_cancel' hk
  rw [hIcc n, hIcc k]
  conv_lhs => rw [← hn, Finset.prod_range_add]
  have htail :
      ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (2 * (k + j + 1)) - 1) =
        (∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) - 1)) *
          (∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1)) := by
    rw [← Finset.prod_mul_distrib,
      ← Finset.prod_range_reflect (fun j ↦ (p : ℝ) ^ (2 * (k + j + 1)) - 1) (n - k)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjr : j < n - k := Finset.mem_range.mp hj
    have hidx : k + (n - k - 1 - j) + 1 = n - j := by omega
    rw [hidx, two_mul, pow_add]
    ring
  rw [htail, mul_assoc]

/-- **Lemma `lem:stabiliser_codes` (`main.tex:622-647`)**: exact prime-power counting formula for
`nStab n k (p ^ m)`. -/
theorem nStab_prime_pow (n k p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) (hk : k ≤ n) :
    nStab n k (p ^ m) =
      (p ^ (m - 1)) ^ ((n - k) * (n + 3 * k + 1) / 2) * qBinom p n (n - k) *
        ∏ j ∈ Finset.range (n - k), (p ^ (n - j) + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpm : 2 ≤ p ^ m := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hpm0 : p ^ m ≠ 0 := by omega
  have hrn : n - k ≤ n := Nat.sub_le n k
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hcard :
      nStab n k (p ^ m) * Nat.card (tnkSubgroup (p ^ m) n k hk) =
        Nat.card (Matrix.symplecticGroup (Fin n) (ZMod (p ^ m))) :=
    nStab_mul_natCard_tnkSubgroup hpm hk
  suffices h :
      (p ^ (m - 1)) ^ ((n - k) * (n + 3 * k + 1) / 2) * qBinom p n (n - k) *
          (∏ j ∈ Finset.range (n - k), (p ^ (n - j) + 1)) *
          Nat.card (tnkSubgroup (p ^ m) n k hk) =
        Nat.card (Matrix.symplecticGroup (Fin n) (ZMod (p ^ m))) by
    exact Nat.mul_right_cancel (natCard_tnkSubgroup_pos hpm0 hk) (hcard.trans h.symm)
  apply Nat.cast_injective (R := ℝ)
  rw [natCard_tnkSubgroup hpm0 hk,
    Matrix.GeneralLinearGroup.natCard_zmod_prime_pow_eq_prod (n - k) p m hm,
    Matrix.SymplecticGroup.natCard_zmod_prime_pow n p m hm,
    Matrix.SymplecticGroup.natCard_zmod_prime_pow k p m hm]
  simp only [Nat.cast_mul, Nat.cast_pow, qBinom_natCast]
  rw [prod_gl_factors_real p (n - k) hp, prod_icc_split_real p n k hk hp.ne_zero]
  have hprod_add :
      ((∏ j ∈ Finset.range (n - k), (p ^ (n - j) + 1) : ℕ) : ℝ) =
        ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1) := by
    simp [Nat.cast_prod]
  rw [hprod_add]
  have hq :
      qBinom (p : ℝ) n (n - k) * ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (j + 1) - 1) =
        ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) - 1) := by
    have hden_ne : (∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (j + 1) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact (sub_pos.mpr (one_lt_pow₀ hp1 (Nat.succ_ne_zero j))).ne'
    rw [qBinom_eq_prod_div_prod hp1 hrn, div_mul_cancel₀ _ hden_ne]
  have hpow_lhs :
      ((p : ℝ) ^ (m - 1)) ^ ((n - k) * (n + 3 * k + 1) / 2) *
          (((p : ℝ) ^ m) ^ ((n - k) * (n - k + 1) / 2) * ((p : ℝ) ^ m) ^ (2 * k * (n - k)) *
            ((p : ℝ) ^ ((m - 1) * (n - k) ^ 2) * (p : ℝ) ^ ((n - k) * (n - k - 1) / 2)) *
            (p : ℝ) ^ ((2 * m - 1) * k ^ 2 + (m - 1) * k)) =
        (p : ℝ) ^ ((2 * m - 1) * n ^ 2 + (m - 1) * n) := by
    simp only [← pow_mul, ← pow_add]
    rw [exponent_balance_prime_pow n k m hm hk]
  calc
    ((p : ℝ) ^ (m - 1)) ^ ((n - k) * (n + 3 * k + 1) / 2) * qBinom (p : ℝ) n (n - k) *
        (∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1)) *
        (((p : ℝ) ^ m) ^ ((n - k) * (n - k + 1) / 2) * ((p : ℝ) ^ m) ^ (2 * k * (n - k)) *
          ((p : ℝ) ^ ((m - 1) * (n - k) ^ 2) *
            ((p : ℝ) ^ ((n - k) * (n - k - 1) / 2) *
              ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (j + 1) - 1))) *
          ((p : ℝ) ^ ((2 * m - 1) * k ^ 2 + (m - 1) * k) *
            ((∏ j ∈ Finset.Icc 1 k, (p ^ (2 * j) - 1) : ℕ) : ℝ)))
      = (((p : ℝ) ^ (m - 1)) ^ ((n - k) * (n + 3 * k + 1) / 2) *
          (((p : ℝ) ^ m) ^ ((n - k) * (n - k + 1) / 2) * ((p : ℝ) ^ m) ^ (2 * k * (n - k)) *
            ((p : ℝ) ^ ((m - 1) * (n - k) ^ 2) * (p : ℝ) ^ ((n - k) * (n - k - 1) / 2)) *
            (p : ℝ) ^ ((2 * m - 1) * k ^ 2 + (m - 1) * k))) *
          (((∏ j ∈ Finset.Icc 1 k, (p ^ (2 * j) - 1) : ℕ) : ℝ) *
            (qBinom (p : ℝ) n (n - k) * ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (j + 1) - 1)) *
            ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1)) := by ring
    _ = (p : ℝ) ^ ((2 * m - 1) * n ^ 2 + (m - 1) * n) *
          (((∏ j ∈ Finset.Icc 1 k, (p ^ (2 * j) - 1) : ℕ) : ℝ) *
            (∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) - 1)) *
            ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1)) := by rw [hpow_lhs, hq]

/-- **Remark `rem:d_prime_Gross` (`main.tex:611-614`, Gross 2006 Thm. 20)**:
prime-dimensional formula for `nStab n k p`. -/
theorem nStab_prime (n k p : ℕ) (hp : p.Prime) (hk : k ≤ n) :
    nStab n k p =
      qBinom p n (n - k) * ∏ j ∈ Finset.range (n - k), (p ^ (n - j) + 1) := by
  have h := nStab_prime_pow n k p 1 hp (le_refl 1) hk
  simpa using h

/-- **Remark `rem:d_prime_Gross` (`main.tex:611-614`, Gross 2006 Cor. 21)**:
prime-dimensional formula for `nStabSpaces n k p`. -/
theorem nStabSpaces_prime (n k p : ℕ) (hp : p.Prime) (hk : k ≤ n) :
    nStabSpaces n k p =
      p ^ (n - k) * qBinom p n (n - k) * ∏ j ∈ Finset.range (n - k), (p ^ (n - j) + 1) := by
  rw [nStabSpaces_eq hp.ne_zero, nStab_prime n k p hp hk, mul_assoc]

/-- Real-cast prime-dimensional formula for `nStab n k p` (`rem:d_prime_Gross`). -/
theorem nStab_prime_real (n k p : ℕ) (hp : p.Prime) (hk : k ≤ n) :
    (nStab n k p : ℝ) =
      qBinom (p : ℝ) n (n - k) * ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1) := by
  have h := congrArg (Nat.cast (R := ℝ)) (nStab_prime n k p hp hk)
  push_cast [qBinom_natCast] at h
  exact h

/-- Real-cast prime-dimensional formula for `nStabSpaces n k p` (`rem:d_prime_Gross`). -/
theorem nStabSpaces_prime_real (n k p : ℕ) (hp : p.Prime) (hk : k ≤ n) :
    (nStabSpaces n k p : ℝ) =
      (p : ℝ) ^ (n - k) * qBinom (p : ℝ) n (n - k) *
        ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1) := by
  have h := congrArg (Nat.cast (R := ℝ)) (nStabSpaces_prime n k p hp hk)
  push_cast [qBinom_natCast] at h
  exact h

/-! ### 5. General-$d$ Formula (`thm:counting_general_d`) -/

/-- **Eq. (677) (`eq:Gaussian_coeff`)**: rewriting the prime product in terms of `zetaFactor`. -/
theorem qBinom_mul_prod_add_one_eq_zetaFactor (p n k : ℕ) (hp : 2 ≤ p) (hk : k ≤ n) :
    qBinom (p : ℝ) n (n - k) * ∏ j ∈ Finset.range (n - k), ((p : ℝ) ^ (n - j) + 1) =
      (p : ℝ) ^ ((n - k) * (n + 3 * k + 1) / 2) * zetaFactor p n k := by
  set r := n - k
  have hrn : r ≤ n := Nat.sub_le n k
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hq := qBinom_eq_pow_mul_prod_div_prod hp1 hrn
  rw [Nat.sub_sub_self hk] at hq
  have hadd :
      ∏ j ∈ Finset.range r, ((p : ℝ) ^ (n - j) + 1) =
        (p : ℝ) ^ (∑ j ∈ Finset.range r, (n - j)) *
          ∏ j ∈ Finset.range r, (1 + (p : ℝ)⁻¹ ^ (n - j)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ hp0, one_pow]
  have hexp : r * k + ∑ j ∈ Finset.range r, (n - j) = r * (n + 3 * k + 1) / 2 := by
    rw [sum_sub_range_eq n k hk]
    obtain ⟨b, hb⟩ := even_mul_succ r
    obtain ⟨a, ha⟩ := even_sub_mul_add_three_mul n k
    have h1 : r * (r + 1) / 2 = b := by omega
    have h2 : r * (n + 3 * k + 1) / 2 = a := by dsimp [r]; omega
    have h3 : 2 * (r * k + r * k + b) = 2 * a := by
      have h2b : 2 * b = r * (r + 1) := by omega
      have h2a : 2 * a = r * (n + 3 * k + 1) := by dsimp [r]; omega
      rw [mul_add, mul_add, h2b, h2a, show n = k + r from (Nat.add_sub_cancel' hk).symm]
      ring
    rw [h1, h2]; dsimp [r] at h3 ⊢; omega
  have hnum :
      (∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (n - j))) *
          (∏ j ∈ Finset.range r, (1 + (p : ℝ)⁻¹ ^ (n - j))) =
        ∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (2 * (n - j))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [two_mul, pow_add]
    ring
  have hden :
      ∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (j + 1)) =
        ∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (n - k - j)) := by
    rw [← Finset.prod_range_reflect (fun j ↦ 1 - (p : ℝ)⁻¹ ^ (j + 1)) r]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjr : j < r := Finset.mem_range.mp hj
    rw [show r - 1 - j + 1 = n - k - j by omega]
  rw [hq, hadd]
  calc
    (p : ℝ) ^ (r * k) * (∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (n - j))) /
          (∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (j + 1))) *
        ((p : ℝ) ^ (∑ j ∈ Finset.range r, (n - j)) *
          ∏ j ∈ Finset.range r, (1 + (p : ℝ)⁻¹ ^ (n - j)))
      = ((p : ℝ) ^ (r * k) * (p : ℝ) ^ (∑ j ∈ Finset.range r, (n - j))) *
          (((∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (n - j))) *
            (∏ j ∈ Finset.range r, (1 + (p : ℝ)⁻¹ ^ (n - j)))) /
            (∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (j + 1)))) := by ring
    _ = (p : ℝ) ^ (r * (n + 3 * k + 1) / 2) *
          ((∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (2 * (n - j)))) /
            (∏ j ∈ Finset.range r, (1 - (p : ℝ)⁻¹ ^ (n - k - j)))) := by
          rw [← pow_add, hexp, hnum, hden]
    _ = (p : ℝ) ^ (r * (n + 3 * k + 1) / 2) * zetaFactor p n k := by
          rw [zetaFactor_eq_prod, Finset.prod_div_distrib]

/-- **Eq. (681) (`eq:count_stab2_2`)**: prime-power real formula in terms of `zetaFactor`. -/
theorem nStab_prime_pow_real (n k p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) (hk : k ≤ n) :
    (nStab n k (p ^ m) : ℝ) =
      ((p ^ m : ℕ) : ℝ) ^ ((n - k) * (n + 3 * k + 1) / 2) * zetaFactor p n k := by
  have h := congrArg (Nat.cast (R := ℝ)) (nStab_prime_pow n k p m hp hm hk)
  push_cast [qBinom_natCast] at h
  rw [h, mul_assoc, qBinom_mul_prod_add_one_eq_zetaFactor p n k hp.two_le hk, ← mul_assoc,
    ← mul_pow, ← pow_succ, Nat.sub_add_cancel hm, Nat.cast_pow]

/-- **Theorem `thm:counting_general_d` (`eq:count_stab2_1`, `main.tex:652-664`)**:
general-$d$ formula for `nStab n k d` over `ℝ`. -/
theorem nStab_real (n k d : ℕ) (hd : 2 ≤ d) (hk : k ≤ n) :
    (nStab n k d : ℝ) =
      (d : ℝ) ^ ((n - k) * (n + 3 * k + 1) / 2) * ∏ p ∈ d.primeFactors, zetaFactor p n k := by
  have hd0 : d ≠ 0 := by omega
  have hprod := congrArg (Nat.cast (R := ℝ)) (nStab_eq_prod_primeFactors hd hk)
  rw [Nat.cast_prod] at hprod
  rw [hprod]
  have heach :
      ∏ p ∈ d.primeFactors, (nStab n k (p ^ d.factorization p) : ℝ) =
        ∏ p ∈ d.primeFactors,
          (((p ^ d.factorization p : ℕ) : ℝ) ^ ((n - k) * (n + 3 * k + 1) / 2) *
            zetaFactor p n k) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac : 1 ≤ d.factorization p :=
      hp_prime.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
    exact nStab_prime_pow_real n k p (d.factorization p) hp_prime hfac hk
  rw [heach, Finset.prod_mul_distrib, Finset.prod_pow, ← Nat.cast_prod,
    ← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hd0]

/-- General-$d$ real formula for `nStabSpaces n k d` (`main.tex:693, 725`). -/
theorem nStabSpaces_real (n k d : ℕ) (hd : 2 ≤ d) (hk : k ≤ n) :
    (nStabSpaces n k d : ℝ) =
      (d : ℝ) ^ ((n - k) * (n + 3 * k + 3) / 2) * ∏ p ∈ d.primeFactors, zetaFactor p n k := by
  have hd0 : d ≠ 0 := by omega
  rw [nStabSpaces_eq hd0, Nat.cast_mul, Nat.cast_pow, nStab_real n k d hd hk, ← mul_assoc,
    ← pow_add]
  congr 2
  obtain ⟨a, ha⟩ := even_sub_mul_add_three_mul n k
  have hev2 : Even ((n - k) * (n + 3 * k + 3)) := by
    rw [show n + 3 * k + 3 = (n + 3 * k + 1) + 2 by omega, mul_add, mul_comm (n - k) 2]
    exact (even_sub_mul_add_three_mul n k).add (even_two_mul _)
  obtain ⟨b, hb⟩ := hev2
  have h1 : (n - k) * (n + 3 * k + 1) / 2 = a := by omega
  have h2 : (n - k) * (n + 3 * k + 3) / 2 = b := by omega
  rw [h1, h2]
  have h3 : 2 * (n - k + a) = 2 * b := by
    have h2a : 2 * a = (n - k) * (n + 3 * k + 1) := by omega
    have h2b : 2 * b = (n - k) * (n + 3 * k + 3) := by omega
    rw [mul_add, h2a, h2b]; ring
  omega

/-- General-$d$ real formula for `nStabStates n d` (`main.tex:697, 725`). -/
theorem nStabStates_real (n d : ℕ) (hd : 2 ≤ d) :
    (nStabStates n d : ℝ) =
      (d : ℝ) ^ (n * (n + 3) / 2) * ∏ p ∈ d.primeFactors, zetaFactor p n 0 := by
  simpa [nStabStates_apply] using nStabSpaces_real n 0 d hd (Nat.zero_le n)

/-! ### 6. Concrete Evaluation Witnesses -/

/-- Single-qubit stabilizer codes: `nStab 1 0 2 = 3`. -/
theorem nStab_one_zero_two : nStab 1 0 2 = 3 := by
  rw [nStab_prime 1 0 2 Nat.prime_two (by decide)]
  norm_num [qBinom_self]

/-- Single-qubit stabilizer states: `nStabStates 1 2 = 6`. -/
theorem nStabStates_one_two : nStabStates 1 2 = 6 := by
  rw [nStabStates_eq (by decide), nStab_one_zero_two]
  norm_num

/-- Single-ququart (`d = 4`) stabilizer codes: `nStab 1 0 4 = 6`. -/
theorem nStab_one_zero_four : nStab 1 0 4 = 6 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide,
    nStab_prime_pow 1 0 2 2 Nat.prime_two (by decide) (by decide)]
  norm_num [qBinom_self]

/-- Single-ququart (`d = 4`) stabilizer states: `nStabStates 1 4 = 24`. -/
theorem nStabStates_one_four : nStabStates 1 4 = 24 := by
  rw [nStabStates_eq (by decide), nStab_one_zero_four]
  norm_num

/-- Single-qusex (`d = 6`) stabilizer codes: `nStab 1 0 6 = 12`. -/
theorem nStab_one_zero_six : nStab 1 0 6 = 12 := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have hf2 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hf3 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have h3 : nStab 1 0 3 = 4 := by
    rw [nStab_prime 1 0 3 Nat.prime_three (by decide)]
    norm_num [qBinom_self]
  rw [nStab_eq_prod_primeFactors (by decide) (by decide), hpf, Finset.prod_pair (by decide),
    hf2, hf3, pow_one, pow_one, nStab_one_zero_two, h3]
  norm_num

/-- Single-qusex (`d = 6`) stabilizer states: `nStabStates 1 6 = 72`. -/
theorem nStabStates_one_six : nStabStates 1 6 = 72 := by
  rw [nStabStates_eq (by decide), nStab_one_zero_six]
  norm_num

end Papers.arxiv_2209_01449
