module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil Yorgov, "Derivatives of Complete
   Weight Enumerators and New Balance Principle of Binary Self-Dual Codes", arXiv:2207.00886
   (v1), https://arxiv.org/abs/2207.00886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Binary.Generators
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Extended Quadratic Residue Code of Length 48

This module constructs the `[48, 24, 12]` binary extended quadratic residue code `extendedQR48Code`
referenced in Section 4.3 of Vassil Yorgov, *Derivatives of Complete Weight Enumerators and New
Balance Principle of Binary Self-Dual Codes* (`arXiv:2207.00886v1`), and proves under standard
Lean axioms that it is doubly even, Euclidean self-dual, and has minimum Hamming weight at least
`12` (`twelve_le_hammingNorm_extendedQR48Code`).

The minimum-weight proof combines:

1. Invariance of `extendedQR48Code` under the cyclic shift on the `47` finite coordinates and
   under the projective inversion $j \mapsto -j^{-1} \pmod{47}$ swapping $0$ and $\infty = 47$
   (verified via self-duality and orthogonality of the permuted generator rows).
2. The idempotent identity $e_Q * e_Q = e_Q$ and $e_Q * \overline{e_Q} = \mathbf{1}$ in the
   group algebra $\mathbb{F}_2[\mathbb{Z}/47\mathbb{Z}]$, which yields the square-root bound
   $w(w - 1) \ge 46$ for the odd weight $w = \mathrm{wt}(c) - 1$ of any codeword with $c_{47} = 1$,
   eliminating weights $4$ and $8$.

## Main declarations

* `Papers.arxiv_2207_00886.qr48Residues`: the `23` nonzero quadratic residues modulo `47`.
* `Papers.arxiv_2207_00886.qr48Generator`: the `24 × 48` generator matrix of the extended
  quadratic residue code of length `48`.
* `Papers.arxiv_2207_00886.extendedQR48Code`: the `[48, 24, 12]` extended quadratic residue code
  over `ZMod 2`.
* `Papers.arxiv_2207_00886.qr48Generator_mul_transpose_eq_zero`: pairwise orthogonality of rows.
* `Papers.arxiv_2207_00886.isDoublyEven_extendedQR48Code`: doubly-evenness of
  `extendedQR48Code`.
* `Papers.arxiv_2207_00886.isSelfDual_extendedQR48Code`: Euclidean self-duality of
  `extendedQR48Code`.
* `Papers.arxiv_2207_00886.twelve_le_hammingNorm_extendedQR48Code`: every nonzero codeword of
  `extendedQR48Code` has Hamming weight at least `12`.

## Source correspondence

* Section 4.3 (`main.tex`, lines 452–458):
  `qr48Residues`, `qr48Generator`, `extendedQR48Code`, `isDoublyEven_extendedQR48Code`,
  `isSelfDual_extendedQR48Code`, `twelve_le_hammingNorm_extendedQR48Code`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00886

open Finset Matrix TauCeti

/-! ### 1. Generator matrix, doubly-evenness, and self-duality -/

/-- The `23` nonzero quadratic residues modulo `47`. -/
def qr48Residues : Finset ℕ :=
  {1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42}

/-- The `24 × 48` generator matrix of the extended quadratic residue code of length `48`, whose
rows are the first `24` cyclic shifts of the quadratic-residue indicator modulo `47` extended by an
overall parity check at coordinate `47`. -/
def qr48Generator : Matrix (Fin 24) (Fin 48) (ZMod 2) :=
  Matrix.of fun i j ↦
    if j.1 = 47 then 1
    else if ((j.1 + 47 - i.1) % 47) ∈ qr48Residues then 1 else 0

/-- The `[48, 24, 12]` extended quadratic residue code over `ZMod 2`. -/
noncomputable def extendedQR48Code : TauCeti.LinearCode (ZMod 2) (Fin 48) :=
  qr48Generator.generatedBy

/-- The rows of `qr48Generator` are pairwise Euclidean-orthogonal. -/
theorem qr48Generator_mul_transpose_eq_zero : qr48Generator * qr48Generator.transpose = 0 := by
  decide +kernel

/-- The extended quadratic residue code `extendedQR48Code` is doubly even. -/
theorem isDoublyEven_extendedQR48Code : TauCeti.BinaryCode.IsDoublyEven extendedQR48Code := by
  rw [extendedQR48Code, TauCeti.BinaryCode.isDoublyEven_generatedBy_iff]
  exact ⟨by decide +kernel, qr48Generator_mul_transpose_eq_zero⟩

private def qr48GaussStep {n : ℕ}
    (AB : Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) (k : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) :=
  let A := AB.1
  let B := AB.2
  let p := ((List.finRange n).find? fun i ↦ decide (k ≤ i ∧ A i k ≠ 0)).getD k
  let A1 : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ A (Equiv.swap k p i) j
  let B1 : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ B (Equiv.swap k p i) j
  (Matrix.of fun i j ↦ if i ≠ k ∧ A1 i k ≠ 0 then A1 i j + A1 k j else A1 i j,
   Matrix.of fun i j ↦ if i ≠ k ∧ A1 i k ≠ 0 then B1 i j + B1 k j else B1 i j)

private def qr48RightInverse : Matrix (Fin 48) (Fin 24) (ZMod 2) :=
  let A0 : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
    Matrix.of fun i j ↦ qr48Generator i (j.castAdd 24)
  let B := ((List.finRange 24).foldl qr48GaussStep (A0, (1 : Matrix (Fin 24) (Fin 24) (ZMod 2)))).2
  Matrix.of fun j i ↦ if h : j.1 < 24 then B ⟨j.1, h⟩ i else 0

private theorem qr48Generator_mul_rightInverse : qr48Generator * qr48RightInverse = 1 := by
  decide +kernel

private theorem vecMul_qr48Generator_injective :
    Function.Injective (fun a : Fin 24 → ZMod 2 ↦ a ᵥ* qr48Generator) := by
  intro a b hab
  have h := congrArg (· ᵥ* qr48RightInverse) hab
  simpa [Matrix.vecMul_vecMul, qr48Generator_mul_rightInverse] using h

/-- The extended quadratic residue code `extendedQR48Code` is Euclidean self-dual. -/
theorem isSelfDual_extendedQR48Code : extendedQR48Code.IsSelfDual := by
  apply Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le qr48Generator
    qr48Generator_mul_transpose_eq_zero
  rw [← Matrix.finrank_generatedBy]
  have heq := (LinearCode.IsGeneratorMatrix.encodingEquiv
    ((LinearCode.isGeneratorMatrix_def _ _).mpr rfl)
    (Matrix.vecMul_injective_iff.mp vecMul_qr48Generator_injective)).finrank_eq
  simp only [Module.finrank_pi, Fintype.card_fin] at heq ⊢
  omega

/-! ### 2. Transitive coordinate automorphisms of `extendedQR48Code` -/

private def qr48ShiftFun (j : Fin 48) : Fin 48 :=
  if j.1 = 47 then ⟨47, by decide⟩ else ⟨(j.1 + 1) % 47, by omega⟩

private def qr48ShiftInvFun (j : Fin 48) : Fin 48 :=
  if j.1 = 47 then ⟨47, by decide⟩ else ⟨(j.1 + 46) % 47, by omega⟩

private def qr48Shift : Equiv.Perm (Fin 48) where
  toFun := qr48ShiftFun
  invFun := qr48ShiftInvFun
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def qr48InvFun (j : Fin 48) : Fin 48 :=
  if j.1 = 0 then ⟨47, by decide⟩
  else if j.1 = 47 then ⟨0, by decide⟩
  else ⟨((-(j.1 : ZMod 47) ^ 45)).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩

private def qr48Inv : Equiv.Perm (Fin 48) where
  toFun := qr48InvFun
  invFun := qr48InvFun
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem qr48Generator_shift_mul_transpose :
    qr48Generator.submatrix id qr48Shift * qr48Generator.transpose = 0 := by
  decide +kernel

private theorem qr48Generator_inv_mul_transpose :
    qr48Generator.submatrix id qr48Inv * qr48Generator.transpose = 0 := by
  decide +kernel

private theorem mem_extendedQR48Code_comp_of_perm (σ : Equiv.Perm (Fin 48))
    (hσ : qr48Generator.submatrix id σ * qr48Generator.transpose = 0)
    {c : Fin 48 → ZMod 2} (hc : c ∈ extendedQR48Code) :
    c ∘ σ ∈ extendedQR48Code := by
  rw [← isSelfDual_extendedQR48Code.euclideanDual_eq, Submodule.mem_euclideanDual]
  intro y hy
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
  have hcomp : (a ᵥ* qr48Generator) ∘ σ = a ᵥ* qr48Generator.submatrix id σ := by
    ext j
    simp [Matrix.vecMul, dotProduct]
  rw [hcomp, ← Matrix.mulVec_transpose (qr48Generator.submatrix id σ) a,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hzero :
      (qr48Generator.submatrix id σ * qr48Generator.transpose).transpose = 0 := by
    rw [hσ, Matrix.transpose_zero]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hzero
  rw [hzero, Matrix.zero_mulVec, dotProduct_zero]

private theorem mem_extendedQR48Code_comp_shift_pow (k : ℕ) {c : Fin 48 → ZMod 2}
    (hc : c ∈ extendedQR48Code) :
    c ∘ ⇑(qr48Shift ^ k) ∈ extendedQR48Code := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    have hcomp : c ∘ ⇑(qr48Shift ^ (k + 1)) = (c ∘ ⇑(qr48Shift ^ k)) ∘ ⇑qr48Shift := by
      ext j
      simp [pow_succ]
    rw [hcomp]
    exact mem_extendedQR48Code_comp_of_perm qr48Shift qr48Generator_shift_mul_transpose ih

private theorem qr48Shift_pow_zero (k : ℕ) (hk : k < 47) :
    (qr48Shift ^ k) ⟨0, by decide⟩ = ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    change qr48ShiftFun ⟨k, by omega⟩ = ⟨k + 1, by omega⟩
    unfold qr48ShiftFun
    have hne : k ≠ 47 := by omega
    simp only [hne, ↓reduceIte]
    ext
    dsimp only
    exact Nat.mod_eq_of_lt hk

private theorem hammingNorm_comp_perm (σ : Equiv.Perm (Fin 48)) (c : Fin 48 → ZMod 2) :
    hammingNorm (c ∘ σ) = hammingNorm c := by
  rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm]
  exact Equiv.sum_comp σ (fun j ↦ (c j).val)

private theorem exists_mem_extendedQR48Code_last_eq_one {c : Fin 48 → ZMod 2}
    (hc : c ∈ extendedQR48Code) (hc0 : c ≠ 0) :
    ∃ c' ∈ extendedQR48Code, hammingNorm c' = hammingNorm c ∧ c' ⟨47, by decide⟩ = 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 48, c j ≠ 0 := Function.ne_iff.mp hc0
  have hj1 : c j = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (c j) hj
  by_cases hj47 : j.1 = 47
  · have hjeq : j = ⟨47, by decide⟩ := Fin.ext hj47
    exact ⟨c, hc, rfl, hjeq ▸ hj1⟩
  · have hjlt : j.1 < 47 := by omega
    let c₁ : Fin 48 → ZMod 2 := c ∘ ⇑(qr48Shift ^ j.1)
    have hc₁ : c₁ ∈ extendedQR48Code := mem_extendedQR48Code_comp_shift_pow j.1 hc
    have hc₁0 : c₁ ⟨0, by decide⟩ = 1 := by
      change c ((qr48Shift ^ j.1) ⟨0, by decide⟩) = 1
      rw [qr48Shift_pow_zero j.1 hjlt]
      exact hj1
    let c' : Fin 48 → ZMod 2 := c₁ ∘ ⇑qr48Inv
    have hc' : c' ∈ extendedQR48Code :=
      mem_extendedQR48Code_comp_of_perm qr48Inv qr48Generator_inv_mul_transpose hc₁
    have hnorm : hammingNorm c' = hammingNorm c := by
      rw [hammingNorm_comp_perm qr48Inv c₁, hammingNorm_comp_perm (qr48Shift ^ j.1) c]
    have hc'47 : c' ⟨47, by decide⟩ = 1 := by
      change c₁ (qr48InvFun ⟨47, by decide⟩) = 1
      simpa [qr48InvFun] using hc₁0
    exact ⟨c', hc', hnorm, hc'47⟩

/-! ### 3. Convolution idempotent and square-root bound on $\mathbb{Z}/47\mathbb{Z}$ -/

private def conv47 (f g : ZMod 47 → ZMod 2) : ZMod 47 → ZMod 2 :=
  fun k ↦ ∑ i : ZMod 47, f i * g (k - i)

private def rev47 (f : ZMod 47 → ZMod 2) : ZMod 47 → ZMod 2 :=
  fun j ↦ f (-j)

private def eQ47 : ZMod 47 → ZMod 2 :=
  fun j ↦ if j.val ∈ qr48Residues then 1 else 0

private def restr47 (c : Fin 48 → ZMod 2) : ZMod 47 → ZMod 2 :=
  fun j ↦ c ⟨j.val, Nat.lt_succ_of_lt (ZMod.val_lt j)⟩

private theorem conv47_add_left (f₁ f₂ g : ZMod 47 → ZMod 2) :
    conv47 (f₁ + f₂) g = conv47 f₁ g + conv47 f₂ g := by
  funext k
  simp only [conv47, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem conv47_smul_left (a : ZMod 2) (f g : ZMod 47 → ZMod 2) :
    conv47 (a • f) g = a • conv47 f g := by
  funext k
  simp only [conv47, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem conv47_comm (f g : ZMod 47 → ZMod 2) : conv47 f g = conv47 g f := by
  funext k
  simp only [conv47]
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun i ↦ ?_
  simp [mul_comm]

private theorem conv47_assoc (f g h : ZMod 47 → ZMod 2) :
    conv47 (conv47 f g) h = conv47 f (conv47 g h) := by
  funext k
  simp only [conv47, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right, mul_assoc]

private theorem rev47_conv47 (f g : ZMod 47 → ZMod 2) :
    rev47 (conv47 f g) = conv47 (rev47 f) (rev47 g) := by
  funext k
  simp only [rev47, conv47]
  refine Fintype.sum_equiv (Equiv.neg (ZMod 47)) _ _ fun i ↦ ?_
  simp [sub_eq_add_neg, add_comm]

private theorem conv47_one_right (f : ZMod 47 → ZMod 2) (k : ZMod 47) :
    conv47 f (fun _ ↦ 1) k = ∑ i : ZMod 47, f i := by
  simp [conv47]

private theorem sum_conv47 (f g : ZMod 47 → ZMod 2) :
    (∑ k : ZMod 47, conv47 f g k) = (∑ i : ZMod 47, f i) * (∑ j : ZMod 47, g j) := by
  simp only [conv47]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  exact congrArg (f i * ·)
    (Fintype.sum_equiv (Equiv.subRight i) (fun k ↦ g (k - i)) g fun _ ↦ rfl)

private theorem conv47_eQ47_rev : conv47 eQ47 (rev47 eQ47) = fun _ ↦ 1 := by
  funext k
  revert k
  decide +kernel

private theorem conv47_restr47_qr48Generator_row (i : Fin 24) :
    conv47 (restr47 (qr48Generator.row i)) eQ47 = restr47 (qr48Generator.row i) := by
  funext k
  revert i k
  decide +kernel

private theorem conv47_restr47_eQ47 {c : Fin 48 → ZMod 2} (hc : c ∈ extendedQR48Code) :
    conv47 (restr47 c) eQ47 = restr47 c := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  have hlin :
      restr47 (a ᵥ* qr48Generator) =
        ∑ i : Fin 24, a i • restr47 (qr48Generator.row i) := by
    funext k
    simp [restr47, Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [hlin]
  have hsum : ∀ (s : Finset (Fin 24)),
      conv47 (∑ i ∈ s, a i • restr47 (qr48Generator.row i)) eQ47 =
        ∑ i ∈ s, a i • restr47 (qr48Generator.row i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      funext k
      simp [conv47]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, conv47_add_left, conv47_smul_left,
        conv47_restr47_qr48Generator_row, ih]
  exact hsum Finset.univ

private theorem hammingNorm_eq_restr47_add_last (c : Fin 48 → ZMod 2) :
    hammingNorm c = hammingNorm (restr47 c) + (c ⟨47, by decide⟩).val := by
  rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm,
    Fin.sum_univ_castSucc]
  rfl

private theorem sum_eq_hammingNorm_zmod_two (f : ZMod 47 → ZMod 2) :
    (∑ i : ZMod 47, f i) = (hammingNorm f : ZMod 2) := by
  rw [← TauCeti.sum_val_eq_hammingNorm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize f i = x
  fin_cases x <;> rfl

/-- Every nonzero codeword of `extendedQR48Code` has Hamming weight at least `12`. -/
theorem twelve_le_hammingNorm_extendedQR48Code {c : Fin 48 → ZMod 2}
    (hc : c ∈ extendedQR48Code) (hc0 : c ≠ 0) :
    12 ≤ hammingNorm c := by
  obtain ⟨c', hc', hnorm, hc'47⟩ := exists_mem_extendedQR48Code_last_eq_one hc hc0
  rw [← hnorm]
  have hde : 4 ∣ hammingNorm c' :=
    TauCeti.BinaryCode.isDoublyEven_iff.mp isDoublyEven_extendedQR48Code c' hc'
  let f : ZMod 47 → ZMod 2 := restr47 c'
  have hwt : hammingNorm c' = hammingNorm f + 1 := by
    rw [hammingNorm_eq_restr47_add_last, hc'47]
    rfl
  have hf_sum : (∑ i : ZMod 47, f i) = 1 := by
    rw [sum_eq_hammingNorm_zmod_two]
    have hmod : hammingNorm f % 2 = 1 := by omega
    have hcast : (hammingNorm f : ZMod 2) = ((hammingNorm f % 2 : ℕ) : ZMod 2) := by
      rw [ZMod.natCast_mod]
    rw [hcast, hmod]
    rfl
  have hrev_sum : (∑ j : ZMod 47, rev47 f j) = 1 := by
    have heq : (∑ j : ZMod 47, rev47 f j) = ∑ i : ZMod 47, f i :=
      Fintype.sum_equiv (Equiv.neg (ZMod 47)) _ _ fun j ↦ rfl
    rw [heq, hf_sum]
  have hconv_id : conv47 f (rev47 f) = fun _ ↦ 1 := by
    have hfe : conv47 f eQ47 = f := conv47_restr47_eQ47 hc'
    have hrfe : conv47 (rev47 f) (rev47 eQ47) = rev47 f := by
      rw [← rev47_conv47, hfe]
    have h1 : conv47 f (rev47 f) = conv47 (conv47 f (rev47 f)) (conv47 eQ47 (rev47 eQ47)) := by
      calc
        conv47 f (rev47 f) = conv47 (conv47 f eQ47) (conv47 (rev47 f) (rev47 eQ47)) := by
          rw [hfe, hrfe]
        _ = conv47 f (conv47 eQ47 (conv47 (rev47 f) (rev47 eQ47))) := conv47_assoc _ _ _
        _ = conv47 f (conv47 (conv47 eQ47 (rev47 f)) (rev47 eQ47)) := by rw [conv47_assoc]
        _ = conv47 f (conv47 (conv47 (rev47 f) eQ47) (rev47 eQ47)) := by rw [conv47_comm eQ47]
        _ = conv47 f (conv47 (rev47 f) (conv47 eQ47 (rev47 eQ47))) := by rw [conv47_assoc]
        _ = conv47 (conv47 f (rev47 f)) (conv47 eQ47 (rev47 eQ47)) := (conv47_assoc _ _ _).symm
    funext k
    rw [h1, conv47_eQ47_rev, conv47_one_right, sum_conv47, hf_sum, hrev_sum, mul_one]
  let S : Finset (ZMod 47) := Finset.univ.filter fun i ↦ f i ≠ 0
  have hS_card : S.card = hammingNorm f := rfl
  have hsub :
      (Finset.univ.erase (0 : ZMod 47)) ⊆ S.offDiag.image (fun p ↦ p.1 - p.2) := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hsumk : (∑ i : ZMod 47, f i * rev47 f (k - i)) = 1 := congrFun hconv_id k
    have hex : ∃ i ∈ (Finset.univ : Finset (ZMod 47)), f i * rev47 f (k - i) ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero hall] at hsumk
      exact zero_ne_one hsumk
    obtain ⟨i, _, hi⟩ := hex
    have hfi : f i ≠ 0 := left_ne_zero_of_mul hi
    have hfik : f (i - k) ≠ 0 := by
      have h' : rev47 f (k - i) ≠ 0 := right_ne_zero_of_mul hi
      simpa [rev47, neg_sub] using h'
    refine Finset.mem_image.mpr ⟨(i, i - k), ?_, by ring⟩
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfik⟩, ?_⟩
    intro heq
    dsimp only at heq
    apply hk0
    have h0 : i - (i - k) = 0 := by rw [← heq, sub_self]
    simpa using h0
  have hcard_le : 46 ≤ S.card * (S.card - 1) := by
    have h1 : (Finset.univ.erase (0 : ZMod 47)).card = 46 := by decide
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_image_le (s := S.offDiag) (f := fun p : ZMod 47 × ZMod 47 ↦ p.1 - p.2)
    have h4 : S.offDiag.card = S.card * S.card - S.card := Finset.offDiag_card S
    have h5 : S.card * S.card - S.card = S.card * (S.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hS_card] at hcard_le
  have hf_ge : 8 ≤ hammingNorm f := by
    by_contra hlt
    push Not at hlt
    have : hammingNorm f * (hammingNorm f - 1) ≤ 7 * 6 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

end Papers.arxiv_2207_00886
