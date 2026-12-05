module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04758.Defs
public import Papers.arxiv_2212_04758.ModelClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral Normal Forms and Conjugation of Four-Dimensional Lattice Symmetries

This module proves `GL_4(ℤ)`-transport of four-dimensional lattice-basis configurations, refutes
the tenth printed `(2, 2)`-basis formula and the printed order-`4` case list on `G'_2` via a
modulo-`2` rank invariant, constructs explicit `GL_4(ℤ)` conjugations to `\widetilde{G}_1, \ldots,
\widetilde{G}_{10}` and `G'_1, \ldots, G'_7`, and proves the integral normal forms for
`(2, 2)`-involutions and order-`4` operators in `GL_4(ℤ)` for I. A. Tlyustangelov, *On symmetries
of 3-dimensional algebraic continued fractions* (`arXiv:2212.04758v1`), under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2212_04758.IsLatticeBasis4.map_glZ`, `BasisCase22.map_glZ`,
  `PrintedBasisCase22.map_glZ`, `BasisCase4.map_glZ`
* `Papers.arxiv_2212_04758.not_printedBasisCase22_ten`, `printedBasisCase22_iff_basisCase22_of_ne`
* `Papers.arxiv_2212_04758.tildeCaseTarget`, `exists_glZ_conj_tildeG_of_basisCase22`,
  `exists_glZ_conj_primeG_of_basisCase4`, `not_exists_printedBasisCase4_primeG_one`
* `Papers.arxiv_2212_04758.exists_basisCase22_of_involution`, `exists_basisCase4_of_order_four`

## Source correspondence
* `main.tex` (`arXiv:2212.04758v1`): Section 4
  (, , 471–2287) and Section 6
  (, 3866–4015).

## Formalization Notes
* Lemma 7 `(10)` (`main.tex:494`) prints `\frac{1}{2}\vec z_4` instead of `\frac{1}{4}\vec z_4`;
  `not_printedBasisCase22_ten` refutes it for `z_1, z_4 ∈ ℤ^4`.
* Lemma 8 (`main.tex:2249-2261`) lists `{(4), (8), (7), (3), (10), (5), (1)}`, omitting `(2)`;
  `not_exists_printedBasisCase4_primeG_one` refutes it on `G'_2` (`primeG 1`).
* Case `(5)` of Theorems 3 and 4 (`main.tex:3902, 3994`) prints fourth column `\vec e_1 + \vec e_2`
  while `3903, 3995` use `\vec e_1 + 2\vec e_2 + \vec e_4` (`\vec e_1 + \vec e_2 + \vec e_4`).
-/

public section
namespace Papers.arxiv_2212_04758
open KleinPolyhedron Matrix

private abbrev GLZ (m : ℕ) := Matrix.GeneralLinearGroup (Fin m) ℤ
private lemma gl_mul_inv {m : ℕ} (P : GLZ m) : P.1 * (P⁻¹).1 = 1 :=
  congrArg Units.val (mul_inv_cancel P)
private lemma gl_inv_mul {m : ℕ} (P : GLZ m) : (P⁻¹).1 * P.1 = 1 :=
  congrArg Units.val (inv_mul_cancel P)

/-! ### Transport of four-dimensional lattice bases under `GL_4(ℤ)` -/

/-- Applying an operator `P ∈ GL_4(ℤ)` preserves four-element `ℤ`-bases of `ℤ^4`. -/
theorem IsLatticeBasis4.map_glZ (P : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    {b : Fin 4 → (Fin 4 → ℝ)} (hb : IsLatticeBasis4 b) :
    IsLatticeBasis4 (fun i ↦ glZLinearEquiv P (b i)) := by
  obtain ⟨B, hB⟩ := (isLatticeBasis4_iff_exists_glZ b).mp hb
  refine (isLatticeBasis4_iff_exists_glZ _).mpr ⟨P * B, fun i j ↦ ?_⟩
  simp [glZLinearEquiv_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, hB]

private lemma basisVecs22_map_glZ (P : GLZ 4) (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) :
    basisVecs22 i (fun k ↦ glZLinearEquiv P (z k)) =
      fun m ↦ glZLinearEquiv P (basisVecs22 i z m) := by
  fin_cases i <;> ext m j <;> fin_cases m <;> simp [basisVecs22_def, map_add, map_sub, map_smul]

/-- Applying an operator `P ∈ GL_4(ℤ)` preserves `BasisCase22 i`. -/
theorem BasisCase22.map_glZ (P : Matrix.GeneralLinearGroup (Fin 4) ℤ) {i : Fin 11}
    {z : Fin 4 → (Fin 4 → ℝ)} (hz : BasisCase22 i z) :
    BasisCase22 i (fun k ↦ glZLinearEquiv P (z k)) := by
  rw [basisCase22_def] at hz ⊢; rw [basisVecs22_map_glZ]; exact hz.map_glZ P

/-- Applying an operator `P ∈ GL_4(ℤ)` preserves `PrintedBasisCase22 i`. -/
theorem PrintedBasisCase22.map_glZ (P : Matrix.GeneralLinearGroup (Fin 4) ℤ) {i : Fin 11}
    {z : Fin 4 → (Fin 4 → ℝ)} (hz : PrintedBasisCase22 i z) :
    PrintedBasisCase22 i (fun k ↦ glZLinearEquiv P (z k)) := by
  rw [printedBasisCase22_def] at hz ⊢
  suffices h : printedBasisVecs22 i (fun k ↦ glZLinearEquiv P (z k)) =
      fun m ↦ glZLinearEquiv P (printedBasisVecs22 i z m) by rw [h]; exact hz.map_glZ P
  by_cases hi : i = ⟨9, by decide⟩
  · subst hi; ext m j; fin_cases m <;> simp [printedBasisVecs22_def, map_add, map_smul]
  · rw [printedBasisVecs22_def i (fun k ↦ glZLinearEquiv P (z k)), printedBasisVecs22_def i z,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      basisVecs22_map_glZ]

/-- Applying an operator `P ∈ GL_4(ℤ)` preserves `BasisCase4 i`. -/
theorem BasisCase4.map_glZ (P : Matrix.GeneralLinearGroup (Fin 4) ℤ) {i : Fin 7}
    {z : Fin 4 → (Fin 4 → ℝ)} (hz : BasisCase4 i z) :
    BasisCase4 i (fun k ↦ glZLinearEquiv P (z k)) := by
  rw [basisCase4_def] at hz ⊢; exact hz.map_glZ P

/-! ### Impossibility of the tenth printed `(2, 2)`-basis formula -/

/-- Whenever `z 0` and `z 3` lie in the standard integer lattice `ℤ^4`, the tenth variant
`PrintedBasisCase22 ⟨9, _⟩ z` with coefficient `1 / 2` on `z 3` cannot form a `ℤ`-basis of `ℤ^4`. -/
theorem not_printedBasisCase22_ten {z : Fin 4 → (Fin 4 → ℝ)}
    (hz0 : z 0 ∈ integerLattice (Fin 4)) (hz3 : z 3 ∈ integerLattice (Fin 4)) :
    ¬ PrintedBasisCase22 ⟨9, by decide⟩ z := by
  intro hp; rw [printedBasisCase22_def] at hp; set b := printedBasisVecs22 ⟨9, by decide⟩ z
  obtain ⟨B, hB⟩ := (isLatticeBasis4_iff_exists_glZ b).mp hp
  have hb3 : b 3 ∈ integerLattice (Fin 4) :=
    mem_integerLattice_iff.mpr ⟨fun j ↦ B.1 j 3, funext fun j ↦ (hB 3 j).symm⟩
  have hw_mem : (2 : ℤ) • b 3 - z 0 - z 3 ∈ Submodule.span ℤ (Set.range b) := by
    have hlat := sub_mem_integerLattice (sub_mem_integerLattice
      (zsmul_mem_integerLattice 2 hb3) hz0) hz3
    rwa [← (isLatticeBasis4_def b).mp hp] at hlat
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem; obtain ⟨c, hc⟩ := hw_mem
  have hmul : B.1.mulVec ((2 : ℤ) • c) = B.1.mulVec (Pi.single 1 1) := by
    ext j; have hj := congr_fun hc j
    have hhalf : ((2 : ℤ) • b 3 - z 0 - z 3) j = (1 / 2 : ℝ) * b 1 j := by
      simp [b, printedBasisVecs22_def, zsmul_eq_mul]; ring
    rw [hhalf] at hj
    have hj' : (∑ i : Fin 4, (B.1 j i : ℝ) * (c i : ℝ)) = (1 / 2 : ℝ) * (B.1 j 1 : ℝ) := by
      simpa [Finset.sum_apply, zsmul_eq_mul, hB, mul_comm] using hj
    have hint : ∑ i : Fin 4, B.1 j i * (2 * c i) = B.1 j 1 := Int.cast_injective (α := ℝ) (by
      simp only [Fin.sum_univ_four, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hj' ⊢; linarith)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hint
  have hinv := congr_fun (congrArg (B⁻¹).1.mulVec hmul) 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gl_inv_mul B, Matrix.one_mulVec,
    Matrix.one_mulVec] at hinv
  have h2c : 2 * c 1 = 1 := by simpa [Pi.single_apply] using hinv
  omega

/-- Away from index `9`, `PrintedBasisCase22 i z` is equivalent to `BasisCase22 i z`. -/
theorem printedBasisCase22_iff_basisCase22_of_ne {i : Fin 11} (hi : i ≠ ⟨9, by decide⟩)
    (z : Fin 4 → (Fin 4 → ℝ)) : PrintedBasisCase22 i z ↔ BasisCase22 i z := by
  rw [printedBasisCase22_def, basisCase22_def, printedBasisVecs22_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-! ### Explicit `GL_4(ℤ)` conjugations to the model operators -/

/-- Index map sending `0, \ldots, 9` to `0, \ldots, 9` and `10` to `1`, matching the ten model
operators `\widetilde{G}_1, \ldots, \widetilde{G}_{10}`. -/
@[expose] def tildeCaseTarget (i : Fin 11) : Fin 10 :=
  if h : i.1 < 10 then ⟨i.1, h⟩ else ⟨1, by decide⟩

/-- Definitional expansion of `tildeCaseTarget`. -/
theorem tildeCaseTarget_def (i : Fin 11) :
    tildeCaseTarget i = if h : i.1 < 10 then ⟨i.1, h⟩ else ⟨1, by decide⟩ := by rfl

private def targetMat (i : Fin 11) : Matrix (Fin 4) (Fin 4) ℤ := match i with
  | ⟨0, _⟩ => of ![![1, 1, 1, 1], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, -1, 0]]
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨9, _⟩ => of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]]
  | ⟨3, _⟩ => of ![![1, 1, 1, 1], ![0, -1, 1, 0], ![-1, 2, -1, 0], ![1, -1, 1, 0]]
  | ⟨4, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 1]]
  | ⟨5, _⟩ => of ![![1, 1, 1, 1], ![1, 0, 0, 0], ![0, 0, -1, 0], ![1, 0, 1, 1]]
  | ⟨6, _⟩ => of ![![1, 1, 1, 1], ![1, -1, 2, 0], ![-1, 2, 0, 0], ![2, 0, 2, 1]]
  | ⟨10, _⟩ => of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, -1]]
private noncomputable def targetGL (i : Fin 11) : GLZ 4 :=
  Matrix.GeneralLinearGroup.mk'' (targetMat i) (Int.isUnit_iff.mpr (by fin_cases i <;> decide))
private def basisCoeffInv (i : Fin 11) : Matrix (Fin 4) (Fin 4) ℤ := match i with
  | ⟨0, _⟩ => of ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 4]]
  | ⟨1, _⟩ => of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | ⟨2, _⟩ => of ![![1, -1, -1, -1], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]]
  | ⟨3, _⟩ => of ![![1, 0, -1, 0], ![0, 1, 0, -1], ![0, 0, 2, -2], ![0, 0, 0, 4]]
  | ⟨4, _⟩ => of ![![1, 0, -1, 0], ![0, 1, 0, -1], ![0, 0, 2, 0], ![0, 0, 0, 2]]
  | ⟨5, _⟩ => of ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, -1], ![0, 0, 0, 2]]
  | ⟨6, _⟩ => of ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 1], ![0, 0, 0, 4]]
  | ⟨7, _⟩ => of ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
  | ⟨8, _⟩ => of ![![1, 0, -1, -1], ![0, 1, 0, -1], ![0, 0, 2, 1], ![0, 0, 0, 2]]
  | ⟨9, _⟩ => of ![![1, 0, -1, -2], ![0, 1, 0, -1], ![0, 0, 2, 0], ![0, 0, 0, 4]]
  | ⟨10, _⟩ => of ![![1, -1, 0, -2], ![0, 2, 0, 2], ![0, 0, 1, -1], ![0, 0, 0, 2]]
private def permMat22 : Matrix (Fin 4) (Fin 4) ℤ :=
  of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
private def permMat4 : Matrix (Fin 4) (Fin 4) ℤ :=
  of ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
private lemma z_eq_mul_basisCoeffInv {i : Fin 11} {z : Fin 4 → (Fin 4 → ℝ)}
    {B : Matrix (Fin 4) (Fin 4) ℤ} (hB : ∀ m j, basisVecs22 i z m j = (B j m : ℝ))
    (k j : Fin 4) : z k j = (((B * basisCoeffInv i) j k : ℤ) : ℝ) := by
  have hb0 := hB 0 j; have hb1 := hB 1 j; have hb2 := hB 2 j; have hb3 := hB 3 j
  fin_cases i <;> fin_cases k <;>
    simp [basisVecs22_def, basisCoeffInv, Matrix.mul_apply, Fin.sum_univ_four] at hb0 hb1 hb2 hb3 ⊢
    <;> linarith
private lemma tildeGMatrix_mul_targetZ (i : Fin 11) :
    tildeGMatrix (tildeCaseTarget i) * (targetMat i * basisCoeffInv i) =
      (targetMat i * basisCoeffInv i) * permMat22 := by fin_cases i <;> decide
private lemma primeGMatrix_mul_targetZ (i : Fin 7) :
    primeGMatrix i * (targetMat ⟨i.1, by omega⟩ * basisCoeffInv ⟨i.1, by omega⟩) =
      (targetMat ⟨i.1, by omega⟩ * basisCoeffInv ⟨i.1, by omega⟩) * permMat4 := by
  fin_cases i <;> decide

private lemma conj_targetGL_of_perm {M H : GLZ 4} {z : Fin 4 → (Fin 4 → ℝ)} {i : Fin 11}
    {P : Matrix (Fin 4) (Fin 4) ℤ} {σ : Fin 4 → Fin 4} (hb : IsLatticeBasis4 (basisVecs22 i z))
    (hM : ∀ k, glZLinearEquiv M (z k) = z (σ k)) (hP : ∀ m k, P m k = if m = σ k then 1 else 0)
    (hH : H.1 * (targetMat i * basisCoeffInv i) = (targetMat i * basisCoeffInv i) * P) :
    ∃ X : GLZ 4, X * M * X⁻¹ = H := by
  obtain ⟨B, hB⟩ := (isLatticeBasis4_iff_exists_glZ _).mp hb
  have hz : ∀ k j, z k j = (((B.1 * basisCoeffInv i) j k : ℤ) : ℝ) := z_eq_mul_basisCoeffInv hB
  have hMZ : M.1 * (B.1 * basisCoeffInv i) = (B.1 * basisCoeffInv i) * P := by
    ext j k; apply Int.cast_injective (α := ℝ)
    simpa [glZLinearEquiv_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, hz, hP] using
      congr_fun (hM k) j
  let X := targetGL i * B⁻¹; let Z := targetMat i * basisCoeffInv i
  have hXZ : X.1 * (B.1 * basisCoeffInv i) = Z := by
    change targetMat i * (B⁻¹).1 * (B.1 * basisCoeffInv i) = Z
    rw [Matrix.mul_assoc (targetMat i), ← Matrix.mul_assoc (B⁻¹).1, gl_inv_mul B, Matrix.one_mul]
  have hdet : ∀ r : Fin 11, (targetMat r * basisCoeffInv r).det ≠ 0 := fun r ↦ by
    fin_cases r <;> decide
  have heq : (X * M * X⁻¹).1 * Z = H.1 * Z := by
    calc (X * M * X⁻¹).1 * Z = X.1 * M.1 * ((X⁻¹).1 * (X.1 * (B.1 * basisCoeffInv i))) := by
          rw [← hXZ]; simp only [Units.val_mul, Matrix.mul_assoc]
      _ = (X.1 * (B.1 * basisCoeffInv i)) * P := by
          rw [← Matrix.mul_assoc (X⁻¹).1, gl_inv_mul X, Matrix.one_mul, Matrix.mul_assoc, hMZ,
            ← Matrix.mul_assoc X.1]
      _ = H.1 * Z := by rw [hXZ, hH]
  have hadj := congrArg (· * Z.adjugate) heq
  rw [Matrix.mul_assoc _ Z, Matrix.mul_assoc _ Z, Matrix.mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one] at hadj
  exact ⟨X, Units.ext (Matrix.ext fun j k ↦
    mul_left_cancel₀ (hdet i) (by simpa [Z] using congr_fun (congr_fun hadj j) k))⟩

/-- If `F ∈ GL_4(ℤ)` swaps `z 0 ↔ z 2` and `z 1 ↔ z 3` on a four-tuple `z` satisfying
`BasisCase22 i z`, then `F` is `GL_4(ℤ)`-conjugate to `tildeG (tildeCaseTarget i)`. -/
theorem exists_glZ_conj_tildeG_of_basisCase22 {F : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    {z : Fin 4 → (Fin 4 → ℝ)} {i : Fin 11}
    (hF0 : glZLinearEquiv F (z 0) = z 2) (hF1 : glZLinearEquiv F (z 1) = z 3)
    (hF2 : glZLinearEquiv F (z 2) = z 0) (hF3 : glZLinearEquiv F (z 3) = z 1)
    (hb : BasisCase22 i z) :
    ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ, X * F * X⁻¹ = tildeG (tildeCaseTarget i) := by
  rw [basisCase22_def] at hb; exact conj_targetGL_of_perm (σ := ![2, 3, 0, 1]) (P := permMat22) hb
    (fun k ↦ by fin_cases k <;> assumption) (fun m k ↦ by fin_cases m <;> fin_cases k <;> decide)
    (by simpa [tildeG_val] using tildeGMatrix_mul_targetZ i)

/-- If `G ∈ GL_4(ℤ)` cyclically permutes `z 0 ↦ z 1 ↦ z 2 ↦ z 3 ↦ z 0` on a four-tuple `z`
satisfying `BasisCase4 i z`, then `G` is `GL_4(ℤ)`-conjugate to `primeG i`. -/
theorem exists_glZ_conj_primeG_of_basisCase4 {G : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    {z : Fin 4 → (Fin 4 → ℝ)} {i : Fin 7}
    (hG0 : glZLinearEquiv G (z 0) = z 1) (hG1 : glZLinearEquiv G (z 1) = z 2)
    (hG2 : glZLinearEquiv G (z 2) = z 3) (hG3 : glZLinearEquiv G (z 3) = z 0)
    (hb : BasisCase4 i z) :
    ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ, X * G * X⁻¹ = primeG i := by
  rw [basisCase4_def, basisCase22_def] at hb
  exact conj_targetGL_of_perm (σ := ![1, 2, 3, 0]) (P := permMat4) hb
    (fun k ↦ by fin_cases k <;> assumption) (fun m k ↦ by fin_cases m <;> fin_cases k <;> decide)
    (by simpa [primeG_val] using primeGMatrix_mul_targetZ i)

/-! ### Modulo-`2` rank obstruction refuting `PrintedBasisCase4` on `primeG 1` -/

private def mod2ImCard (k : Fin 10) : ℕ :=
  (Finset.univ.image ((1 + tildeGMatrix k).map (Int.castRingHom (ZMod 2))).mulVec).card
private lemma mod2ImCard_one : mod2ImCard ⟨1, by decide⟩ = 4 := by decide
private lemma mod2ImCard_ne_four_of_ne {k : Fin 10} (hk : k ≠ ⟨1, by decide⟩) :
    mod2ImCard k ≠ 4 := by fin_cases k <;> first | exact absurd rfl hk | decide
private lemma image_mulVec_card_eq {M₁ M₂ X Y : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hXY : X * Y = 1) (hYX : Y * X = 1) (hcomm : X * M₁ = M₂ * X) :
    (Finset.univ.image M₁.mulVec).card = (Finset.univ.image M₂.mulVec).card := by
  have himg : (Finset.univ.image M₁.mulVec).image X.mulVec = Finset.univ.image M₂.mulVec := by
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨X.mulVec v, by rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec]⟩
    · rintro ⟨v, rfl⟩; refine ⟨M₁.mulVec (Y.mulVec v), ⟨Y.mulVec v, rfl⟩, ?_⟩
      rw [Matrix.mulVec_mulVec, hcomm, Matrix.mulVec_mulVec, Matrix.mul_assoc, hXY, Matrix.mul_one]
  have hinj : Function.Injective X.mulVec := fun u v huv ↦ by
    have h := congrArg Y.mulVec huv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hYX, Matrix.one_mulVec, Matrix.one_mulVec] at h
  rw [← himg, Finset.card_image_of_injective _ hinj]

/-- No four-tuple of lattice vectors cyclically permuted by `primeG 1` satisfies any of the seven
conditions `PrintedBasisCase4 i z`. -/
theorem not_exists_printedBasisCase4_primeG_one :
    ¬ ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ k, z k ∈ integerLattice (Fin 4)) ∧
      glZLinearEquiv (primeG ⟨1, by decide⟩) (z 0) = z 1 ∧
      glZLinearEquiv (primeG ⟨1, by decide⟩) (z 1) = z 2 ∧
      glZLinearEquiv (primeG ⟨1, by decide⟩) (z 2) = z 3 ∧
      glZLinearEquiv (primeG ⟨1, by decide⟩) (z 3) = z 0 ∧
      ∃ i : Fin 7, PrintedBasisCase4 i z := by
  rintro ⟨z, hz_lat, hz0, hz1, hz2, hz3, i, hpi⟩; rw [printedBasisCase4_def] at hpi
  by_cases hi4 : i = ⟨4, by decide⟩
  · subst hi4; exact not_printedBasisCase22_ten (hz_lat 0) (hz_lat 3) hpi
  · have hm_ne9 : printedCase4Index i ≠ ⟨9, by decide⟩ := by
      fin_cases i <;> simp_all [printedCase4Index_def]
    have hb22 := (printedBasisCase22_iff_basisCase22_of_ne hm_ne9 z).mp hpi
    have hF : ∀ u v w, glZLinearEquiv (primeG ⟨1, by decide⟩) u = v →
        glZLinearEquiv (primeG ⟨1, by decide⟩) v = w →
        glZLinearEquiv (tildeG ⟨1, by decide⟩) u = w := fun u v w huv hvw ↦ by
      rw [← primeG_sq ⟨1, by decide⟩, sq, glZLinearEquiv_mul,
        ContinuousLinearEquiv.trans_apply, huv, hvw]
    obtain ⟨X, hX⟩ := exists_glZ_conj_tildeG_of_basisCase22
      (hF _ _ _ hz0 hz1) (hF _ _ _ hz1 hz2) (hF _ _ _ hz2 hz3) (hF _ _ _ hz3 hz0) hb22
    let k := tildeCaseTarget (printedCase4Index i)
    have hk_ne : k ≠ ⟨1, by decide⟩ := by
      fin_cases i <;> simp_all [k, printedCase4Index_def, tildeCaseTarget]
    let f2 := Int.castRingHom (ZMod 2); let X2 := Matrix.GeneralLinearGroup.map f2 X
    have hcomm : X2.1 * (1 + tildeGMatrix ⟨1, by decide⟩).map f2 =
        (1 + tildeGMatrix k).map f2 * X2.1 := by
      have h2 := congrArg (· * X) hX; rw [mul_assoc, inv_mul_cancel, mul_one] at h2
      have h1 : X.1 * tildeGMatrix ⟨1, by decide⟩ = tildeGMatrix k * X.1 := by
        simpa [tildeG_val] using congrArg Units.val h2
      have hZ : (X.1 * (1 + tildeGMatrix ⟨1, by decide⟩)).map f2 =
          ((1 + tildeGMatrix k) * X.1).map f2 := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, h1]
      have hx2 : X2.1 = X.1.map f2 := by ext r s; rfl
      rwa [Matrix.map_mul, Matrix.map_mul, ← hx2] at hZ
    have hcard : mod2ImCard ⟨1, by decide⟩ = mod2ImCard k := image_mulVec_card_eq
      (congrArg Units.val (mul_inv_cancel X2)) (congrArg Units.val (inv_mul_cancel X2)) hcomm
    exact mod2ImCard_ne_four_of_ne hk_ne (hcard.symm.trans mod2ImCard_one)

/-! ### Model lattice vectors and intertwining relation -/

private noncomputable def modelZ (i : Fin 11) (k j : Fin 4) : ℝ :=
  (((targetMat i * basisCoeffInv i) j k : ℤ) : ℝ)
private lemma basisCase22_modelZ (i : Fin 11) : BasisCase22 i (modelZ i) := by
  rw [basisCase22_def]; refine (isLatticeBasis4_iff_exists_glZ _).mpr ⟨targetGL i, fun m j ↦ ?_⟩
  change basisVecs22 i (modelZ i) m j = (targetMat i j m : ℝ); fin_cases i <;> fin_cases m <;>
    simp [basisVecs22_def, modelZ, basisCoeffInv, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private def GL4Conj (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℤ) : Prop := ∃ Q : GLZ 4, Q.1 * M₁ = M₂ * Q.1
private lemma GL4Conj.trans {M₁ M₂ M₃ : Matrix (Fin 4) (Fin 4) ℤ}
    (h₁₂ : GL4Conj M₁ M₂) (h₂₃ : GL4Conj M₂ M₃) : GL4Conj M₁ M₃ := by
  rcases h₁₂ with ⟨Q₁, h₁⟩; rcases h₂₃ with ⟨Q₂, h₂⟩
  exact ⟨Q₂ * Q₁, by change Q₂.1 * Q₁.1 * M₁ = M₃ * (Q₂.1 * Q₁.1); rw [Matrix.mul_assoc, h₁,
    ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]⟩
private lemma glZLinearEquiv_conj_inv_apply {Q F H : GLZ 4} (hQ : Q.1 * F.1 = H.1 * Q.1)
    (v : Fin 4 → ℝ) :
    glZLinearEquiv F (glZLinearEquiv Q⁻¹ v) = glZLinearEquiv Q⁻¹ (glZLinearEquiv H v) := by
  have hQF : Q * F = H * Q := Units.ext hQ
  have hFQ : F * Q⁻¹ = Q⁻¹ * H := by
    calc F * Q⁻¹ = Q⁻¹ * (Q * F) * Q⁻¹ := by simp
      _ = Q⁻¹ * H := by rw [hQF]; simp [mul_assoc]
  rw [← ContinuousLinearEquiv.trans_apply, ← glZLinearEquiv_mul, hFQ, glZLinearEquiv_mul,
    ContinuousLinearEquiv.trans_apply]
private lemma exists_witness_of_conj_tildeG {F : GLZ 4} {k : Fin 10}
    (hk9 : k ≠ ⟨9, by decide⟩) (hconj : GL4Conj F.1 (tildeGMatrix k)) :
    ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ m, z m ∈ integerLattice (Fin 4)) ∧
      glZLinearEquiv F (z 0) = z 2 ∧ glZLinearEquiv F (z 1) = z 3 ∧
      glZLinearEquiv F (z 2) = z 0 ∧ glZLinearEquiv F (z 3) = z 1 ∧
      (∃ i : Fin 11, BasisCase22 i z) ∧ (∃ i : Fin 11, PrintedBasisCase22 i z) := by
  rcases hconj with ⟨Q, hQ⟩; let i : Fin 11 := ⟨k.1, by omega⟩
  have htarget : tildeCaseTarget i = k := by simp [tildeCaseTarget, i, k.2]
  have hi9 : i ≠ ⟨9, by decide⟩ := fun h ↦ hk9 (Fin.ext (by simpa [i] using congrArg Fin.val h))
  have hstep : ∀ m : Fin 4, glZLinearEquiv F (glZLinearEquiv Q⁻¹ (modelZ i m)) =
      glZLinearEquiv Q⁻¹ (modelZ i (![2, 3, 0, 1] m)) := fun m ↦ by
    rw [glZLinearEquiv_conj_inv_apply (H := tildeG k) (by simpa [tildeG_val] using hQ), ← htarget]
    congr 1; ext j; have hmul := congr_fun (congr_fun (tildeGMatrix_mul_targetZ i) j) m
    fin_cases m <;> simpa [glZLinearEquiv_apply, tildeG_val, modelZ, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, permMat22, Fin.sum_univ_four] using congrArg (Int.cast : ℤ → ℝ) hmul
  refine ⟨fun m ↦ glZLinearEquiv Q⁻¹ (modelZ i m), fun m ↦ ?_,
    hstep 0, hstep 1, hstep 2, hstep 3, ⟨i, (basisCase22_modelZ i).map_glZ Q⁻¹⟩,
    ⟨i, ((printedBasisCase22_iff_basisCase22_of_ne hi9 _).mpr (basisCase22_modelZ i)).map_glZ Q⁻¹⟩⟩
  rw [← glZLinearEquiv_image_integerLattice Q⁻¹]
  exact ⟨modelZ i m, intCast_mem_integerLattice _, rfl⟩
private lemma exists_witness_of_conj_primeG {G : GLZ 4} {i : Fin 7}
    (hconj : GL4Conj G.1 (primeGMatrix i)) :
    ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ m, z m ∈ integerLattice (Fin 4)) ∧
      glZLinearEquiv G (z 0) = z 1 ∧ glZLinearEquiv G (z 1) = z 2 ∧
      glZLinearEquiv G (z 2) = z 3 ∧ glZLinearEquiv G (z 3) = z 0 ∧
      ∃ r : Fin 7, BasisCase4 r z := by
  rcases hconj with ⟨Q, hQ⟩; let i' : Fin 11 := ⟨i.1, by omega⟩
  have hb4 : BasisCase4 i (modelZ i') := (basisCase4_def i _).mpr (basisCase22_modelZ i')
  have hstep : ∀ m : Fin 4, glZLinearEquiv G (glZLinearEquiv Q⁻¹ (modelZ i' m)) =
      glZLinearEquiv Q⁻¹ (modelZ i' (![1, 2, 3, 0] m)) := fun m ↦ by
    rw [glZLinearEquiv_conj_inv_apply (H := primeG i) (by simpa [primeG_val] using hQ)]
    congr 1; ext j; have hmul := congr_fun (congr_fun (primeGMatrix_mul_targetZ i) j) m
    fin_cases m <;> simpa [glZLinearEquiv_apply, primeG_val, modelZ, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, permMat4, Fin.sum_univ_four] using congrArg (Int.cast : ℤ → ℝ) hmul
  refine ⟨fun m ↦ glZLinearEquiv Q⁻¹ (modelZ i' m), fun m ↦ ?_,
    hstep 0, hstep 1, hstep 2, hstep 3, ⟨i, hb4.map_glZ Q⁻¹⟩⟩
  rw [← glZLinearEquiv_image_integerLattice Q⁻¹]
  exact ⟨modelZ i' m, intCast_mem_integerLattice _, rfl⟩

/-! ### Saturated sublattice splitting for integer involutions -/

private lemma trace_glZ_conj {m : ℕ} (P : GLZ m) (M : Matrix (Fin m) (Fin m) ℤ) :
    ((P⁻¹).1 * M * P.1).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_mul_inv P, Matrix.one_mul]
private lemma exists_glZ_adapted_involution {m : ℕ} {U : Matrix (Fin m) (Fin m) ℤ}
    (hU : U * U = 1) : ∃ (n : ℕ) (_ : n ≤ m) (P : GLZ m),
      (∀ x : Fin m → ℤ, (U - 1).mulVec x = 0 ↔
        ∀ j : Fin m, n ≤ j.1 → ((P⁻¹).1.mulVec x) j = 0) ∧
      (∀ j k : Fin m, k.1 < n → ((P⁻¹).1 * U * P.1) j k = (1 : Matrix (Fin m) (Fin m) ℤ) j k) ∧
      (∀ j k : Fin m, n ≤ j.1 →
        ((P⁻¹).1 * U * P.1) j k = -(1 : Matrix (Fin m) (Fin m) ℤ) j k) := by
  let N : Submodule ℤ (Fin m → ℤ) := LinearMap.ker (Matrix.toLin' (U - 1))
  obtain ⟨n, o, hno, bO, bN, a, hsnf⟩ :=
    N.exists_smith_normal_form_of_le (Pi.basisFun ℤ (Fin m)) ⊤ le_top
  have ho : o = m := by
    simpa using Fintype.card_eq.mpr
      ⟨(bO.map (LinearEquiv.ofTop ⊤ rfl)).indexEquiv (Pi.basisFun ℤ (Fin m))⟩
  subst o; let bM : Module.Basis (Fin m) ℤ (Fin m → ℤ) := bO.map (LinearEquiv.ofTop ⊤ rfl)
  have hsnf' : ∀ i : Fin n, (bN i : Fin m → ℤ) = a i • bM (Fin.castLE hno i) := fun i ↦ hsnf i
  let Pmat : Matrix (Fin m) (Fin m) ℤ := of fun j k ↦ bM k j
  let Qmat : Matrix (Fin m) (Fin m) ℤ := of fun k j ↦ bM.repr (Pi.single j 1) k
  have hPQ : Pmat * Qmat = 1 := by
    ext j l; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Pmat, Qmat, Pi.single_apply, zsmul_eq_mul, mul_comm, eq_comm] using
      congr_fun (bM.sum_repr (Pi.single l 1)) j
  let P : GLZ m := ⟨Pmat, Qmat, hPQ, mul_eq_one_comm.mp hPQ⟩
  have hcol : ∀ k : Fin m, P.1.mulVec (Pi.single k 1) = bM k := fun k ↦ by
    ext r; simp [P, Pmat, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hPinv_bM : ∀ k : Fin m, (P⁻¹).1.mulVec (bM k) = Pi.single k 1 := fun k ↦ by
    rw [← hcol k, Matrix.mulVec_mulVec, gl_inv_mul P, Matrix.one_mulVec]
  have hbM_ker : ∀ i : Fin n, (U - 1).mulVec (bM (Fin.castLE hno i)) = 0 := fun i ↦ by
    have ha0 : a i ≠ 0 := fun h0 ↦ bN.ne_zero i (Subtype.ext (by simp [hsnf' i, h0]))
    have hker : (U - 1).mulVec (bN i : Fin m → ℤ) = 0 := (bN i).2
    rw [hsnf' i, Matrix.mulVec_smul] at hker; exact (smul_eq_zero.mp hker).resolve_left ha0
  have hmem : ∀ x : Fin m → ℤ, (U - 1).mulVec x = 0 ↔
      ∀ j : Fin m, n ≤ j.1 → ((P⁻¹).1.mulVec x) j = 0 := fun x ↦ by
    refine ⟨fun hx j hj ↦ ?_, fun hj ↦ ?_⟩
    · have hxN : x ∈ N := LinearMap.mem_ker.mpr hx
      have h1 : x = ∑ i : Fin n, (bN.repr ⟨x, hxN⟩ i * a i) • bM (Fin.castLE hno i) := by
        have hs := congrArg Subtype.val (bN.sum_repr ⟨x, hxN⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul, hsnf', smul_smul] at hs; exact hs.symm
      rw [h1, Matrix.mulVec_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Matrix.mulVec_smul, hPinv_bM, Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
        exact fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega
    · have hx_sum : x = ∑ k : Fin m, ((P⁻¹).1.mulVec x k) • bM k := by
        calc x = P.1.mulVec ((P⁻¹).1.mulVec x) := by
              rw [Matrix.mulVec_mulVec, gl_mul_inv P, Matrix.one_mulVec]
          _ = P.1.mulVec (∑ k : Fin m, ((P⁻¹).1.mulVec x k) • Pi.single k 1) := by
              congr 1; ext r; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ k : Fin m, ((P⁻¹).1.mulVec x k) • bM k := by
              rw [Matrix.mulVec_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec_smul, hcol]
      rw [hx_sum, Matrix.mulVec_sum]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : k.1 < n
        · have hk' : (U - 1).mulVec (bM k) = 0 := hbM_ker ⟨k.1, hk⟩
          rw [Matrix.mulVec_smul, hk', smul_zero]
        · rw [hj k (Nat.le_of_not_lt hk), zero_smul, Matrix.mulVec_zero]
  have hmul_col : ∀ (M : Matrix (Fin m) (Fin m) ℤ) (j k : Fin m),
      ((P⁻¹).1 * M * P.1) j k = ((P⁻¹).1.mulVec (M.mulVec (bM k))) j := fun M j k ↦ by
    have h1 : (P⁻¹).1.mulVec (M.mulVec (bM k)) = ((P⁻¹).1 * M * P.1).mulVec (Pi.single k 1) := by
      rw [← hcol k, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨n, hno, P, hmem, fun j k hk ↦ ?_, fun j k hj ↦ ?_⟩
  · have hk' : (U - 1).mulVec (bM k) = 0 := hbM_ker ⟨k.1, hk⟩
    have h0 : ((P⁻¹).1 * (U - 1) * P.1) j k = 0 := by
      rw [hmul_col, hk', Matrix.mulVec_zero, Pi.zero_apply]
    exact sub_eq_zero.mp (by
      simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, gl_inv_mul P] using h0)
  · have hprod : (U - 1) * (U + 1) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hU]; abel
    have h0 : ((P⁻¹).1 * (U + 1) * P.1) j k = 0 := by
      rw [hmul_col]
      exact (hmem _).mp (by rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]) j hj
    exact eq_neg_of_add_eq_zero_left (by
      simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, gl_inv_mul P] using h0)

/-! ### Block `GL_4(ℤ)` constructors and `(2, 2)`-involution normal forms -/

private def blk4 (A C D B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  of fun j k ↦ if hj : j.1 < 2 then
      if hk : k.1 < 2 then A ⟨j.1, hj⟩ ⟨k.1, hk⟩ else C ⟨j.1, hj⟩ ⟨k.1 - 2, by omega⟩
    else if hk : k.1 < 2 then D ⟨j.1 - 2, by omega⟩ ⟨k.1, hk⟩
      else B ⟨j.1 - 2, by omega⟩ ⟨k.1 - 2, by omega⟩
private lemma blk4_one : blk4 1 0 0 1 = 1 := by ext j k; fin_cases j <;> fin_cases k <;> simp [blk4]
private lemma blk4_mul (A₁ C₁ D₁ B₁ A₂ C₂ D₂ B₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    blk4 A₁ C₁ D₁ B₁ * blk4 A₂ C₂ D₂ B₂ =
      blk4 (A₁ * A₂ + C₁ * D₂) (A₁ * C₂ + C₁ * B₂) (D₁ * A₂ + B₁ * D₂) (D₁ * C₂ + B₁ * B₂) := by
  ext j k; fin_cases j <;> fin_cases k <;>
    simp [blk4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
private def diagGL4 (U V : GLZ 2) : GLZ 4 := ⟨blk4 U.1 0 0 V.1, blk4 (U⁻¹).1 0 0 (V⁻¹).1,
  by simp [blk4_mul, blk4_one], by simp [blk4_mul, blk4_one]⟩
private def unipGL4 (M : Matrix (Fin 2) (Fin 2) ℤ) : GLZ 4 :=
  ⟨blk4 1 M 0 1, blk4 1 (-M) 0 1, by simp [blk4_mul, blk4_one], by simp [blk4_mul, blk4_one]⟩
private lemma gl4Conj_unip (A C B M : Matrix (Fin 2) (Fin 2) ℤ) :
    GL4Conj (blk4 A C 0 B) (blk4 A (C + A * M - M * B) 0 B) := ⟨unipGL4 (-M), by
  change blk4 1 (-M) 0 1 * blk4 A C 0 B = blk4 A (C + A * M - M * B) 0 B * blk4 1 (-M) 0 1
  rw [blk4_mul, blk4_mul]; ext j k; fin_cases j <;> fin_cases k <;>
    simp [blk4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
private lemma blk4_of_adapted_involution {U' : Matrix (Fin 4) (Fin 4) ℤ}
    (h1 : ∀ j k : Fin 4, k.1 < 2 → U' j k = (1 : Matrix (Fin 4) (Fin 4) ℤ) j k)
    (h2 : ∀ j k : Fin 4, 2 ≤ j.1 → U' j k = -(1 : Matrix (Fin 4) (Fin 4) ℤ) j k) :
    U' = blk4 1 (fun j k ↦ U' ⟨j.1, by omega⟩ ⟨k.1 + 2, by omega⟩) 0 (-1) := by
  ext j k; by_cases hk : k.1 < 2
  · rw [h1 j k hk]; fin_cases j <;> fin_cases k <;> simp_all [blk4]
  · by_cases hj : j.1 < 2 <;> [skip; rw [h2 j k (Nat.le_of_not_lt hj)]] <;>
      (fin_cases j <;> fin_cases k <;> simp_all [blk4])
private def bitMat2 (m : Fin 16) : Matrix (Fin 2) (Fin 2) ℤ :=
  of ![![(m.1 % 2 : ℕ), ((m.1 / 2) % 2 : ℕ)], ![((m.1 / 4) % 2 : ℕ), ((m.1 / 8) % 2 : ℕ)]]
private def invConj16 (m : Fin 16) : Matrix (Fin 4) (Fin 4) ℤ := match m with
  | ⟨0, _⟩ => of ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, -1, 0, 1], ![0, 1, 0, 0]]
  | ⟨1, _⟩ => of ![![2, 1, 1, 0], ![0, 1, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  | ⟨2, _⟩ => of ![![2, 1, 0, 1], ![0, 1, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  | ⟨3, _⟩ => of ![![2, 1, 1, 1], ![0, 1, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  | ⟨4, _⟩ => of ![![1, 2, 1, 0], ![1, 0, 0, -1], ![0, 1, 0, 0], ![1, 0, 0, 0]]
  | ⟨5, _⟩ => of ![![1, 1, 1, 0], ![-1, 1, 0, -1], ![1, 0, 0, 0], ![-1, 1, 0, 0]]
  | ⟨6, _⟩ => of ![![2, 2, 1, 1], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]]
  | ⟨7, _⟩ => of ![![2, 2, 2, 1], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]]
  | ⟨8, _⟩ => of ![![1, 2, 0, 1], ![1, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]
  | ⟨9, _⟩ => of ![![2, 2, 1, 1], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]]
  | ⟨10, _⟩ => of ![![1, 1, 0, 1], ![-1, 1, -1, 0], ![1, 0, 0, 0], ![-1, 1, 0, 0]]
  | ⟨11, _⟩ => of ![![2, 2, 1, 2], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]]
  | ⟨12, _⟩ => of ![![1, 2, 1, 1], ![1, 0, 0, -1], ![0, 1, 0, 0], ![1, 0, 0, 0]]
  | ⟨13, _⟩ => of ![![2, 2, 2, 1], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 1]]
  | ⟨14, _⟩ => of ![![2, 2, 1, 2], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 1]]
  | _ => of ![![1, 1, 1, 1], ![-1, 1, 0, -1], ![1, 0, 0, 0], ![-1, 1, 0, 0]]
private def invTarget16 : Fin 16 → Fin 10 :=
  ![⟨3, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩,
    ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩,
    ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩]
private lemma invConj16_eq (m : Fin 16) : invConj16 m * blk4 1 (bitMat2 m) 0 (-1) =
    tildeGMatrix (invTarget16 m) * invConj16 m := by fin_cases m <;> decide
private lemma gl4Conj_inv_block (C : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ m : Fin 16, GL4Conj (blk4 1 C 0 (-1)) (tildeGMatrix (invTarget16 m)) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := of fun j k ↦ -(C j k / 2)
  let m : Fin 16 := ⟨(C 0 0 % 2).toNat + 2 * (C 0 1 % 2).toNat + 4 * (C 1 0 % 2).toNat +
    8 * (C 1 1 % 2).toNat, by omega⟩
  have hC : C + (1 : Matrix (Fin 2) (Fin 2) ℤ) * M - M * (-1) = bitMat2 m := by
    rw [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]; ext j k; fin_cases j <;> fin_cases k <;>
      simp [bitMat2, m, M, Matrix.add_apply, Matrix.sub_apply] <;> omega
  have hdet : ∀ r : Fin 16, IsUnit (invConj16 r).det := fun r ↦
    Int.isUnit_iff.mpr (by fin_cases r <;> decide)
  exact ⟨m, (hC ▸ gl4Conj_unip 1 C (-1) M).trans
    ⟨Matrix.GeneralLinearGroup.mk'' (invConj16 m) (hdet m), invConj16_eq m⟩⟩

/-- Every involution `F ∈ GL_4(ℤ)` with rational characteristic polynomial `(X - 1)^2 (X + 1)^2`
admits four lattice vectors `z 0, z 1, z 2, z 3 ∈ ℤ^4` with `F(z 0) = z 2`, `F(z 1) = z 3`,
`F(z 2) = z 0`, and `F(z 3) = z 1` satisfying both `BasisCase22` and `PrintedBasisCase22`. -/
theorem exists_basisCase22_of_involution {F : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hsq : F ^ 2 = 1) (hchar : (F.1.map (Int.castRingHom ℚ)).charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2) :
    ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ k, z k ∈ integerLattice (Fin 4)) ∧
      glZLinearEquiv F (z 0) = z 2 ∧ glZLinearEquiv F (z 1) = z 3 ∧
      glZLinearEquiv F (z 2) = z 0 ∧ glZLinearEquiv F (z 3) = z 1 ∧
      (∃ i : Fin 11, BasisCase22 i z) ∧ (∃ i : Fin 11, PrintedBasisCase22 i z) := by
  have hcharZ : F.1.charpoly = (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [← Matrix.charpoly_map, hchar]; simp
  have htr : F.1.trace = 0 := by
    rw [Matrix.trace_eq_neg_charpoly_coeff F.1, hcharZ, show
      ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 : Polynomial ℤ) =
        Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1 by ring]; simp [Polynomial.coeff_one]
  obtain ⟨n, _, P, _, hP1, hP2⟩ :=
    exists_glZ_adapted_involution (show F.1 * F.1 = 1 by simpa [sq] using congrArg Units.val hsq)
  have htrP : ((P⁻¹).1 * F.1 * P.1).trace = 0 := (trace_glZ_conj P F.1).trans htr
  have hn2 : n = 2 := by
    have hdiag : ∀ j : Fin 4, ((P⁻¹).1 * F.1 * P.1) j j = if j.1 < n then 1 else -1 := fun j ↦ by
      split_ifs with hj
      · exact (hP1 j j hj).trans (Matrix.one_apply_eq j)
      · rw [hP2 j j (Nat.le_of_not_lt hj), Matrix.one_apply_eq]
    have hsum : (∑ j : Fin 4, if j.1 < n then (1 : ℤ) else -1) = 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, hdiag] using htrP
    interval_cases n <;> simp_all [Fin.sum_univ_four]
  subst hn2; let C : Matrix (Fin 2) (Fin 2) ℤ :=
    fun j k ↦ ((P⁻¹).1 * F.1 * P.1) ⟨j.1, by omega⟩ ⟨k.1 + 2, by omega⟩
  have hF1 : GL4Conj F.1 (blk4 1 C 0 (-1)) := ⟨P⁻¹, by
    rw [← blk4_of_adapted_involution hP1 hP2, Matrix.mul_assoc, gl_mul_inv P, Matrix.mul_one]⟩
  obtain ⟨m, hm⟩ := gl4Conj_inv_block C
  exact exists_witness_of_conj_tildeG (by fin_cases m <;> decide) (hF1.trans hm)

/-! ### Integral normal forms for order-`4` operators in `GL_4(ℤ)` -/

private def rot2Mat : Matrix (Fin 2) (Fin 2) ℤ := of ![![0, -1], ![1, 0]]
private def stepGL2 (k : ℤ) : GLZ 2 := ⟨of ![![0, 1], ![1, k]], of ![![-k, 1], ![1, 0]],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private lemma exists_gl2_conj_of_sq_eq_neg_one :
    ∀ (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ), (B 0 1).natAbs = m → B * B = -1 →
      ∃ U : GLZ 2, (U⁻¹).1 * B * U.1 = rot2Mat := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro B hm hB; let a := B 0 0; let b := B 0 1; let c := B 1 0; let d := B 1 1
    have h00 : a * a + b * c = -1 := by
      simpa [a, b, c, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hB 0) 0
    have h01 : a * b + b * d = 0 := by
      simpa [a, b, d, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hB 0) 1
    have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, zero_mul, add_zero] at h00; nlinarith
    have hd : d = -a := by
      have had := (mul_eq_zero.mp (by linarith : b * (a + d) = 0)).resolve_left hb_ne; linarith
    have hm_pos : 1 ≤ m := hm ▸ Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb_ne)
    have hB_eq : B = of ![![a, b], ![c, d]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    by_cases hm1 : m = 1
    · rcases Int.natAbs_eq_iff.mp (hm.trans hm1) with hb_pos | hb_neg
      · have hb1 : b = 1 := by simpa [b] using hb_pos
        rw [hb1, one_mul] at h00; refine ⟨stepGL2 (-a), ?_⟩; rw [hB_eq, hb1, hd]
        ext i j; fin_cases i <;> fin_cases j <;> simp [stepGL2, rot2Mat]; linarith
      · have hbm1 : b = -1 := by simpa [b] using hb_neg
        rw [hbm1, neg_one_mul] at h00; refine ⟨⟨of ![![1, 0], ![a, 1]], of ![![1, 0], ![-a, 1]],
          by ext i j; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; fin_cases i <;> fin_cases j <;> simp⟩, ?_⟩
        rw [hB_eq, hbm1, hd]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot2Mat]; linarith
    · have hb_sq4 : 4 ≤ b * b := by
        have h1 : (2 : ℤ) ≤ |b| := by
          rw [← Int.natCast_natAbs]; exact_mod_cast (by omega : 2 ≤ b.natAbs)
        nlinarith [sq_abs b]
      have hk_ex : ∃ k : ℤ, 4 * ((a + b * k) * (a + b * k)) ≤ b * b := by
        have habs_pos : 0 < |b| := abs_pos.mpr hb_ne; let q := a / |b|; let r := a % |b|
        have ha_eq := Int.mul_ediv_add_emod a |b|; have hr0 := Int.emod_nonneg a (ne_of_gt habs_pos)
        have hr_lt := Int.emod_lt_of_pos a habs_pos; let q' := if 2 * r ≤ |b| then q else q + 1
        have hsq : 4 * ((a - |b| * q') * (a - |b| * q')) ≤ b * b := by
          dsimp only [q']; split_ifs <;> nlinarith [sq_abs b]
        rcases abs_choice b with hb_eq | hb_eq
        · exact ⟨-q', by simpa [hb_eq, sub_eq_add_neg, mul_neg] using hsq⟩
        · exact ⟨q', by simpa [hb_eq, sub_eq_add_neg] using hsq⟩
      obtain ⟨k, hk⟩ := hk_ex; let W := stepGL2 k; let B' := (W⁻¹).1 * B * W.1
      have hB'_sq : B' * B' = -1 := by
        calc B' * B' = (W⁻¹).1 * B * (W.1 * (W⁻¹).1) * B * W.1 := by
              simp only [B', Matrix.mul_assoc]
          _ = -1 := by rw [gl_mul_inv W, Matrix.mul_one, Matrix.mul_assoc (W⁻¹).1 B B, hB,
              Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, gl_inv_mul W]
      have hB'_10 : B' 1 0 = b := by simp [B', W, stepGL2, hB_eq]
      have hB'_11 : B' 1 1 = a + b * k := by simp [B', W, stepGL2, hB_eq]
      have hrel : (a + b * k) * (a + b * k) + b * B' 0 1 = -1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hB'_10, hB'_11, add_comm] using
          congr_fun (congr_fun hB'_sq 1) 1
      have hlt_sq : B' 0 1 * B' 0 1 < b * b := by
        have hsq1 : (4 * (-b * B' 0 1)) * (4 * (-b * B' 0 1)) =
            16 * (b * b) * (B' 0 1 * B' 0 1) := by ring
        have h16 : 16 * (b * b) * (B' 0 1 * B' 0 1) ≤ (b * b + 4) * (b * b + 4) := by
          nlinarith [mul_self_nonneg (a + b * k)]
        nlinarith
      have hlt_nat : (B' 0 1).natAbs < m := by
        rw [← hm]; have hnat_sq : (B' 0 1).natAbs * (B' 0 1).natAbs < b.natAbs * b.natAbs := by
          exact_mod_cast (by simpa [Int.natAbs_mul_self] using hlt_sq :
            ((B' 0 1).natAbs : ℤ) * (B' 0 1).natAbs < (b.natAbs : ℤ) * b.natAbs)
        nlinarith
      obtain ⟨U', hU'⟩ := ih (B' 0 1).natAbs hlt_nat B' rfl hB'_sq; refine ⟨W * U', ?_⟩
      rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← hU']; simp only [B', Matrix.mul_assoc]

private def order4Model (s : Fin 8) : Matrix (Fin 4) (Fin 4) ℤ := match s with
  | ⟨0, _⟩ => blk4 (of ![![1, 0], ![0, -1]]) (of ![![0, 0], ![0, 0]]) 0 rot2Mat
  | ⟨1, _⟩ => blk4 (of ![![1, 0], ![0, -1]]) (of ![![0, 0], ![1, 0]]) 0 rot2Mat
  | ⟨2, _⟩ => blk4 (of ![![1, 0], ![0, -1]]) (of ![![1, 0], ![0, 0]]) 0 rot2Mat
  | ⟨3, _⟩ => blk4 (of ![![1, 0], ![0, -1]]) (of ![![1, 0], ![1, 0]]) 0 rot2Mat
  | ⟨4, _⟩ => blk4 (of ![![0, 1], ![1, 0]]) (of ![![0, 0], ![0, 0]]) 0 rot2Mat
  | ⟨5, _⟩ => blk4 (of ![![0, 1], ![1, 0]]) (of ![![0, 1], ![0, 0]]) 0 rot2Mat
  | ⟨6, _⟩ => blk4 (of ![![0, 1], ![1, 0]]) (of ![![1, 0], ![0, 0]]) 0 rot2Mat
  | ⟨7, _⟩ => blk4 (of ![![0, 1], ![1, 0]]) (of ![![1, 1], ![0, 0]]) 0 rot2Mat
private def order4ConjMat (s : Fin 8) : Matrix (Fin 4) (Fin 4) ℤ := match s with
  | ⟨0, _⟩ => of ![![-1, 0, 0, 0], ![0, -1, -1, 0], ![0, 1, 0, 1], ![0, -1, 0, 0]]
  | ⟨1, _⟩ => of ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 1, -1, 0], ![0, -1, 1, 1]]
  | ⟨2, _⟩ => of ![![-2, 0, -1, 1], ![-1, -1, -1, 0], ![-1, 1, -1, 1], ![-2, -1, -1, 1]]
  | ⟨3, _⟩ => of ![![-2, 0, -1, 1], ![0, -1, 0, 0], ![0, 1, -1, 0], ![-1, -1, 0, 1]]
  | ⟨4, _⟩ => of ![![-1, -1, 0, 0], ![-1, 0, -1, 0], ![0, -1, 0, 1], ![-1, 0, 0, 0]]
  | ⟨5, _⟩ => of ![![-2, -2, -1, -1], ![-1, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
  | ⟨6, _⟩ => of ![![-2, -2, -1, 1], ![-1, 0, 0, 0], ![0, -1, -1, 0], ![-1, 0, 0, 1]]
  | ⟨7, _⟩ => of ![![-1, -1, -1, 0], ![-1, 0, -1, 0], ![0, -1, -1, 0], ![-1, 0, 0, 1]]
private def order4Target : Fin 8 → Fin 7 :=
  ![⟨3, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩,
    ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
private lemma order4Conj_eq (s : Fin 8) :
    order4ConjMat s * order4Model s = primeGMatrix (order4Target s) * order4ConjMat s := by
  fin_cases s <;> decide
private lemma exists_gl2_conj_involution_trace_zero {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA_sq : A * A = 1) (hA_tr : A.trace = 0) :
    ∃ U_A : GLZ 2, (U_A⁻¹).1 * A * U_A.1 = of ![![1, 0], ![0, -1]] ∨
      (U_A⁻¹).1 * A * U_A.1 = of ![![0, 1], ![1, 0]] := by
  obtain ⟨mA, _, V_A, _, hVA1, hVA2⟩ := exists_glZ_adapted_involution hA_sq
  have htrVA : ((V_A⁻¹).1 * A * V_A.1).trace = 0 := (trace_glZ_conj V_A A).trans hA_tr
  have hmA1 : mA = 1 := by
    have hdiag : ∀ j : Fin 2, ((V_A⁻¹).1 * A * V_A.1) j j = if j.1 < mA then 1 else -1 := fun j ↦ by
      split_ifs with hj
      · exact (hVA1 j j hj).trans (Matrix.one_apply_eq j)
      · rw [hVA2 j j (Nat.le_of_not_lt hj), Matrix.one_apply_eq]
    have hsum : (∑ j : Fin 2, if j.1 < mA then (1 : ℤ) else -1) = 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, hdiag] using htrVA
    interval_cases mA <;> simp_all [Fin.sum_univ_two]
  subst hmA1; obtain ⟨c, hc⟩ : ∃ c, ((V_A⁻¹).1 * A * V_A.1) 0 1 = c := ⟨_, rfl⟩
  have hVA_form : (V_A⁻¹).1 * A * V_A.1 = of ![![1, c], ![0, -1]] := by
    ext r s; fin_cases r <;> fin_cases s <;>
      [simpa using hVA1 0 0 (by decide); exact hc; simpa using hVA1 1 0 (by decide);
        simpa using hVA2 1 1 (by decide)]
  let T_A : GLZ 2 := ⟨of ![![1, -(c / 2)], ![0, 1]], of ![![1, c / 2], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hTA : ((V_A * T_A)⁻¹).1 * A * (V_A * T_A).1 = of ![![1, c % 2], ![0, -1]] := by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul,
      show (T_A⁻¹).1 * (V_A⁻¹).1 * A * (V_A.1 * T_A.1) =
        (T_A⁻¹).1 * ((V_A⁻¹).1 * A * V_A.1) * T_A.1 by simp only [Matrix.mul_assoc], hVA_form]
    ext r s; fin_cases r <;> fin_cases s <;> simp [T_A]; omega
  rcases Int.emod_two_eq_zero_or_one c with hc0 | hc1
  · exact ⟨V_A * T_A, Or.inl (by rw [hTA, hc0])⟩
  · let W4 : GLZ 2 := ⟨of ![![0, 1], ![1, -1]], of ![![1, 1], ![1, 0]], by decide, by decide⟩
    refine ⟨V_A * T_A * W4, Or.inr ?_⟩; rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul,
      show (W4⁻¹).1 * ((V_A * T_A)⁻¹).1 * A * ((V_A * T_A).1 * W4.1) =
        (W4⁻¹).1 * (((V_A * T_A)⁻¹).1 * A * (V_A * T_A).1) * W4.1 by
        simp only [Matrix.mul_assoc], hTA, hc1]; decide

private lemma gl4Conj_order4_block {A₀ C : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A₀ = of ![![1, 0], ![0, -1]] ∨ A₀ = of ![![0, 1], ![1, 0]]) :
    ∃ s : Fin 8, GL4Conj (blk4 A₀ C 0 rot2Mat) (primeGMatrix (order4Target s)) := by
  have h_model : ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (s : Fin 8),
      blk4 A₀ (C + A₀ * M - M * rot2Mat) 0 rot2Mat = order4Model s := by
    rcases hA with rfl | rfl
    · let b₀ := (C 0 0 - C 0 1) / 2; let m11 := (C 1 0 + C 1 1) / 2
      let M : Matrix (Fin 2) (Fin 2) ℤ := of ![![-b₀ - C 0 1, b₀], ![m11 - C 1 1, m11]]
      let s : Fin 8 := ⟨2 * ((C 0 0 - C 0 1) % 2).toNat + ((C 1 0 + C 1 1) % 2).toNat, by omega⟩
      have hC : C + of ![![1, 0], ![0, -1]] * M - M * rot2Mat =
          of ![![(C 0 0 - C 0 1) % 2, 0], ![(C 1 0 + C 1 1) % 2, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, rot2Mat, b₀, m11] <;> omega
      refine ⟨M, s, ?_⟩; rcases Int.emod_two_eq_zero_or_one (C 0 0 - C 0 1) with h0 | h0 <;>
        rcases Int.emod_two_eq_zero_or_one (C 1 0 + C 1 1) with h1 | h1 <;>
        (rw [hC]; simp [s, h0, h1, order4Model])
    · let m01 := (C 0 0 - C 1 1) / 2; let m11 := -((C 0 1 - C 1 0) / 2)
      let M : Matrix (Fin 2) (Fin 2) ℤ := of ![![m11 - C 1 0, m01], ![-m01 - C 1 1, m11]]
      let s : Fin 8 := ⟨4 + 2 * ((C 0 0 - C 1 1) % 2).toNat + ((C 0 1 - C 1 0) % 2).toNat, by omega⟩
      have hC : C + of ![![0, 1], ![1, 0]] * M - M * rot2Mat =
          of ![![(C 0 0 - C 1 1) % 2, (C 0 1 - C 1 0) % 2], ![0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, rot2Mat, m01, m11] <;> omega
      refine ⟨M, s, ?_⟩; rcases Int.emod_two_eq_zero_or_one (C 0 0 - C 1 1) with h0 | h0 <;>
        rcases Int.emod_two_eq_zero_or_one (C 0 1 - C 1 0) with h1 | h1 <;>
        (rw [hC]; simp [s, h0, h1, order4Model])
  obtain ⟨M, s, hMs⟩ := h_model
  let Qs := Matrix.GeneralLinearGroup.mk'' (order4ConjMat s)
    (Int.isUnit_iff.mpr (by fin_cases s <;> decide))
  exact ⟨s, (hMs ▸ gl4Conj_unip A₀ C rot2Mat M).trans ⟨Qs, order4Conj_eq s⟩⟩

/-- Every operator `G ∈ GL_4(ℤ)` with rational characteristic polynomial `X^4 - 1` admits four
lattice vectors `z 0, z 1, z 2, z 3 ∈ ℤ^4` cyclically permuted as `z 0 ↦ z 1 ↦ z 2 ↦ z 3 ↦ z 0`
and satisfying `BasisCase4 i z` for some `i : Fin 7`. -/
theorem exists_basisCase4_of_order_four {G : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hchar : (G.1.map (Int.castRingHom ℚ)).charpoly = Polynomial.X ^ 4 - 1) :
    ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ k, z k ∈ integerLattice (Fin 4)) ∧
      glZLinearEquiv G (z 0) = z 1 ∧ glZLinearEquiv G (z 1) = z 2 ∧
      glZLinearEquiv G (z 2) = z 3 ∧ glZLinearEquiv G (z 3) = z 0 ∧
      ∃ i : Fin 7, BasisCase4 i z := by
  have hcharZ : G.1.charpoly = Polynomial.X ^ 4 - 1 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [← Matrix.charpoly_map, hchar]; simp
  have hG4 : (G.1 * G.1) * (G.1 * G.1) = 1 := by
    have haeval := Matrix.aeval_self_charpoly G.1
    rw [hcharZ, map_sub, map_pow, map_one, Polynomial.aeval_X, sub_eq_zero] at haeval
    simpa [pow_succ, Matrix.mul_assoc] using haeval
  obtain ⟨n, _, P₁, hmem, hP1, hP2⟩ := exists_glZ_adapted_involution hG4
  let G₁ := (P₁⁻¹).1 * G.1 * P₁.1
  have hcharG₁ : G₁.charpoly = Polynomial.X ^ 4 - 1 := by
    dsimp only [G₁]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, gl_mul_inv P₁, Matrix.one_mul, hcharZ]
  have hG₁_sq : G₁ * G₁ = (P₁⁻¹).1 * (G.1 * G.1) * P₁.1 := by
    calc G₁ * G₁ = (P₁⁻¹).1 * G.1 * (P₁.1 * (P₁⁻¹).1) * G.1 * P₁.1 := by
          simp only [G₁, Matrix.mul_assoc]
      _ = (P₁⁻¹).1 * (G.1 * G.1) * P₁.1 := by
          rw [gl_mul_inv P₁]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hn2 : n = 2 := by
    let S : Matrix (Fin 4) (Fin 4) ℤ := (4 : ℤ) • 1 - G₁ * G₁
    have htri : S.IsUpperTriangular := fun j k hkj ↦ by
      have hne : j ≠ k := ne_of_gt hkj
      dsimp only [S]; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hG₁_sq]
      by_cases hk : k.1 < n
      · rw [hP1 j k hk, Matrix.one_apply_ne hne]; norm_num
      · rw [hP2 j k (le_trans (Nat.le_of_not_lt hk) (le_of_lt hkj)), Matrix.one_apply_ne hne]
        norm_num
    have hdet1 : S.det = ∏ j : Fin 4, (if j.1 < n then (3 : ℤ) else 5) := by
      rw [Matrix.det_of_isUpperTriangular htri]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [S]; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hG₁_sq]
      split_ifs with hj
      · rw [hP1 j j hj, Matrix.one_apply_eq]; norm_num
      · rw [hP2 j j (Nat.le_of_not_lt hj), Matrix.one_apply_eq]; norm_num
    have hsc : ∀ c : ℤ, Matrix.scalar (Fin 4) c = c • (1 : Matrix (Fin 4) (Fin 4) ℤ) := fun c ↦ by
      ext j k; rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hfac : S =
        (Matrix.scalar (Fin 4) (2 : ℤ) - G₁) * (Matrix.scalar (Fin 4) (2 : ℤ) + G₁) := by
      simp only [S, hsc, Matrix.sub_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
      rw [show (2 * 2 : ℤ) = 4 by norm_num]; abel
    have hev2 : (Matrix.scalar (Fin 4) (2 : ℤ) - G₁).det = 15 := by
      rw [← Matrix.eval_charpoly G₁ 2, hcharG₁]; norm_num
    have hevm2 : (Matrix.scalar (Fin 4) (2 : ℤ) + G₁).det = 15 := by
      have hneg : Matrix.scalar (Fin 4) (-2 : ℤ) - G₁ =
          (-1 : ℤ) • (Matrix.scalar (Fin 4) (2 : ℤ) + G₁) := by
        simp only [hsc, smul_add, smul_smul, neg_one_smul]
        rw [show (-1 * 2 : ℤ) = -2 by norm_num, sub_eq_add_neg]
      have h1 : (Matrix.scalar (Fin 4) (-2 : ℤ) - G₁).det = 15 := by
        rw [← Matrix.eval_charpoly G₁ (-2), hcharG₁]; norm_num
      rw [hneg, Matrix.det_smul, Fintype.card_fin] at h1; linarith
    have h225 : (∏ j : Fin 4, if j.1 < n then (3 : ℤ) else 5) = 225 := by
      rw [← hdet1, hfac, Matrix.det_mul, hev2, hevm2]; norm_num
    interval_cases n <;> simp_all [Fin.prod_univ_four]
  subst hn2; have hG₁_low : ∀ j k : Fin 4, k.1 < 2 → 2 ≤ j.1 → G₁ j k = 0 := fun j k hk hj ↦ by
    have hker_col : (G.1 * G.1 - 1).mulVec (P₁.1.mulVec (Pi.single k 1)) = 0 := (hmem _).mpr
      fun r hr ↦ by rw [Matrix.mulVec_mulVec, gl_inv_mul P₁, Matrix.one_mulVec,
        Pi.single_eq_of_ne (fun h ↦ by subst h; omega)]
    have hker_G : (G.1 * G.1 - 1).mulVec (G.1.mulVec (P₁.1.mulVec (Pi.single k 1))) = 0 := by
      rw [Matrix.mulVec_mulVec, show (G.1 * G.1 - 1) * G.1 = G.1 * (G.1 * G.1 - 1) by
        simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, hker_col, Matrix.mulVec_zero]
    have h1 := (hmem _).mp hker_G j hj; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
    simpa [G₁, Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  let A : Matrix (Fin 2) (Fin 2) ℤ := fun r s ↦ G₁ ⟨r.1, by omega⟩ ⟨s.1, by omega⟩
  let C₀ : Matrix (Fin 2) (Fin 2) ℤ := fun r s ↦ G₁ ⟨r.1, by omega⟩ ⟨s.1 + 2, by omega⟩
  let B : Matrix (Fin 2) (Fin 2) ℤ := fun r s ↦ G₁ ⟨r.1 + 2, by omega⟩ ⟨s.1 + 2, by omega⟩
  have hG₁_blk : G₁ = blk4 A C₀ 0 B := by
    ext j k; fin_cases j <;> fin_cases k <;> simp only [blk4, Matrix.of_apply, Matrix.zero_apply]
    all_goals first | rfl | exact hG₁_low _ _ (by decide) (by decide)
  have hsq_blk : (P₁⁻¹).1 * (G.1 * G.1) * P₁.1 = blk4 (A * A) (A * C₀ + C₀ * B) 0 (B * B) := by
    rw [← hG₁_sq, hG₁_blk, blk4_mul]; simp
  have hA_sq : A * A = 1 := by
    ext r s; have h1 := hP1 ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ s.2
    rw [hsq_blk] at h1; fin_cases r <;> fin_cases s <;> simpa [blk4] using h1
  have hB_sq : B * B = -1 := by
    ext r s; have h1 := hP2 ⟨r.1 + 2, by omega⟩ ⟨s.1 + 2, by omega⟩ (by simp)
    rw [hsq_blk] at h1; fin_cases r <;> fin_cases s <;> simpa [blk4] using h1
  obtain ⟨U_B, hU_B⟩ := exists_gl2_conj_of_sq_eq_neg_one (B 0 1).natAbs B rfl hB_sq
  have hB_tr : B.trace = 0 := by rw [← trace_glZ_conj U_B B, hU_B]; decide
  have hA_tr : A.trace = 0 := by
    have htrG₁ : G₁.trace = 0 := by
      rw [Matrix.trace_eq_neg_charpoly_coeff G₁, hcharG₁]; simp [Polynomial.coeff_one]
    have hsum : G₁.trace = A.trace + B.trace := by
      rw [hG₁_blk]; simp [Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_two, blk4]; ring
    linarith
  obtain ⟨U_A, hU_A⟩ := exists_gl2_conj_involution_trace_zero hA_sq hA_tr
  let A₀ := (U_A⁻¹).1 * A * U_A.1; let C := (U_A⁻¹).1 * C₀ * U_B.1
  have hconj1 : GL4Conj G.1 (blk4 A C₀ 0 B) := ⟨P₁⁻¹, by
    rw [← hG₁_blk, show G₁ * (P₁⁻¹).1 = (P₁⁻¹).1 * G.1 * (P₁.1 * (P₁⁻¹).1) by
      simp only [G₁, Matrix.mul_assoc], gl_mul_inv P₁, Matrix.mul_one]⟩
  have hconj2 : GL4Conj (blk4 A C₀ 0 B) (blk4 A₀ C 0 rot2Mat) := by
    refine ⟨diagGL4 U_A⁻¹ U_B⁻¹, ?_⟩
    have hUA' : (U_A⁻¹).1 * A = A₀ * (U_A⁻¹).1 := by
      rw [show A₀ * (U_A⁻¹).1 = (U_A⁻¹).1 * A * (U_A.1 * (U_A⁻¹).1) by
        simp only [A₀, Matrix.mul_assoc], gl_mul_inv U_A, Matrix.mul_one]
    have hUB' : (U_B⁻¹).1 * B = rot2Mat * (U_B⁻¹).1 := by
      rw [← hU_B, Matrix.mul_assoc, Matrix.mul_assoc, gl_mul_inv U_B, Matrix.mul_one]
    have hC' : (U_A⁻¹).1 * C₀ = C * (U_B⁻¹).1 := by
      rw [show C * (U_B⁻¹).1 = (U_A⁻¹).1 * C₀ * (U_B.1 * (U_B⁻¹).1) by
        simp only [C, Matrix.mul_assoc], gl_mul_inv U_B, Matrix.mul_one]
    change blk4 (U_A⁻¹).1 0 0 (U_B⁻¹).1 * blk4 A C₀ 0 B =
      blk4 A₀ C 0 rot2Mat * blk4 (U_A⁻¹).1 0 0 (U_B⁻¹).1
    rw [blk4_mul, blk4_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hUA', hUB', hC']
  obtain ⟨s, hs⟩ := gl4Conj_order4_block (C := C) hU_A
  exact exists_witness_of_conj_primeG ((hconj1.trans hconj2).trans hs)

end Papers.arxiv_2212_04758
