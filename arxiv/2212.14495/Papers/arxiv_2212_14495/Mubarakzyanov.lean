module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2212_14495.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Mubarakzyanov 4-Dimensional Lie Algebras and Engel-Like Coefficients

This module formalizes the Engel-like coefficient (`elc`) criterion for existence of Engel-like
structures on 4-dimensional Lie algebras (`engel-like-w3.tex`, Section 6), all 12 Mubarakzyanov
4-dimensional Lie algebras (`tableOfD4-2.tex`), their exact Engel-like coefficient polynomial
identities, and the complete existence and non-existence classification across the 12 types,
including two Case-1 errata repairs (`elc_mub9` and the witness for `MubLie5`).
-/

public section

namespace Papers.arxiv_2212_14495

/-! ### Engel-Like Coefficient and Criterion -/

section EngelLikeCoeff

variable {K : Type*} [CommRing K]

/-- The `2 × 2` minor `p i * q j - p j * q i` of two coordinate vectors `p, q : Fin 4 → K`. -/
def det2 (p q : Fin 4 → K) (i j : Fin 4) : K :=
  p i * q j - p j * q i

@[simp]
lemma det2_apply (p q : Fin 4 → K) (i j : Fin 4) :
    det2 p q i j = p i * q j - p j * q i := by
  unfold det2; rfl

/-- The `4 × 4` matrix whose rows are `p`, `q`, `[p, q]`, and `[p, [p, q]]`. -/
def elcMatrix (c : StructConst4 K) (p q : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![p, q, c.bracket p q, c.bracket p (c.bracket p q)]

lemma elcMatrix_def (c : StructConst4 K) (p q : Fin 4 → K) :
    elcMatrix c p q = Matrix.of ![p, q, c.bracket p q, c.bracket p (c.bracket p q)] := by
  unfold elcMatrix; rfl

@[simp]
lemma elcMatrix_row_zero (c : StructConst4 K) (p q : Fin 4 → K) :
    elcMatrix c p q 0 = p := by
  unfold elcMatrix; rfl

@[simp]
lemma elcMatrix_row_one (c : StructConst4 K) (p q : Fin 4 → K) :
    elcMatrix c p q 1 = q := by
  unfold elcMatrix; rfl

@[simp]
lemma elcMatrix_row_two (c : StructConst4 K) (p q : Fin 4 → K) :
    elcMatrix c p q 2 = c.bracket p q := by
  unfold elcMatrix; rfl

@[simp]
lemma elcMatrix_row_three (c : StructConst4 K) (p q : Fin 4 → K) :
    elcMatrix c p q 3 = c.bracket p (c.bracket p q) := by
  unfold elcMatrix; rfl

/-- The Engel-like coefficient of `(c, p, q)`, defined as the determinant of `elcMatrix c p q`. -/
def elc (c : StructConst4 K) (p q : Fin 4 → K) : K :=
  (elcMatrix c p q).det

lemma elc_def (c : StructConst4 K) (p q : Fin 4 → K) :
    elc c p q = (elcMatrix c p q).det := by
  unfold elc; rfl

end EngelLikeCoeff

section EngelLikeCriterion

variable {K : Type*} [Field K]

private lemma isEngelLike_of_linearIndependent_adapted {L : Type*} [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (hL : Module.finrank K L = 4) {w₁ w₂ : L}
    (hli : LinearIndependent K ![w₁, w₂, ⁅w₁, w₂⁆, ⁅w₁, ⁅w₁, w₂⁆⁆]) :
    IsEngelLike K (Submodule.span K ({w₁, w₂} : Set L)) := by
  let w₃ : L := ⁅w₁, w₂⁆
  let w₄ : L := ⁅w₁, w₃⁆
  let D : Submodule K L := Submodule.span K ({w₁, w₂} : Set L)
  have hD_range : D = Submodule.span K (Set.range ![w₁, w₂]) := by
    dsimp only [D]
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hD_dim : Module.finrank K D = 2 := by
    rw [hD_range]
    have hli2 : LinearIndependent K ![w₁, w₂] := by
      have hc : (![w₁, w₂, w₃, w₄] : Fin 4 → L) ∘ (![0, 1] : Fin 2 → Fin 4) = ![w₁, w₂] := by
        ext i; fin_cases i <;> rfl
      rw [← hc]
      exact hli.comp _ (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    rw [finrank_span_eq_card hli2, Fintype.card_fin]
  have hD2_eq : derivedStep K D = Submodule.span K (Set.range ![w₁, w₂, w₃]) := by
    apply le_antisymm
    · rw [derivedStep_def, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [bracketSpan_le_iff]
        intro x hx y hy
        rw [Submodule.mem_span_pair] at hx hy
        rcases hx with ⟨a₁, a₂, rfl⟩
        rcases hy with ⟨b₁, b₂, rfl⟩
        have hbr : ⁅a₁ • w₁ + a₂ • w₂, b₁ • w₁ + b₂ • w₂⁆ = (a₁ * b₂ - a₂ * b₁) • w₃ := by
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero]
          rw [← lie_skew w₂ w₁]
          module
        rw [hbr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact le_derivedStep K D (Submodule.subset_span (by simp))
      · exact le_derivedStep K D (Submodule.subset_span (by simp))
      · exact bracketSpan_le_derivedStep K D
          (bracket_mem_bracketSpan K (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp)))
  have hD2_dim : Module.finrank K (derivedStep K D) = 3 := by
    rw [hD2_eq]
    have hli3 : LinearIndependent K ![w₁, w₂, w₃] := by
      have hc : (![w₁, w₂, w₃, w₄] : Fin 4 → L) ∘ (![0, 1, 2] : Fin 3 → Fin 4) =
          ![w₁, w₂, w₃] := by
        ext i; fin_cases i <;> rfl
      rw [← hc]
      exact hli.comp _ (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    rw [finrank_span_eq_card hli3, Fintype.card_fin]
  have hD3_dim : Module.finrank K (derivedStep K (derivedStep K D)) = 4 := by
    have hsp4 : Submodule.span K (Set.range ![w₁, w₂, w₃, w₄]) ≤
        derivedStep K (derivedStep K D) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact le_derivedStep K _ (le_derivedStep K D (Submodule.subset_span (by simp)))
      · exact le_derivedStep K _ (le_derivedStep K D (Submodule.subset_span (by simp)))
      · exact le_derivedStep K _ (by rw [hD2_eq]; exact Submodule.subset_span ⟨2, rfl⟩)
      · exact bracketSpan_le_derivedStep K _
          (bracket_mem_bracketSpan K
            (by rw [hD2_eq]; exact Submodule.subset_span ⟨0, rfl⟩)
            (by rw [hD2_eq]; exact Submodule.subset_span ⟨2, rfl⟩))
    have hge : 4 ≤ Module.finrank K (derivedStep K (derivedStep K D)) := by
      have hcard : Module.finrank K (Submodule.span K (Set.range ![w₁, w₂, w₃, w₄])) = 4 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact hcard ▸ Submodule.finrank_mono hsp4
    have hle : Module.finrank K (derivedStep K (derivedStep K D)) ≤ 4 :=
      hL ▸ Submodule.finrank_le _
    omega
  rw [isEngelLike_def]
  exact ⟨hL, hD_dim, hD2_dim, hD3_dim⟩

/-- If `elc c p q ≠ 0`, then `span {⟨p⟩, ⟨q⟩}` is an Engel-like structure on `Lie4 c hc`. -/
theorem engelLike_of_elc_ne_zero {c : StructConst4 K} (hc : c.IsJacobi) {p q : Fin 4 → K}
    (h : elc c p q ≠ 0) :
    IsEngelLike K (Submodule.span K ({⟨p⟩, ⟨q⟩} : Set (Lie4 c hc))) := by
  have hli_rows : LinearIndependent K (fun i : Fin 4 ↦ elcMatrix c p q i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (by rwa [elc_def] at h)
  have hli : LinearIndependent K
      ![(⟨p⟩ : Lie4 c hc), ⟨q⟩, ⁅(⟨p⟩ : Lie4 c hc), ⟨q⟩⁆,
        ⁅(⟨p⟩ : Lie4 c hc), ⁅(⟨p⟩ : Lie4 c hc), ⟨q⟩⁆⁆] := by
    have hmap := hli_rows.map' (Lie4.toPiEquiv c hc).symm.toLinearMap
      (LinearEquiv.ker (Lie4.toPiEquiv c hc).symm)
    have heq : ((Lie4.toPiEquiv c hc).symm.toLinearMap ∘ fun i : Fin 4 ↦ elcMatrix c p q i) =
        ![(⟨p⟩ : Lie4 c hc), ⟨q⟩, ⁅(⟨p⟩ : Lie4 c hc), ⟨q⟩⁆,
          ⁅(⟨p⟩ : Lie4 c hc), ⁅(⟨p⟩ : Lie4 c hc), ⟨q⟩⁆⁆] := by
      ext i k
      fin_cases i <;> rfl
    rwa [heq] at hmap
  exact isEngelLike_of_linearIndependent_adapted (Lie4.finrank c hc) hli

/-- Converse criterion: if `Lie4 c hc` admits an Engel-like structure, then there exist `p, q`
with `elc c p q ≠ 0`. -/
theorem exists_elc_ne_zero_of_isEngelLike {c : StructConst4 K} {hc : c.IsJacobi}
    (h : ∃ D : Submodule K (Lie4 c hc), IsEngelLike K D) :
    ∃ p q : Fin 4 → K, elc c p q ≠ 0 := by
  rcases h with ⟨D, hD⟩
  obtain ⟨w₁, -, w₂, -, hli⟩ := exists_adapted_vectors_of_isEngelLike K hD
  refine ⟨w₁.val, w₂.val, ?_⟩
  have hli_rows : LinearIndependent K (fun i : Fin 4 ↦ elcMatrix c w₁.val w₂.val i) := by
    have hmap := hli.map' (Lie4.toPiEquiv c hc).toLinearMap
      (LinearEquiv.ker (Lie4.toPiEquiv c hc))
    have heq : ((Lie4.toPiEquiv c hc).toLinearMap ∘
        ![w₁, w₂, ⁅w₁, w₂⁆, ⁅w₁, ⁅w₁, w₂⁆⁆]) =
        fun i : Fin 4 ↦ elcMatrix c w₁.val w₂.val i := by
      ext i k
      fin_cases i <;> rfl
    rwa [heq] at hmap
  intro hzero
  rw [elc_def] at hzero
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  have hsum : ∑ i : Fin 4, v i • elcMatrix c w₁.val w₂.val i = 0 := by
    ext k
    have hk := congrFun hv_mul k
    simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using hk
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_rows v hsum))

/-- `Lie4 c hc` admits an Engel-like structure if and only if `elc c p q ≠ 0` for some `p, q`. -/
theorem exists_isEngelLike_iff_exists_elc_ne_zero {c : StructConst4 K} (hc : c.IsJacobi) :
    (∃ D : Submodule K (Lie4 c hc), IsEngelLike K D) ↔ ∃ p q : Fin 4 → K, elc c p q ≠ 0 :=
  ⟨exists_elc_ne_zero_of_isEngelLike, fun ⟨_, _, hpq⟩ ↦ ⟨_, engelLike_of_elc_ne_zero hc hpq⟩⟩

end EngelLikeCriterion

/-! ### The 12 Mubarakzyanov 4-Dimensional Lie Algebras -/

section MubarakzyanovAlgebras

variable {K : Type*} [CommRing K]

/-- Mubarakzyanov type 1 structure constants: `[y₂, y₄] = y₁`, `[y₃, y₄] = y₂`. -/
@[expose] def mubStruct1 : StructConst4 K where
  c12 := 0; c13 := 0; c14 := 0
  c23 := 0; c24 := stdVec 0; c34 := stdVec 1

/-- Mubarakzyanov type 2 structure constants: `[y₁, y₄] = a y₁`, `[y₂, y₄] = y₂`,
`[y₃, y₄] = y₂ + y₃`. -/
@[expose] def mubStruct2 (a : K) : StructConst4 K where
  c12 := 0; c13 := 0; c14 := a • stdVec 0
  c23 := 0; c24 := stdVec 1; c34 := stdVec 1 + stdVec 2

/-- Mubarakzyanov type 3 structure constants: `[y₁, y₄] = y₁`, `[y₃, y₄] = y₂`. -/
@[expose] def mubStruct3 : StructConst4 K where
  c12 := 0; c13 := 0; c14 := stdVec 0
  c23 := 0; c24 := 0; c34 := stdVec 1

/-- Mubarakzyanov type 4 structure constants: `[y₁, y₄] = y₁`, `[y₂, y₄] = y₁ + y₂`,
`[y₃, y₄] = y₂ + y₃`. -/
@[expose] def mubStruct4 : StructConst4 K where
  c12 := 0; c13 := 0; c14 := stdVec 0
  c23 := 0; c24 := stdVec 0 + stdVec 1; c34 := stdVec 1 + stdVec 2

/-- Mubarakzyanov type 5 structure constants: `[y₁, y₄] = y₁`, `[y₂, y₄] = a y₂`,
`[y₃, y₄] = b y₃`. -/
@[expose] def mubStruct5 (a b : K) : StructConst4 K where
  c12 := 0; c13 := 0; c14 := stdVec 0
  c23 := 0; c24 := a • stdVec 1; c34 := b • stdVec 2

/-- Mubarakzyanov type 6 structure constants: `[y₁, y₄] = a y₁`, `[y₂, y₄] = b y₂ - y₃`,
`[y₃, y₄] = y₂ + b y₃`. -/
@[expose] def mubStruct6 (a b : K) : StructConst4 K where
  c12 := 0; c13 := 0; c14 := a • stdVec 0
  c23 := 0; c24 := b • stdVec 1 - stdVec 2; c34 := stdVec 1 + b • stdVec 2

/-- Mubarakzyanov type 7 structure constants: `[y₁, y₄] = 2 y₁`, `[y₂, y₃] = y₁`,
`[y₂, y₄] = y₂`, `[y₃, y₄] = y₂ + y₃`. -/
@[expose] def mubStruct7 : StructConst4 K where
  c12 := 0; c13 := 0; c14 := (2 : K) • stdVec 0
  c23 := stdVec 0; c24 := stdVec 1; c34 := stdVec 1 + stdVec 2

/-- Mubarakzyanov type 8 structure constants: `[y₂, y₃] = y₁`, `[y₂, y₄] = y₂`,
`[y₃, y₄] = -y₃`. -/
@[expose] def mubStruct8 : StructConst4 K where
  c12 := 0; c13 := 0; c14 := 0
  c23 := stdVec 0; c24 := stdVec 1; c34 := -stdVec 2

/-- Mubarakzyanov type 9 structure constants: `[y₁, y₄] = (1 + b) y₁`, `[y₂, y₃] = y₁`,
`[y₂, y₄] = y₂`, `[y₃, y₄] = b y₃`. -/
@[expose] def mubStruct9 (b : K) : StructConst4 K where
  c12 := 0; c13 := 0; c14 := (1 + b) • stdVec 0
  c23 := stdVec 0; c24 := stdVec 1; c34 := b • stdVec 2

/-- Mubarakzyanov type 10 structure constants: `[y₂, y₃] = y₁`, `[y₂, y₄] = -y₃`,
`[y₃, y₄] = y₂`. -/
@[expose] def mubStruct10 : StructConst4 K where
  c12 := 0; c13 := 0; c14 := 0
  c23 := stdVec 0; c24 := -stdVec 2; c34 := stdVec 1

/-- Mubarakzyanov type 11 structure constants: `[y₁, y₄] = 2 a y₁`, `[y₂, y₃] = y₁`,
`[y₂, y₄] = a y₂ - y₃`, `[y₃, y₄] = y₂ + a y₃`. -/
@[expose] def mubStruct11 (a : K) : StructConst4 K where
  c12 := 0; c13 := 0; c14 := (2 * a) • stdVec 0
  c23 := stdVec 0; c24 := a • stdVec 1 - stdVec 2; c34 := stdVec 1 + a • stdVec 2

/-- Mubarakzyanov type 12 structure constants: `[y₁, y₃] = y₁`, `[y₁, y₄] = -y₂`,
`[y₂, y₃] = y₂`, `[y₂, y₄] = y₁`. -/
@[expose] def mubStruct12 : StructConst4 K where
  c12 := 0; c13 := stdVec 0; c14 := -stdVec 1
  c23 := stdVec 1; c24 := stdVec 0; c34 := 0

/-- Jacobi identity for `mubStruct1`. -/
lemma mubStruct1_isJacobi : (mubStruct1 (K := K)).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct1, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct2`. -/
lemma mubStruct2_isJacobi (a : K) : (mubStruct2 a).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct2, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct3`. -/
lemma mubStruct3_isJacobi : (mubStruct3 (K := K)).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct3, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct4`. -/
lemma mubStruct4_isJacobi : (mubStruct4 (K := K)).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct4, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct5`. -/
lemma mubStruct5_isJacobi (a b : K) : (mubStruct5 a b).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct5, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct6`. -/
lemma mubStruct6_isJacobi (a b : K) : (mubStruct6 a b).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct6, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct7`. -/
lemma mubStruct7_isJacobi : (mubStruct7 (K := K)).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct7, StructConst4.bracket_apply] ; ring

/-- Jacobi identity for `mubStruct8`. -/
lemma mubStruct8_isJacobi : (mubStruct8 (K := K)).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct8, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct9`. -/
lemma mubStruct9_isJacobi (b : K) : (mubStruct9 b).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct9, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct10`. -/
lemma mubStruct10_isJacobi : (mubStruct10 (K := K)).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct10, StructConst4.bracket_apply]

/-- Jacobi identity for `mubStruct11`. -/
lemma mubStruct11_isJacobi (a : K) : (mubStruct11 a).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct11, StructConst4.bracket_apply] ; ring

/-- Jacobi identity for `mubStruct12`. -/
lemma mubStruct12_isJacobi : (mubStruct12 (K := K)).IsJacobi := by
  rw [StructConst4.isJacobi_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> simp [mubStruct12, StructConst4.bracket_apply]

end MubarakzyanovAlgebras

/-- Mubarakzyanov type 1 Lie algebra. -/
abbrev MubLie1 (K : Type*) [CommRing K] := Lie4 (mubStruct1 (K := K)) mubStruct1_isJacobi

/-- Mubarakzyanov type 2 Lie algebra. -/
abbrev MubLie2 {K : Type*} [CommRing K] (a : K) := Lie4 (mubStruct2 a) (mubStruct2_isJacobi a)

/-- Mubarakzyanov type 3 Lie algebra. -/
abbrev MubLie3 (K : Type*) [CommRing K] := Lie4 (mubStruct3 (K := K)) mubStruct3_isJacobi

/-- Mubarakzyanov type 4 Lie algebra. -/
abbrev MubLie4 (K : Type*) [CommRing K] := Lie4 (mubStruct4 (K := K)) mubStruct4_isJacobi

/-- Mubarakzyanov type 5 Lie algebra. -/
abbrev MubLie5 {K : Type*} [CommRing K] (a b : K) :=
  Lie4 (mubStruct5 a b) (mubStruct5_isJacobi a b)

/-- Mubarakzyanov type 6 Lie algebra. -/
abbrev MubLie6 {K : Type*} [CommRing K] (a b : K) :=
  Lie4 (mubStruct6 a b) (mubStruct6_isJacobi a b)

/-- Mubarakzyanov type 7 Lie algebra. -/
abbrev MubLie7 (K : Type*) [CommRing K] := Lie4 (mubStruct7 (K := K)) mubStruct7_isJacobi

/-- Mubarakzyanov type 8 Lie algebra. -/
abbrev MubLie8 (K : Type*) [CommRing K] := Lie4 (mubStruct8 (K := K)) mubStruct8_isJacobi

/-- Mubarakzyanov type 9 Lie algebra. -/
abbrev MubLie9 {K : Type*} [CommRing K] (b : K) := Lie4 (mubStruct9 b) (mubStruct9_isJacobi b)

/-- Mubarakzyanov type 10 Lie algebra. -/
abbrev MubLie10 (K : Type*) [CommRing K] := Lie4 (mubStruct10 (K := K)) mubStruct10_isJacobi

/-- Mubarakzyanov type 11 Lie algebra. -/
abbrev MubLie11 {K : Type*} [CommRing K] (a : K) := Lie4 (mubStruct11 a) (mubStruct11_isJacobi a)

/-- Mubarakzyanov type 12 Lie algebra. -/
abbrev MubLie12 (K : Type*) [CommRing K] := Lie4 (mubStruct12 (K := K)) mubStruct12_isJacobi

/-! ### Exact Engel-Like Coefficient Polynomial Identities -/

section ElcFormulas

variable {K : Type*} [CommRing K]

private lemma elc_expand (c : StructConst4 K) (p q : Fin 4 → K) :
    elc c p q =
      let r := c.bracket p q
      let s := c.bracket p r
      p 0 * (q 1 * (r 2 * s 3 - r 3 * s 2) - q 2 * (r 1 * s 3 - r 3 * s 1) +
        q 3 * (r 1 * s 2 - r 2 * s 1)) -
      p 1 * (q 0 * (r 2 * s 3 - r 3 * s 2) - q 2 * (r 0 * s 3 - r 3 * s 0) +
        q 3 * (r 0 * s 2 - r 2 * s 0)) +
      p 2 * (q 0 * (r 1 * s 3 - r 3 * s 1) - q 1 * (r 0 * s 3 - r 3 * s 0) +
        q 3 * (r 0 * s 1 - r 1 * s 0)) -
      p 3 * (q 0 * (r 1 * s 2 - r 2 * s 1) - q 1 * (r 0 * s 2 - r 2 * s 0) +
        q 2 * (r 0 * s 1 - r 1 * s 0)) := by
  rw [elc_def, Matrix.det_fin_four]
  unfold elcMatrix
  rfl

/-- Exact Engel-like coefficient for Mubarakzyanov type 1. -/
theorem elc_mub1 (p q : Fin 4 → K) :
    elc mubStruct1 p q = p 3 * det2 p q 2 3 ^ 3 := by
  rw [elc_expand]
  simp only [mubStruct1, StructConst4.bracket_apply, stdVec_apply, det2_apply, Pi.zero_apply]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 2. -/
theorem elc_mub2 (a : K) (p q : Fin 4 → K) :
    elc (mubStruct2 a) p q = (a - 1) ^ 2 * p 3 * det2 p q 0 3 * det2 p q 2 3 ^ 2 := by
  rw [elc_expand]
  simp only [mubStruct2, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 3. -/
theorem elc_mub3 (p q : Fin 4 → K) :
    elc mubStruct3 p q = p 3 * det2 p q 0 3 * det2 p q 2 3 ^ 2 := by
  rw [elc_expand]
  simp only [mubStruct3, StructConst4.bracket_apply, stdVec_apply, det2_apply, Pi.zero_apply]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 4. -/
theorem elc_mub4 (p q : Fin 4 → K) :
    elc mubStruct4 p q = p 3 * det2 p q 2 3 ^ 3 := by
  rw [elc_expand]
  simp only [mubStruct4, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.add_apply]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 5. -/
theorem elc_mub5 (a b : K) (p q : Fin 4 → K) :
    elc (mubStruct5 a b) p q =
      (a - 1) * (b - 1) * (a - b) * p 3 * det2 p q 0 3 * det2 p q 1 3 * det2 p q 2 3 := by
  rw [elc_expand]
  simp only [mubStruct5, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 6. -/
theorem elc_mub6 (a b : K) (p q : Fin 4 → K) :
    elc (mubStruct6 a b) p q =
      ((a - b) ^ 2 + 1) * p 3 * det2 p q 0 3 * (det2 p q 1 3 ^ 2 + det2 p q 2 3 ^ 2) := by
  rw [elc_expand]
  simp only [mubStruct6, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 7. -/
theorem elc_mub7 (p q : Fin 4 → K) :
    elc mubStruct7 p q =
      det2 p q 2 3 ^ 2 * (p 3 * det2 p q 0 3 + p 3 * det2 p q 1 2 + p 2 * det2 p q 2 3) := by
  rw [elc_expand]
  simp only [mubStruct7, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 8. -/
theorem elc_mub8 (p q : Fin 4 → K) :
    elc mubStruct8 p q =
      -2 * det2 p q 1 3 * det2 p q 2 3 *
        (p 3 * det2 p q 0 3 - p 2 * det2 p q 1 3 - p 1 * det2 p q 2 3) := by
  rw [elc_expand]
  simp only [mubStruct8, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.neg_apply]
  norm_num
  ring

/-- Exact (repaired) Engel-like coefficient for Mubarakzyanov type 9, replacing the printed
`det2 p q 0 3` factor next to `p 2` by `det2 p q 1 3`. -/
theorem elc_mub9 (b : K) (p q : Fin 4 → K) :
    elc (mubStruct9 b) p q =
      -(b - 1) * det2 p q 1 3 * det2 p q 2 3 *
        (p 2 * det2 p q 1 3 + b * (p 3 * det2 p q 0 3 - p 1 * det2 p q 2 3)) := by
  rw [elc_expand]
  simp only [mubStruct9, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Counterexample showing that the printed Engel-like coefficient formula for Mubarakzyanov
type 9 (with `det2 p q 0 3` instead of `det2 p q 1 3` next to `p 2`) fails already over `ℝ`
within the admissible parameter range `-1 < b ≤ 1`. -/
theorem elc_mub9_printed_false :
    ∃ (b : ℝ) (p q : Fin 4 → ℝ), (-1 < b ∧ b ≤ 1) ∧
      elc (mubStruct9 b) p q ≠
        -(b - 1) * det2 p q 1 3 * det2 p q 2 3 *
          (p 2 * det2 p q 0 3 + b * (p 3 * det2 p q 0 3 - p 1 * det2 p q 2 3)) := by
  refine ⟨0, ![0, 1, 1, 0], ![1, 0, 0, 1], ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [elc_mub9]
  simp [det2_apply]

/-- Exact Engel-like coefficient for Mubarakzyanov type 10. -/
theorem elc_mub10 (p q : Fin 4 → K) :
    elc mubStruct10 p q =
      (det2 p q 1 3 ^ 2 + det2 p q 2 3 ^ 2) *
        (p 3 * det2 p q 0 3 + p 1 * det2 p q 1 3 + p 2 * det2 p q 2 3) := by
  rw [elc_expand]
  simp only [mubStruct10, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.neg_apply]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 11. -/
theorem elc_mub11 (a : K) (p q : Fin 4 → K) :
    elc (mubStruct11 a) p q =
      (det2 p q 1 3 ^ 2 + det2 p q 2 3 ^ 2) *
        (a ^ 2 * p 3 * det2 p q 0 3 + a * p 3 * det2 p q 1 2 +
          p 3 * det2 p q 0 3 + p 1 * det2 p q 1 3 + p 2 * det2 p q 2 3) := by
  rw [elc_expand]
  simp only [mubStruct11, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Exact Engel-like coefficient for Mubarakzyanov type 12. -/
theorem elc_mub12 (p q : Fin 4 → K) :
    elc mubStruct12 p q =
      p 3 * det2 p q 2 3 *
        (det2 p q 0 2 ^ 2 + det2 p q 0 3 ^ 2 + det2 p q 1 2 ^ 2 + det2 p q 1 3 ^ 2 +
          2 * det2 p q 0 1 * det2 p q 2 3) := by
  rw [elc_expand]
  simp only [mubStruct12, StructConst4.bracket_apply, stdVec_apply, det2_apply,
    Pi.zero_apply, Pi.neg_apply]
  norm_num
  ring

end ElcFormulas

/-! ### Existence and Non-Existence Classification Across All 12 Types -/

section Classification

variable {K : Type*} [Field K]

omit [Field K] in
private lemma vec4_three (x₀ x₁ x₂ x₃ : K) : (![x₀, x₁, x₂, x₃] : Fin 4 → K) 3 = x₃ := rfl

/-- Mubarakzyanov type 1 admits an Engel-like structure. -/
theorem mub1_exists_engelLike : ∃ D : Submodule K (MubLie1 K), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero mubStruct1_isJacobi (p := ![0, 0, 0, 1])
    (q := ![0, 0, 1, 0]) ?_⟩
  rw [elc_mub1]
  simp [det2_apply]

/-- Mubarakzyanov type 2 admits an Engel-like structure whenever `a ≠ 1`. -/
theorem mub2_exists_engelLike {a : K} (ha : a ≠ 1) :
    ∃ D : Submodule K (MubLie2 a), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero (mubStruct2_isJacobi a) (p := ![0, 0, 0, 1])
    (q := ![1, 0, 1, 0]) ?_⟩
  rw [elc_mub2]
  intro hzero
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue, vec4_three] at hzero
  have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  exact mul_ne_zero h1 h1 (by linear_combination -hzero)

/-- Mubarakzyanov type 2 admits no Engel-like structure when `a = 1`. -/
theorem mub2_no_engelLike_of_eq_one {a : K} (ha : a = 1) :
    ¬ ∃ D : Submodule K (MubLie2 a), IsEngelLike K D := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_elc_ne_zero_of_isEngelLike h
  apply hpq
  rw [elc_mub2, ha]
  ring

/-- Mubarakzyanov type 3 admits an Engel-like structure. -/
theorem mub3_exists_engelLike : ∃ D : Submodule K (MubLie3 K), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero mubStruct3_isJacobi (p := ![0, 0, 0, 1])
    (q := ![1, 0, 1, 0]) ?_⟩
  rw [elc_mub3]
  simp [det2_apply]

/-- Mubarakzyanov type 4 admits an Engel-like structure. -/
theorem mub4_exists_engelLike : ∃ D : Submodule K (MubLie4 K), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero mubStruct4_isJacobi (p := ![0, 0, 0, 1])
    (q := ![0, 0, 1, 0]) ?_⟩
  rw [elc_mub4]
  simp [det2_apply]

/-- Mubarakzyanov type 5 admits an Engel-like structure whenever `(a - 1) * (b - 1) * (a - b) ≠ 0`,
witnessed by the repaired pair `p = ![0, 0, 0, 1]`, `q = ![1, 1, 1, 0]`. -/
theorem mub5_exists_engelLike {a b : K} (h : (a - 1) * (b - 1) * (a - b) ≠ 0) :
    ∃ D : Submodule K (MubLie5 a b), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero (mubStruct5_isJacobi a b) (p := ![0, 0, 0, 1])
    (q := ![1, 1, 1, 0]) ?_⟩
  rw [elc_mub5]
  intro hzero
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, vec4_three] at hzero
  exact h (by linear_combination -hzero)

/-- Counterexample showing that the printed witness `p = ![0, 0, 0, 1]`, `q = ![1, 0, 1, 0]` for
Mubarakzyanov type 5 has vanishing Engel-like coefficient and does not span an Engel-like
structure for any parameters `a, b : K`. -/
theorem mub5_printed_witness_not_engelLike (a b : K) :
    elc (mubStruct5 a b) ![0, 0, 0, 1] ![1, 0, 1, 0] = 0 ∧
      ¬ IsEngelLike K
        (Submodule.span K ({⟨![0, 0, 0, 1]⟩, ⟨![1, 0, 1, 0]⟩} : Set (MubLie5 a b))) := by
  constructor
  · rw [elc_mub5]
    simp [det2_apply]
  · intro hD
    let D : Submodule K (MubLie5 a b) :=
      Submodule.span K ({⟨![0, 0, 0, 1]⟩, ⟨![1, 0, 1, 0]⟩} : Set (MubLie5 a b))
    let S : Submodule K (MubLie5 a b) :=
      { carrier := {x | x.val 1 = 0}
        add_mem' := fun {x y} hx hy ↦ by
          change x.val 1 + y.val 1 = 0
          change x.val 1 = 0 at hx
          change y.val 1 = 0 at hy
          rw [hx, hy, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r x hx ↦ by
          change r * x.val 1 = 0
          change x.val 1 = 0 at hx
          rw [hx, mul_zero] }
    have hD_le : D ≤ S := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl) <;> rfl
    have hS_closed : bracketSpan K S S ≤ S := by
      rw [bracketSpan_le_iff]
      intro x hx y hy
      change (mubStruct5 a b).bracket x.val y.val 1 = 0
      simp only [mubStruct5, StructConst4.bracket_apply, stdVec_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul]
      change x.val 1 = 0 at hx
      change y.val 1 = 0 at hy
      rw [hx, hy]
      norm_num
    have hstep : ∀ U : Submodule K (MubLie5 a b), U ≤ S → derivedStep K U ≤ S := by
      intro U hU
      rw [derivedStep_def, sup_le_iff]
      refine ⟨hU, ?_⟩
      rw [bracketSpan_le_iff]
      intro x hx y hy
      exact hS_closed (bracket_mem_bracketSpan K (hU hx) (hU hy))
    have hD3_le : derivedStep K (derivedStep K D) ≤ S :=
      hstep _ (hstep D hD_le)
    have hS_ne : S ≠ ⊤ := by
      intro htop
      have hmem : (⟨![0, 1, 0, 0]⟩ : MubLie5 a b) ∈ S := by rw [htop]; trivial
      change (1 : K) = 0 at hmem
      exact one_ne_zero hmem
    have hS_dim : Module.finrank K S < 4 := by
      have hlt := Submodule.finrank_lt hS_ne
      rw [Lie4.finrank] at hlt
      exact hlt
    have hle := Submodule.finrank_mono hD3_le
    rw [isEngelLike_def] at hD
    have h4 : Module.finrank K (derivedStep K (derivedStep K D)) = 4 := hD.2.2.2
    omega

/-- Mubarakzyanov type 5 admits no Engel-like structure when `(a - 1) * (b - 1) * (a - b) = 0`. -/
theorem mub5_no_engelLike_of_deg {a b : K} (h : (a - 1) * (b - 1) * (a - b) = 0) :
    ¬ ∃ D : Submodule K (MubLie5 a b), IsEngelLike K D := by
  intro hD
  obtain ⟨p, q, hpq⟩ := exists_elc_ne_zero_of_isEngelLike hD
  apply hpq
  rw [elc_mub5, h]
  ring

/-- Mubarakzyanov type 6 admits an Engel-like structure whenever `2 ≠ 0` and
`(a - b) ^ 2 + 1 ≠ 0`. -/
theorem mub6_exists_engelLike {a b : K} (h2 : (2 : K) ≠ 0) (hab : (a - b) ^ 2 + 1 ≠ 0) :
    ∃ D : Submodule K (MubLie6 a b), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero (mubStruct6_isJacobi a b) (p := ![0, 0, 0, 1])
    (q := ![1, 1, 1, 0]) ?_⟩
  rw [elc_mub6]
  intro hzero
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, vec4_three] at hzero
  exact mul_ne_zero h2 hab (by linear_combination -hzero)

/-- Over `ℝ`, Mubarakzyanov type 6 unconditionally admits an Engel-like structure. -/
theorem mub6_exists_engelLike_real (a b : ℝ) :
    ∃ D : Submodule ℝ (MubLie6 a b), IsEngelLike ℝ D :=
  mub6_exists_engelLike (by norm_num) (by have := sq_nonneg (a - b); linarith)

/-- Mubarakzyanov type 7 admits an Engel-like structure. -/
theorem mub7_exists_engelLike : ∃ D : Submodule K (MubLie7 K), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero mubStruct7_isJacobi (p := ![0, 0, 1, 1])
    (q := ![0, 0, 0, 1]) ?_⟩
  rw [elc_mub7]
  simp [det2_apply]

/-- Mubarakzyanov type 8 admits an Engel-like structure whenever `2 ≠ 0`. -/
theorem mub8_exists_engelLike (h2 : (2 : K) ≠ 0) :
    ∃ D : Submodule K (MubLie8 K), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero mubStruct8_isJacobi (p := ![0, 0, 0, 1])
    (q := ![1, 1, 1, 0]) ?_⟩
  rw [elc_mub8]
  intro hzero
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, vec4_three] at hzero
  exact h2 (by linear_combination hzero)

/-- Mubarakzyanov type 9 admits an Engel-like structure whenever `b ≠ 1`. -/
theorem mub9_exists_engelLike {b : K} (hb : b ≠ 1) :
    ∃ D : Submodule K (MubLie9 b), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero (mubStruct9_isJacobi b) (p := ![1, 1, 1, 1])
    (q := ![0, 0, 0, 1]) ?_⟩
  rw [elc_mub9]
  intro hzero
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, vec4_three] at hzero
  exact sub_ne_zero.mpr hb (by linear_combination -hzero)

/-- Mubarakzyanov type 9 admits no Engel-like structure when `b = 1`. -/
theorem mub9_no_engelLike_of_eq_one {b : K} (hb : b = 1) :
    ¬ ∃ D : Submodule K (MubLie9 b), IsEngelLike K D := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_elc_ne_zero_of_isEngelLike h
  apply hpq
  rw [elc_mub9, hb]
  ring

/-- Mubarakzyanov type 10 admits an Engel-like structure. -/
theorem mub10_exists_engelLike : ∃ D : Submodule K (MubLie10 K), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero mubStruct10_isJacobi (p := ![0, 0, 0, 1])
    (q := ![1, 0, 1, 0]) ?_⟩
  rw [elc_mub10]
  simp [det2_apply]

/-- Mubarakzyanov type 11 admits an Engel-like structure. -/
theorem mub11_exists_engelLike (a : K) : ∃ D : Submodule K (MubLie11 a), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero (mubStruct11_isJacobi a) (p := ![0, 0, 1, 0])
    (q := ![0, 0, 0, 1]) ?_⟩
  rw [elc_mub11]
  simp [det2_apply]

/-- Mubarakzyanov type 12 admits an Engel-like structure whenever `2 ≠ 0`. -/
theorem mub12_exists_engelLike (h2 : (2 : K) ≠ 0) :
    ∃ D : Submodule K (MubLie12 K), IsEngelLike K D := by
  refine ⟨_, engelLike_of_elc_ne_zero mubStruct12_isJacobi (p := ![0, 1, 0, 1])
    (q := ![0, 1, 1, 0]) ?_⟩
  rw [elc_mub12]
  intro hzero
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, vec4_three] at hzero
  exact h2 (by linear_combination -hzero)

/-- Criterion for an Engel-like structure in terms of a basis `(w₁, w₂)` of a 2-plane expressed
in the standard basis of `Lie4 c hc`: if `{w₁, w₂, [w₁, w₂]}` and
`{w₁, w₂, [w₁, w₂], [w₁, [w₁, w₂]]}` are linearly independent, then `span {w₁, w₂}` is an
Engel-like structure. -/
theorem proposition_6_1 {c : StructConst4 K} (hc : c.IsJacobi) (p q : Fin 4 → K) :
    let w₁ : Lie4 c hc := ∑ i : Fin 4, p i • Lie4.basis c hc i
    let w₂ : Lie4 c hc := ∑ i : Fin 4, q i • Lie4.basis c hc i
    LinearIndependent K ![w₁, w₂, ⁅w₁, w₂⁆] ∧
      LinearIndependent K ![w₁, w₂, ⁅w₁, w₂⁆, ⁅w₁, ⁅w₁, w₂⁆⁆] →
    IsEngelLike K (Submodule.span K ({w₁, w₂} : Set (Lie4 c hc))) := by
  intro w₁ w₂ h
  exact isEngelLike_of_linearIndependent_adapted (Lie4.finrank c hc) h.2

end Classification

end Papers.arxiv_2212_14495
