module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v1), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02483.Intertwiner
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RepresentationTheory.Continuous.Schur

/-!
# Penrose Binor Calculus, Symmetrizers, Spin Paths, and Theta Networks

This module formalizes Appendix B (`Chapters/thetaNet.tex`, lines 1–63) and the theta-network and
coupling-path prerequisites of Section 4 (`Chapters/sufficient_cond.tex`, lines 13–40, 54–60) of
Mansuroglu and Sahlmann (`arXiv:2210.02483v1`) under standard Lean axioms. Throughout, the natural
number `d : ℕ` denotes twice the `SU(2)` spin quantum number (`d = 2j`).

## Main declarations

* `Papers.arxiv_2210_02483.wirePerm`, `Papers.arxiv_2210_02483.symProj`: qubit wire-permutation
  matrices and the normalized symmetrizer on `(ℂ²)^{⊗ d}`, with idempotence, self-adjointness,
  `SU(2)`-commutation, and `trace_symProj`.
* `Papers.arxiv_2210_02483.appendId`, `Papers.arxiv_2210_02483.rightPartialTrace_symProj`,
  `Papers.arxiv_2210_02483.contractStep`, `Papers.arxiv_2210_02483.stepDownNorm`: tensoring
  with an identity wire, partial trace of `symProj (d + 1)`, Levi-Civita binor contraction, and
  the Clebsch–Gordan projector resolution `appendId_symProj_eq_add`.
* `Papers.arxiv_2210_02483.symSubrep`, `Papers.arxiv_2210_02483.symContRep`,
  `Papers.arxiv_2210_02483.isIrreducible_symSubrep`: identification of the range of `symProj d`
  with the irreducible symmetric-power representation `TauCeti.SU2.symPower d`, together with the
  matrix Schur lemmas `eq_zero_of_equivariant_symProj_ne` and
  `exists_eq_smul_symProj_of_equivariant`.
* `Papers.arxiv_2210_02483.SpinPath`, `Papers.arxiv_2210_02483.PackedSpinPath`,
  `Papers.arxiv_2210_02483.spinSeq`, `Papers.arxiv_2210_02483.stepMap`,
  `Papers.arxiv_2210_02483.thetaVal`, `Papers.arxiv_2210_02483.thetaNetwork`: inductive spin
  coupling paths on `(ℂ²)^{⊗ (m + 1)}`, loop-state evaluation, theta-network orthogonality and
  product formula, and the resolution of the identity `sum_stepMap_conjTranspose_mul`.

## Source correspondence

* `Chapters/thetaNet.tex`:
  - Lemma B.1 (, eqs. (B.4)–(B.6)): `symProj_succ_mul_appendId_symProj`,
    `rightPartialTrace_symProj`, `contractStep_mul_conjTranspose`, `stepDownNorm_mul_conjTranspose`,
    `eq_zero_of_equivariant_symProj_ne`.
  - Lemma B.2 (, eq. (B.7), `j₁ = k₁ = 1/2`; general case in
    `ThetaLoops.lean`): `stepMap_mul_conjTranspose_self`, `stepMap_mul_conjTranspose_eq_zero`.
  - Corollary B.3 (, eq. (B.8), `j₁ = k₁ = 1/2`; general case in
    `ThetaLoops.lean`): `trace_stepMap_mul_conjTranspose`, `thetaNetwork_eq_ite`,
    `thetaVal_eq_two_mul_prod`.
* `Chapters/sufficient_cond.tex`:
  - Remark 4.2(1) (admissible spin coupling sequences): `IsValidSpinSeq`, `spinSeqEquiv`.
  - Definition 4.3 (, `j₁ = 1/2`; general case in `ThetaLoops.lean`):
    `thetaVal`, `thetaNetwork`.
  - Maximal spin path: `maxSpinPath`, `thetaVal_maxSpinPath`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Wire permutations and the qubit symmetrizer -/

section Symmetrizer

/-- Permutation matrix acting by permuting `d` spin-`1/2` tensor legs according to `σ`. -/
def wirePerm {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x ∘ σ = y then 1 else 0

/-- Definitional expansion of `wirePerm`. -/
theorem wirePerm_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    wirePerm σ = Matrix.of fun x y ↦ if x ∘ σ = y then 1 else 0 := by rfl

@[simp, grind =] theorem wirePerm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x y : Fin d → Fin 2) :
    wirePerm σ x y = if x ∘ σ = y then 1 else 0 := by rfl

@[simp] theorem wirePerm_one {d : ℕ} : wirePerm (1 : Equiv.Perm (Fin d)) = 1 := by
  ext x y; simp [Matrix.one_apply]

/-- Composition law for wire-permutation matrices. -/
theorem wirePerm_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    wirePerm (σ * τ) = wirePerm σ * wirePerm τ := by
  ext x z; simp only [Matrix.mul_apply, wirePerm_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl

@[simp] theorem wirePerm_conjTranspose {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (wirePerm σ)ᴴ = wirePerm σ⁻¹ := by
  ext x y
  have heq : (y ∘ ⇑σ = x) ↔ (x ∘ ⇑σ⁻¹ = y) := by
    rw [Equiv.Perm.inv_def]; constructor <;> intro h <;> funext i
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (congr_fun h (σ.symm i)).symm
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (congr_fun h (σ i)).symm
  simp only [Matrix.conjTranspose_apply, wirePerm_apply, apply_ite star, star_one, star_zero, heq]

/-- Every wire permutation commutes with uniform tensor-power matrices `M^{⊗ d}`. -/
theorem wirePerm_commute_piKronecker {d : ℕ} (σ : Equiv.Perm (Fin d))
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (wirePerm σ) (Matrix.piKronecker fun _ : Fin d ↦ M) := by
  ext x z
  simp only [Matrix.mul_apply, wirePerm_apply, Matrix.piKronecker_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have heq (y : Fin d → Fin 2) : (y ∘ ⇑σ = z) ↔ y = z ∘ ⇑σ.symm := by
    constructor <;> intro h <;> funext i
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congr_fun h (σ.symm i)
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congr_fun h (σ i)
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
  symm; rw [← Equiv.prod_comp σ (fun i ↦ M (x i) (z (σ.symm i)))]; simp

/-- Normalized symmetrizer projecting `(ℂ²)^{⊗ d}` onto its symmetric subspace of spin `d / 2`. -/
def symProj (d : ℕ) : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ :=
  ((Nat.factorial d : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin d), wirePerm σ

/-- Definitional expansion of `symProj`. -/
theorem symProj_def (d : ℕ) :
    symProj d = ((Nat.factorial d : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin d), wirePerm σ := by rfl

@[simp, grind =] theorem symProj_apply (d : ℕ) (x y : Fin d → Fin 2) :
    symProj d x y = ((Nat.factorial d : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), wirePerm σ x y := by
  simp [symProj_def, Matrix.sum_apply]

@[simp] theorem symProj_zero : symProj 0 = 1 := by
  rw [symProj_def, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0)), wirePerm_one]

@[simp] theorem symProj_one : symProj 1 = 1 := by
  rw [symProj_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), wirePerm_one]

/-- Explicit matrix entries of the two-qubit symmetrizer `symProj 2`. -/
theorem symProj_two_apply (x y : Fin 2 → Fin 2) :
    symProj 2 x y =
      (2 : ℂ)⁻¹ * ((if x = y then 1 else 0) + (if (x ∘ Equiv.swap 0 1) = y then 1 else 0)) := by
  rw [symProj_apply, show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat]; congr 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h; simp at h0
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_pair hne]
          exact le_rfl)).symm
  rw [huniv, Finset.sum_pair hne, wirePerm_apply, wirePerm_apply]; simp [Function.comp_def]

@[simp] theorem wirePerm_mul_symProj {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    wirePerm σ * symProj d = symProj d := by
  rw [symProj_def, Matrix.mul_smul, Matrix.mul_sum]; congr 1; simp_rw [← wirePerm_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun τ ↦ wirePerm τ

@[simp] theorem symProj_mul_wirePerm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    symProj d * wirePerm σ = symProj d := by
  rw [symProj_def, Matrix.smul_mul, Matrix.sum_mul]; congr 1; simp_rw [← wirePerm_mul]
  exact Equiv.sum_comp (Equiv.mulRight σ) fun τ ↦ wirePerm τ

@[simp] theorem symProj_conjTranspose (d : ℕ) : (symProj d)ᴴ = symProj d := by
  rw [symProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    show star ((Nat.factorial d : ℂ)⁻¹) = (Nat.factorial d : ℂ)⁻¹ by simp]
  congr 1; simp_rw [wirePerm_conjTranspose]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d))) fun τ ↦ wirePerm τ

@[simp] theorem symProj_mul_self (d : ℕ) : symProj d * symProj d = symProj d := by
  nth_rw 1 [symProj_def]; rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [wirePerm_mul_symProj, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_smul]

/-- `symProj d` is an idempotent matrix. -/
theorem isIdempotentElem_symProj (d : ℕ) : IsIdempotentElem (symProj d) := symProj_mul_self d

/-- `symProj d` commutes with uniform tensor powers `M^{⊗ d}` of any `2 × 2` matrix `M`. -/
theorem symProj_commute_piKronecker (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (symProj d) (Matrix.piKronecker fun _ : Fin d ↦ M) := by
  rw [symProj_def]
  exact (Commute.sum_left _ _ _ fun σ _ ↦ wirePerm_commute_piKronecker σ M).smul_left _

end Symmetrizer

/-! ### 2. Right partial trace, Levi-Civita contraction, and Clebsch–Gordan projectors -/

section BinorContraction

private def snocEquiv (d : ℕ) : (Fin d → Fin 2) × Fin 2 ≃ (Fin (d + 1) → Fin 2) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last d))
  left_inv p := by ext <;> simp
  right_inv z := Fin.snoc_init_self z

private lemma sum_fin_succ_pi {d : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (d + 1) → Fin 2) → M) :
    (∑ z : Fin (d + 1) → Fin 2, f z) =
      ∑ x : Fin d → Fin 2, ∑ u : Fin 2, f (Fin.snoc x u) := by
  rw [← Equiv.sum_comp (snocEquiv d), Fintype.sum_prod_type]; rfl

private def extPerm {d : ℕ} (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.lastCases (Fin.last d) (fun i ↦ Fin.castSucc (τ i))
  invFun := Fin.lastCases (Fin.last d) (fun i ↦ Fin.castSucc (τ.symm i))
  left_inv x := by induction x using Fin.lastCases <;> simp
  right_inv x := by induction x using Fin.lastCases <;> simp

@[simp] private lemma extPerm_last {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    extPerm τ (Fin.last d) = Fin.last d := by simp [extPerm]

@[simp] private lemma extPerm_castSucc {d : ℕ} (τ : Equiv.Perm (Fin d)) (i : Fin d) :
    extPerm τ (Fin.castSucc i) = Fin.castSucc (τ i) := by simp [extPerm]

private def decomposeLastSymm {d : ℕ} (q : Fin (d + 1) × Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d + 1)) :=
  Equiv.swap (Fin.last d) q.1 * extPerm q.2

private lemma decomposeLastSymm_bijective (d : ℕ) :
    Function.Bijective (decomposeLastSymm (d := d)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨p₁, τ₁⟩ ⟨p₂, τ₂⟩ h ↦ ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  have hp : p₁ = p₂ := by
    have hl := congrArg (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ (Fin.last d)) h
    simpa only [decomposeLastSymm, Equiv.Perm.coe_mul, Function.comp_apply, extPerm_last,
      Equiv.swap_apply_left] using hl
  subst hp
  have hext : extPerm τ₁ = extPerm τ₂ := mul_left_cancel h
  have hτ : τ₁ = τ₂ := Equiv.Perm.ext fun i ↦ Fin.castSucc_injective d (by
    simpa only [extPerm_castSucc] using
      congrArg (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ (Fin.castSucc i)) hext)
  subst hτ; rfl

/-- Tensor product `M ⊗ 1` appending an identity operator on an extra final spin-`1/2` wire. -/
def appendId {d₁ d₂ : ℕ} (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) :
    Matrix (Fin (d₁ + 1) → Fin 2) (Fin (d₂ + 1) → Fin 2) ℂ :=
  Matrix.of fun x y ↦
    M (Fin.init x) (Fin.init y) * (if x (Fin.last d₁) = y (Fin.last d₂) then 1 else 0)

/-- Definitional expansion of `appendId`. -/
theorem appendId_def {d₁ d₂ : ℕ} (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) :
    appendId M = Matrix.of fun x y ↦
      M (Fin.init x) (Fin.init y) * (if x (Fin.last d₁) = y (Fin.last d₂) then 1 else 0) := by rfl

@[simp, grind =] theorem appendId_apply {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ)
    (x : Fin (d₁ + 1) → Fin 2) (y : Fin (d₂ + 1) → Fin 2) : appendId M x y =
      M (Fin.init x) (Fin.init y) * (if x (Fin.last d₁) = y (Fin.last d₂) then 1 else 0) := by rfl

theorem appendId_snoc {d₁ d₂ : ℕ} (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ)
    (x : Fin d₁ → Fin 2) (y : Fin d₂ → Fin 2) (u v : Fin 2) :
    appendId M (Fin.snoc x u) (Fin.snoc y v) = M x y * (if u = v then 1 else 0) := by
  simp [appendId_apply]

@[simp] theorem appendId_zero {d₁ d₂ : ℕ} :
    appendId (0 : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) = 0 := by ext x y; simp

@[simp] theorem appendId_one {d : ℕ} :
    appendId (1 : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ) = 1 := by
  ext x y; simp only [appendId_apply, Matrix.one_apply]
  have hiff : (Fin.init x = Fin.init y ∧ x (Fin.last d) = y (Fin.last d)) ↔ x = y :=
    ⟨fun ⟨h1, h2⟩ ↦ by rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, h1, h2],
      fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  by_cases h1 : Fin.init x = Fin.init y <;> by_cases h2 : x (Fin.last d) = y (Fin.last d) <;>
    simp [← hiff, h1, h2]

theorem appendId_add {d₁ d₂ : ℕ} (M N : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) :
    appendId (M + N) = appendId M + appendId N := by
  ext x y; simp only [appendId_apply, Matrix.add_apply]; split_ifs <;> ring

theorem appendId_smul {d₁ d₂ : ℕ} (c : ℂ) (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) :
    appendId (c • M) = c • appendId M := by
  ext x y; simp only [appendId_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem appendId_sum {d₁ d₂ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) :
    appendId (∑ i ∈ s, f i) = ∑ i ∈ s, appendId (f i) := by
  ext x y; simp only [appendId_apply, Matrix.sum_apply]; split_ifs <;> simp

/-- Multiplicativity of `appendId` under matrix multiplication. -/
theorem appendId_mul {d₁ d₂ d₃ : ℕ} (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ)
    (N : Matrix (Fin d₂ → Fin 2) (Fin d₃ → Fin 2) ℂ) :
    appendId (M * N) = appendId M * appendId N := by
  ext x z; rw [appendId_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_succ_pi]
  simp only [appendId_apply, Fin.init_snoc, Fin.snoc_last]
  by_cases huv : x (Fin.last d₁) = z (Fin.last d₃)
  · simp [huv]
  · simp only [huv, ↓reduceIte, mul_zero]
    refine (Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_).symm
    by_cases hxu : x (Fin.last d₁) = u <;> simp_all

@[simp] theorem appendId_conjTranspose {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) : (appendId M)ᴴ = appendId Mᴴ := by
  ext x y; simp [Matrix.conjTranspose_apply, appendId_apply, apply_ite star, eq_comm]

theorem trace_appendId {d : ℕ} (M : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ) :
    (appendId M).trace = 2 * M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]; rw [sum_fin_succ_pi]; simp [Finset.mul_sum]

private lemma piKronecker_snoc {d : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin d → Fin 2) (u v : Fin 2) :
    Matrix.piKronecker (fun _ : Fin (d + 1) ↦ A) (Fin.snoc x u) (Fin.snoc y v) =
      Matrix.piKronecker (fun _ : Fin d ↦ A) x y * A u v := by
  simp only [Matrix.piKronecker_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma piKronecker_mul_appendId_of_equivariant {d₁ d₂ : ℕ}
    (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ)
    (hM : (Matrix.piKronecker fun _ : Fin d₁ ↦ A) * M =
      M * (Matrix.piKronecker fun _ : Fin d₂ ↦ A)) :
    (Matrix.piKronecker fun _ : Fin (d₁ + 1) ↦ A) * appendId M =
      appendId M * (Matrix.piKronecker fun _ : Fin (d₂ + 1) ↦ A) := by
  ext x z
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self z, Matrix.mul_apply, Matrix.mul_apply,
    sum_fin_succ_pi, sum_fin_succ_pi]
  simp only [piKronecker_snoc, appendId_snoc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hL : (∑ y, Matrix.piKronecker (fun _ : Fin d₁ ↦ A) (Fin.init x) y *
        A (x (Fin.last d₁)) (z (Fin.last d₂)) * M y (Fin.init z)) =
      ((Matrix.piKronecker fun _ : Fin d₁ ↦ A) * M) (Fin.init x) (Fin.init z) *
        A (x (Fin.last d₁)) (z (Fin.last d₂)) := by
    rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : (∑ y, M (Fin.init x) y * (Matrix.piKronecker (fun _ : Fin d₂ ↦ A) y (Fin.init z) *
        A (x (Fin.last d₁)) (z (Fin.last d₂)))) =
      (M * (Matrix.piKronecker fun _ : Fin d₂ ↦ A)) (Fin.init x) (Fin.init z) *
        A (x (Fin.last d₁)) (z (Fin.last d₂)) := by
    rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hR, hM]

private lemma trace_appendId_mul_piKronecker {d : ℕ}
    (M : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (appendId M * Matrix.piKronecker (fun _ : Fin (d + 1) ↦ A)).trace =
      (M * Matrix.piKronecker (fun _ : Fin d ↦ A)).trace * A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [sum_fin_succ_pi]
  have hinner (x : Fin d → Fin 2) (u : Fin 2) :
      (∑ z : Fin (d + 1) → Fin 2, appendId M (Fin.snoc x u) z *
        Matrix.piKronecker (fun _ : Fin (d + 1) ↦ A) z (Fin.snoc x u)) =
      (∑ y : Fin d → Fin 2, M x y * Matrix.piKronecker (fun _ : Fin d ↦ A) y x) * A u u := by
    rw [sum_fin_succ_pi]
    simp only [appendId_snoc, piKronecker_snoc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma appendId_wirePerm {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    appendId (wirePerm τ) = wirePerm (extPerm τ) := by
  ext x y
  have heq : (x ∘ ⇑(extPerm τ) = y) ↔
      (Fin.init x ∘ ⇑τ = Fin.init y ∧ x (Fin.last d) = y (Fin.last d)) := by
    constructor
    · intro h; refine ⟨funext fun i ↦ ?_, ?_⟩
      · simpa only [Function.comp_apply, extPerm_castSucc, Fin.init_def] using
          congr_fun h (Fin.castSucc i)
      · simpa only [Function.comp_apply, extPerm_last] using congr_fun h (Fin.last d)
    · rintro ⟨h1, h2⟩; funext k; induction k using Fin.lastCases with
      | last => simpa only [Function.comp_apply, extPerm_last] using h2
      | cast i =>
        simpa only [Function.comp_apply, extPerm_castSucc, Fin.init_def] using congr_fun h1 i
  simp only [appendId_apply, wirePerm_apply, heq]
  by_cases h1 : Fin.init x ∘ ⇑τ = Fin.init y <;> by_cases h2 : x (Fin.last d) = y (Fin.last d) <;>
    simp [h1, h2]

/-- Absorbing `appendId (symProj d)` on the right of `symProj (d + 1)`. -/
@[simp] theorem symProj_succ_mul_appendId_symProj (d : ℕ) :
    symProj (d + 1) * appendId (symProj d) = symProj (d + 1) := by
  rw [symProj_def d, appendId_smul, appendId_sum, Matrix.mul_smul, Matrix.mul_sum]
  simp_rw [appendId_wirePerm, symProj_mul_wirePerm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_smul]

/-- Absorbing `appendId (symProj d)` on the left of `symProj (d + 1)`. -/
@[simp] theorem appendId_symProj_mul_symProj_succ (d : ℕ) :
    appendId (symProj d) * symProj (d + 1) = symProj (d + 1) := by
  rw [symProj_def d, appendId_smul, appendId_sum, Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [appendId_wirePerm, wirePerm_mul_symProj]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_smul]

/-- Right partial trace of `symProj (d + 1)` over its final spin-`1/2` wire evaluates to
`((d + 2) / (d + 1)) • symProj d`. -/
theorem rightPartialTrace_symProj (d : ℕ) :
    Matrix.of (fun x y : Fin d → Fin 2 ↦
      ∑ u : Fin 2, symProj (d + 1) (Fin.snoc x u) (Fin.snoc y u)) =
      ((d + 2 : ℂ) / (d + 1)) • symProj d := by
  ext x y
  simp only [Matrix.of_apply, symProj_apply, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Equiv.ofBijective decomposeLastSymm (decomposeLastSymm_bijective d)),
    Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [Equiv.ofBijective_apply]
  have hlast (τ : Equiv.Perm (Fin d)) :
      (∑ u : Fin 2, wirePerm (decomposeLastSymm (Fin.last d, τ)) (Fin.snoc x u) (Fin.snoc y u)) =
        2 * wirePerm τ x y := by
    have he : decomposeLastSymm (Fin.last d, τ) = extPerm τ := by
      rw [decomposeLastSymm, Equiv.swap_self]; exact one_mul (extPerm τ)
    have hu (u : Fin 2) : wirePerm (extPerm τ) (Fin.snoc x u) (Fin.snoc y u) = wirePerm τ x y := by
      rw [← appendId_wirePerm, appendId_snoc]; simp
    rw [he]; simp_rw [hu]; simp
  have hcast (i : Fin d) (τ : Equiv.Perm (Fin d)) :
      (∑ u : Fin 2,
        wirePerm (decomposeLastSymm (Fin.castSucc i, τ)) (Fin.snoc x u) (Fin.snoc y u)) =
        wirePerm τ x y := by
    have hiff (u : Fin 2) :
        (Fin.snoc x u ∘ ⇑(decomposeLastSymm (Fin.castSucc i, τ)) = Fin.snoc y u) ↔
          (u = x i ∧ x ∘ ⇑τ = y) := by
      constructor
      · intro h
        have h1 : x i = u := by
          simpa only [decomposeLastSymm, Equiv.Perm.coe_mul, Function.comp_apply, extPerm_last,
            Equiv.swap_apply_left, Fin.snoc_castSucc, Fin.snoc_last] using
            congr_fun h (Fin.last d)
        refine ⟨h1.symm, funext fun j ↦ ?_⟩
        have hj := congr_fun h (Fin.castSucc j)
        simp only [decomposeLastSymm, Equiv.Perm.coe_mul, Function.comp_apply, extPerm_castSucc,
          Fin.snoc_castSucc] at hj ⊢
        by_cases hτ : τ j = i
        · rw [hτ, Equiv.swap_apply_right, Fin.snoc_last] at hj; rw [hτ, h1, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
            (fun hc ↦ hτ (Fin.castSucc_injective d hc)), Fin.snoc_castSucc] at hj
          exact hj
      · rintro ⟨rfl, hxy⟩; funext k
        induction k using Fin.lastCases with
        | last => simp [decomposeLastSymm, Function.comp_apply]
        | cast j =>
          have hxyj : x (τ j) = y j := congr_fun hxy j
          simp only [decomposeLastSymm, Equiv.Perm.coe_mul, Function.comp_apply, extPerm_castSucc,
            Fin.snoc_castSucc]
          by_cases hτ : τ j = i
          · rw [hτ, Equiv.swap_apply_right, Fin.snoc_last]; rwa [hτ] at hxyj
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
              (fun hc ↦ hτ (Fin.castSucc_injective d hc)), Fin.snoc_castSucc]
            exact hxyj
    have hsum : (∑ u : Fin 2,
          wirePerm (decomposeLastSymm (Fin.castSucc i, τ)) (Fin.snoc x u) (Fin.snoc y u)) =
        ∑ u : Fin 2, if u = x i then wirePerm τ x y else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by
        simp only [wirePerm_apply, hiff]
        by_cases hu : u = x i <;> by_cases hxy : x ∘ ⇑τ = y <;> simp [hu, hxy]
    rw [hsum]; simp
  simp_rw [hlast, hcast, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hfac : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp [hd1, hfac]

/-- The trace of `symProj d` equals the dimension `d + 1` of the spin-`(d / 2)` representation. -/
@[simp] theorem trace_symProj (d : ℕ) : (symProj d).trace = (d : ℂ) + 1 := by
  induction d with
  | zero => rw [symProj_zero, Matrix.trace_one, Fintype.card_pi]; simp
  | succ d ih =>
    have htr : (symProj (d + 1)).trace =
        (Matrix.of fun x y : Fin d → Fin 2 ↦
          ∑ u : Fin 2, symProj (d + 1) (Fin.snoc x u) (Fin.snoc y u)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      exact sum_fin_succ_pi fun z ↦ symProj (d + 1) z z
    rw [htr, rightPartialTrace_symProj, Matrix.trace_smul, ih, smul_eq_mul]
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    push_cast; field_simp [hd1]; ring

/-- Levi-Civita binor contraction coupling spin `(d + 1) / 2` and spin `1 / 2` down to `d / 2`. -/
def contractStep (d : ℕ) : Matrix (Fin d → Fin 2) (Fin (d + 2) → Fin 2) ℂ :=
  Matrix.of fun y z ↦
    ∑ u : Fin 2, symProj (d + 1) (Fin.snoc y u) (Fin.init z) * leviCivita u (z (Fin.last (d + 1)))

/-- Definitional expansion of `contractStep`. -/
theorem contractStep_def (d : ℕ) :
    contractStep d = Matrix.of fun y z ↦
      ∑ u : Fin 2,
        symProj (d + 1) (Fin.snoc y u) (Fin.init z) * leviCivita u (z (Fin.last (d + 1))) := by rfl

@[simp, grind =]
theorem contractStep_apply (d : ℕ) (y : Fin d → Fin 2) (z : Fin (d + 2) → Fin 2) :
    contractStep d y z =
      ∑ u : Fin 2,
        symProj (d + 1) (Fin.snoc y u) (Fin.init z) * leviCivita u (z (Fin.last (d + 1))) := by rfl

private def rawContract (d : ℕ) : Matrix (Fin d → Fin 2) (Fin (d + 2) → Fin 2) ℂ :=
  Matrix.of fun y z ↦
    (if y = Fin.init (Fin.init z) then 1 else 0) *
      leviCivita (z (Fin.castSucc (Fin.last d))) (z (Fin.last (d + 1)))

private lemma rawContract_mul_appendId_symProj (d : ℕ) :
    rawContract d * appendId (symProj (d + 1)) = contractStep d := by
  ext y z; rw [Matrix.mul_apply, sum_fin_succ_pi]; simp_rw [sum_fin_succ_pi (d := d)]
  have hterm (y' : Fin d → Fin 2) (u v : Fin 2) :
      rawContract d y (Fin.snoc (Fin.snoc y' u) v) *
        appendId (symProj (d + 1)) (Fin.snoc (Fin.snoc y' u) v) z =
      if y = y' then
        (if v = z (Fin.last (d + 1)) then
          symProj (d + 1) (Fin.snoc y' u) (Fin.init z) * leviCivita u v
        else 0)
      else 0 := by
    have hlast : Fin.snoc (α := fun _ ↦ Fin 2)
        (Fin.snoc (α := fun _ ↦ Fin 2) y' u) v (Fin.castSucc (Fin.last d)) = u := by
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [rawContract, Matrix.of_apply, Fin.init_snoc, hlast, Fin.snoc_last, appendId_apply]
    by_cases hy : y = y' <;> by_cases hv : v = z (Fin.last (d + 1)) <;> simp [hy, hv, mul_comm]
  simp_rw [hterm]; simp [contractStep_apply]

/-- Left-invariance of `contractStep d` under the output symmetrizer `symProj d`. -/
@[simp] theorem symProj_mul_contractStep (d : ℕ) : symProj d * contractStep d = contractStep d := by
  ext y z; simp only [Matrix.mul_apply, contractStep_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have habs : ∑ y' : Fin d → Fin 2, symProj d y y' * symProj (d + 1) (Fin.snoc y' u) (Fin.init z) =
      symProj (d + 1) (Fin.snoc y u) (Fin.init z) := by
    have hmat := congr_fun₂ (appendId_symProj_mul_symProj_succ d) (Fin.snoc y u) (Fin.init z)
    rw [Matrix.mul_apply, sum_fin_succ_pi] at hmat; simpa [appendId_snoc, ite_mul] using hmat
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, habs]

/-- Right-invariance of `contractStep d` under `appendId (symProj (d + 1))`. -/
@[simp] theorem contractStep_mul_appendId_symProj (d : ℕ) :
    contractStep d * appendId (symProj (d + 1)) = contractStep d := by
  rw [← rawContract_mul_appendId_symProj, Matrix.mul_assoc, ← appendId_mul, symProj_mul_self]

/-- `SU(2)`-equivariance of `contractStep d`. -/
theorem contractStep_su2_equivariant (d : ℕ) (g : SU2) :
    (Matrix.piKronecker fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * contractStep d =
      contractStep d *
        (Matrix.piKronecker fun _ : Fin (d + 2) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  set G : Matrix (Fin 2) (Fin 2) ℂ := ↑g
  ext y z; rw [← Fin.snoc_init_self z]
  set z₀ := Fin.init z; set zv := z (Fin.last (d + 1))
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_succ_pi]
  have hR : (∑ w : Fin (d + 1) → Fin 2, ∑ v : Fin 2,
        contractStep d y (Fin.snoc w v) *
          Matrix.piKronecker (fun _ : Fin (d + 2) ↦ G) (Fin.snoc w v) (Fin.snoc z₀ zv)) =
      ∑ u : Fin 2,
        ((symProj (d + 1) * Matrix.piKronecker (fun _ : Fin (d + 1) ↦ G)) (Fin.snoc y u) z₀) *
          ((leviCivita * G) u zv) := by
    simp only [contractStep_apply, Fin.init_snoc, Fin.snoc_last, piKronecker_snoc, Matrix.mul_apply]
    calc (∑ w, ∑ v, (∑ u, symProj (d + 1) (Fin.snoc y u) w * leviCivita u v) *
            (Matrix.piKronecker (fun _ : Fin (d + 1) ↦ G) w z₀ * G v zv))
        = ∑ w, ∑ u, ∑ v, (symProj (d + 1) (Fin.snoc y u) w *
            Matrix.piKronecker (fun _ : Fin (d + 1) ↦ G) w z₀) * (leviCivita u v * G v zv) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ u, ∑ w, (symProj (d + 1) (Fin.snoc y u) w *
            Matrix.piKronecker (fun _ : Fin (d + 1) ↦ G) w z₀) *
            (∑ v, leviCivita u v * G v zv) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hR]; simp_rw [(symProj_commute_piKronecker (d + 1) G).eq]
  have hexp (u : Fin 2) :
      (Matrix.piKronecker (fun _ : Fin (d + 1) ↦ G) * symProj (d + 1)) (Fin.snoc y u) z₀ =
        ∑ y' : Fin d → Fin 2, ∑ u' : Fin 2,
          Matrix.piKronecker (fun _ : Fin d ↦ G) y y' * G u u' *
            symProj (d + 1) (Fin.snoc y' u') z₀ := by
    rw [Matrix.mul_apply, sum_fin_succ_pi]; simp only [piKronecker_snoc]
  simp_rw [hexp, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [contractStep_apply, Fin.init_snoc, Fin.snoc_last, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  have hlevi : ∑ u : Fin 2, G u u' * (leviCivita * G) u zv = leviCivita u' zv := by
    have hsu2 := su2_transpose_mul_leviCivita_mul g
    rw [Matrix.mul_assoc] at hsu2
    simpa only [G, Matrix.mul_apply, Matrix.transpose_apply] using congr_fun₂ hsu2 u' zv
  symm
  calc (∑ x : Fin 2, Matrix.piKronecker (fun _ : Fin d ↦ G) y y' * G x u' *
          symProj (d + 1) (Fin.snoc y' u') z₀ * (leviCivita * G) x zv)
      = Matrix.piKronecker (fun _ : Fin d ↦ G) y y' * symProj (d + 1) (Fin.snoc y' u') z₀ *
          ∑ x : Fin 2, G x u' * (leviCivita * G) x zv := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [hlevi]; ring

/-- Loop contraction identity for `contractStep d * (contractStep d)ᴴ`. -/
theorem contractStep_mul_conjTranspose (d : ℕ) :
    contractStep d * (contractStep d)ᴴ = ((d + 2 : ℂ) / (d + 1)) • symProj d := by
  ext x y; rw [Matrix.mul_apply, sum_fin_succ_pi]
  have hinner (w : Fin (d + 1) → Fin 2) :
      (∑ v : Fin 2, contractStep d x (Fin.snoc w v) * (contractStep d)ᴴ (Fin.snoc w v) y) =
        ∑ u : Fin 2, symProj (d + 1) (Fin.snoc x u) w * (symProj (d + 1))ᴴ w (Fin.snoc y u) := by
    simp only [Matrix.conjTranspose_apply, contractStep_apply, Fin.init_snoc, Fin.snoc_last,
      star_sum, star_mul']
    calc (∑ v, (∑ u₁, symProj (d + 1) (Fin.snoc x u₁) w * leviCivita u₁ v) *
            ∑ u₂, star (symProj (d + 1) (Fin.snoc y u₂) w) * star (leviCivita u₂ v))
        = ∑ u₁, ∑ u₂, (symProj (d + 1) (Fin.snoc x u₁) w *
            star (symProj (d + 1) (Fin.snoc y u₂) w)) * (leviCivita * leviCivitaᴴ) u₁ u₂ := by
          simp_rw [Finset.sum_mul]
          simp only [Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by simp [Matrix.one_apply]
  simp_rw [hinner, symProj_conjTranspose]; rw [Finset.sum_comm]
  have hproj (u : Fin 2) :
      (∑ w, symProj (d + 1) (Fin.snoc x u) w * symProj (d + 1) w (Fin.snoc y u)) =
        symProj (d + 1) (Fin.snoc x u) (Fin.snoc y u) := by
    simpa [Matrix.mul_apply] using
      congr_fun₂ (symProj_mul_self (d + 1)) (Fin.snoc x u) (Fin.snoc y u)
  simp_rw [hproj]; exact congr_fun₂ (rightPartialTrace_symProj d) x y

/-- Normalized downward coupling operator with `stepDownNorm d * (stepDownNorm d)ᴴ = symProj d`. -/
def stepDownNorm (d : ℕ) : Matrix (Fin d → Fin 2) (Fin (d + 2) → Fin 2) ℂ :=
  ((Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2)) : ℝ) : ℂ) • contractStep d

/-- Definitional expansion of `stepDownNorm`. -/
theorem stepDownNorm_def (d : ℕ) : stepDownNorm d =
    ((Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2)) : ℝ) : ℂ) • contractStep d := by rfl

@[simp, grind =] theorem stepDownNorm_apply (d : ℕ) (y : Fin d → Fin 2) (z : Fin (d + 2) → Fin 2) :
    stepDownNorm d y z =
      ((Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2)) : ℝ) : ℂ) * contractStep d y z := by rfl

/-- Normalized downward loop identity `stepDownNorm d * (stepDownNorm d)ᴴ = symProj d`. -/
@[simp] theorem stepDownNorm_mul_conjTranspose (d : ℕ) :
    stepDownNorm d * (stepDownNorm d)ᴴ = symProj d := by
  rw [stepDownNorm_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    contractStep_mul_conjTranspose, smul_smul, smul_smul]
  have hreal : Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2)) *
      Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (((d : ℝ) + 2) / ((d : ℝ) + 1)) = 1 := by
    rw [Real.mul_self_sqrt (by positivity)]
    have : (d : ℝ) + 1 ≠ 0 := by positivity
    have : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  have hc : (((Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2)) : ℝ) : ℂ)) *
      star (((Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2)) : ℝ) : ℂ)) *
        (((d : ℂ) + 2) / ((d : ℂ) + 1)) = 1 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add] using
      congrArg Complex.ofReal hreal
  rw [hc, one_smul]

/-- Orthogonality between `contractStep d` and the symmetric spin-`(d + 2) / 2` projector. -/
@[simp] theorem contractStep_mul_symProj_succ_succ (d : ℕ) :
    contractStep d * symProj (d + 2) = 0 := by
  rw [← rawContract_mul_appendId_symProj, Matrix.mul_assoc, appendId_symProj_mul_symProj_succ]
  set τ : Equiv.Perm (Fin (d + 2)) := Equiv.swap (Fin.castSucc (Fin.last d)) (Fin.last (d + 1))
  have hraw : rawContract d * wirePerm τ = -rawContract d := by
    ext y z
    have hτinv (w : Fin (d + 2) → Fin 2) : (w ∘ ⇑τ = z) ↔ w = z ∘ ⇑τ := by
      constructor <;> intro h <;> funext k <;>
        simpa only [τ, Function.comp_apply, Equiv.swap_apply_self] using congr_fun h (τ k)
    rw [Matrix.mul_apply]; simp only [wirePerm_apply, hτinv, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.neg_apply, rawContract,
      Matrix.of_apply]
    have hinit : Fin.init (Fin.init (z ∘ ⇑τ)) = Fin.init (Fin.init z) := by
      funext i; simp only [Fin.init, Function.comp_apply, τ]
      rw [Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ Fin.castSucc_ne_last i (Fin.castSucc_injective (d + 1) h))
        (Fin.castSucc_ne_last _)]
    have hanti : leviCivita (z (Fin.last (d + 1))) (z (Fin.castSucc (Fin.last d))) =
        -leviCivita (z (Fin.castSucc (Fin.last d))) (z (Fin.last (d + 1))) := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congr_fun₂ leviCivita_transpose (z (Fin.castSucc (Fin.last d))) (z (Fin.last (d + 1)))
    simp only [τ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hinit ⊢
    rw [hinit, hanti, mul_neg]
  have heq : rawContract d * symProj (d + 2) = -(rawContract d * symProj (d + 2)) := by
    calc rawContract d * symProj (d + 2)
        = (rawContract d * wirePerm τ) * symProj (d + 2) := by
          rw [Matrix.mul_assoc, wirePerm_mul_symProj]
      _ = -(rawContract d * symProj (d + 2)) := by rw [hraw, Matrix.neg_mul]
  ext y z; have hyz := congr_fun₂ heq y z
  simp only [Matrix.neg_apply, Matrix.zero_apply] at hyz ⊢
  linear_combination (1 / 2 : ℂ) * hyz

/-- Orthogonality `symProj (d + 2) * (contractStep d)ᴴ = 0`. -/
@[simp] theorem symProj_succ_succ_mul_contractStep_conjTranspose (d : ℕ) :
    symProj (d + 2) * (contractStep d)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (contractStep_mul_symProj_succ_succ d)
  rwa [Matrix.conjTranspose_mul, symProj_conjTranspose, Matrix.conjTranspose_zero] at h

/-- Clebsch–Gordan projector resolution decomposing `(symProj (d + 1)) ⊗ 1` into its spin
`(d + 2) / 2` and spin `d / 2` orthogonal summands. -/
theorem appendId_symProj_eq_add (d : ℕ) :
    appendId (symProj (d + 1)) =
      symProj (d + 2) + ((d + 1 : ℂ) / (d + 2)) • ((contractStep d)ᴴ * contractStep d) := by
  set P₁ := appendId (symProj (d + 1)) with hP₁_def
  set P₂ := symProj (d + 2) with hP₂_def
  set c : ℂ := ((d : ℂ) + 1) / ((d : ℂ) + 2) with hc_def
  set P₃ := c • ((contractStep d)ᴴ * contractStep d) with hP₃_def
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
  have hP₁ : P₁ * P₁ = P₁ := by rw [hP₁_def, ← appendId_mul, symProj_mul_self]
  have hP₂ : P₂ * P₂ = P₂ := symProj_mul_self (d + 2)
  have hP₃ : P₃ * P₃ = P₃ := by
    rw [hP₃_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmid : ((contractStep d)ᴴ * contractStep d) * ((contractStep d)ᴴ * contractStep d) =
        (((d : ℂ) + 2) / ((d : ℂ) + 1)) • ((contractStep d)ᴴ * contractStep d) := by
      calc ((contractStep d)ᴴ * contractStep d) * ((contractStep d)ᴴ * contractStep d)
          = (contractStep d)ᴴ * (contractStep d * (contractStep d)ᴴ) * contractStep d := by
            simp only [Matrix.mul_assoc]
        _ = (((d : ℂ) + 2) / ((d : ℂ) + 1)) •
              ((contractStep d)ᴴ * (symProj d * contractStep d)) := by
            rw [contractStep_mul_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = _ := by rw [symProj_mul_contractStep]
    rw [hmid, smul_smul]; congr 1; rw [hc_def]; field_simp [hd1, hd2]
  have h13 : P₁ * P₃ = P₃ := by
    have hadj : P₁ * (contractStep d)ᴴ = (contractStep d)ᴴ := by
      have hh := congrArg Matrix.conjTranspose (contractStep_mul_appendId_symProj d)
      rwa [Matrix.conjTranspose_mul, appendId_conjTranspose, symProj_conjTranspose, ← hP₁_def]
        at hh
    rw [hP₃_def, Matrix.mul_smul, ← Matrix.mul_assoc, hadj]
  have h31 : P₃ * P₁ = P₃ := by
    rw [hP₃_def, hP₁_def, Matrix.smul_mul, Matrix.mul_assoc, contractStep_mul_appendId_symProj]
  have h23 : P₂ * P₃ = 0 := by
    rw [hP₂_def, hP₃_def, Matrix.mul_smul, ← Matrix.mul_assoc,
      symProj_succ_succ_mul_contractStep_conjTranspose, Matrix.zero_mul, smul_zero]
  have h32 : P₃ * P₂ = 0 := by
    rw [hP₂_def, hP₃_def, Matrix.smul_mul, Matrix.mul_assoc, contractStep_mul_symProj_succ_succ,
      Matrix.mul_zero, smul_zero]
  have h12 : P₁ * P₂ = P₂ := appendId_symProj_mul_symProj_succ (d + 1)
  have h21 : P₂ * P₁ = P₂ := symProj_succ_mul_appendId_symProj (d + 1)
  set Q := P₁ - P₂ - P₃ with hQ_def
  have hQ_idem : IsIdempotentElem Q := by
    change Q * Q = Q; rw [hQ_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hP₁, hP₂, hP₃, h12, h21, h13, h31, h23, h32,
      sub_zero]; abel
  have hQ_tr : Q.trace = 0 := by
    have htr3 : P₃.trace = (d : ℂ) + 1 := by
      rw [hP₃_def, hc_def, Matrix.trace_smul, Matrix.trace_mul_comm, contractStep_mul_conjTranspose,
        Matrix.trace_smul, trace_symProj, smul_eq_mul, smul_eq_mul]; field_simp [hd1, hd2]
    rw [hQ_def, Matrix.trace_sub, Matrix.trace_sub, hP₁_def, hP₂_def, trace_appendId,
      trace_symProj, trace_symProj, htr3]; push_cast; ring
  have hQ0 : Q = 0 := Matrix.IsIdempotentElem.eq_zero_of_trace_eq_zero hQ_idem hQ_tr
  have hsub : P₁ - (P₂ + P₃) = 0 := by rw [← sub_sub, ← hQ_def]; exact hQ0
  simpa only [hP₁_def, hP₂_def, hP₃_def, hc_def] using sub_eq_zero.mp hsub

end BinorContraction

/-! ### 3. Irreducibility of the symmetrized representation and matrix Schur lemma -/

section IrreducibilityAndSchur

/-- The trace of `symProj d * g^{⊗ d}` equals the `SU(2)` character `(symPower d).character g`. -/
theorem trace_symProj_mul_piKronecker (d : ℕ) (g : SU2) :
    (symProj d * Matrix.piKronecker (fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))).trace =
      (symPower d).character g := by
  induction d using Nat.twoStepInduction with
  | zero =>
    rw [symProj_zero, Matrix.one_mul, character_symPower_zero]
    simp [Matrix.trace, Matrix.piKronecker_apply]
  | one =>
    rw [symProj_one, Matrix.one_mul, character_symPower_one_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.piKronecker_apply, Fin.prod_univ_one]
    exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2))
      fun u ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) u u
  | more d ih0 ih1 =>
    set G : Matrix (Fin 2) (Fin 2) ℂ := ↑g
    have hres := congrArg (fun M ↦ (M * Matrix.piKronecker (fun _ : Fin (d + 2) ↦ G)).trace)
      (appendId_symProj_eq_add d)
    rw [trace_appendId_mul_piKronecker, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul] at hres
    have hdown : ((contractStep d)ᴴ * contractStep d *
          Matrix.piKronecker (fun _ : Fin (d + 2) ↦ G)).trace =
        (((d : ℂ) + 2) / ((d : ℂ) + 1)) * (symPower d).character g := by
      rw [Matrix.mul_assoc, ← contractStep_su2_equivariant d g, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm ((contractStep d)ᴴ * _), ← Matrix.mul_assoc,
        contractStep_mul_conjTranspose, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ih0]
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
    rw [ih1, hdown, show (((d : ℂ) + 1) / ((d : ℂ) + 2)) *
      ((((d : ℂ) + 2) / ((d : ℂ) + 1)) * (symPower d).character g) =
      (symPower d).character g by field_simp [hd1, hd2]] at hres
    linear_combination -hres + trace_mul_character_symPower d g

/-- `SU(2)`-invariant symmetric subrepresentation `range (symProj d).toEuclideanLin` inside the
`d`-qubit tensor-product representation. -/
def symSubrep (d : ℕ) :
    Subrepresentation (tensorAction (fun _ : Fin d ↦ stdSpinHalf)).toRepresentation where
  toSubmodule := LinearMap.range (symProj d).toEuclideanLin
  apply_mem_toSubmodule := by
    rintro g _ ⟨w, rfl⟩
    change tensorAction (fun _ : Fin d ↦ stdSpinHalf) g ((symProj d).toEuclideanLin w) ∈
      LinearMap.range (symProj d).toEuclideanLin
    rw [tensorAction_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      show (fun _ : Fin d ↦ siteMatrix stdSpinHalf g) =
        fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) from
        funext fun _ ↦ siteMatrix_stdSpinHalf g,
      (symProj_commute_piKronecker d (g : Matrix (Fin 2) (Fin 2) ℂ)).symm.eq,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    exact ⟨_, rfl⟩

/-- Definitional expansion of `(symSubrep d).toSubmodule`. -/
theorem symSubrep_toSubmodule (d : ℕ) :
    (symSubrep d).toSubmodule = LinearMap.range (symProj d).toEuclideanLin := by rfl

@[simp] theorem mem_symSubrep_iff {d : ℕ} (v : EuclideanSpace ℂ (Fin d → Fin 2)) :
    v ∈ symSubrep d ↔ v ∈ LinearMap.range (symProj d).toEuclideanLin := Iff.rfl

/-- Invariance of `(symSubrep d).toSubmodule` under `tensorAction`. -/
theorem symSubrep_mem_apply (d : ℕ) (g : SU2)
    (v : EuclideanSpace ℂ (Fin d → Fin 2)) (hv : v ∈ (symSubrep d).toSubmodule) :
    tensorAction (fun _ : Fin d ↦ stdSpinHalf) g v ∈ (symSubrep d).toSubmodule :=
  (symSubrep d).apply_mem_toSubmodule g hv

/-- Restricted continuous `SU(2)` representation on `(symSubrep d).toSubmodule`. -/
def symContRep (d : ℕ) : ContRepresentation ℂ SU2 (symSubrep d).toSubmodule :=
  ContRepresentation.subrepresentation (tensorAction (fun _ : Fin d ↦ stdSpinHalf))
    (symSubrep d).toSubmodule (symSubrep_mem_apply d)

/-- Definitional expansion of `symContRep`. -/
theorem symContRep_def (d : ℕ) :
    symContRep d = ContRepresentation.subrepresentation
      (tensorAction (fun _ : Fin d ↦ stdSpinHalf))
      (symSubrep d).toSubmodule (symSubrep_mem_apply d) := by rfl

@[simp] private lemma coe_symContRep_apply (d : ℕ) (g : SU2) (v : (symSubrep d).toSubmodule) :
    ((symContRep d g v : (symSubrep d).toSubmodule) : EuclideanSpace ℂ (Fin d → Fin 2)) =
      tensorAction (fun _ : Fin d ↦ stdSpinHalf) g v.1 := by
  rw [symContRep_def, ContRepresentation.coe_subrepresentation_apply]

/-- Continuity of `symContRep d`. -/
theorem continuous_symContRep (d : ℕ) : Continuous (symContRep d) :=
  ContRepresentation.continuous_subrepresentation
    (continuous_tensorAction fun _ ↦ continuous_stdSpinHalf)

/-- The character of `symContRep d` coincides with `symPowerCharacter d`. -/
theorem character_symContRep (d : ℕ) :
    ContRepresentation.character (symContRep d) (continuous_symContRep d) =
      symPowerCharacter d := by
  ext g; rw [symPowerCharacter_apply, ContRepresentation.coe_character]
  let G : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ :=
    Matrix.piKronecker fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)
  let c : Module.End ℂ (EuclideanSpace ℂ (Fin d → Fin 2)) := (symProj d).toEuclideanLin
  let f : Module.End ℂ (EuclideanSpace ℂ (Fin d → Fin 2)) := G.toEuclideanLin
  have hc : c * c = (1 : ℂ) • c := by
    change c ∘ₗ c = (1 : ℂ) • c; rw [one_smul, ← Matrix.toLpLin_mul_same, symProj_mul_self]
  have hcf : Commute c f := by
    change c ∘ₗ f = f ∘ₗ c
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
      (symProj_commute_piKronecker d (g : Matrix (Fin 2) (Fin 2) ℂ)).eq]
  have hsite : (fun _ : Fin d ↦ siteMatrix stdSpinHalf g) =
      fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) := funext fun _ ↦ siteMatrix_stdSpinHalf g
  have hinv : ∀ x ∈ LinearMap.range c, f x ∈ LinearMap.range c := fun x hx ↦ by
    have hg := symSubrep_mem_apply d g x hx; rw [tensorAction_apply, hsite] at hg; exact hg
  have hres_eq : ContRepresentation.toRepresentation ℂ SU2 (symSubrep d).toSubmodule
      (symContRep d) g = f.restrict hinv := by
    refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    change ((symContRep d g ⟨x, hx⟩ : (symSubrep d).toSubmodule) :
      EuclideanSpace ℂ (Fin d → Fin 2)) = f x
    rw [coe_symContRep_apply, tensorAction_apply, hsite]
  have htr_proj := TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range hc hcf hinv
  rw [one_mul] at htr_proj
  have hcf_mul : c * f = (symProj d * G).toEuclideanLin := by
    change c ∘ₗ f = _; rw [← Matrix.toLpLin_mul_same]
  change LinearMap.trace ℂ (symSubrep d).toSubmodule
    (ContRepresentation.toRepresentation ℂ SU2 (symSubrep d).toSubmodule (symContRep d) g) = _
  rw [hres_eq]
  change LinearMap.trace ℂ (LinearMap.range c) (f.restrict hinv) = _
  rw [← htr_proj, hcf_mul, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin d → Fin 2) ℂ).toBasis,
    LinearMap.toMatrix_toLin]
  exact trace_symProj_mul_piKronecker d g

/-- `symSubrep d` is isomorphic as an `SU(2)` representation to `TauCeti.SU2.symPower d`. -/
theorem nonempty_equiv_symSubrep_symPower (d : ℕ) :
    Nonempty ((symSubrep d).toRepresentation.Equiv (symPower d)) := by
  obtain ⟨φ⟩ := nonempty_equiv_su2IrrepModel d
  obtain ⟨ψ⟩ := (nonempty_equiv_iff_character_eq (symContRep d) (continuous_symContRep d)
    (su2IrrepModel d).rep (su2IrrepModel d).continuous_rep).mpr fun g ↦ by
      rw [character_symContRep, character_su2IrrepModel]
  rw [symContRep_def, (symSubrep d).toRepresentation_subrepresentation_toSubmodule] at ψ
  exact ⟨ψ.trans φ.symm⟩

/-- `symSubrep d` is an irreducible representation of `SU(2)`. -/
theorem isIrreducible_symSubrep (d : ℕ) :
    Representation.IsIrreducible (symSubrep d).toRepresentation := by
  obtain ⟨e⟩ := nonempty_equiv_symSubrep_symPower d
  exact Representation.isIrreducible_of_linearEquiv e.symm.toLinearEquiv
    (fun g v ↦ by simpa using
      Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g v)
    (isIrreducible_symPower d)

private lemma isIrreducible_symContRep (d : ℕ) :
    Representation.IsIrreducible (symContRep d).toRepresentation := by
  rw [symContRep_def, (symSubrep d).toRepresentation_subrepresentation_toSubmodule]
  exact isIrreducible_symSubrep d

private def symIntertwinerOfMatrix {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ) (hL : symProj d₁ * M = M)
    (heq : ∀ g : SU2,
      (Matrix.piKronecker fun _ : Fin d₁ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * M =
        M * (Matrix.piKronecker fun _ : Fin d₂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))) :
    ContIntertwiningMap (symContRep d₂) (symContRep d₁) where
  toContinuousLinearMap := LinearMap.toContinuousLinearMap
    ((M.toEuclideanLin.comp (symSubrep d₂).toSubmodule.subtype).codRestrict
      (symSubrep d₁).toSubmodule fun x ↦ by
        change M.toEuclideanLin x.1 ∈ LinearMap.range (symProj d₁).toEuclideanLin
        rw [← hL, Matrix.toLpLin_mul_same]; exact ⟨M.toEuclideanLin x.1, rfl⟩)
  isIntertwining' g := by
    refine ContinuousLinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    have hs₁ : (fun _ : Fin d₁ ↦ siteMatrix stdSpinHalf g) =
        fun _ : Fin d₁ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) := funext fun _ ↦ siteMatrix_stdSpinHalf g
    have hs₂ : (fun _ : Fin d₂ ↦ siteMatrix stdSpinHalf g) =
        fun _ : Fin d₂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) := funext fun _ ↦ siteMatrix_stdSpinHalf g
    change M.toEuclideanLin ((symContRep d₂ g ⟨x, hx⟩ : (symSubrep d₂).toSubmodule) :
        EuclideanSpace ℂ (Fin d₂ → Fin 2)) =
      ((symContRep d₁ g _ : (symSubrep d₁).toSubmodule) : EuclideanSpace ℂ (Fin d₁ → Fin 2))
    rw [coe_symContRep_apply, coe_symContRep_apply, tensorAction_apply, tensorAction_apply,
      hs₁, hs₂]
    change M.toEuclideanLin
        ((Matrix.piKronecker fun _ : Fin d₂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin x) =
      (Matrix.piKronecker fun _ : Fin d₁ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin
        (M.toEuclideanLin x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, (heq g).symm]

/-- Matrix Schur vanishing: any `SU(2)`-equivariant matrix between distinct symmetrized spaces
(`d₁ ≠ d₂`) vanishes. -/
theorem eq_zero_of_equivariant_symProj_ne {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂)
    (M : Matrix (Fin d₁ → Fin 2) (Fin d₂ → Fin 2) ℂ)
    (hL : symProj d₁ * M = M) (hR : M * symProj d₂ = M)
    (heq : ∀ g : SU2,
      (Matrix.piKronecker fun _ : Fin d₁ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * M =
        M * (Matrix.piKronecker fun _ : Fin d₂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))) :
    M = 0 := by
  have hemp : IsEmpty (ContRepresentation.Equiv (symContRep d₂) (symContRep d₁)) := by
    rw [← not_nonempty_iff, ContRepresentation.nonempty_equiv_iff, symContRep_def, symContRep_def,
      (symSubrep d₂).toRepresentation_subrepresentation_toSubmodule,
      (symSubrep d₁).toRepresentation_subrepresentation_toSubmodule]
    rintro ⟨e⟩; obtain ⟨e₁⟩ := nonempty_equiv_symSubrep_symPower d₁
    obtain ⟨e₂⟩ := nonempty_equiv_symSubrep_symPower d₂
    exact hne ((@nonempty_equiv_symPower_iff d₁ d₂).mp ⟨e₁.symm.trans (e.symm.trans e₂)⟩)
  set f := symIntertwinerOfMatrix M hL heq
  have hf0 : f = 0 := ContRepresentation.eq_zero_of_isEmpty_equiv
    (isIrreducible_symContRep d₂) (isIrreducible_symContRep d₁) hemp f
  apply Matrix.toEuclideanLin.injective; rw [map_zero]; refine LinearMap.ext fun w ↦ ?_
  let pw : (symSubrep d₂).toSubmodule := ⟨(symProj d₂).toEuclideanLin w, ⟨w, rfl⟩⟩
  have hval : ((f pw : (symSubrep d₁).toSubmodule) : EuclideanSpace ℂ (Fin d₁ → Fin 2)) =
      M.toEuclideanLin w := by
    change M.toEuclideanLin ((symProj d₂).toEuclideanLin w) = M.toEuclideanLin w
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hR]
  exact hval.symm.trans (by rw [hf0]; rfl)

/-- Matrix Schur scalar lemma: any `SU(2)`-equivariant endomorphism supported on `symProj d` is a
scalar multiple of `symProj d`. -/
theorem exists_eq_smul_symProj_of_equivariant {d : ℕ}
    (M : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ)
    (hL : symProj d * M = M) (hR : M * symProj d = M)
    (heq : ∀ g : SU2,
      (Matrix.piKronecker fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * M =
        M * (Matrix.piKronecker fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))) :
    ∃ μ : ℂ, M = μ • symProj d := by
  set f := symIntertwinerOfMatrix M hL heq
  obtain ⟨μ, hμ⟩ := ContRepresentation.exists_eq_smul_one_of_isIrreducible
    (symContRep d) (isIrreducible_symContRep d) f
  refine ⟨μ, Matrix.toEuclideanLin.injective (LinearMap.ext fun w ↦ ?_)⟩
  let pw : (symSubrep d).toSubmodule := ⟨(symProj d).toEuclideanLin w, ⟨w, rfl⟩⟩
  have hval : ((f pw : (symSubrep d).toSubmodule) : EuclideanSpace ℂ (Fin d → Fin 2)) =
      M.toEuclideanLin w := by
    change M.toEuclideanLin ((symProj d).toEuclideanLin w) = M.toEuclideanLin w
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hR]
  exact hval.symm.trans (by rw [hμ, map_smul]; rfl)

end IrreducibilityAndSchur

/-! ### 4. Spin coupling paths, step maps, theta networks, and resolution of the identity -/

section SpinPathsAndTheta

/-- Inductive spin-coupling paths on `m + 1` spin-`1/2` wires starting at `2 j_1 = 1` and ending
at `2 j_{m + 1} = d`. -/
inductive SpinPath : ℕ → ℕ → Type
  /-- Base path on a single spin-`1/2` wire (`2 j_1 = 1`). -/
  | base : SpinPath 0 1
  /-- Upward Clebsch–Gordan step incrementing `2 j` from `d` to `d + 1`. -/
  | up {m d : ℕ} (p : SpinPath m d) : SpinPath (m + 1) (d + 1)
  /-- Downward Clebsch–Gordan step decrementing `2 j` from `d + 1` to `d`. -/
  | down {m d : ℕ} (p : SpinPath m (d + 1)) : SpinPath (m + 1) d

/-- Sigma bundle of all spin-coupling paths on `m + 1` qubits paired with their final spin `d`. -/
abbrev PackedSpinPath (m : ℕ) : Type := Σ d : ℕ, SpinPath m d

/-- Sequence of intermediate doubled spins `2 j_1, …, 2 j_{m + 1}` along a `SpinPath m d`. -/
def spinSeq {m d : ℕ} : SpinPath m d → Fin (m + 1) → ℕ
  | .base => fun _ ↦ 1
  | .up (d := d') p => Fin.snoc (spinSeq p) (d' + 1)
  | .down (d := d') p => Fin.snoc (spinSeq p) d'

theorem spinSeq_base : spinSeq SpinPath.base = fun _ ↦ 1 := by rfl
@[simp] theorem spinSeq_up {m d : ℕ} (p : SpinPath m d) :
    spinSeq (SpinPath.up p) = Fin.snoc (spinSeq p) (d + 1) := by rfl
@[simp] theorem spinSeq_down {m d : ℕ} (p : SpinPath m (d + 1)) :
    spinSeq (SpinPath.down p) = Fin.snoc (spinSeq p) d := by rfl

@[simp] theorem spinSeq_zero {m d : ℕ} (p : SpinPath m d) : spinSeq p 0 = 1 := by
  induction p with
  | base => rfl
  | @up m' _ _ ih =>
    rw [spinSeq_up, show (0 : Fin (m' + 2)) = Fin.castSucc (0 : Fin (m' + 1)) from rfl,
      Fin.snoc_castSucc, ih]
  | @down m' _ _ ih =>
    rw [spinSeq_down, show (0 : Fin (m' + 2)) = Fin.castSucc (0 : Fin (m' + 1)) from rfl,
      Fin.snoc_castSucc, ih]

@[simp] theorem spinSeq_last {m d : ℕ} (p : SpinPath m d) : spinSeq p (Fin.last m) = d := by
  cases p <;> simp

/-- Consecutive doubled spins along `spinSeq p` differ by `1`. -/
theorem spinSeq_step {m d : ℕ} (p : SpinPath m d) :
    ∀ a : Fin m, spinSeq p a.succ = spinSeq p a.castSucc + 1 ∨
      spinSeq p a.castSucc = spinSeq p a.succ + 1 := by
  induction p with
  | base => intro a; exact Fin.elim0 a
  | @up _ _ _ ih =>
    intro a; induction a using Fin.lastCases with
    | last => left; rw [spinSeq_up, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, spinSeq_last]
    | cast i => rw [spinSeq_up, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ih i
  | @down _ _ _ ih =>
    intro a; induction a using Fin.lastCases with
    | last =>
      right; rw [spinSeq_down, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, spinSeq_last]
    | cast i =>
      rw [spinSeq_down, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ih i

/-- Injectivity of `spinSeq` on `PackedSpinPath m`. -/
theorem packed_spinSeq_injective (m : ℕ) :
    Function.Injective (fun s : PackedSpinPath m ↦ spinSeq s.2) := by
  induction m with
  | zero => rintro ⟨_, p₁⟩ ⟨_, p₂⟩ _; cases p₁; cases p₂; rfl
  | succ m ih =>
    rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ h
    have hlast : d₁ = d₂ := by
      simpa only [spinSeq_last] using congr_fun h (Fin.last (m + 1))
    cases p₁ with
    | up q₁ =>
      cases p₂ with
      | up q₂ =>
        have hq := @ih ⟨_, q₁⟩ ⟨_, q₂⟩
          (by simpa only [spinSeq_up, Fin.init_snoc] using congrArg Fin.init h)
        cases hq; rfl
      | down q₂ =>
        have hq := (Sigma.mk.inj_iff.mp (@ih ⟨_, q₁⟩ ⟨_, q₂⟩
          (by simpa only [spinSeq_up, spinSeq_down, Fin.init_snoc] using congrArg Fin.init h))).1
        omega
    | down q₁ =>
      cases p₂ with
      | up q₂ =>
        have hq := (Sigma.mk.inj_iff.mp (@ih ⟨_, q₁⟩ ⟨_, q₂⟩
          (by simpa only [spinSeq_down, spinSeq_up, Fin.init_snoc] using congrArg Fin.init h))).1
        omega
      | down q₂ =>
        have hq := @ih ⟨_, q₁⟩ ⟨_, q₂⟩
          (by simpa only [spinSeq_down, Fin.init_snoc] using congrArg Fin.init h)
        cases hq; rfl

/-- Injectivity of `spinSeq` on `SpinPath m d`. -/
theorem spinSeq_injective (m d : ℕ) : Function.Injective (spinSeq (m := m) (d := d)) :=
  fun p q h ↦ eq_of_heq (Sigma.mk.inj_iff.mp
    (packed_spinSeq_injective m (a₁ := ⟨d, p⟩) (a₂ := ⟨d, q⟩) h)).2

/-- Decidable equality instance for `PackedSpinPath m`. -/
instance instDecidableEqPackedSpinPath (m : ℕ) : DecidableEq (PackedSpinPath m) :=
  (packed_spinSeq_injective m).decidableEq

/-- Decidable equality instance for `SpinPath m d`. -/
instance instDecidableEqSpinPath (m d : ℕ) : DecidableEq (SpinPath m d) :=
  (spinSeq_injective m d).decidableEq

private def packedZeroEquiv : Unit ≃ PackedSpinPath 0 where
  toFun _ := ⟨1, .base⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv | ⟨_, .base⟩ => rfl

@[simp] private lemma packedZeroEquiv_apply (u : Unit) : packedZeroEquiv u = ⟨1, .base⟩ := rfl

private def packedSuccEquiv (m : ℕ) :
    PackedSpinPath m ⊕ {s : PackedSpinPath m // s.1 ≠ 0} ≃ PackedSpinPath (m + 1) where
  toFun
    | Sum.inl ⟨d, p⟩ => ⟨d + 1, .up p⟩
    | Sum.inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
    | Sum.inr ⟨⟨d + 1, p⟩, _⟩ => ⟨d, .down p⟩
  invFun
    | ⟨_, .up p⟩ => Sum.inl ⟨_, p⟩
    | ⟨d, .down p⟩ => Sum.inr ⟨⟨d + 1, p⟩, Nat.succ_ne_zero d⟩
  left_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
    | Sum.inr ⟨⟨_ + 1, _⟩, _⟩ => rfl
  right_inv | ⟨_, .up _⟩ => rfl | ⟨_, .down _⟩ => rfl

@[simp] private lemma packedSuccEquiv_inl {m d : ℕ} (p : SpinPath m d) :
    packedSuccEquiv m (Sum.inl ⟨d, p⟩) = ⟨d + 1, .up p⟩ := rfl

@[simp] private lemma packedSuccEquiv_inr {m d : ℕ} (p : SpinPath m (d + 1)) (h : d + 1 ≠ 0) :
    packedSuccEquiv m (Sum.inr ⟨⟨d + 1, p⟩, h⟩) = ⟨d, .down p⟩ := rfl

/-- Finite type instance for `PackedSpinPath m`. -/
instance instFinitePackedSpinPath : ∀ m : ℕ, Finite (PackedSpinPath m)
  | 0 => Finite.of_equiv Unit packedZeroEquiv
  | m + 1 => let _ := instFinitePackedSpinPath m; Finite.of_equiv _ (packedSuccEquiv m)

/-- Finite enumeration instance for `PackedSpinPath m`. -/
instance instFintypePackedSpinPath (m : ℕ) : Fintype (PackedSpinPath m) :=
  Fintype.ofFinite (PackedSpinPath m)

/-- Finite enumeration instance for `SpinPath m d`. -/
instance instFintypeSpinPath (m d : ℕ) : Fintype (SpinPath m d) :=
  have : Finite (SpinPath m d) :=
    Finite.of_injective (fun p : SpinPath m d ↦ (⟨d, p⟩ : PackedSpinPath m))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  Fintype.ofFinite (SpinPath m d)

/-- Admissibility condition characterizing valid doubled-spin coupling sequences on `m + 1` qubits
ending at `d`. -/
def IsValidSpinSeq (m d : ℕ) (j : Fin (m + 1) → ℕ) : Prop :=
  j 0 = 1 ∧ j (Fin.last m) = d ∧
    ∀ a : Fin m, j a.succ = j a.castSucc + 1 ∨ j a.castSucc = j a.succ + 1

/-- Definitional expansion of `IsValidSpinSeq`. -/
theorem isValidSpinSeq_def (m d : ℕ) (j : Fin (m + 1) → ℕ) :
    IsValidSpinSeq m d j = (j 0 = 1 ∧ j (Fin.last m) = d ∧
      ∀ a : Fin m, j a.succ = j a.castSucc + 1 ∨ j a.castSucc = j a.succ + 1) := by rfl

@[simp, grind =] theorem isValidSpinSeq_iff {m d : ℕ} {j : Fin (m + 1) → ℕ} :
    IsValidSpinSeq m d j ↔ j 0 = 1 ∧ j (Fin.last m) = d ∧
      ∀ a : Fin m, j a.succ = j a.castSucc + 1 ∨ j a.castSucc = j a.succ + 1 := Iff.rfl

theorem isValidSpinSeq_spinSeq {m d : ℕ} (p : SpinPath m d) : IsValidSpinSeq m d (spinSeq p) :=
  ⟨spinSeq_zero p, spinSeq_last p, spinSeq_step p⟩

private def spinPathOfValidSeq :
    ∀ (m d : ℕ) (j : Fin (m + 1) → ℕ), IsValidSpinSeq m d j → SpinPath m d
  | 0, _, _, hj => (hj.2.1.symm.trans hj.1) ▸ SpinPath.base
  | m + 1, d, j, hj =>
    let hj' : IsValidSpinSeq m (j (Fin.castSucc (Fin.last m))) (Fin.init j) :=
      ⟨hj.1, rfl, fun a ↦ by simpa only [Fin.init_def, Fin.succ_castSucc] using hj.2.2 a.castSucc⟩
    let p' := spinPathOfValidSeq m (j (Fin.castSucc (Fin.last m))) (Fin.init j) hj'
    if hup : d = j (Fin.castSucc (Fin.last m)) + 1 then hup ▸ SpinPath.up p'
    else
      have hdown : j (Fin.castSucc (Fin.last m)) = d + 1 := by
        rcases hj.2.2 (Fin.last m) with h1 | h2
        · exfalso; rw [Fin.succ_last, hj.2.1] at h1; exact hup h1
        · rwa [Fin.succ_last, hj.2.1] at h2
      SpinPath.down (hdown ▸ p')

private lemma spinSeq_spinPathOfValidSeq (m : ℕ) :
    ∀ (d : ℕ) (j : Fin (m + 1) → ℕ) (hj : IsValidSpinSeq m d j),
      spinSeq (spinPathOfValidSeq m d j hj) = j := by
  induction m with
  | zero =>
    intro d j hj
    have hcast : ∀ {d' : ℕ} (heq : 1 = d'),
        spinSeq (heq ▸ SpinPath.base) = fun _ : Fin 1 ↦ 1 := by rintro _ rfl; rfl
    dsimp only [spinPathOfValidSeq]; rw [hcast]; funext i; rw [Fin.eq_zero i]; exact hj.1.symm
  | succ m ih =>
    intro d j hj; dsimp only [spinPathOfValidSeq]
    let hj' : IsValidSpinSeq m (j (Fin.castSucc (Fin.last m))) (Fin.init j) :=
      ⟨hj.1, rfl, fun a ↦ by simpa only [Fin.init_def, Fin.succ_castSucc] using hj.2.2 a.castSucc⟩
    split_ifs with hup
    · have hcast : ∀ {d' d₀ : ℕ} (q : SpinPath m d') (heq : d₀ = d' + 1),
          spinSeq (heq ▸ SpinPath.up q) = Fin.snoc (spinSeq q) d₀ := by rintro _ _ _ rfl; rfl
      rw [hcast _ hup, ih _ (Fin.init j) hj', ← hj.2.1]; exact Fin.snoc_init_self j
    · have hdown : j (Fin.castSucc (Fin.last m)) = d + 1 := by
        rcases hj.2.2 (Fin.last m) with h1 | h2
        · exfalso; rw [Fin.succ_last, hj.2.1] at h1; exact hup h1
        · rwa [Fin.succ_last, hj.2.1] at h2
      have hcast : ∀ {d' : ℕ} (q : SpinPath m d') (heq : d' = d + 1),
          spinSeq (SpinPath.down (heq ▸ q)) = Fin.snoc (spinSeq q) d := by rintro _ _ rfl; rfl
      rw [hcast _ hdown, ih _ (Fin.init j) hj', ← hj.2.1]; exact Fin.snoc_init_self j

/-- Bijection between `SpinPath m d` and valid doubled-spin sequences on `Fin (m + 1)`. -/
def spinSeqEquiv (m d : ℕ) : SpinPath m d ≃ {j : Fin (m + 1) → ℕ // IsValidSpinSeq m d j} where
  toFun p := ⟨spinSeq p, isValidSpinSeq_spinSeq p⟩
  invFun j := spinPathOfValidSeq m d j.1 j.2
  left_inv p := spinSeq_injective m d (spinSeq_spinPathOfValidSeq m d (spinSeq p) _)
  right_inv j := Subtype.ext (spinSeq_spinPathOfValidSeq m d j.1 j.2)

@[simp] theorem coe_spinSeqEquiv_apply {m d : ℕ} (p : SpinPath m d) :
    (spinSeqEquiv m d p : Fin (m + 1) → ℕ) = spinSeq p := by rfl

/-- Maximal spin-coupling path incrementing spin at every step (`1, 2, …, m + 1`). -/
def maxSpinPath : ∀ m : ℕ, SpinPath m (m + 1)
  | 0 => .base
  | m + 1 => .up (maxSpinPath m)

@[simp] theorem maxSpinPath_zero : maxSpinPath 0 = SpinPath.base := by rfl
@[simp] theorem maxSpinPath_succ (m : ℕ) : maxSpinPath (m + 1) = SpinPath.up (maxSpinPath m) := by
  rfl

@[simp] theorem spinSeq_maxSpinPath (m : ℕ) (i : Fin (m + 1)) :
    spinSeq (maxSpinPath m) i = i.val + 1 := by
  induction m with
  | zero => rw [Fin.eq_zero i]; rfl
  | succ m ih => induction i using Fin.lastCases with | last => simp | cast j => simp [ih j]

/-- Stepwise Clebsch–Gordan binor coupling matrix associated with a `SpinPath m d`. -/
def stepMap {m d : ℕ} : SpinPath m d → Matrix (Fin d → Fin 2) (Fin (m + 1) → Fin 2) ℂ
  | .base => 1
  | .up (d := d') p => symProj (d' + 1) * appendId (stepMap p)
  | .down (d := d') p => contractStep d' * appendId (stepMap p)

@[simp] theorem stepMap_base : stepMap SpinPath.base = 1 := by rfl
@[simp] theorem stepMap_up {m d : ℕ} (p : SpinPath m d) :
    stepMap (SpinPath.up p) = symProj (d + 1) * appendId (stepMap p) := by rfl
@[simp] theorem stepMap_down {m d : ℕ} (p : SpinPath m (d + 1)) :
    stepMap (SpinPath.down p) = contractStep d * appendId (stepMap p) := by rfl

/-- Positive real evaluation of the diagonal theta network associated with a `SpinPath m d`. -/
def thetaVal {m d : ℕ} : SpinPath m d → ℝ
  | .base => 2
  | .up (d := d') p => thetaVal p * (((d' : ℝ) + 2) / ((d' : ℝ) + 1))
  | .down p => thetaVal p

@[simp] theorem thetaVal_base : thetaVal SpinPath.base = 2 := by rfl
@[simp] theorem thetaVal_up {m d : ℕ} (p : SpinPath m d) :
    thetaVal (SpinPath.up p) = thetaVal p * (((d : ℝ) + 2) / ((d : ℝ) + 1)) := by rfl
@[simp] theorem thetaVal_down {m d : ℕ} (p : SpinPath m (d + 1)) :
    thetaVal (SpinPath.down p) = thetaVal p := by rfl

/-- Diagonal theta-network values are strictly positive. -/
theorem thetaVal_pos {m d : ℕ} (p : SpinPath m d) : 0 < thetaVal p := by
  induction p with
  | base => norm_num
  | up _ ih => exact mul_pos ih (by positivity)
  | down _ ih => exact ih

theorem thetaVal_ne_zero {m d : ℕ} (p : SpinPath m d) : (thetaVal p : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (thetaVal_pos p).ne'

/-- Explicit evaluation `thetaVal (maxSpinPath m) = m + 2` for the maximal spin path. -/
@[simp] theorem thetaVal_maxSpinPath (m : ℕ) : thetaVal (maxSpinPath m) = (m : ℝ) + 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [maxSpinPath_succ, thetaVal_up, ih]
    have hm : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast; field_simp [hm]; ring

/-- Explicit product formula for `thetaVal p` in terms of consecutive doubled spins `spinSeq p`. -/
theorem thetaVal_eq_two_mul_prod {m d : ℕ} (p : SpinPath m d) :
    thetaVal p = 2 * ∏ a : Fin m,
      ((if spinSeq p a.succ = spinSeq p a.castSucc + 1 then
          ((spinSeq p a.castSucc : ℝ) + 2) / ((spinSeq p a.castSucc : ℝ) + 1)
        else 0) +
       (if spinSeq p a.castSucc = spinSeq p a.succ + 1 then (1 : ℝ) else 0)) := by
  let stepF {k : ℕ} (j : Fin (k + 1) → ℕ) (a : Fin k) : ℝ :=
    (if j a.succ = j a.castSucc + 1 then ((j a.castSucc : ℝ) + 2) / ((j a.castSucc : ℝ) + 1)
      else 0) + (if j a.castSucc = j a.succ + 1 then (1 : ℝ) else 0)
  have hsnoc {k : ℕ} (j : Fin (k + 1) → ℕ) (x : ℕ) (i : Fin k) :
      stepF (Fin.snoc j x) i.castSucc = stepF j i := by
    dsimp only [stepF]; rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  change thetaVal p = 2 * ∏ a : Fin m, stepF (spinSeq p) a
  induction p with
  | base => simp
  | @up _ d' q ih =>
    rw [thetaVal_up, spinSeq_up, Fin.prod_univ_castSucc, ← mul_assoc]; simp_rw [hsnoc]; rw [← ih]
    congr 1; have hno : ¬ d' = d' + 1 + 1 := by omega
    simp [stepF, Fin.succ_last, spinSeq_last, hno]
  | @down _ d' q ih =>
    rw [thetaVal_down, spinSeq_down, Fin.prod_univ_castSucc, ← mul_assoc]; simp_rw [hsnoc]
    rw [← ih]; have hno : ¬ d' = d' + 1 + 1 := by omega
    simp [stepF, Fin.succ_last, spinSeq_last, hno]

/-- Output-side projection invariance `symProj d * stepMap p = stepMap p`. -/
@[simp] theorem symProj_mul_stepMap {m d : ℕ} (p : SpinPath m d) :
    symProj d * stepMap p = stepMap p := by
  cases p with
  | base => simp
  | up _ => rw [stepMap_up, ← Matrix.mul_assoc, symProj_mul_self]
  | down _ => rw [stepMap_down, ← Matrix.mul_assoc, symProj_mul_contractStep]

/-- `SU(2)`-equivariance of the step coupling matrix `stepMap p`. -/
theorem stepMap_su2_equivariant {m d : ℕ} (p : SpinPath m d) (g : SU2) :
    (Matrix.piKronecker fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * stepMap p =
      stepMap p * (Matrix.piKronecker fun _ : Fin (m + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  induction p with
  | base => simp
  | @up _ d' _ ih =>
    rw [stepMap_up, ← Matrix.mul_assoc,
      (symProj_commute_piKronecker (d' + 1) (g : Matrix (Fin 2) (Fin 2) ℂ)).symm.eq,
      Matrix.mul_assoc, piKronecker_mul_appendId_of_equivariant _ _ ih, Matrix.mul_assoc]
  | @down _ d' _ ih =>
    rw [stepMap_down, ← Matrix.mul_assoc, contractStep_su2_equivariant d' g,
      Matrix.mul_assoc, piKronecker_mul_appendId_of_equivariant _ _ ih, Matrix.mul_assoc]

private lemma mul_appendId_mul_conjTranspose_mul {d₁ d₂ m a b : ℕ}
    (L : Matrix (Fin a → Fin 2) (Fin (d₁ + 1) → Fin 2) ℂ)
    (M : Matrix (Fin d₁ → Fin 2) (Fin (m + 1) → Fin 2) ℂ)
    (N : Matrix (Fin d₂ → Fin 2) (Fin (m + 1) → Fin 2) ℂ)
    (R : Matrix (Fin b → Fin 2) (Fin (d₂ + 1) → Fin 2) ℂ) :
    (L * appendId M) * (R * appendId N)ᴴ = L * appendId (M * Nᴴ) * Rᴴ := by
  rw [Matrix.conjTranspose_mul, appendId_conjTranspose, Matrix.mul_assoc L,
    ← Matrix.mul_assoc (appendId M), ← appendId_mul, ← Matrix.mul_assoc]

/-- Diagonal loop-state evaluation `stepMap p * (stepMap p)ᴴ = (thetaVal p / (d + 1)) • symProj d`.
-/
theorem stepMap_mul_conjTranspose_self {m d : ℕ} (p : SpinPath m d) :
    stepMap p * (stepMap p)ᴴ = ((thetaVal p : ℂ) / ((d : ℂ) + 1)) • symProj d := by
  induction p with
  | base => rw [stepMap_base, thetaVal_base, symProj_one]; norm_num
  | @up _ d' q ih =>
    rw [stepMap_up, mul_appendId_mul_conjTranspose_mul, symProj_conjTranspose, ih, appendId_smul,
      Matrix.mul_smul, Matrix.smul_mul, symProj_succ_mul_appendId_symProj, symProj_mul_self]
    have hsc : thetaVal q / ((d' : ℝ) + 1) = thetaVal q.up / (((d' + 1 : ℕ) : ℝ) + 1) := by
      rw [thetaVal_up]; push_cast
      have : (d' : ℝ) + 1 ≠ 0 := by positivity
      have : (d' : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [show ((thetaVal q : ℂ) / ((d' : ℂ) + 1)) =
      ((thetaVal q.up : ℂ) / (((d' + 1 : ℕ) : ℂ) + 1)) by
      simpa [Complex.ofReal_div, Complex.ofReal_add] using congrArg Complex.ofReal hsc]
  | @down _ d' q ih =>
    rw [stepMap_down, mul_appendId_mul_conjTranspose_mul, ih, appendId_smul, Matrix.mul_smul,
      Matrix.smul_mul, contractStep_mul_appendId_symProj, contractStep_mul_conjTranspose, smul_smul]
    have hsc : (thetaVal q / (((d' + 1 : ℕ) : ℝ) + 1)) * (((d' : ℝ) + 2) / ((d' : ℝ) + 1)) =
        thetaVal q.down / ((d' : ℝ) + 1) := by
      rw [thetaVal_down]; push_cast
      have : (d' : ℝ) + 1 ≠ 0 := by positivity
      have : (d' : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [show ((thetaVal q : ℂ) / (((d' + 1 : ℕ) : ℂ) + 1)) * (((d' : ℂ) + 2) / ((d' : ℂ) + 1)) =
      ((thetaVal q.down : ℂ) / ((d' : ℂ) + 1)) by
      simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add] using
        congrArg Complex.ofReal hsc]

/-- Off-diagonal loop-state orthogonality: distinct spin paths contract to zero. -/
theorem stepMap_mul_conjTranspose_eq_zero {m d₁ d₂ : ℕ} (p : SpinPath m d₁) (q : SpinPath m d₂)
    (hne : (⟨d₁, p⟩ : PackedSpinPath m) ≠ ⟨d₂, q⟩) :
    stepMap p * (stepMap q)ᴴ = 0 := by
  induction m generalizing d₁ d₂ with
  | zero => cases p; cases q; exact absurd rfl hne
  | succ m ih =>
    cases p with
    | up p' =>
      cases q with
      | up q' =>
        have hpq : (⟨_, p'⟩ : PackedSpinPath m) ≠ ⟨_, q'⟩ := fun h ↦ by cases h; exact hne rfl
        rw [stepMap_up, stepMap_up, mul_appendId_mul_conjTranspose_mul, ih p' q' hpq,
          appendId_zero, Matrix.mul_zero, Matrix.zero_mul]
      | down q' =>
        rw [stepMap_up, stepMap_down, mul_appendId_mul_conjTranspose_mul]
        by_cases hpq : (⟨_, p'⟩ : PackedSpinPath m) = ⟨d₂ + 1, q'⟩
        · cases hpq
          rw [stepMap_mul_conjTranspose_self q', appendId_smul, Matrix.mul_smul, Matrix.smul_mul,
            symProj_succ_mul_appendId_symProj, symProj_succ_succ_mul_contractStep_conjTranspose,
            smul_zero]
        · rw [ih p' q' hpq, appendId_zero, Matrix.mul_zero, Matrix.zero_mul]
    | down p' =>
      cases q with
      | up q' =>
        rw [stepMap_down, stepMap_up, mul_appendId_mul_conjTranspose_mul, symProj_conjTranspose]
        by_cases hqp : (⟨d₁ + 1, p'⟩ : PackedSpinPath m) = ⟨_, q'⟩
        · cases hqp
          rw [stepMap_mul_conjTranspose_self p', appendId_smul, Matrix.mul_smul, Matrix.smul_mul,
            contractStep_mul_appendId_symProj, contractStep_mul_symProj_succ_succ, smul_zero]
        · rw [ih p' q' hqp, appendId_zero, Matrix.mul_zero, Matrix.zero_mul]
      | down q' =>
        have hpq : (⟨_, p'⟩ : PackedSpinPath m) ≠ ⟨_, q'⟩ := fun h ↦ by cases h; exact hne rfl
        rw [stepMap_down, stepMap_down, mul_appendId_mul_conjTranspose_mul, ih p' q' hpq,
          appendId_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Two-path theta network evaluating `(stepMap p * (stepMap q)ᴴ).trace` when `d₁ = d₂`, and `0`
otherwise. -/
def thetaNetwork {m d₁ d₂ : ℕ} (p : SpinPath m d₁) (q : SpinPath m d₂) : ℂ :=
  if h : d₁ = d₂ then (stepMap p * (stepMap (h ▸ q))ᴴ).trace else 0

/-- Definitional expansion of `thetaNetwork`. -/
theorem thetaNetwork_def {m d₁ d₂ : ℕ} (p : SpinPath m d₁) (q : SpinPath m d₂) :
    thetaNetwork p q = if h : d₁ = d₂ then (stepMap p * (stepMap (h ▸ q))ᴴ).trace else 0 := by rfl

@[simp] theorem thetaNetwork_same {m d : ℕ} (p q : SpinPath m d) :
    thetaNetwork p q = (stepMap p * (stepMap q)ᴴ).trace := by simp [thetaNetwork_def]

/-- Trace orthogonality and evaluation of `stepMap p * (stepMap q)ᴴ` for two spin paths sharing the
same final spin `d`. -/
theorem trace_stepMap_mul_conjTranspose {m d : ℕ} (p q : SpinPath m d) :
    (stepMap p * (stepMap q)ᴴ).trace = if p = q then (thetaVal p : ℂ) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, stepMap_mul_conjTranspose_self, Matrix.trace_smul, trace_symProj,
      smul_eq_mul]
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    field_simp [hd1]
  · simp only [hpq, ↓reduceIte]
    have hpack : (⟨d, p⟩ : PackedSpinPath m) ≠ ⟨d, q⟩ := fun h ↦ hpq (spinSeq_injective m d
      (congrArg (fun s : PackedSpinPath m ↦ spinSeq s.2) h))
    rw [stepMap_mul_conjTranspose_eq_zero p q hpack, Matrix.trace_zero]

theorem thetaNetwork_self {m d : ℕ} (p : SpinPath m d) : thetaNetwork p p = (thetaVal p : ℂ) := by
  simp [thetaNetwork_same, trace_stepMap_mul_conjTranspose]

/-- General orthogonality formula for two-path theta networks. -/
theorem thetaNetwork_eq_ite {m d₁ d₂ : ℕ} (p : SpinPath m d₁) (q : SpinPath m d₂) :
    thetaNetwork p q =
      if (⟨d₁, p⟩ : PackedSpinPath m) = ⟨d₂, q⟩ then (thetaVal p : ℂ) else 0 := by
  by_cases hd : d₁ = d₂
  · subst hd; rw [thetaNetwork_same, trace_stepMap_mul_conjTranspose]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hpack : (⟨d₁, p⟩ : PackedSpinPath m) ≠ ⟨d₁, q⟩ :=
        fun h ↦ hpq (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      simp [hpq, hpack]
  · have hpack : (⟨d₁, p⟩ : PackedSpinPath m) ≠ ⟨d₂, q⟩ := fun h ↦ hd (congrArg Sigma.fst h)
    simp [thetaNetwork_def, hd, hpack]

/-- Complete resolution of the identity on `(ℂ²)^{⊗ (m + 1)}` by orthogonal `stepMap` projectors. -/
theorem sum_stepMap_conjTranspose_mul (m : ℕ) :
    (∑ s : PackedSpinPath m,
      (((s.1 : ℂ) + 1) / (thetaVal s.2 : ℂ)) • ((stepMap s.2)ᴴ * stepMap s.2)) = 1 := by
  induction m with
  | zero =>
    rw [← Equiv.sum_comp packedZeroEquiv, Fintype.sum_unique, packedZeroEquiv_apply]
    dsimp only; rw [stepMap_base, thetaVal_base, Matrix.conjTranspose_one, Matrix.one_mul,
      show (((1 : ℕ) : ℂ) + 1) / ((2 : ℝ) : ℂ) = 1 by norm_num, one_smul]
  | succ m ih =>
    let F (t : PackedSpinPath (m + 1)) : Matrix (Fin (m + 2) → Fin 2) (Fin (m + 2) → Fin 2) ℂ :=
      (((t.1 : ℂ) + 1) / (thetaVal t.2 : ℂ)) • ((stepMap t.2)ᴴ * stepMap t.2)
    change (∑ t : PackedSpinPath (m + 1), F t) = 1
    rw [← Equiv.sum_comp (packedSuccEquiv m), Fintype.sum_sum_type]
    have hsub : (∑ s : PackedSpinPath m,
          if hs : s.1 ≠ 0 then F (packedSuccEquiv m (Sum.inr ⟨s, hs⟩)) else 0) =
        ∑ a₂ : {s : PackedSpinPath m // s.1 ≠ 0}, F (packedSuccEquiv m (Sum.inr a₂)) := by
      rw [← Equiv.sum_comp (Equiv.sumCompl (fun s : PackedSpinPath m ↦ s.1 ≠ 0)),
        Fintype.sum_sum_type]
      have h1 : (∑ a₁ : {s : PackedSpinPath m // s.1 ≠ 0},
          (if hs : (Equiv.sumCompl (fun s : PackedSpinPath m ↦ s.1 ≠ 0) (Sum.inl a₁)).1 ≠ 0 then
            F (packedSuccEquiv m
              (Sum.inr ⟨Equiv.sumCompl (fun s : PackedSpinPath m ↦ s.1 ≠ 0) (Sum.inl a₁), hs⟩))
          else 0)) = ∑ a₁, F (packedSuccEquiv m (Sum.inr a₁)) :=
        Finset.sum_congr rfl fun ⟨s, hs⟩ _ ↦ by simp [hs]
      have h2 : (∑ a₂ : {s : PackedSpinPath m // ¬s.1 ≠ 0},
          (if hs : (Equiv.sumCompl (fun s : PackedSpinPath m ↦ s.1 ≠ 0) (Sum.inr a₂)).1 ≠ 0 then
            F (packedSuccEquiv m
              (Sum.inr ⟨Equiv.sumCompl (fun s : PackedSpinPath m ↦ s.1 ≠ 0) (Sum.inr a₂), hs⟩))
          else 0)) = 0 := Finset.sum_eq_zero fun ⟨s, hns⟩ _ ↦ by simp [hns]
      rw [h1, h2, add_zero]
    rw [← hsub, ← Finset.sum_add_distrib]
    have hstep (s : PackedSpinPath m) :
        F (packedSuccEquiv m (Sum.inl s)) +
          (if hs : s.1 ≠ 0 then F (packedSuccEquiv m (Sum.inr ⟨s, hs⟩)) else 0) =
        appendId ((((s.1 : ℂ) + 1) / (thetaVal s.2 : ℂ)) • ((stepMap s.2)ᴴ * stepMap s.2)) := by
      rcases s with ⟨_ | d, p⟩
      · split_ifs with hs
        · exact absurd rfl hs
        · rw [add_zero, packedSuccEquiv_inl]; dsimp only [F]
          rw [appendId_smul, stepMap_up, symProj_one, Matrix.one_mul, appendId_conjTranspose,
            ← appendId_mul]
          have hsc : (((1 : ℕ) : ℝ) + 1) / thetaVal p.up = (((0 : ℕ) : ℝ) + 1) / thetaVal p := by
            rw [thetaVal_up]; have htp := (thetaVal_pos p).ne'; push_cast; field_simp [htp]; ring
          rw [show (((1 : ℕ) : ℂ) + 1) / (thetaVal p.up : ℂ) =
              (((0 : ℕ) : ℂ) + 1) / (thetaVal p : ℂ) by
            simpa [Complex.ofReal_div, Complex.ofReal_add] using congrArg Complex.ofReal hsc]
      · split_ifs with hs
        · rw [packedSuccEquiv_inl, packedSuccEquiv_inr]; dsimp only [F]; rw [appendId_smul]
          have hc_up_r : (((d + 2 : ℕ) : ℝ) + 1) / thetaVal p.up = ((d : ℝ) + 2) / thetaVal p := by
            rw [thetaVal_up]; push_cast
            have : (d : ℝ) + 1 + 1 ≠ 0 := by positivity
            have : (d : ℝ) + 1 + 2 ≠ 0 := by positivity
            field_simp [(thetaVal_pos p).ne']; ring
          have hc_up : (((d + 2 : ℕ) : ℂ) + 1) / (thetaVal p.up : ℂ) =
              ((d : ℂ) + 2) / (thetaVal p : ℂ) := by
            simpa [Complex.ofReal_div, Complex.ofReal_add] using congrArg Complex.ofReal hc_up_r
          have hc_down : ((d : ℂ) + 1) / (thetaVal p.down : ℂ) =
              (((d : ℂ) + 2) / (thetaVal p : ℂ)) * (((d : ℂ) + 1) / ((d : ℂ) + 2)) := by
            have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
            rw [thetaVal_down]; field_simp [thetaVal_ne_zero p, hd2]
          rw [hc_up, hc_down, stepMap_up, stepMap_down, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, symProj_conjTranspose]
          have hup_prod : (appendId (stepMap p))ᴴ * symProj (d + 2) *
                (symProj (d + 2) * appendId (stepMap p)) =
              (appendId (stepMap p))ᴴ * symProj (d + 2) * appendId (stepMap p) := by
            rw [Matrix.mul_assoc ((appendId (stepMap p))ᴴ), ← Matrix.mul_assoc (symProj (d + 2)),
              symProj_mul_self, ← Matrix.mul_assoc]
          have hdown_prod : (appendId (stepMap p))ᴴ * (contractStep d)ᴴ *
                (contractStep d * appendId (stepMap p)) =
              (appendId (stepMap p))ᴴ * ((contractStep d)ᴴ * contractStep d) *
                appendId (stepMap p) := by simp only [Matrix.mul_assoc]
          rw [hup_prod, hdown_prod, mul_smul, ← smul_add]
          have hadd : (appendId (stepMap p))ᴴ * symProj (d + 2) * appendId (stepMap p) +
                (((d : ℂ) + 1) / ((d : ℂ) + 2)) •
                  ((appendId (stepMap p))ᴴ * ((contractStep d)ᴴ * contractStep d) *
                    appendId (stepMap p)) =
              (appendId (stepMap p))ᴴ * (symProj (d + 2) +
                (((d : ℂ) + 1) / ((d : ℂ) + 2)) • ((contractStep d)ᴴ * contractStep d)) *
                appendId (stepMap p) := by
            simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hadd, ← appendId_symProj_eq_add d, appendId_conjTranspose, ← appendId_mul,
            ← appendId_mul, Matrix.mul_assoc, symProj_mul_stepMap]
          congr 2; push_cast; ring
        · exact absurd (Nat.succ_ne_zero d) hs
    simp_rw [hstep, ← appendId_sum, ih, appendId_one]

end SpinPathsAndTheta

end Papers.arxiv_2210_02483
