module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Core Definitions for Verifying $k$-Contraction without Computing $k$-Compounds

This module defines the shared mathematical objects from Sections 2–4 of Dalin, Ofir, Bar Shalom,
Ovseevich, Bullo, and Margaliot, *Verifying $k$-Contraction without Computing $k$-Compounds*
(`arXiv:2209.01046`), built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Matrix.compound`, `ContinuousLinearMap.logNorm`, `Matrix.lpLogNorm`, `Matrix.toLpCLM`).

## Main definitions

* `lexLT`, `lexEmbEquiv`: the lexicographic ordering and enumeration of `Q(k, n)` (all strictly
  increasing `k`-tuples in `Fin n`).
* `multCompound`: the lexicographically ordered `k`-multiplicative compound `A^{(k)}`
  (Definition 1, `def:multi`), linked by permutation reindexing to `Matrix.compound` and satisfying
  the Cauchy–Binet theorem (Theorem 1, `thm:CB`).
* `addCompound`: the `k`-additive compound `A^{[k]} = d/dε (I + ε A)^{(k)} |_{ε = 0}`
  (Definition 2, `def:add_comp`).
* `idxSign`, `complEmb`, `dualityMatrix`: index signatures `s(α)`, ordered complements `ᾱ`, and the
  anti-diagonal sign-permutation matrix `U(k, n)` (Definition 3, `def:U_matrices`).
* `scaledLogNorm`, `scaledLpLogNorm`, `scaledLpOpNorm`, `conjExp`, `shiftedLogNorm`: scaled matrix
  measures `μ_H`, conjugate exponents, and the `k`-shifted logarithmic norm `τ_{p,k}`
  (Definition 4, `def:deftau`).
* `IsInfinitesimalKContracting`: the infinitesimal `k`-contraction condition `μ(J^{[k]}) ≤ -η`.
-/

public section

namespace Papers.arxiv_2209_01046

open scoped ENNReal Matrix

/-! ### Lexicographic enumeration `Q(k, n)` of increasing `k`-tuples -/

/-- Strict lexicographic order on strictly increasing `k`-tuples `Fin k ↪o Fin n`. -/
def lexLT {k n : ℕ} (α β : Fin k ↪o Fin n) : Prop :=
  Pi.Lex (· < ·) (· < ·) (α : Fin k → Fin n) (β : Fin k → Fin n)

/-- Definitional equation for `lexLT`. -/
theorem lexLT_def {k n : ℕ} (α β : Fin k ↪o Fin n) :
    lexLT α β = Pi.Lex (· < ·) (· < ·) (α : Fin k → Fin n) (β : Fin k → Fin n) := by rfl

/-- Explicit witness characterization of the strict lexicographic order `lexLT`. -/
theorem lexLT_iff {k n : ℕ} (α β : Fin k ↪o Fin n) :
    lexLT α β ↔ ∃ m : Fin k, (∀ r : Fin k, r < m → α r = β r) ∧ α m < β m := by rfl

private lemma card_fin_orderEmb (k n : ℕ) :
    Fintype.card (Fin k ↪o Fin n) = n.choose k := by
  have e : (Fin k ↪o Fin n) ≃ Fin (n.choose k) :=
    Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv n k)
  simpa using Fintype.card_congr e

private lemma toLex_coe_injective (k n : ℕ) :
    Function.Injective (fun α : Fin k ↪o Fin n ↦ toLex (α : Fin k → Fin n)) := by
  intro α β h
  exact RelEmbedding.ext fun m ↦ congrFun (congrArg ofLex h) m

@[instance_reducible]
private noncomputable def lexLinearOrder (k n : ℕ) : LinearOrder (Fin k ↪o Fin n) :=
  LinearOrder.lift' (fun α : Fin k ↪o Fin n ↦ toLex (α : Fin k → Fin n))
    (toLex_coe_injective k n)

/-- Canonical lexicographic enumeration `Q(k, n) = (α¹, …, αʳ)` of strictly increasing `k`-tuples
in `Fin n`, where `r = n.choose k`. -/
noncomputable def lexEmbEquiv (k n : ℕ) : Fin (n.choose k) ≃ (Fin k ↪o Fin n) :=
  let _ : LinearOrder (Fin k ↪o Fin n) := lexLinearOrder k n
  (Fintype.orderIsoFinOfCardEq (Fin k ↪o Fin n) (card_fin_orderEmb k n)).toEquiv

/-- The enumeration `lexEmbEquiv k n` is strictly increasing with respect to `lexLT`. -/
theorem lexEmbEquiv_lt_iff {k n : ℕ} (i j : Fin (n.choose k)) :
    i < j ↔ lexLT (lexEmbEquiv k n i) (lexEmbEquiv k n j) := by
  let _ : LinearOrder (Fin k ↪o Fin n) := lexLinearOrder k n
  change i < j ↔ (lexLinearOrder k n).lt (lexEmbEquiv k n i) (lexEmbEquiv k n j)
  exact (Fintype.orderIsoFinOfCardEq (Fin k ↪o Fin n) (card_fin_orderEmb k n)).lt_iff_lt.symm

/-- Reindexing permutation between the lexicographic index `Fin (n.choose k)` and the
`Set.powersetCard.finChooseEquiv` index used by `Matrix.compound`. -/
noncomputable def lexToCompoundEquiv (k n : ℕ) : Fin (n.choose k) ≃ Fin (n.choose k) :=
  (lexEmbEquiv k n).trans
    (Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv n k))

@[simp]
theorem lexToCompoundEquiv_symm_apply (k n : ℕ) (i : Fin (n.choose k)) :
    Set.powersetCard.ofFinEmbEquiv.symm
      ((Set.powersetCard.finChooseEquiv n k).symm (lexToCompoundEquiv k n i)) =
      lexEmbEquiv k n i := by
  simp [lexToCompoundEquiv]

/-! ### Multiplicative compound matrix (Definition 1, `def:multi`) -/

/-- The lexicographically ordered `k`-multiplicative compound matrix `A^{(k)}` of
`A : Matrix (Fin m) (Fin n) R` (Definition 1, `def:multi`), obtained by reindexing the canonical
`PaperLib` carrier `Matrix.compound` into lexicographic order `Q(k, ·)`. -/
noncomputable def multCompound (k : ℕ) {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m.choose k)) (Fin (n.choose k)) R :=
  Matrix.reindex (lexToCompoundEquiv k m).symm (lexToCompoundEquiv k n).symm (Matrix.compound k A)

/-- Definitional equation for `multCompound` in terms of `Matrix.compound`. -/
theorem multCompound_def (k : ℕ) {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    multCompound k A =
      Matrix.reindex (lexToCompoundEquiv k m).symm (lexToCompoundEquiv k n).symm
        (Matrix.compound k A) := by rfl

/-- Entrywise minor formula for `multCompound k A` in lexicographic order `Q(k, m) × Q(k, n)`. -/
@[simp]
theorem multCompound_apply (k : ℕ) {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin (m.choose k)) (j : Fin (n.choose k)) :
    multCompound k A i j = (A.submatrix (lexEmbEquiv k m i) (lexEmbEquiv k n j)).det := by
  rw [multCompound_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.symm_symm, Matrix.compound_apply, lexToCompoundEquiv_symm_apply,
    lexToCompoundEquiv_symm_apply]

/-- The `k`-multiplicative compound of the identity matrix is the identity matrix. -/
@[simp]
theorem multCompound_one (k n : ℕ) {R : Type*} [CommRing R] :
    multCompound k (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [multCompound_def, Matrix.compound_one]
  ext i j
  simp [Matrix.one_apply]

/-- **Cauchy–Binet Theorem** (Theorem 1, `thm:CB`): `(A * B)^{(k)} = A^{(k)} * B^{(k)}`. -/
theorem multCompound_mul (k : ℕ) {l m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    multCompound k (A * B) = multCompound k A * multCompound k B := by
  rw [multCompound_def, multCompound_def, multCompound_def, Matrix.compound_mul]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm]
  exact (Equiv.sum_comp (lexToCompoundEquiv k m) _).symm

/-- Multiplicative compound commutes with transposition: `(Aᵀ)^{(k)} = (A^{(k)})ᵀ`. -/
@[simp]
theorem multCompound_transpose (k : ℕ) {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    multCompound k Aᵀ = (multCompound k A)ᵀ := by
  ext i j
  rw [multCompound_apply, Matrix.transpose_apply, multCompound_apply, ← Matrix.transpose_submatrix,
    Matrix.det_transpose]

/-- Scalar homogeneity of `multCompound`: `(c • A)^{(k)} = c^k • A^{(k)}`. -/
theorem multCompound_smul (k : ℕ) {m n : ℕ} {R : Type*} [CommRing R]
    (c : R) (A : Matrix (Fin m) (Fin n) R) :
    multCompound k (c • A) = (c ^ k) • multCompound k A := by
  rw [multCompound_def, multCompound_def, Matrix.compound_smul]
  ext i j
  simp

/-- Top-order multiplicative compound: `A^{(n)} = det(A) • 1`. -/
theorem multCompound_self {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    multCompound n A = A.det • 1 := by
  rw [multCompound_def, Matrix.compound_self]
  ext i j
  simp [Matrix.one_apply]

/-- Multiplicative compound commutes with ring homomorphisms applied entrywise. -/
theorem multCompound_map (k : ℕ) {m n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) :
    (multCompound k A).map f = multCompound k (A.map f) := by
  ext i j
  rw [Matrix.map_apply, multCompound_apply, multCompound_apply, RingHom.map_det]
  rfl

/-- Multiplicative compound of a diagonal matrix is diagonal with products of `k` entries. -/
theorem multCompound_diagonal (k : ℕ) {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → R) :
    multCompound k (Matrix.diagonal d) =
      Matrix.diagonal (fun i : Fin (n.choose k) ↦ ∏ r : Fin k, d (lexEmbEquiv k n i r)) := by
  ext i j
  rw [multCompound_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsub : (Matrix.diagonal d).submatrix (lexEmbEquiv k n i) (lexEmbEquiv k n i) =
        Matrix.diagonal (fun r : Fin k ↦ d (lexEmbEquiv k n i r)) := by
      ext r s
      simp [Matrix.diagonal_apply, (lexEmbEquiv k n i).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
  · simp only [hij, ↓reduceIte]
    have hne : lexEmbEquiv k n i ≠ lexEmbEquiv k n j := fun h ↦ hij ((lexEmbEquiv k n).injective h)
    have hnot : ¬ Set.range (lexEmbEquiv k n i) ⊆ Set.range (lexEmbEquiv k n j) := by
      intro hsub
      have heq_img : Finset.image (lexEmbEquiv k n i) Finset.univ =
          Finset.image (lexEmbEquiv k n j) Finset.univ := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
          rcases hsub ⟨r, rfl⟩ with ⟨s, hs⟩
          exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
        · rw [Finset.card_image_of_injective _ (lexEmbEquiv k n i).injective,
            Finset.card_image_of_injective _ (lexEmbEquiv k n j).injective]
      have hcard_eq : Set.powersetCard.ofFinEmbEquiv (lexEmbEquiv k n i) =
          Set.powersetCard.ofFinEmbEquiv (lexEmbEquiv k n j) := by
        apply Subtype.ext
        simpa [Set.powersetCard.ofFinEmbEquiv, Finset.map_eq_image] using heq_img
      exact hne (Set.powersetCard.ofFinEmbEquiv.injective hcard_eq)
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨x, ⟨r, rfl⟩, hxnot⟩
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro s
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    rw [ite_eq_right_iff]
    intro heq
    exact False.elim (hxnot ⟨s, heq.symm⟩)

/-- For an invertible matrix `A` (`IsUnit A.det`), `A^{(k)}` is invertible with
`(A^{(k)})⁻¹ = (A⁻¹)^{(k)}`. -/
theorem isUnit_multCompound (k : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) :
    IsUnit (multCompound k A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_exists.mpr ⟨multCompound k A⁻¹, ?_, ?_⟩
  · rw [← multCompound_mul, Matrix.mul_nonsing_inv A hA, multCompound_one]
  · rw [← multCompound_mul, Matrix.nonsing_inv_mul A hA, multCompound_one]

/-- Inverse of a multiplicative compound: `(A^{(k)})⁻¹ = (A⁻¹)^{(k)}` when `A` is invertible. -/
theorem multCompound_inv (k : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) :
    (multCompound k A)⁻¹ = multCompound k A⁻¹ := by
  have hmul : multCompound k A * multCompound k A⁻¹ = 1 := by
    rw [← multCompound_mul, Matrix.mul_nonsing_inv A hA, multCompound_one]
  exact Matrix.inv_eq_right_inv hmul

/-- First-order multiplicative compound identifies `A^{(1)}` with `A` via `lexEmbEquiv`. -/
theorem multCompound_one_order_apply {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin (m.choose 1)) (j : Fin (n.choose 1)) :
    multCompound 1 A i j = A (lexEmbEquiv 1 m i 0) (lexEmbEquiv 1 n j 0) := by
  rw [multCompound_apply, Matrix.det_unique]
  rfl

/-! ### Additive compound matrix (Definition 2, `def:add_comp`) -/

/-- The `k`-additive compound matrix `A^{[k]} := d/dε (I_n + ε A)^{(k)} |_{ε = 0}`
(Definition 2, `def:add_comp`), defined uniformly over `𝕜` (`ℝ` or `ℂ` via `[RCLike 𝕜]`). -/
noncomputable def addCompound (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 :=
  Matrix.of fun i j ↦ deriv (fun ε : 𝕜 ↦ multCompound k (1 + ε • A) i j) 0

/-- Definitional equation for `addCompound`. -/
theorem addCompound_def (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k A =
      Matrix.of fun i j ↦ deriv (fun ε : 𝕜 ↦ multCompound k (1 + ε • A) i j) 0 := by rfl

/-- Entrywise derivative formula for `addCompound k A`. -/
@[simp]
theorem addCompound_apply (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose k)) :
    addCompound k A i j = deriv (fun ε : 𝕜 ↦ multCompound k (1 + ε • A) i j) 0 := by rfl

/-! ### Index signatures, complements, and the anti-diagonal matrix `U(k, n)` (Definition 3) -/

/-- The 1-indexed signature `s(α) = (-1)^{α₁ + … + αₖ}` of `α : Fin k ↪o Fin n`. -/
def idxSign {k n : ℕ} (α : Fin k ↪o Fin n) : ℤ :=
  (-1 : ℤ) ^ (∑ m : Fin k, ((α m).val + 1))

/-- Definitional equation for `idxSign`. -/
theorem idxSign_def {k n : ℕ} (α : Fin k ↪o Fin n) :
    idxSign α = (-1 : ℤ) ^ (∑ m : Fin k, ((α m).val + 1)) := by rfl

/-- The square of any index signature is `1`. -/
@[simp]
theorem idxSign_mul_self {k n : ℕ} (α : Fin k ↪o Fin n) :
    idxSign α * idxSign α = 1 := by
  rw [idxSign_def, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Cast of `idxSign α * idxSign α` to any ring is `1`. -/
@[simp]
theorem idxSign_cast_mul_self {k n : ℕ} {R : Type*} [Ring R] (α : Fin k ↪o Fin n) :
    (idxSign α : R) * (idxSign α : R) = 1 := by
  rw [← Int.cast_mul, idxSign_mul_self, Int.cast_one]

private lemma card_compl_image_emb {k n : ℕ} (α : Fin k ↪o Fin n) :
    (Finset.univ \ Finset.image α Finset.univ).card = n - k := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ α.injective, Finset.card_univ, Fintype.card_fin]

/-- The strictly increasing complement `ᾱ ∈ Q(n - k, n)` of `α ∈ Q(k, n)` (Section 3). -/
noncomputable def complEmb {k n : ℕ} (α : Fin k ↪o Fin n) : Fin (n - k) ↪o Fin n :=
  ((Finset.univ \ Finset.image α Finset.univ).orderEmbOfFin (card_compl_image_emb α))

/-- Range membership of the complement embedding `complEmb α`. -/
theorem mem_range_complEmb_iff {k n : ℕ} (α : Fin k ↪o Fin n) (x : Fin n) :
    x ∈ Set.range (complEmb α) ↔ x ∉ Set.range α := by
  simp [complEmb, Finset.range_orderEmbOfFin]

/-- The anti-diagonal sign-permutation matrix `U = U(k, n) ∈ {-1, 0, 1}^{r × r}`
(Definition 3, `def:U_matrices`, `eq:U_r`), with entries `u_{ij} = s(αʲ)` when `i + j = r - 1`
(0-indexed, i.e., `i + j + 1 = r`) and `0` otherwise. -/
noncomputable def dualityMatrix (k n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n.choose k)) (Fin (n.choose k)) R :=
  Matrix.of fun i j ↦
    if i.val + j.val + 1 = n.choose k then (idxSign (lexEmbEquiv k n j) : R) else 0

/-- Definitional equation for `dualityMatrix`. -/
theorem dualityMatrix_def (k n : ℕ) (R : Type*) [CommRing R] :
    dualityMatrix k n R =
      Matrix.of fun i j ↦
        if i.val + j.val + 1 = n.choose k then (idxSign (lexEmbEquiv k n j) : R) else 0 := by rfl

/-- Entrywise formula for `dualityMatrix k n R`. -/
@[simp]
theorem dualityMatrix_apply (k n : ℕ) (R : Type*) [CommRing R] (i j : Fin (n.choose k)) :
    dualityMatrix k n R i j =
      if i.val + j.val + 1 = n.choose k then (idxSign (lexEmbEquiv k n j) : R) else 0 := by rfl

/-- Index-reversal characterization for `Fin.rev`: `i.val + j.val + 1 = r ↔ i = j.rev`. -/
theorem add_val_add_one_eq_iff_eq_rev {r : ℕ} (i j : Fin r) :
    i.val + j.val + 1 = r ↔ i = j.rev := by
  constructor
  · intro h
    ext
    simp only [Fin.val_rev]
    omega
  · rintro rfl
    simp only [Fin.val_rev]
    omega

/-- Orthogonality of `U(k, n)`: `Uᵀ * U = I_r` (`root.tex:884`). -/
@[simp]
theorem dualityMatrix_transpose_mul_self (k n : ℕ) (R : Type*) [CommRing R] :
    (dualityMatrix k n R)ᵀ * dualityMatrix k n R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, dualityMatrix_apply, add_val_add_one_eq_iff_eq_rev]
  rw [Finset.sum_eq_single i.rev]
  · by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
      simp [hne, hij]
  · intro p _ hpi
    simp [hpi]
  · intro h
    exact absurd (Finset.mem_univ i.rev) h

/-- Orthogonality of `U(k, n)`: `U * Uᵀ = I_r` (`root.tex:884`). -/
@[simp]
theorem dualityMatrix_mul_transpose_self (k n : ℕ) (R : Type*) [CommRing R] :
    dualityMatrix k n R * (dualityMatrix k n R)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, dualityMatrix_apply, add_val_add_one_eq_iff_eq_rev]
  have hrev_eq : ∀ a b : Fin (n.choose k), a = b.rev ↔ b = a.rev := fun a b ↦ by
    constructor <;> rintro rfl <;> simp
  simp only [hrev_eq i, hrev_eq j]
  rw [Finset.sum_eq_single i.rev]
  · by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
      simp [hne, hij]
  · intro p _ hpi
    simp [hpi]
  · intro h
    exact absurd (Finset.mem_univ i.rev) h

/-- Explicit entrywise conjugation formula `(Uᵀ * B * U)_{ij} = s(αⁱ) s(αʲ) B_{rev i, rev j}`
(`eq:utu`, `root.tex:891`). -/
theorem dualityMatrix_conj_apply (k n : ℕ) {R : Type*} [CommRing R]
    (B : Matrix (Fin (n.choose k)) (Fin (n.choose k)) R) (i j : Fin (n.choose k)) :
    ((dualityMatrix k n R)ᵀ * B * dualityMatrix k n R) i j =
      (idxSign (lexEmbEquiv k n i) : R) * (idxSign (lexEmbEquiv k n j) : R) * B i.rev j.rev := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dualityMatrix_apply,
    add_val_add_one_eq_iff_eq_rev]
  rw [Finset.sum_eq_single j.rev]
  · rw [Finset.sum_eq_single i.rev]
    · simp only [↓reduceIte]
      ring
    · intro p _ hpi
      simp [hpi]
    · intro h
      exact absurd (Finset.mem_univ i.rev) h
  · intro q _ hqj
    simp [hqj]
  · intro h
    exact absurd (Finset.mem_univ j.rev) h

/-- The reversal permutation on `Fin r`. -/
def revPerm (r : ℕ) : Equiv.Perm (Fin r) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp]
theorem revPerm_apply (r : ℕ) (i : Fin r) : revPerm r i = i.rev := by rfl

/-- The permutation matrix associated to a permutation `σ : Equiv.Perm m`. -/
def permMatrix {m : Type*} [DecidableEq m] (σ : Equiv.Perm m) (R : Type*) [Zero R] [One R] :
    Matrix m m R :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

/-- Definitional equation for `permMatrix`. -/
theorem permMatrix_def {m : Type*} [DecidableEq m] (σ : Equiv.Perm m) (R : Type*)
    [Zero R] [One R] :
    permMatrix σ R = Matrix.of fun i j ↦ if i = σ j then 1 else 0 := by rfl

@[simp]
theorem permMatrix_apply {m : Type*} [DecidableEq m] (σ : Equiv.Perm m) (R : Type*)
    [Zero R] [One R] (i j : m) :
    permMatrix σ R i j = if i = σ j then 1 else 0 := by rfl

/-- Factorization of `U(k, n)` as a permutation matrix times a diagonal signature matrix. -/
theorem dualityMatrix_eq_perm_mul_diagonal (k n : ℕ) (R : Type*) [CommRing R] :
    dualityMatrix k n R =
      permMatrix (revPerm (n.choose k)) R *
        Matrix.diagonal (fun j : Fin (n.choose k) ↦ (idxSign (lexEmbEquiv k n j) : R)) := by
  ext i j
  simp only [dualityMatrix_apply, Matrix.mul_diagonal, add_val_add_one_eq_iff_eq_rev,
    permMatrix_apply, revPerm_apply]
  by_cases h : i = j.rev <;> simp [h]

/-! ### Scaled logarithmic norms, conjugate exponents, and `τ_{p,k}` (Definition 4) -/

/-- Scaled logarithmic norm `μ_H(A) := μ(H A H⁻¹)` (`eq:weight_mat_meas`). -/
noncomputable def scaledLogNorm {m : Type*} [Fintype m] [DecidableEq m]
    (μ : Matrix m m ℝ → ℝ) (H A : Matrix m m ℝ) : ℝ :=
  μ (H * A * H⁻¹)

/-- Definitional equation for `scaledLogNorm`. -/
theorem scaledLogNorm_def {m : Type*} [Fintype m] [DecidableEq m]
    (μ : Matrix m m ℝ → ℝ) (H A : Matrix m m ℝ) :
    scaledLogNorm μ H A = μ (H * A * H⁻¹) := by rfl

/-- Scaled `ℓ^p` matrix logarithmic norm `μ_{p,H}(A) := μ_p(H A H⁻¹)`. -/
noncomputable def scaledLpLogNorm {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (H A : Matrix m m ℝ) : ℝ :=
  Matrix.lpLogNorm p (H * A * H⁻¹)

/-- Definitional equation for `scaledLpLogNorm`. -/
theorem scaledLpLogNorm_def {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (H A : Matrix m m ℝ) :
    scaledLpLogNorm p H A = Matrix.lpLogNorm p (H * A * H⁻¹) := by rfl

@[simp]
theorem scaledLpLogNorm_one {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix m m ℝ) :
    scaledLpLogNorm p 1 A = Matrix.lpLogNorm p A := by
  simp [scaledLpLogNorm]

/-- Scaled `ℓ^p` induced operator norm `‖A‖_{p,H} := ‖H A H⁻¹‖_p`. -/
noncomputable def scaledLpOpNorm {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (H A : Matrix m m ℝ) : ℝ :=
  ‖Matrix.toLpCLM p (H * A * H⁻¹)‖

/-- Definitional equation for `scaledLpOpNorm`. -/
theorem scaledLpOpNorm_def {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (H A : Matrix m m ℝ) :
    scaledLpOpNorm p H A = ‖Matrix.toLpCLM p (H * A * H⁻¹)‖ := by rfl

/-- Hölder conjugate exponent `q` satisfying `p⁻¹ + q⁻¹ = 1` for `p ∈ [1, ∞]`. -/
noncomputable def conjExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 1 then ∞ else if p = ∞ then 1 else p / (p - 1)

/-- Definitional equation for `conjExp`. -/
theorem conjExp_def (p : ℝ≥0∞) :
    conjExp p = if p = 1 then ∞ else if p = ∞ then 1 else p / (p - 1) := by rfl

/-- The Hölder conjugate exponent of `p ≥ 1` satisfies `1 ≤ conjExp p`. -/
theorem one_le_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ conjExp p := by
  unfold conjExp
  by_cases h1 : p = 1
  · simp [h1]
  · by_cases htop : p = ∞
    · simp [htop]
    · simp only [h1, htop, ↓reduceIte]
      have hsub_ne_zero : p - 1 ≠ 0 := by
        intro hzero
        exact h1 (le_antisymm (tsub_eq_zero_iff_le.mp hzero) hp)
      have hsub_ne_top : p - 1 ≠ ∞ := ne_top_of_le_ne_top htop tsub_le_self
      rw [ENNReal.le_div_iff_mul_le (Or.inl hsub_ne_zero) (Or.inl hsub_ne_top), one_mul]
      exact tsub_le_self

@[simp]
theorem conjExp_one : conjExp 1 = ∞ := by simp [conjExp]

@[simp]
theorem conjExp_top : conjExp ∞ = 1 := by simp [conjExp]

@[simp]
theorem conjExp_two : conjExp 2 = 2 := by
  simp only [conjExp]
  have h1 : (2 : ℝ≥0∞) ≠ 1 := by norm_num
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := by simp
  simp only [h1, h2, ↓reduceIte]
  have hsub : (2 : ℝ≥0∞) - 1 = 1 := by
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  rw [hsub, div_one]

/-- The `k`-shifted logarithmic norm `τ_{p,k}(A) := tr(A) + (n - k) μ_{q,T}(-A)`
(Definition 4, `def:deftau`, `eq:deftau`), where `q = conjExp p`. -/
noncomputable def shiftedLogNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  A.trace + ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T (-A)

/-- Definitional equation for `shiftedLogNorm`. -/
theorem shiftedLogNorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T A : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    shiftedLogNorm p k T A =
      A.trace + ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T (-A) := by rfl

/-! ### Infinitesimal `k`-contraction condition (`eq:infik`) -/

/-- The infinitesimal sufficient condition for `k`-contraction with rate `η > 0` on `Ω ⊆ ℝⁿ`
(`eq:infik`, `root.tex:700-702`): `μ(J^{[k]}(t, x)) ≤ -η` for all `t ≥ 0` and `x ∈ Ω`. -/
def IsInfinitesimalKContracting (k : ℕ) {n : ℕ}
    (μ : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ → ℝ)
    (J : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (Fin n → ℝ)) (η : ℝ) : Prop :=
  0 < η ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, μ (addCompound k (J t x)) ≤ -η

/-- Definitional equation for `IsInfinitesimalKContracting`. -/
theorem isInfinitesimalKContracting_def (k : ℕ) {n : ℕ}
    (μ : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ → ℝ)
    (J : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (Fin n → ℝ)) (η : ℝ) :
    IsInfinitesimalKContracting k μ J Ω η =
      (0 < η ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, μ (addCompound k (J t x)) ≤ -η) := by rfl

/-- Characterization of `IsInfinitesimalKContracting`. -/
theorem isInfinitesimalKContracting_iff {k n : ℕ}
    {μ : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ → ℝ}
    {J : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Set (Fin n → ℝ)} {η : ℝ} :
    IsInfinitesimalKContracting k μ J Ω η ↔
      0 < η ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, μ (addCompound k (J t x)) ≤ -η := by rfl

end Papers.arxiv_2209_01046
