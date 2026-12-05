module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Boumuki, "An example of a domain
   in a complex flag manifold", arXiv:2208.02158 (v1), https://arxiv.org/abs/2208.02158. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.Algebra.Lie.Symplectic.Killing
public import TauCeti.Topology.Algebra.SymplecticGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Algebraic Flag Subalgebras and Subgroups for Boumuki's Counterexample

This module formalizes the complex symplectic Lie algebra $\mathfrak{sp}(2, \mathbb{C})$,
the Borel and parabolic Lie subalgebras $\mathfrak{b}, \mathfrak{q} \subset
\mathfrak{sp}(2, \mathbb{C})$, and their normalizers $B, Q \subset Sp(2, \mathbb{C})$ from
Nobutaka Boumuki, *An example of a domain in a complex flag manifold* (`arXiv:2208.02158v1`,
Section 1 and Example 1), using Mathlib's canonical symplectic
group `Matrix.symplecticGroup (Fin 2) ℂ` and Lie algebra
`LieAlgebra.Symplectic.sp (Fin 2) ℂ` indexed by `Fin 2 ⊕ Fin 2`.

## Main declarations

- `Papers.«arxiv-2208.02158».V₁`, `Papers.«arxiv-2208.02158».V₂`: the standard isotropic flag
  `V₁ ≤ V₂` in `ℂ⁴` (`Fin 2 ⊕ Fin 2 → ℂ`).
- `Papers.«arxiv-2208.02158».blockDiagSymp`: embedding `Matrix (Fin 2) (Fin 2) ℂ` pairs acting on
  the `(e₁, e₃)` and `(e₂, e₄)` symplectic coordinate planes.
- `Papers.«arxiv-2208.02158».bAlg`, `Papers.«arxiv-2208.02158».qAlg`: the Borel and parabolic
  complex Lie subalgebras $\mathfrak{b} \subset \mathfrak{q} \subset \mathfrak{sp}(2, \mathbb{C})$,
  with parametric and flag-invariance characterizations.
- `Papers.«arxiv-2208.02158».isSemisimple_sp2`: semisimplicity of $\mathfrak{sp}(2, \mathbb{C})$.
- `Papers.«arxiv-2208.02158».B`, `Papers.«arxiv-2208.02158».Q`: normalizers of $\mathfrak{b}$
  and $\mathfrak{q}$ in $Sp(2, \mathbb{C})$, with flag-invariance and block characterizations,
  closedness, `(c1)` `B ≤ Q`, and `Q < ⊤`.
-/

public section

namespace Papers.arxiv_2208_02158

open Matrix

/-- Abbreviation for `4 × 4` complex matrices on the symplectic basis `Fin 2 ⊕ Fin 2`. -/
abbrev Mat4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-- Abbreviation for `Sp(2, ℂ) = Matrix.symplecticGroup (Fin 2) ℂ`. -/
abbrev Sp2C := Matrix.symplecticGroup (Fin 2) ℂ

/-- Abbreviation for `sp(2, ℂ) = LieAlgebra.Symplectic.sp (Fin 2) ℂ`. -/
abbrev sp2C := LieAlgebra.Symplectic.sp (Fin 2) ℂ

/-! ### Canonical basis, flag subspaces, and block-diagonal symplectic embeddings -/

/-- The standard basis vector `eᵢ` in `Fin 2 ⊕ Fin 2 → ℂ`. -/
def stdBasis (i : Fin 2 ⊕ Fin 2) : Fin 2 ⊕ Fin 2 → ℂ :=
  Pi.single i 1

@[simp]
theorem stdBasis_apply (i j : Fin 2 ⊕ Fin 2) :
    stdBasis i j = if j = i then 1 else 0 := by
  rw [stdBasis, Pi.single_apply]

/-- The 1-dimensional isotropic subspace spanned by `e₃` (`Sum.inr 0`). -/
def V₁ : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ) :=
  Submodule.span ℂ {stdBasis (.inr 0)}

/-- The 2-dimensional isotropic subspace spanned by `e₃, e₄` (`Sum.inr 0`, `Sum.inr 1`). -/
def V₂ : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ) :=
  Submodule.span ℂ {stdBasis (.inr 0), stdBasis (.inr 1)}

/-- Membership characterization for the 1-dimensional flag subspace `V₁`. -/
@[simp]
theorem mem_V₁_iff {v : Fin 2 ⊕ Fin 2 → ℂ} :
    v ∈ V₁ ↔ v (.inl 0) = 0 ∧ v (.inl 1) = 0 ∧ v (.inr 1) = 0 := by
  rw [V₁, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · rintro ⟨h0, h1, h3⟩
    refine ⟨v (.inr 0), funext fun i ↦ ?_⟩
    rcases i with a | a <;> fin_cases a <;> simp [h0, h1, h3]

/-- Membership characterization for the 2-dimensional flag subspace `V₂`. -/
@[simp]
theorem mem_V₂_iff {v : Fin 2 ⊕ Fin 2 → ℂ} :
    v ∈ V₂ ↔ v (.inl 0) = 0 ∧ v (.inl 1) = 0 := by
  rw [V₂, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h0, h1⟩
    refine ⟨v (.inr 0), v (.inr 1), funext fun i ↦ ?_⟩
    rcases i with a | a <;> fin_cases a <;> simp [h0, h1]

/-- The standard isotropic flag satisfies `V₁ ≤ V₂`. -/
theorem V₁_le_V₂ : V₁ ≤ V₂ := by
  intro v hv
  rw [mem_V₁_iff] at hv
  rw [mem_V₂_iff]
  exact ⟨hv.1, hv.2.1⟩

/-- The `4 × 4` block matrix acting by `A` on `{inl 0, inr 0}` and `B` on `{inl 1, inr 1}`. -/
def blockDiagSymp (A B : Matrix (Fin 2) (Fin 2) ℂ) : Mat4 :=
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => A 0 0
    | .inl 0, .inr 0 => A 0 1
    | .inr 0, .inl 0 => A 1 0
    | .inr 0, .inr 0 => A 1 1
    | .inl 1, .inl 1 => B 0 0
    | .inl 1, .inr 1 => B 0 1
    | .inr 1, .inl 1 => B 1 0
    | .inr 1, .inr 1 => B 1 1
    | _, _ => 0

/-- Entrywise evaluation formula for `blockDiagSymp`. -/
theorem blockDiagSymp_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2 ⊕ Fin 2) :
    blockDiagSymp A B i j = match i, j with
      | .inl 0, .inl 0 => A 0 0
      | .inl 0, .inr 0 => A 0 1
      | .inr 0, .inl 0 => A 1 0
      | .inr 0, .inr 0 => A 1 1
      | .inl 1, .inl 1 => B 0 0
      | .inl 1, .inr 1 => B 0 1
      | .inr 1, .inl 1 => B 1 0
      | .inr 1, .inr 1 => B 1 1
      | _, _ => 0 := by
  rw [blockDiagSymp, Matrix.of_apply]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> rfl

@[simp]
theorem blockDiagSymp_apply_zero_zero (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inl 0) (.inl 0) = A 0 0 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_apply_zero_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inl 0) (.inr 0) = A 0 1 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_apply_two_zero (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inr 0) (.inl 0) = A 1 0 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_apply_two_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inr 0) (.inr 0) = A 1 1 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_apply_one_one (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inl 1) (.inl 1) = B 0 0 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_apply_one_three (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inl 1) (.inr 1) = B 0 1 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_apply_three_one (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inr 1) (.inl 1) = B 1 0 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_apply_three_three (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A B (.inr 1) (.inr 1) = B 1 1 := by rw [blockDiagSymp_apply]; rfl

@[simp]
theorem blockDiagSymp_one : blockDiagSymp 1 1 = 1 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [blockDiagSymp_apply]

@[simp]
theorem blockDiagSymp_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A₁ B₁ * blockDiagSymp A₂ B₂ = blockDiagSymp (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [blockDiagSymp_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

@[simp]
theorem blockDiagSymp_add (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagSymp A₁ B₁ + blockDiagSymp A₂ B₂ = blockDiagSymp (A₁ + A₂) (B₁ + B₂) := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [blockDiagSymp_apply]

@[simp]
theorem blockDiagSymp_smul (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockDiagSymp A B = blockDiagSymp (c • A) (c • B) := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [blockDiagSymp_apply]

@[simp]
theorem blockDiagSymp_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagSymp A B)ᴴ = blockDiagSymp Aᴴ Bᴴ := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [blockDiagSymp_apply, Matrix.conjTranspose_apply]

@[simp]
theorem blockDiagSymp_transpose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagSymp A B)ᵀ = blockDiagSymp Aᵀ Bᵀ := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [blockDiagSymp_apply]

/-- `blockDiagSymp` is injective in both `2 × 2` blocks simultaneously. -/
theorem blockDiagSymp_injective : Function.Injective2 blockDiagSymp := by
  intro A₁ B₁ A₂ B₂ h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j
  · simpa using congrFun (congrFun h (.inl 0)) (.inl 0)
  · simpa using congrFun (congrFun h (.inl 0)) (.inr 0)
  · simpa using congrFun (congrFun h (.inr 0)) (.inl 0)
  · simpa using congrFun (congrFun h (.inr 0)) (.inr 0)
  · simpa using congrFun (congrFun h (.inl 1)) (.inl 1)
  · simpa using congrFun (congrFun h (.inl 1)) (.inr 1)
  · simpa using congrFun (congrFun h (.inr 1)) (.inl 1)
  · simpa using congrFun (congrFun h (.inr 1)) (.inr 1)

/-- `blockDiagSymp` is continuous in the pair of `2 × 2` complex matrix blocks. -/
theorem continuous_blockDiagSymp :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
      blockDiagSymp p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have hc1 (a b : Fin 2) :
      Continuous (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ p.1 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  have hc2 (a b : Fin 2) :
      Continuous (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ p.2 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    first
    | simpa [blockDiagSymp_apply] using continuous_const
    | simpa [blockDiagSymp_apply] using hc1 0 0
    | simpa [blockDiagSymp_apply] using hc1 0 1
    | simpa [blockDiagSymp_apply] using hc1 1 0
    | simpa [blockDiagSymp_apply] using hc1 1 1
    | simpa [blockDiagSymp_apply] using hc2 0 0
    | simpa [blockDiagSymp_apply] using hc2 0 1
    | simpa [blockDiagSymp_apply] using hc2 1 0
    | simpa [blockDiagSymp_apply] using hc2 1 1

/-- Membership in `Sp(2, ℂ)` for `blockDiagSymp A B` holds iff both `2 × 2` blocks have
determinant `1`. -/
theorem blockDiagSymp_mem_symplecticGroup_iff {A B : Matrix (Fin 2) (Fin 2) ℂ} :
    blockDiagSymp A B ∈ Sp2C ↔ A.det = 1 ∧ B.det = 1 := by
  rw [SymplecticGroup.mem_iff']
  constructor
  · intro h
    have h02 := congrFun (congrFun h (.inl 0)) (.inr 0)
    have h13 := congrFun (congrFun h (.inl 1)) (.inr 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      blockDiagSymp_apply] at h02 h13
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    constructor
    · linear_combination -h02
    · linear_combination -h13
  · rintro ⟨hA, hB⟩
    rw [Matrix.det_fin_two] at hA hB
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J,
        blockDiagSymp_apply]
    · ring
    · ring
    · linear_combination -hA
    · linear_combination -hB
    · linear_combination hA
    · linear_combination hB
    · ring
    · ring

/-- Membership in `sp(2, ℂ)` for `blockDiagSymp A B` holds iff both `2 × 2` blocks are
traceless. -/
theorem blockDiagSymp_mem_sp_iff {A B : Matrix (Fin 2) (Fin 2) ℂ} :
    blockDiagSymp A B ∈ sp2C ↔ A.trace = 0 ∧ B.trace = 0 := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  constructor
  · rintro ⟨_, _, h⟩
    have h0 := h 0 0
    have h1 := h 1 1
    simp only [blockDiagSymp_apply] at h0 h1
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    exact ⟨by rw [h0, add_neg_cancel], by rw [h1, add_neg_cancel]⟩
  · rintro ⟨hA, hB⟩
    rw [Matrix.trace_fin_two] at hA hB
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp [blockDiagSymp_apply]
    · linear_combination hA
    · linear_combination hB

/-! ### The Lie subalgebras `bAlg`, `qAlg`, and `sp(2, ℂ)` semisimplicity -/

/-- The Borel Lie subalgebra $\mathfrak{b} \subset \mathfrak{sp}(2, \mathbb{C})$, consisting of
symplectic matrices stabilizing the standard isotropic flag `V₁ ⊂ V₂`. -/
def bAlg : LieSubalgebra ℂ sp2C where
  carrier := {X | (X : Mat4) (.inl 0) (.inr 0) = 0 ∧
    (X : Mat4) (.inl 0) (.inr 1) = 0 ∧
    (X : Mat4) (.inl 1) (.inr 1) = 0 ∧
    (X : Mat4) (.inl 0) (.inl 1) = 0}
  add_mem' {X Y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
    by simp [hx.2.2.1, hy.2.2.1], by simp [hx.2.2.2, hy.2.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2]⟩
  lie_mem' {X Y} hX hY := by
    obtain ⟨hX12_sym, _, hXd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    obtain ⟨hY12_sym, _, hYd⟩ := (Matrix.mem_symplecticLieAlgebra_iff Y.1).mp Y.2
    have hX32 : X.1 (.inr 1) (.inr 0) = 0 := by rw [hXd 1 0, hX.2.2.2, neg_zero]
    have hY32 : Y.1 (.inr 1) (.inr 0) = 0 := by rw [hYd 1 0, hY.2.2.2, neg_zero]
    have hX12 : X.1 (.inl 1) (.inr 0) = 0 := (hX12_sym 0 1).symm.trans hX.2.1
    have hY12 : Y.1 (.inl 1) (.inr 0) = 0 := (hY12_sym 0 1).symm.trans hY.2.1
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
        hX32, hY32, hX12, hY12]

@[simp]
theorem mem_bAlg_iff {X : sp2C} :
    X ∈ bAlg ↔ (X : Mat4) (.inl 0) (.inr 0) = 0 ∧
      (X : Mat4) (.inl 0) (.inr 1) = 0 ∧
      (X : Mat4) (.inl 1) (.inr 1) = 0 ∧
      (X : Mat4) (.inl 0) (.inl 1) = 0 :=
  Iff.rfl

/-- Explicit 6-parameter matrix form of elements of `bAlg`. -/
theorem mem_bAlg_iff_params {X : sp2C} :
    X ∈ bAlg ↔ ∃ z₁ z₂ w₁ w₂ w₃ w₄ : ℂ,
      (X : Mat4) = Matrix.of fun i j ↦ match i, j with
        | .inl 0, .inl 0 => z₁
        | .inl 1, .inl 0 => w₁
        | .inl 1, .inl 1 => z₂
        | .inr 0, .inl 0 => w₂
        | .inr 0, .inl 1 => w₃
        | .inr 0, .inr 0 => -z₁
        | .inr 0, .inr 1 => -w₁
        | .inr 1, .inl 0 => w₃
        | .inr 1, .inl 1 => w₄
        | .inr 1, .inr 1 => -z₂
        | _, _ => 0 := by
  constructor
  · intro hX
    obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    refine ⟨X.1 (.inl 0) (.inl 0), X.1 (.inl 1) (.inl 1), X.1 (.inl 1) (.inl 0),
      X.1 (.inr 0) (.inl 0), X.1 (.inr 0) (.inl 1), X.1 (.inr 1) (.inl 1), ?_⟩
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, h12 1 0, h21 1 0, hd 0 0, hd 0 1, hd 1 0, hd 1 1]
  · rintro ⟨z₁, z₂, w₁, w₂, w₃, w₄, h⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h]

/-- Flag-invariance characterization of `bAlg`: `X ∈ bAlg` iff `X` preserves `V₁` and `V₂`. -/
theorem mem_bAlg_iff_invariant {X : sp2C} :
    X ∈ bAlg ↔ (∀ v ∈ V₁, (X : Mat4) *ᵥ v ∈ V₁) ∧
      (∀ v ∈ V₂, (X : Mat4) *ᵥ v ∈ V₂) := by
  constructor
  · intro hX
    obtain ⟨z₁, z₂, w₁, w₂, w₃, w₄, h⟩ := mem_bAlg_iff_params.mp hX
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [mem_V₁_iff] at hv ⊢
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          h, hv.1, hv.2.1, hv.2.2]
    · rw [mem_V₂_iff] at hv ⊢
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h, hv.1, hv.2]
  · rintro ⟨hV₁, hV₂⟩
    have h1 := mem_V₁_iff.mp (hV₁ (stdBasis (.inr 0)) (Submodule.subset_span rfl))
    have h2 := mem_V₂_iff.mp (hV₂ (stdBasis (.inr 1))
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    simp only [Matrix.mulVec, dotProduct, stdBasis_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2
    obtain ⟨_, _, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    have h01 : X.1 (.inl 0) (.inl 1) = 0 := by
      have h' := h1.2.2
      rw [hd 1 0, neg_eq_zero] at h'
      exact h'
    exact ⟨h1.1, h2.1, h2.2, h01⟩

/-- The parabolic Lie subalgebra $\mathfrak{q} \subset \mathfrak{sp}(2, \mathbb{C})$, consisting
of symplectic matrices stabilizing the 1-dimensional isotropic line `V₁`. -/
def qAlg : LieSubalgebra ℂ sp2C where
  carrier := {X | (X : Mat4) (.inl 0) (.inr 0) = 0 ∧
    (X : Mat4) (.inl 0) (.inr 1) = 0 ∧
    (X : Mat4) (.inl 0) (.inl 1) = 0}
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩
  lie_mem' {X Y} hX hY := by
    obtain ⟨hX12, _, hXd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    obtain ⟨hY12, _, hYd⟩ := (Matrix.mem_symplecticLieAlgebra_iff Y.1).mp Y.2
    have hX32 : X.1 (.inr 1) (.inr 0) = 0 := by rw [hXd 1 0, hX.2.2, neg_zero]
    have hY32 : Y.1 (.inr 1) (.inr 0) = 0 := by rw [hYd 1 0, hY.2.2, neg_zero]
    have hX12' : X.1 (.inl 1) (.inr 0) = 0 := (hX12 0 1).symm.trans hX.2.1
    have hY12' : Y.1 (.inl 1) (.inr 0) = 0 := (hY12 0 1).symm.trans hY.2.1
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2, hX32, hY32, hX12', hY12']

@[simp]
theorem mem_qAlg_iff {X : sp2C} :
    X ∈ qAlg ↔ (X : Mat4) (.inl 0) (.inr 0) = 0 ∧
      (X : Mat4) (.inl 0) (.inr 1) = 0 ∧
      (X : Mat4) (.inl 0) (.inl 1) = 0 :=
  Iff.rfl

/-- Explicit 7-parameter matrix form of elements of `qAlg`. -/
theorem mem_qAlg_iff_params {X : sp2C} :
    X ∈ qAlg ↔ ∃ z₁ z₂ z₃ z₄ w₁ w₂ w₃ : ℂ,
      (X : Mat4) = Matrix.of fun i j ↦ match i, j with
        | .inl 0, .inl 0 => z₁
        | .inl 1, .inl 0 => w₁
        | .inl 1, .inl 1 => z₂
        | .inl 1, .inr 1 => z₃
        | .inr 0, .inl 0 => w₂
        | .inr 0, .inl 1 => w₃
        | .inr 0, .inr 0 => -z₁
        | .inr 0, .inr 1 => -w₁
        | .inr 1, .inl 0 => w₃
        | .inr 1, .inl 1 => z₄
        | .inr 1, .inr 1 => -z₂
        | _, _ => 0 := by
  constructor
  · intro hX
    obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    refine ⟨X.1 (.inl 0) (.inl 0), X.1 (.inl 1) (.inl 1), X.1 (.inl 1) (.inr 1),
      X.1 (.inr 1) (.inl 1), X.1 (.inl 1) (.inl 0), X.1 (.inr 0) (.inl 0),
      X.1 (.inr 0) (.inl 1), ?_⟩
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [hX.1, hX.2.1, hX.2.2, h12 1 0, h21 1 0, hd 0 0, hd 0 1, hd 1 0, hd 1 1]
  · rintro ⟨z₁, z₂, z₃, z₄, w₁, w₂, w₃, h⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h]

/-- Flag-invariance characterization of `qAlg`: `X ∈ qAlg` iff `X` preserves `V₁`. -/
theorem mem_qAlg_iff_invariant {X : sp2C} :
    X ∈ qAlg ↔ ∀ v ∈ V₁, (X : Mat4) *ᵥ v ∈ V₁ := by
  constructor
  · intro hX v hv
    obtain ⟨z₁, z₂, z₃, z₄, w₁, w₂, w₃, h⟩ := mem_qAlg_iff_params.mp hX
    rw [mem_V₁_iff] at hv ⊢
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        h, hv.1, hv.2.1, hv.2.2]
  · intro hV₁
    have h1 := mem_V₁_iff.mp (hV₁ (stdBasis (.inr 0)) (Submodule.subset_span rfl))
    simp only [Matrix.mulVec, dotProduct, stdBasis_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    obtain ⟨h12, _, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    exact ⟨h1.1, (h12 0 1).trans h1.2.1, by rw [← neg_eq_zero, ← hd 1 0]; exact h1.2.2⟩

/-- `bAlg` is contained in `qAlg`. -/
theorem bAlg_le_qAlg : bAlg ≤ qAlg :=
  fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.2⟩

/-- `qAlg` is a proper Lie subalgebra of `sp(2, ℂ)`. -/
theorem qAlg_lt_top : qAlg < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hmem : (⟨single (.inl 0) (.inr 0) 1, single_inl_inr_mem_sp 0⟩ : sp2C) ∈ qAlg :=
    h ▸ LieSubalgebra.mem_top _
  have h0 := hmem.1
  simp at h0

/-- The complex symplectic Lie algebra $\mathfrak{sp}(2, \mathbb{C})$ is semisimple. -/
theorem isSemisimple_sp2 : LieAlgebra.IsSemisimple ℂ sp2C :=
  inferInstance

/-! ### Conjugation action `sympAd`, normalizers `B`, `Q`, and flag characterizations -/

private lemma coe_inv_mul (g : Sp2C) : ((g⁻¹ : Sp2C) : Mat4) * (g : Mat4) = 1 := by
  rw [← Submonoid.coe_mul, inv_mul_cancel]
  rfl

private lemma coe_mul_inv (g : Sp2C) : (g : Mat4) * ((g⁻¹ : Sp2C) : Mat4) = 1 := by
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  rfl

private lemma conj_mem_sp {g : Sp2C} {X : sp2C} :
    (g : Mat4) * X.1 * (g⁻¹ : Sp2C) ∈ sp2C := by
  have hX := LieAlgebra.Symplectic.mul_J_add_J_mul_transpose_eq_zero X.2
  rw [LieAlgebra.Symplectic.mem_sp_iff_mul_J_add_J_mul_transpose_eq_zero]
  rw [SymplecticGroup.coe_inv]
  have h1 : (g : Mat4) * X.1 * (-J (Fin 2) ℂ * (g : Mat4)ᵀ * J (Fin 2) ℂ) * J (Fin 2) ℂ =
      (g : Mat4) * (X.1 * J (Fin 2) ℂ) * (g : Mat4)ᵀ := by
    calc (g : Mat4) * X.1 * (-J (Fin 2) ℂ * (g : Mat4)ᵀ * J (Fin 2) ℂ) * J (Fin 2) ℂ
        = (g : Mat4) * X.1 * (-J (Fin 2) ℂ) * (g : Mat4)ᵀ * (J (Fin 2) ℂ * J (Fin 2) ℂ) := by
          noncomm_ring
      _ = (g : Mat4) * X.1 * (-J (Fin 2) ℂ) * (g : Mat4)ᵀ * (-1) := by rw [J_squared (Fin 2) ℂ]
      _ = (g : Mat4) * (X.1 * J (Fin 2) ℂ) * (g : Mat4)ᵀ := by noncomm_ring
  have h2 : J (Fin 2) ℂ *
      ((g : Mat4) * X.1 * (-J (Fin 2) ℂ * (g : Mat4)ᵀ * J (Fin 2) ℂ))ᵀ =
      (g : Mat4) * (J (Fin 2) ℂ * (X.1)ᵀ) * (g : Mat4)ᵀ := by
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_mul, J_transpose,
      transpose_transpose, transpose_neg, J_transpose, neg_neg]
    calc J (Fin 2) ℂ * (-J (Fin 2) ℂ * ((g : Mat4) * J (Fin 2) ℂ) * ((X.1)ᵀ * (g : Mat4)ᵀ))
        = -(J (Fin 2) ℂ * J (Fin 2) ℂ) * ((g : Mat4) * (J (Fin 2) ℂ * (X.1)ᵀ) * (g : Mat4)ᵀ) := by
          simp only [Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
      _ = (g : Mat4) * (J (Fin 2) ℂ * (X.1)ᵀ) * (g : Mat4)ᵀ := by
          rw [J_squared (Fin 2) ℂ, neg_neg, one_mul]
  rw [h1, h2]
  calc (g : Mat4) * (X.1 * J (Fin 2) ℂ) * (g : Mat4)ᵀ +
        (g : Mat4) * (J (Fin 2) ℂ * (X.1)ᵀ) * (g : Mat4)ᵀ
      = (g : Mat4) * (X.1 * J (Fin 2) ℂ + J (Fin 2) ℂ * (X.1)ᵀ) * (g : Mat4)ᵀ := by
          noncomm_ring
    _ = 0 := by rw [hX]; simp

/-- Adjoint conjugation action of `Sp(2, ℂ)` on `sp(2, ℂ)`. -/
def sympAd (g : Sp2C) : sp2C →ₗ[ℂ] sp2C where
  toFun X := ⟨(g : Mat4) * X.1 * (g⁻¹ : Sp2C), conj_mem_sp⟩
  map_add' _ _ := by ext1; simp [mul_add, add_mul]
  map_smul' _ _ := by ext1; simp

@[simp]
theorem coe_sympAd_apply (g : Sp2C) (X : sp2C) :
    ((sympAd g X : sp2C) : Mat4) = (g : Mat4) * X.1 * (g⁻¹ : Sp2C) := by
  rw [sympAd]
  rfl

/-- `sympAd 1` is the identity on `sp(2, ℂ)`. -/
@[simp]
theorem sympAd_one (X : sp2C) : sympAd 1 X = X := by
  ext1; simp

/-- `sympAd` is a group action on `sp(2, ℂ)`. -/
theorem sympAd_mul (g h : Sp2C) (X : sp2C) :
    sympAd (g * h) X = sympAd g (sympAd h X) := by
  ext1; simp [mul_assoc]

/-- `sympAd g` is injective for every `g ∈ Sp(2, ℂ)`. -/
theorem sympAd_injective (g : Sp2C) : Function.Injective (sympAd g) := by
  intro X Y h
  have h' := congrArg (sympAd g⁻¹) h
  simpa only [← sympAd_mul, inv_mul_cancel, sympAd_one] using h'

private lemma bAlg_unique_line {v : Fin 2 ⊕ Fin 2 → ℂ}
    (hinv : ∀ X ∈ bAlg, (X : Mat4) *ᵥ v ∈ Submodule.span ℂ {v}) :
    v ∈ V₁ := by
  let H : sp2C := ⟨Matrix.diagonal (Sum.elim ![1, 2] ![-1, -2]), by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp⟩
  have hH_mem : H ∈ bAlg := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hinv H hH_mem)
  have hdiag : ∀ i, H.1 i i * v i = c * v i := fun i ↦ by
    have hi := congrFun hc i
    simpa [H, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm c] using hi.symm
  let X₁ : sp2C :=
    ⟨single (.inl 1) (.inl 0) 1 - single (.inr 0) (.inr 1) 1,
      single_inl_inl_sub_single_inr_inr_mem_sp 1 0⟩
  have hX₁_mem : X₁ ∈ bAlg := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [X₁]
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hinv X₁ hX₁_mem)
  let X₄ : sp2C := ⟨single (.inr 1) (.inl 1) 1, single_inr_inl_mem_sp 1⟩
  have hX₄_mem : X₄ ∈ bAlg := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [X₄]
  obtain ⟨c₄, hc₄⟩ := Submodule.mem_span_singleton.mp (hinv X₄ hX₄_mem)
  have hv1 : v (.inl 0) = 0 := by
    by_contra h0
    have hc_eq : c = 1 :=
      mul_right_cancel₀ h0 (by simpa [H] using (hdiag (.inl 0)).symm)
    have h2 : v (.inl 1) = 0 := by
      have h' := hdiag (.inl 1)
      rw [hc_eq] at h'
      simp only [H, diagonal_apply_eq, Sum.elim_inl, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_mul] at h'
      linear_combination h'
    have h3 : c₁ * v (.inl 0) = 0 := by
      have h' := congrFun hc₁ (.inl 0)
      simpa [X₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply] using h'
    have hc₁0 : c₁ = 0 := (mul_eq_zero.mp h3).resolve_right h0
    have h4 : v (.inl 0) = 0 := by
      have h' := congrFun hc₁ (.inl 1)
      simpa [X₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply, hc₁0, h2] using h'.symm
    exact h0 h4
  have hv2 : v (.inl 1) = 0 := by
    by_contra h0
    have hc_eq : c = 2 := by
      have h' := hdiag (.inl 1)
      simp only [H, diagonal_apply_eq, Sum.elim_inl, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h'
      exact mul_right_cancel₀ h0 (by simpa [mul_comm] using h'.symm)
    have h3 : v (.inr 1) = 0 := by
      have h' := hdiag (.inr 1)
      rw [hc_eq] at h'
      simp only [H, diagonal_apply_eq, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h'
      linear_combination (1 / 4 : ℂ) * (-h')
    have h3' : c₄ * v (.inl 1) = 0 := by
      have h' := congrFun hc₄ (.inl 1)
      simpa [X₄, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply] using h'
    have hc₄0 : c₄ = 0 := (mul_eq_zero.mp h3').resolve_right h0
    have h4 : v (.inl 1) = 0 := by
      have h' := congrFun hc₄ (.inr 1)
      simpa [X₄, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply, hc₄0, h3] using h'.symm
    exact h0 h4
  have hv4 : v (.inr 1) = 0 := by
    by_contra h0
    have hc_eq : c = -2 := by
      have h' := hdiag (.inr 1)
      simp only [H, diagonal_apply_eq, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h'
      exact mul_right_cancel₀ h0 (by simpa [mul_comm] using h'.symm)
    have h3 : v (.inr 0) = 0 := by
      have h' := hdiag (.inr 0)
      rw [hc_eq] at h'
      simp only [H, diagonal_apply_eq, Sum.elim_inr, Matrix.cons_val_zero] at h'
      linear_combination h'
    have h3' : c₁ * v (.inr 1) = 0 := by
      have h' := congrFun hc₁ (.inr 1)
      simpa [X₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply] using h'
    have hc₁0 : c₁ = 0 := (mul_eq_zero.mp h3').resolve_right h0
    have h4 : v (.inr 1) = 0 := by
      have h' := congrFun hc₁ (.inr 0)
      simpa [X₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply, hc₁0, h3] using h'.symm
    exact h0 h4
  exact mem_V₁_iff.mpr ⟨hv1, hv2, hv4⟩

private lemma bAlg_unique_two_plane {W : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ)}
    (hV₁ : V₁ ≤ W) (hdim : Module.finrank ℂ W = 2)
    (hinv : ∀ X ∈ bAlg, ∀ w ∈ W, (X : Mat4) *ᵥ w ∈ W) :
    W = V₂ := by
  have he₃ : stdBasis (.inr 0) ∈ W := hV₁ (Submodule.subset_span rfl)
  let H : sp2C := ⟨Matrix.diagonal (Sum.elim ![1, 2] ![-1, -2]), by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp⟩
  have hH_mem : H ∈ bAlg := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨w₀, hw₀, hw₀_V₁⟩ : ∃ w₀ ∈ W, w₀ ∉ V₁ := by
    by_contra h
    push Not at h
    have hd1 : Module.finrank ℂ V₁ = 1 :=
      finrank_span_singleton (fun hz ↦ one_ne_zero (congrFun hz (.inr 0)))
    have hle := Submodule.finrank_mono (show W ≤ V₁ from h)
    omega
  let u : Fin 2 ⊕ Fin 2 → ℂ := w₀ - (w₀ (.inr 0)) • stdBasis (.inr 0)
  have huW : u ∈ W := W.sub_mem hw₀ (W.smul_mem _ he₃)
  have hu2 : u (.inr 0) = 0 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hw₀_V₁
    rw [sub_eq_zero.mp h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hu_span : ∀ X ∈ bAlg, (X : Mat4) *ᵥ u ∈ Submodule.span ℂ {u, stdBasis (.inr 0)} := by
    intro X hX
    have hW2 : Submodule.span ℂ {u, stdBasis (.inr 0)} = W := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
      · rw [hdim]
        have hind : LinearIndependent ℂ ![u, stdBasis (.inr 0)] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have h0 := congrFun hg (.inr 0)
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu2, mul_zero,
            stdBasis_apply, ↓reduceIte, mul_one, zero_add] at h0
          have hg1 : g 1 = 0 := h0
          have hg0 : g 0 = 0 := by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              hg1, zero_smul, add_zero] at hg
            exact (smul_eq_zero.mp hg).resolve_right hu_ne
          fin_cases i <;> assumption
        have hsp : Submodule.span ℂ {u, stdBasis (.inr 0)} =
            Submodule.span ℂ (Set.range ![u, stdBasis (.inr 0)]) := by
          congr 1; ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
        rw [hsp, finrank_span_eq_card hind, Fintype.card_fin]
    rw [hW2]
    exact hinv X hX u huW
  obtain ⟨c, c₃, hHc⟩ := Submodule.mem_span_pair.mp (hu_span H hH_mem)
  have hdiag : ∀ i, i ≠ .inr 0 → H.1 i i * u i = c * u i := fun i hi ↦ by
    have h' := congrFun hHc i
    simpa [H, Matrix.mulVec_diagonal, stdBasis_apply, hi, mul_comm c] using h'.symm
  let X₁ : sp2C :=
    ⟨single (.inl 1) (.inl 0) 1 - single (.inr 0) (.inr 1) 1,
      single_inl_inl_sub_single_inr_inr_mem_sp 1 0⟩
  have hX₁_mem : X₁ ∈ bAlg := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [X₁]
  obtain ⟨c₁, _, hX₁u⟩ := Submodule.mem_span_pair.mp (hu_span X₁ hX₁_mem)
  let X₄ : sp2C := ⟨single (.inr 1) (.inl 1) 1, single_inr_inl_mem_sp 1⟩
  have hX₄_mem : X₄ ∈ bAlg := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [X₄]
  obtain ⟨c₄, _, hX₄u⟩ := Submodule.mem_span_pair.mp (hu_span X₄ hX₄_mem)
  have hu0 : u (.inl 0) = 0 := by
    by_contra h0
    have hc_eq : c = 1 :=
      mul_right_cancel₀ h0 (by simpa [H] using (hdiag (.inl 0) (by simp)).symm)
    have h2 : u (.inl 1) = 0 := by
      have h' := hdiag (.inl 1) (by simp)
      rw [hc_eq] at h'
      simp only [H, diagonal_apply_eq, Sum.elim_inl, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_mul] at h'
      linear_combination h'
    have h3' : c₁ * u (.inl 0) = 0 := by
      have h' := congrFun hX₁u (.inl 0)
      simpa [X₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply] using h'
    have hc₁0 : c₁ = 0 := (mul_eq_zero.mp h3').resolve_right h0
    have h4 : u (.inl 0) = 0 := by
      have h' := congrFun hX₁u (.inl 1)
      simpa [X₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply, hc₁0, h2] using h'.symm
    exact h0 h4
  have hu1 : u (.inl 1) = 0 := by
    by_contra h0
    have hc_eq : c = 2 := by
      have h' := hdiag (.inl 1) (by simp)
      simp only [H, diagonal_apply_eq, Sum.elim_inl, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h'
      exact mul_right_cancel₀ h0 (by simpa [mul_comm] using h'.symm)
    have h3 : u (.inr 1) = 0 := by
      have h' := hdiag (.inr 1) (by simp)
      rw [hc_eq] at h'
      simp only [H, diagonal_apply_eq, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h'
      linear_combination (1 / 4 : ℂ) * (-h')
    have h3' : c₄ * u (.inl 1) = 0 := by
      have h' := congrFun hX₄u (.inl 1)
      simpa [X₄, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply] using h'
    have hc₄0 : c₄ = 0 := (mul_eq_zero.mp h3').resolve_right h0
    have h4 : u (.inl 1) = 0 := by
      have h' := congrFun hX₄u (.inr 1)
      simpa [X₄, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single_apply, hc₄0, h3] using h'.symm
    exact h0 h4
  have hle : V₂ ≤ W := by
    rw [V₂, Submodule.span_le]
    rintro v (rfl | rfl)
    · exact he₃
    · have hu3 : u (.inr 1) ≠ 0 := by
        intro hz
        apply hu_ne
        funext i
        rcases i with a | a <;> fin_cases a <;> simp [hu0, hu1, hu2, hz]
      have h_eq : u = u (.inr 1) • stdBasis (.inr 1) := by
        funext i
        rcases i with a | a <;> fin_cases a <;> simp [hu0, hu1, hu2]
      have hmem : (u (.inr 1))⁻¹ • (u (.inr 1) • stdBasis (.inr 1)) ∈ W := by
        simpa [← h_eq] using W.smul_mem (u (.inr 1))⁻¹ huW
      rwa [smul_smul, inv_mul_cancel₀ hu3, one_smul] at hmem
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hV₂dim : Module.finrank ℂ V₂ = 2 := by
    have hind : LinearIndependent ℂ ![stdBasis (.inr 0), stdBasis (.inr 1)] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      · simpa [Fin.sum_univ_two] using congrFun hg (.inr 0)
      · simpa [Fin.sum_univ_two] using congrFun hg (.inr 1)
    have hsp : V₂ = Submodule.span ℂ (Set.range ![stdBasis (.inr 0), stdBasis (.inr 1)]) := by
      rw [V₂]; congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rw [hsp, finrank_span_eq_card hind, Fintype.card_fin]
  rw [hV₂dim, hdim]

/-- The Borel subgroup `B = N_{G_ℂ}(b)` of `G_ℂ = Sp(2, ℂ)`, defined as the normalizer of
`bAlg` in `Sp2C`. -/
def B : Subgroup Sp2C where
  carrier := {g | ∀ X ∈ bAlg, sympAd g X ∈ bAlg}
  one_mem' _ hX := by simpa using hX
  mul_mem' {g₁ g₂} hg₁ hg₂ X hX := by
    rw [sympAd_mul]
    exact hg₁ _ (hg₂ _ hX)
  inv_mem' {g} hg := by
    let f : bAlg →ₗ[ℂ] bAlg :=
      { toFun := fun X ↦ ⟨sympAd g X.1, hg X.1 X.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (sympAd_injective g (congrArg Subtype.val h))
    have hf_surj : Function.Surjective f := LinearMap.surjective_of_injective hf_inj
    intro X hX
    obtain ⟨Y, hY⟩ := hf_surj ⟨X, hX⟩
    have hY' : sympAd g Y.1 = X := congrArg Subtype.val hY
    rw [← hY', ← sympAd_mul, inv_mul_cancel, sympAd_one]
    exact Y.2

@[simp]
theorem mem_B_iff {g : Sp2C} :
    g ∈ B ↔ ∀ X ∈ bAlg, sympAd g X ∈ bAlg :=
  Iff.rfl

private lemma mulVec_map_V₁ {g : Sp2C} (hV₁ : ∀ v ∈ V₁, (g : Mat4) *ᵥ v ∈ V₁) :
    V₁.map ((g : Mat4).mulVecLin) = V₁ := by
  have hinj : Function.Injective ((g : Mat4).mulVecLin) := fun x y hxy ↦ by
    have h' := congrArg ((g⁻¹ : Sp2C).1 *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, coe_inv_mul] using h'
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩; exact hV₁ v hv
  · exact (V₁.equivMapOfInjective _ hinj).symm.finrank_eq

/-- Flag-invariance characterization of `B`: `g ∈ B` iff `g` stabilizes `V₁` and `V₂`. -/
theorem mem_B_iff_invariant {g : Sp2C} :
    g ∈ B ↔ (∀ v ∈ V₁, (g : Mat4) *ᵥ v ∈ V₁) ∧
      (∀ v ∈ V₂, (g : Mat4) *ᵥ v ∈ V₂) := by
  constructor
  · intro hg
    have hg_inv : g⁻¹ ∈ B := B.inv_mem hg
    have h1 : ∀ X ∈ bAlg, (X : Mat4) *ᵥ ((g : Mat4) *ᵥ stdBasis (.inr 0)) ∈
        Submodule.span ℂ {(g : Mat4) *ᵥ stdBasis (.inr 0)} := by
      intro X hX
      have hAd := (mem_bAlg_iff_invariant.mp (hg_inv X hX)).1 (stdBasis (.inr 0))
        (Submodule.subset_span rfl)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hAd
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      calc c • ((g : Mat4) *ᵥ stdBasis (.inr 0))
          = (g : Mat4) *ᵥ (c • stdBasis (.inr 0)) := (Matrix.mulVec_smul _ _ _).symm
        _ = (g : Mat4) *ᵥ ((sympAd g⁻¹ X : Mat4) *ᵥ stdBasis (.inr 0)) := by rw [hc]
        _ = (X : Mat4) *ᵥ ((g : Mat4) *ᵥ stdBasis (.inr 0)) := by
            simp only [coe_sympAd_apply, inv_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [← mul_assoc (g : Mat4) ((g⁻¹ : Sp2C) : Mat4), coe_mul_inv, one_mul]
    have hge₃ : (g : Mat4) *ᵥ stdBasis (.inr 0) ∈ V₁ := bAlg_unique_line h1
    have hV₁ : ∀ v ∈ V₁, (g : Mat4) *ᵥ v ∈ V₁ := by
      intro v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [Matrix.mulVec_smul]
      exact V₁.smul_mem c hge₃
    let hW := V₂.map ((g : Mat4).mulVecLin)
    have hV₁_le : V₁ ≤ hW := by
      rw [← mulVec_map_V₁ hV₁]
      exact Submodule.map_mono V₁_le_V₂
    have hdim : Module.finrank ℂ hW = 2 := by
      have hinj : Function.Injective ((g : Mat4).mulVecLin) := fun x y hxy ↦ by
        have h' := congrArg ((g⁻¹ : Sp2C).1 *ᵥ ·) hxy
        simpa [Matrix.mulVec_mulVec, coe_inv_mul] using h'
      rw [(V₂.equivMapOfInjective _ hinj).symm.finrank_eq]
      have hind : LinearIndependent ℂ ![stdBasis (.inr 0), stdBasis (.inr 1)] := by
        rw [Fintype.linearIndependent_iff]
        intro a ha i
        fin_cases i
        · simpa [Fin.sum_univ_two] using congrFun ha (.inr 0)
        · simpa [Fin.sum_univ_two] using congrFun ha (.inr 1)
      have hsp : V₂ = Submodule.span ℂ (Set.range ![stdBasis (.inr 0), stdBasis (.inr 1)]) := by
        rw [V₂]; congr 1; ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
      rw [hsp, finrank_span_eq_card hind, Fintype.card_fin]
    have hW_inv : ∀ X ∈ bAlg, ∀ w ∈ hW, (X : Mat4) *ᵥ w ∈ hW := by
      rintro X hX _ ⟨v, hv, rfl⟩
      refine ⟨(sympAd g⁻¹ X : Mat4) *ᵥ v,
        (mem_bAlg_iff_invariant.mp (hg_inv X hX)).2 v hv, ?_⟩
      simp only [coe_sympAd_apply, inv_inv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
      rw [← mul_assoc (g : Mat4) ((g⁻¹ : Sp2C) : Mat4), coe_mul_inv, one_mul]
    have hW_eq : hW = V₂ := bAlg_unique_two_plane hV₁_le hdim hW_inv
    refine ⟨hV₁, fun v hv ↦ ?_⟩
    rw [← hW_eq]
    exact Submodule.mem_map_of_mem hv
  · rintro ⟨hV₁, hV₂⟩ X hX
    have hinv₁ : ∀ v ∈ V₁, ((g⁻¹ : Sp2C) : Mat4) *ᵥ v ∈ V₁ := by
      have hmap := mulVec_map_V₁ hV₁
      intro v hv
      nth_rw 1 [← hmap] at hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      simpa [Matrix.mulVec_mulVec, coe_inv_mul] using hw
    have hinv₂ : ∀ v ∈ V₂, ((g⁻¹ : Sp2C) : Mat4) *ᵥ v ∈ V₂ := by
      have hinj : Function.Injective ((g : Mat4).mulVecLin) := fun x y hxy ↦ by
        have h' := congrArg ((g⁻¹ : Sp2C).1 *ᵥ ·) hxy
        simpa [Matrix.mulVec_mulVec, coe_inv_mul] using h'
      have hmap : V₂.map ((g : Mat4).mulVecLin) = V₂ :=
        Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, hv, rfl⟩; exact hV₂ v hv)
          (V₂.equivMapOfInjective _ hinj).symm.finrank_eq
      intro v hv
      nth_rw 1 [← hmap] at hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      simpa [Matrix.mulVec_mulVec, coe_inv_mul] using hw
    rw [mem_bAlg_iff_invariant]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [coe_sympAd_apply, ← Matrix.mulVec_mulVec]
      exact hV₁ _ ((mem_bAlg_iff_invariant.mp hX).1 _ (hinv₁ v hv))
    · simp only [coe_sympAd_apply, ← Matrix.mulVec_mulVec]
      exact hV₂ _ ((mem_bAlg_iff_invariant.mp hX).2 _ (hinv₂ v hv))

/-- Block characterization of `B`: `g ∈ B` iff `g.toBlocks₁₂ = 0` and `g (.inr 1) (.inr 0) = 0`. -/
theorem mem_B_iff_blocks {g : Sp2C} :
    g ∈ B ↔ (g : Mat4).toBlocks₁₂ = 0 ∧ (g : Mat4) (.inr 1) (.inr 0) = 0 := by
  rw [mem_B_iff_invariant]
  constructor
  · rintro ⟨hV₁, hV₂⟩
    have h1 := mem_V₁_iff.mp (hV₁ (stdBasis (.inr 0)) (Submodule.subset_span rfl))
    have h2 := mem_V₂_iff.mp (hV₂ (stdBasis (.inr 1))
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    simp only [Matrix.mulVec, dotProduct, stdBasis_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2
    refine ⟨?_, h1.2.2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₁₂, h1.1, h2.1, h1.2.1, h2.2]
  · rintro ⟨hB₀, h32⟩
    have h02 : (g : Mat4) (.inl 0) (.inr 0) = 0 := congrFun (congrFun hB₀ 0) 0
    have h03 : (g : Mat4) (.inl 0) (.inr 1) = 0 := congrFun (congrFun hB₀ 0) 1
    have h12 : (g : Mat4) (.inl 1) (.inr 0) = 0 := congrFun (congrFun hB₀ 1) 0
    have h13 : (g : Mat4) (.inl 1) (.inr 1) = 0 := congrFun (congrFun hB₀ 1) 1
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [mem_V₁_iff] at hv ⊢
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          h02, h12, h32, hv.1, hv.2.1, hv.2.2]
    · rw [mem_V₂_iff] at hv ⊢
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          h02, h03, h12, h13, hv.1, hv.2]

/-- The parabolic subgroup `Q = N_{G_ℂ}(q)` of `G_ℂ = Sp(2, ℂ)`, defined as the normalizer of
`qAlg` in `Sp2C`. -/
def Q : Subgroup Sp2C where
  carrier := {g | ∀ X ∈ qAlg, sympAd g X ∈ qAlg}
  one_mem' _ hX := by simpa using hX
  mul_mem' {g₁ g₂} hg₁ hg₂ X hX := by
    rw [sympAd_mul]
    exact hg₁ _ (hg₂ _ hX)
  inv_mem' {g} hg := by
    let f : qAlg →ₗ[ℂ] qAlg :=
      { toFun := fun X ↦ ⟨sympAd g X.1, hg X.1 X.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (sympAd_injective g (congrArg Subtype.val h))
    have hf_surj : Function.Surjective f := LinearMap.surjective_of_injective hf_inj
    intro X hX
    obtain ⟨Y, hY⟩ := hf_surj ⟨X, hX⟩
    have hY' : sympAd g Y.1 = X := congrArg Subtype.val hY
    rw [← hY', ← sympAd_mul, inv_mul_cancel, sympAd_one]
    exact Y.2

@[simp]
theorem mem_Q_iff {g : Sp2C} :
    g ∈ Q ↔ ∀ X ∈ qAlg, sympAd g X ∈ qAlg :=
  Iff.rfl

/-- Flag-invariance characterization of `Q`: `g ∈ Q` iff `g` stabilizes `V₁`. -/
theorem mem_Q_iff_invariant {g : Sp2C} :
    g ∈ Q ↔ ∀ v ∈ V₁, (g : Mat4) *ᵥ v ∈ V₁ := by
  constructor
  · intro hg
    have hg_inv : g⁻¹ ∈ Q := Q.inv_mem hg
    have h1 : ∀ X ∈ bAlg, (X : Mat4) *ᵥ ((g : Mat4) *ᵥ stdBasis (.inr 0)) ∈
        Submodule.span ℂ {(g : Mat4) *ᵥ stdBasis (.inr 0)} := by
      intro X hX
      have hAd := mem_qAlg_iff_invariant.mp (hg_inv X (bAlg_le_qAlg hX)) (stdBasis (.inr 0))
        (Submodule.subset_span rfl)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hAd
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      calc c • ((g : Mat4) *ᵥ stdBasis (.inr 0))
          = (g : Mat4) *ᵥ (c • stdBasis (.inr 0)) := (Matrix.mulVec_smul _ _ _).symm
        _ = (g : Mat4) *ᵥ ((sympAd g⁻¹ X : Mat4) *ᵥ stdBasis (.inr 0)) := by rw [hc]
        _ = (X : Mat4) *ᵥ ((g : Mat4) *ᵥ stdBasis (.inr 0)) := by
            simp only [coe_sympAd_apply, inv_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [← mul_assoc (g : Mat4) ((g⁻¹ : Sp2C) : Mat4), coe_mul_inv, one_mul]
    have hge₃ := bAlg_unique_line h1
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [Matrix.mulVec_smul]
    exact V₁.smul_mem c hge₃
  · intro hV₁ X hX
    have hinv₁ : ∀ v ∈ V₁, ((g⁻¹ : Sp2C) : Mat4) *ᵥ v ∈ V₁ := by
      have hmap := mulVec_map_V₁ hV₁
      intro v hv
      nth_rw 1 [← hmap] at hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      simpa [Matrix.mulVec_mulVec, coe_inv_mul] using hw
    rw [mem_qAlg_iff_invariant]
    intro v hv
    simp only [coe_sympAd_apply, ← Matrix.mulVec_mulVec]
    exact hV₁ _ (mem_qAlg_iff_invariant.mp hX _ (hinv₁ v hv))

/-- Entrywise characterization of `Q`. -/
theorem mem_Q_iff_entries {g : Sp2C} :
    g ∈ Q ↔ (g : Mat4) (.inl 0) (.inr 0) = 0 ∧
      (g : Mat4) (.inl 1) (.inr 0) = 0 ∧
      (g : Mat4) (.inr 1) (.inr 0) = 0 := by
  rw [mem_Q_iff_invariant]
  constructor
  · intro hV₁
    have h := mem_V₁_iff.mp (hV₁ (stdBasis (.inr 0)) (Submodule.subset_span rfl))
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] using h
  · rintro ⟨h02, h12, h32⟩ v hv
    rw [mem_V₁_iff] at hv ⊢
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        h02, h12, h32, hv.1, hv.2.1, hv.2.2]

/-- Condition `(c1)`: $B \subset Q$. -/
theorem B_le_Q : B ≤ Q := fun _ hg ↦
  mem_Q_iff_invariant.mpr (mem_B_iff_invariant.mp hg).1

/-- `Q` is a proper subgroup of $G_\mathbb{C} = Sp(2, \mathbb{C})$. -/
theorem Q_lt_top : Q < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hJ : SymplecticGroup.symJ (Fin 2) ℂ ∈ Q := h ▸ Subgroup.mem_top _
  have h0 := (mem_Q_iff_entries.mp hJ).1
  simp [SymplecticGroup.coe_J, Matrix.J] at h0

/-- The Borel subgroup `B` is closed in `Sp(2, ℂ)`. -/
theorem isClosed_B : IsClosed (B : Set Sp2C) := by
  have heq : (B : Set Sp2C) =
      {g : Sp2C | (g : Mat4) (.inl 0) (.inr 0) = 0} ∩
      {g : Sp2C | (g : Mat4) (.inl 0) (.inr 1) = 0} ∩
      {g : Sp2C | (g : Mat4) (.inl 1) (.inr 0) = 0} ∩
      {g : Sp2C | (g : Mat4) (.inl 1) (.inr 1) = 0} ∩
      {g : Sp2C | (g : Mat4) (.inr 1) (.inr 0) = 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
    rw [mem_B_iff_blocks]
    constructor
    · rintro ⟨hB₀, h32⟩
      exact ⟨⟨⟨⟨congrFun (congrFun hB₀ 0) 0, congrFun (congrFun hB₀ 0) 1⟩,
        congrFun (congrFun hB₀ 1) 0⟩, congrFun (congrFun hB₀ 1) 1⟩, h32⟩
    · rintro ⟨⟨⟨⟨h02, h03⟩, h12⟩, h13⟩, h32⟩
      refine ⟨?_, h32⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₁₂, h02, h03, h12, h13]
  rw [heq]
  have cont_entry (a b : Fin 2 ⊕ Fin 2) :
      Continuous (fun g : Sp2C ↦ (g : Mat4) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  exact ((((isClosed_eq (cont_entry _ _) continuous_const).inter
    (isClosed_eq (cont_entry _ _) continuous_const)).inter
    (isClosed_eq (cont_entry _ _) continuous_const)).inter
    (isClosed_eq (cont_entry _ _) continuous_const)).inter
    (isClosed_eq (cont_entry _ _) continuous_const)

/-- The parabolic subgroup `Q` is closed in `Sp(2, ℂ)`. -/
theorem isClosed_Q : IsClosed (Q : Set Sp2C) := by
  have heq : (Q : Set Sp2C) =
      {g : Sp2C | (g : Mat4) (.inl 0) (.inr 0) = 0} ∩
      {g : Sp2C | (g : Mat4) (.inl 1) (.inr 0) = 0} ∩
      {g : Sp2C | (g : Mat4) (.inr 1) (.inr 0) = 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
    rw [mem_Q_iff_entries, and_assoc]
  rw [heq]
  have cont_entry (a b : Fin 2 ⊕ Fin 2) :
      Continuous (fun g : Sp2C ↦ (g : Mat4) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  exact ((isClosed_eq (cont_entry _ _) continuous_const).inter
    (isClosed_eq (cont_entry _ _) continuous_const)).inter
    (isClosed_eq (cont_entry _ _) continuous_const)

end Papers.arxiv_2208_02158
