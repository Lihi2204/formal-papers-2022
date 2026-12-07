module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Lindberg, Jose Rodriguez, "Invariants
   of SDP exactness in quadratic programming", arXiv:2211.05645,
   https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v2), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2211_05645.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Symmetry and Group Orbits in SDP Exact Regions

This module formalizes the first half of Section 3 (`\label{sec:3}`) of Julia Lindberg and
Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming"
(`arXiv:2211.05645v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
congruence actions of $\mathrm{GL}_n(\mathbb{R})$ on quadratic objective pairs, subgroup
invariance notions for polynomial systems, complex and real variety orbits and orbit-representative
partitions, and Example 3.1 (`\label{ex:sym}`).

## Main declarations

- `Papers.«arxiv-2211.05645».glTransposeCongr`, `Papers.«arxiv-2211.05645».glInvTransposeCongr`,
  `Papers.«arxiv-2211.05645».glInvTransposeCongrEquiv`: congruence actions of
  $\mathrm{GL}_n(\mathbb{R})$ on quadratic objective pairs `(C, c)`.
- `Papers.«arxiv-2211.05645».IsComplexVarietyInvariant`,
  `Papers.«arxiv-2211.05645».IsRealVarietyInvariant`,
  `Papers.«arxiv-2211.05645».IsIdealInvariant`, `Papers.«arxiv-2211.05645».IsSpanInvariant`:
  subgroup invariance notions and their implication hierarchy.
- `Papers.«arxiv-2211.05645».complexOrbit`, `Papers.«arxiv-2211.05645».realOrbit`,
  `Papers.«arxiv-2211.05645».exists_complexOrbit_representatives`,
  `Papers.«arxiv-2211.05645».exists_complexOrbit_representatives_of_invariant`,
  `Papers.«arxiv-2211.05645».exists_realOrbit_representatives`: complex and real variety orbits,
  equivalence-relation properties, and orbit-representative partitions.
- `Papers.«arxiv-2211.05645».exSymF`, `Papers.«arxiv-2211.05645».signGroup`,
  `Papers.«arxiv-2211.05645».natCard_signGroup`,
  `Papers.«arxiv-2211.05645».isComplexVarietyInvariant_signGroup_exSymF`,
  `Papers.«arxiv-2211.05645».complexOrbit_signGroup_exSymF`,
  `Papers.«arxiv-2211.05645».ncard_complexOrbit_signGroup_exSymF`,
  `Papers.«arxiv-2211.05645».infinite_complexVariety_exSymF`,
  `Papers.«arxiv-2211.05645».infinite_orbits_signGroup_exSymF`: central sign-reflection symmetry
  and infinitely many size-two complex orbits on symmetric quadrics, together with low-dimensional
  and zero-matrix boundary cases.

## Source correspondence

Compiled source: `arXiv:2211.05645v2` (`revision1-arxiv.tex`):
- `\label{sec:3}` (Section 3, lines 546–556): `glTransposeCongr`, `glInvTransposeCongr`,
  `glInvTransposeCongrEquiv`, `IsComplexVarietyInvariant`, `IsRealVarietyInvariant`,
  `IsIdealInvariant`, `IsSpanInvariant`, `complexOrbit`, `complexOrbit_symm`,
  `complexOrbit_symm_iff`, `complexOrbit_disjoint_or_eq`, `complexVariety_eq_iUnion_complexOrbit`,
  `exists_complexOrbit_representatives`, `exists_complexOrbit_representatives_of_invariant`,
  `realOrbit`, `realOrbit_disjoint_or_eq`, `realVariety_eq_iUnion_realOrbit`,
  `exists_realOrbit_representatives`.
- `\label{ex:sym}` (Example 3.1, lines 557–566): `exSymF`, `signGroup`, `ncard_signGroup`,
  `natCard_signGroup`, `isSpanInvariant_signGroup_exSymF`,
  `isComplexVarietyInvariant_signGroup_exSymF`, `neg_mem_complexVariety_exSymF`,
  `complexOrbit_signGroup_exSymF`, `ncard_complexOrbit_signGroup_exSymF`,
  `infinite_complexVariety_exSymF`, `infinite_orbits_signGroup_exSymF`,
  `natCard_signGroup_zero`, `complexVariety_exSymF_zero_dim`,
  `complexVariety_exSymF_zero_matrix`, `complexVariety_exSymF_finOne_one`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### Congruence actions of `GL_n(ℝ)` on quadratic objective pairs -/

section CongruenceActions

/-- Right congruence action of `M ∈ GL_n(ℝ)` sending `(C, c)` to `(Mᵀ * C * M, Mᵀ *ᵥ c)`. -/
noncomputable def glTransposeCongr {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ) :=
  (Matrix.SymmFrobenius.ofIsSymm (M.valᵀ * C.toMatrix * M.val) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      C.transpose_toMatrix, Matrix.mul_assoc]), M.valᵀ.mulVec c)

/-- Definitional formula for `glTransposeCongr`. -/
lemma glTransposeCongr_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glTransposeCongr M C c = (Matrix.SymmFrobenius.ofIsSymm (M.valᵀ * C.toMatrix * M.val) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        C.transpose_toMatrix, Matrix.mul_assoc]), M.valᵀ.mulVec c) := (rfl)

/-- Underlying symmetric matrix of `(glTransposeCongr M C c).1`. -/
@[simp] lemma glTransposeCongr_fst_toMatrix {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) : (glTransposeCongr M C c).1.toMatrix = M.valᵀ * C.toMatrix * M.val := (rfl)

/-- Linear part `(glTransposeCongr M C c).2`. -/
@[simp] lemma glTransposeCongr_snd {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    (glTransposeCongr M C c).2 = M.valᵀ.mulVec c := (rfl)

/-- Left congruence action of `M ∈ GL_n(ℝ)` sending `(C, c)` to
`((M⁻¹)ᵀ * C * M⁻¹, (M⁻¹)ᵀ *ᵥ c)`. -/
noncomputable def glInvTransposeCongr {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ) :=
  glTransposeCongr M⁻¹ C c

/-- Definitional formula for `glInvTransposeCongr`. -/
lemma glInvTransposeCongr_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glInvTransposeCongr M C c = glTransposeCongr M⁻¹ C c := (rfl)

/-- Underlying symmetric matrix of `(glInvTransposeCongr M C c).1`. -/
@[simp] lemma glInvTransposeCongr_fst_toMatrix {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) :
    (glInvTransposeCongr M C c).1.toMatrix =
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * C.toMatrix *
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val := (rfl)

/-- Linear part `(glInvTransposeCongr M C c).2`. -/
@[simp] lemma glInvTransposeCongr_snd {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    (glInvTransposeCongr M C c).2 =
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ.mulVec c := (rfl)

/-- Identity matrix acts trivially under `glTransposeCongr`. -/
@[simp] theorem glTransposeCongr_one {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) :
    glTransposeCongr (1 : Matrix.GeneralLinearGroup (Fin n) ℝ) C c = (C, c) := by
  ext <;> simp

/-- Identity matrix acts trivially under `glInvTransposeCongr`. -/
@[simp] theorem glInvTransposeCongr_one {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) :
    glInvTransposeCongr (1 : Matrix.GeneralLinearGroup (Fin n) ℝ) C c = (C, c) := by
  rw [glInvTransposeCongr_def, inv_one, glTransposeCongr_one]

/-- Contravariant composition law for `glTransposeCongr`. -/
theorem glTransposeCongr_mul {n : ℕ} (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glTransposeCongr (M₁ * M₂) C c =
      glTransposeCongr M₂ (glTransposeCongr M₁ C c).1 (glTransposeCongr M₁ C c).2 := by
  ext
  · simp [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · simp [Units.val_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Left group action law for `glInvTransposeCongr`. -/
theorem glInvTransposeCongr_mul {n : ℕ} (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glInvTransposeCongr (M₁ * M₂) C c =
      glInvTransposeCongr M₁ (glInvTransposeCongr M₂ C c).1 (glInvTransposeCongr M₂ C c).2 := by
  rw [glInvTransposeCongr_def, glInvTransposeCongr_def, glInvTransposeCongr_def, mul_inv_rev,
    glTransposeCongr_mul]

/-- `glTransposeCongr M⁻¹` is a left inverse to `glTransposeCongr M`. -/
theorem glTransposeCongr_inv_left {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glTransposeCongr M⁻¹ (glTransposeCongr M C c).1 (glTransposeCongr M C c).2 = (C, c) := by
  rw [← glTransposeCongr_mul, mul_inv_cancel, glTransposeCongr_one]

/-- `glTransposeCongr M⁻¹` is a right inverse to `glTransposeCongr M`. -/
theorem glTransposeCongr_inv_right {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glTransposeCongr M (glTransposeCongr M⁻¹ C c).1 (glTransposeCongr M⁻¹ C c).2 = (C, c) := by
  rw [← glTransposeCongr_mul, inv_mul_cancel, glTransposeCongr_one]

/-- `glInvTransposeCongr M⁻¹` is a left inverse to `glInvTransposeCongr M`. -/
theorem glInvTransposeCongr_inv_left {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glInvTransposeCongr M⁻¹ (glInvTransposeCongr M C c).1 (glInvTransposeCongr M C c).2 =
      (C, c) := by
  rw [← glInvTransposeCongr_mul, inv_mul_cancel, glInvTransposeCongr_one]

/-- `glInvTransposeCongr M⁻¹` is a right inverse to `glInvTransposeCongr M`. -/
theorem glInvTransposeCongr_inv_right {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glInvTransposeCongr M (glInvTransposeCongr M⁻¹ C c).1 (glInvTransposeCongr M⁻¹ C c).2 =
      (C, c) := by
  rw [← glInvTransposeCongr_mul, mul_inv_cancel, glInvTransposeCongr_one]

/-- Equivalence of `SymmFrobenius (Fin n) × (Fin n → ℝ)` induced by `glInvTransposeCongr M`. -/
noncomputable def glInvTransposeCongrEquiv {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) ≃
      (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) where
  toFun p := glInvTransposeCongr M p.1 p.2
  invFun p := glInvTransposeCongr M⁻¹ p.1 p.2
  left_inv p := glInvTransposeCongr_inv_left M p.1 p.2
  right_inv p := glInvTransposeCongr_inv_right M p.1 p.2

/-- Applying `glInvTransposeCongrEquiv M` evaluates `glInvTransposeCongr M`. -/
@[simp] lemma glInvTransposeCongrEquiv_apply {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (p : Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) :
    glInvTransposeCongrEquiv M p = glInvTransposeCongr M p.1 p.2 := (rfl)

/-- `(glInvTransposeCongrEquiv M).symm` equals `glInvTransposeCongrEquiv M⁻¹`. -/
@[simp] lemma glInvTransposeCongrEquiv_symm {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (glInvTransposeCongrEquiv M).symm = glInvTransposeCongrEquiv M⁻¹ := (rfl)

end CongruenceActions

/-! ### Invariance notions, orbits, and orbit representative partitions -/

section InvarianceAndOrbits

/-- Complex-variety invariance of `F` under `G ≤ GL_n(ℝ)`. -/
def IsComplexVarietyInvariant {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ g ∈ G, ∀ x ∈ complexVariety F, ((g.val.map (algebraMap ℝ ℂ)).mulVec x) ∈ complexVariety F

/-- Definitional formula for `IsComplexVarietyInvariant`. -/
lemma isComplexVarietyInvariant_def {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsComplexVarietyInvariant G F ↔
      ∀ g ∈ G, ∀ x ∈ complexVariety F,
        ((g.val.map (algebraMap ℝ ℂ)).mulVec x) ∈ complexVariety F := Iff.rfl

/-- Real-variety invariance of `F` under `G ≤ GL_n(ℝ)`. -/
def IsRealVarietyInvariant {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ g ∈ G, ∀ x ∈ realVariety F, g.val.mulVec x ∈ realVariety F

/-- Definitional formula for `IsRealVarietyInvariant`. -/
lemma isRealVarietyInvariant_def {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsRealVarietyInvariant G F ↔
      ∀ g ∈ G, ∀ x ∈ realVariety F, g.val.mulVec x ∈ realVariety F := Iff.rfl

/-- Ideal invariance of `F` under `G ≤ GL_n(ℝ)`. -/
def IsIdealInvariant {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ g ∈ G, ∀ i : Fin m, actPolyLeft g (F i) ∈ polyIdeal F

/-- Definitional formula for `IsIdealInvariant`. -/
lemma isIdealInvariant_def {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsIdealInvariant G F ↔ ∀ g ∈ G, ∀ i : Fin m, actPolyLeft g (F i) ∈ polyIdeal F := Iff.rfl

/-- Linear-span invariance of `F` under `G ≤ GL_n(ℝ)`. -/
def IsSpanInvariant {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ g ∈ G, ∀ i : Fin m, actPolyLeft g (F i) ∈ Submodule.span ℝ (Set.range F)

/-- Definitional formula for `IsSpanInvariant`. -/
lemma isSpanInvariant_def {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSpanInvariant G F ↔
      ∀ g ∈ G, ∀ i : Fin m, actPolyLeft g (F i) ∈ Submodule.span ℝ (Set.range F) := Iff.rfl

/-- `IsSpanInvariant G F` holds iff `actPolyLeft g` preserves `Submodule.span ℝ (Set.range F)`. -/
theorem isSpanInvariant_iff_span_eq {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSpanInvariant G F ↔
      ∀ g ∈ G, Submodule.span ℝ (Set.range fun i ↦ actPolyLeft g (F i)) =
        Submodule.span ℝ (Set.range F) := by
  refine ⟨fun h g hg ↦ le_antisymm ?_ ?_, fun h g hg i ↦ ?_⟩
  · rw [Submodule.span_le, Set.range_subset_iff]; exact h g hg
  · rw [Submodule.span_le, Set.range_subset_iff]; intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (h g⁻¹ (G.inv_mem hg) i)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, ?_⟩
    calc ∑ j : Fin m, c j • actPolyLeft g (F j)
      _ = actPolyLeft g (∑ j : Fin m, c j • F j) := by
          simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes]
      _ = F i := by rw [hc, actPolyLeft_inv_right]
  · rw [← h g hg]; exact Submodule.subset_span ⟨i, rfl⟩

/-- `IsIdealInvariant G F` implies `actPolyLeft g` preserves `polyIdeal F` elementwise. -/
theorem IsIdealInvariant.mem_polyIdeal {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hG : IsIdealInvariant G F) {g} (hg : g ∈ G) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ polyIdeal F) : actPolyLeft g p ∈ polyIdeal F := by
  obtain ⟨h, rfl⟩ := mem_polyIdeal_iff_exists_fin.mp hp
  rw [map_sum]
  exact (polyIdeal F).sum_mem fun i _ ↦ by
    rw [map_mul]; exact (polyIdeal F).mul_mem_left _ (hG g hg i)

/-- `IsIdealInvariant G F` holds iff `polyIdeal (fun i ↦ actPolyLeft g (F i)) = polyIdeal F`. -/
theorem isIdealInvariant_iff_polyIdeal_eq {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsIdealInvariant G F ↔
      ∀ g ∈ G, polyIdeal (fun i ↦ actPolyLeft g (F i)) = polyIdeal F := by
  refine ⟨fun h g hg ↦ le_antisymm (polyIdeal_le_iff.mpr (h g hg)) ?_, fun h g hg i ↦ ?_⟩
  · refine polyIdeal_le_iff.mpr fun i ↦ ?_
    obtain ⟨c, hc⟩ := mem_polyIdeal_iff_exists_fin.mp (h g⁻¹ (G.inv_mem hg) i)
    refine mem_polyIdeal_iff_exists_fin.mpr ⟨fun j ↦ actPolyLeft g (c j), ?_⟩
    calc F i = actPolyLeft g (actPolyLeft g⁻¹ (F i)) := (actPolyLeft_inv_right g (F i)).symm
      _ = ∑ j : Fin m, actPolyLeft g (c j) * actPolyLeft g (F j) := by
          rw [hc]; simp only [map_sum, map_mul]
  · rw [← h g hg]; exact mem_polyIdeal_self _ i

/-- Linear-span invariance implies ideal invariance. -/
theorem IsSpanInvariant.isIdealInvariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (h : IsSpanInvariant G F) : IsIdealInvariant G F := fun g hg i ↦ by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (h g hg i)
  refine mem_polyIdeal_iff_exists_fin.mpr ⟨fun j ↦ MvPolynomial.C (c j), ?_⟩
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hc.symm

private lemma gl_map_mulVec_inv_mulVec_complex {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : Fin n → ℂ) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.map (algebraMap ℝ ℂ)).mulVec
        ((g.val.map (algebraMap ℝ ℂ)).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _), Matrix.one_mulVec]

/-- Ideal invariance implies complex-variety invariance. -/
theorem IsIdealInvariant.isComplexVarietyInvariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (h : IsIdealInvariant G F) : IsComplexVarietyInvariant G F := fun g hg x hx ↦ by
  refine mem_complexVariety_iff.mpr fun i ↦ ?_
  have heq : MvPolynomial.aeval x (actPolyLeft g⁻¹ (F i)) =
      MvPolynomial.aeval ((g.val.map (algebraMap ℝ ℂ)).mulVec x) (F i) := by
    rw [aeval_actPolyLeft_complex, inv_inv]
  rw [← heq]
  rw [complexVariety_def] at hx
  exact MvPolynomial.mem_zeroLocus_iff.mp hx _ (h g⁻¹ (G.inv_mem hg) i)

/-- Complex-variety invariance implies real-variety invariance because `G ≤ GL_n(ℝ)` acts by real
matrices. -/
theorem IsComplexVarietyInvariant.isRealVarietyInvariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (h : IsComplexVarietyInvariant G F) : IsRealVarietyInvariant G F := fun g hg x hx ↦ by
  have hofReal : ∀ (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ),
      MvPolynomial.aeval (R := ℝ) (fun j ↦ (y j : ℂ)) p = ((MvPolynomial.eval y p : ℝ) : ℂ) :=
    fun y p ↦ DFunLike.congr_fun
      (MvPolynomial.ringHom_ext (by intro _; simp) (by intro _; simp) :
        (MvPolynomial.aeval (R := ℝ) (fun j ↦ (y j : ℂ))).toRingHom =
          (algebraMap ℝ ℂ).comp (MvPolynomial.eval y)) p
  have hxc : (fun j ↦ (x j : ℂ)) ∈ complexVariety F := mem_complexVariety_iff.mpr fun i ↦ by
    rw [hofReal x (F i), (mem_realVariety_iff.mp hx) i, Complex.ofReal_zero]
  have hzero := (mem_complexVariety_iff.mp (h g hg (fun j ↦ (x j : ℂ)) hxc))
  refine mem_realVariety_iff.mpr fun i ↦ Complex.ofReal_eq_zero.mp ?_
  have hmul : (g.val.map (algebraMap ℝ ℂ)).mulVec (fun j ↦ (x j : ℂ)) =
      fun j ↦ (g.val.mulVec x j : ℂ) := by ext j; simp [Matrix.mulVec, dotProduct]
  rw [← hofReal, ← hmul]; exact hzero i

/-- Linear-span invariance implies complex-variety invariance. -/
theorem IsSpanInvariant.isComplexVarietyInvariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (h : IsSpanInvariant G F) : IsComplexVarietyInvariant G F :=
  h.isIdealInvariant.isComplexVarietyInvariant

/-- Linear-span invariance implies real-variety invariance. -/
theorem IsSpanInvariant.isRealVarietyInvariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (h : IsSpanInvariant G F) : IsRealVarietyInvariant G F :=
  h.isComplexVarietyInvariant.isRealVarietyInvariant

private lemma set_orbit_symm {G : Type*} [Group G] {α : Type*} (H : Subgroup G)
    (act : G → α → α) (hmul : ∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a))
    (hone : ∀ a, act 1 a = a) (V : Set α) {x y : α} (hy : y ∈ V)
    (hxy : x ∈ {z ∈ V | ∃ g ∈ H, z = act g y}) : y ∈ {z ∈ V | ∃ g ∈ H, z = act g x} := by
  rcases hxy with ⟨_, g, hg, rfl⟩
  exact ⟨hy, g⁻¹, H.inv_mem hg, by rw [← hmul, inv_mul_cancel, hone]⟩

private lemma set_orbit_trans {G : Type*} [Group G] {α : Type*} (H : Subgroup G)
    (act : G → α → α) (hmul : ∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a))
    (V : Set α) {x y z : α} (hxy : x ∈ {w ∈ V | ∃ g ∈ H, w = act g y})
    (hzx : z ∈ {w ∈ V | ∃ g ∈ H, w = act g x}) : z ∈ {w ∈ V | ∃ g ∈ H, w = act g y} := by
  rcases hxy with ⟨_, g₁, hg₁, rfl⟩; rcases hzx with ⟨hz, g₂, hg₂, rfl⟩
  exact ⟨hz, g₂ * g₁, H.mul_mem hg₂ hg₁, (hmul g₂ g₁ y).symm⟩

private lemma set_orbit_eq_of_mem {G : Type*} [Group G] {α : Type*} (H : Subgroup G)
    (act : G → α → α) (hmul : ∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a))
    (hone : ∀ a, act 1 a = a) (V : Set α) {x y : α} (hy : y ∈ V)
    (hxy : x ∈ {z ∈ V | ∃ g ∈ H, z = act g y}) :
    {z ∈ V | ∃ g ∈ H, z = act g x} = {z ∈ V | ∃ g ∈ H, z = act g y} :=
  Set.ext fun _ ↦ ⟨set_orbit_trans H act hmul V hxy,
    set_orbit_trans H act hmul V (set_orbit_symm H act hmul hone V hy hxy)⟩

private lemma set_orbit_disjoint_or_eq {G : Type*} [Group G] {α : Type*} (H : Subgroup G)
    (act : G → α → α) (hmul : ∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a))
    (hone : ∀ a, act 1 a = a) (V : Set α) {x y : α} (hx : x ∈ V) (hy : y ∈ V) :
    {z ∈ V | ∃ g ∈ H, z = act g x} = {z ∈ V | ∃ g ∈ H, z = act g y} ∨
      Disjoint {z ∈ V | ∃ g ∈ H, z = act g x} {z ∈ V | ∃ g ∈ H, z = act g y} := by
  by_cases h : ({z ∈ V | ∃ g ∈ H, z = act g x} ∩ {z ∈ V | ∃ g ∈ H, z = act g y}).Nonempty
  · obtain ⟨_, hzx, hzy⟩ := h
    exact Or.inl ((set_orbit_eq_of_mem H act hmul hone V hx hzx).symm.trans
      (set_orbit_eq_of_mem H act hmul hone V hy hzy))
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

private lemma set_orbit_exists_rep {G : Type*} [Group G] {α : Type*} (H : Subgroup G)
    (act : G → α → α) (hmul : ∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a))
    (hone : ∀ a, act 1 a = a) (V : Set α) :
    let O : α → Set α := fun x ↦ {y ∈ V | ∃ g ∈ H, y = act g x}
    ∃ R ⊆ V, (∀ x ∈ R, ∀ y ∈ R, x ≠ y → O x ≠ O y) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (O x) (O y)) ∧ V = ⋃ x ∈ R, O x := by
  intro O
  let s : Setoid {x : α // x ∈ V} :=
    { r := fun a b ↦ a.1 ∈ O b.1
      iseqv := ⟨fun a ↦ ⟨a.2, 1, H.one_mem, (hone a.1).symm⟩,
        fun {a b} h ↦ set_orbit_symm H act hmul hone V b.2 h,
        fun {a b c} hab hbc ↦ set_orbit_trans H act hmul V hbc hab⟩ }
  have huniq : ∀ {q₁ q₂ : Quotient s}, (Quotient.out q₁).1 ∈ O (Quotient.out q₂).1 → q₁ = q₂ :=
    fun {q₁ q₂} hm ↦ by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound hm
  refine ⟨Set.range fun q : Quotient s ↦ (Quotient.out q).1,
    fun x ⟨q, hq⟩ ↦ hq ▸ (Quotient.out q).2, ?_, ?_, ?_⟩
  · rintro x ⟨q₁, rfl⟩ y ⟨q₂, rfl⟩ hxy horb
    apply hxy
    have hmem : (Quotient.out q₁).1 ∈ O (Quotient.out q₂).1 := by
      rw [← horb]; exact ⟨(Quotient.out q₁).2, 1, H.one_mem, (hone _).symm⟩
    rw [huniq hmem]
  · rintro x ⟨q₁, rfl⟩ y ⟨q₂, rfl⟩ hxy
    rw [Set.disjoint_left]; intro z hz₁ hz₂; apply hxy
    rw [huniq (set_orbit_trans H act hmul V hz₂
      (set_orbit_symm H act hmul hone V (Quotient.out q₁).2 hz₁))]
  · ext x; simp only [Set.mem_iUnion]
    exact ⟨fun hx ↦ ⟨(Quotient.out (Quotient.mk s ⟨x, hx⟩)).1, ⟨_, rfl⟩,
      Quotient.exact (Quotient.out_eq (Quotient.mk s ⟨x, hx⟩)).symm⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩

/-- Complex orbit $\mathcal{O}_x = \{y \in \mathcal{V}_{\mathbb{C}}(F) : y = g \cdot x\}$. -/
noncomputable def complexOrbit {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {y ∈ complexVariety F | ∃ g ∈ G, y = (g.val.map (algebraMap ℝ ℂ)).mulVec x}

/-- Definitional formula for `complexOrbit`. -/
lemma complexOrbit_def {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) :
    complexOrbit G F x =
      {y ∈ complexVariety F | ∃ g ∈ G, y = (g.val.map (algebraMap ℝ ℂ)).mulVec x} := (rfl)

/-- Membership characterization for `complexOrbit`. -/
@[simp] lemma mem_complexOrbit_iff {n m : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y : Fin n → ℂ} :
    y ∈ complexOrbit G F x ↔
      y ∈ complexVariety F ∧ ∃ g ∈ G, y = (g.val.map (algebraMap ℝ ℂ)).mulVec x := Iff.rfl

/-- Under `IsComplexVarietyInvariant G F`, membership in `complexOrbit G F x` for
`x ∈ complexVariety F` reduces to `y = g • x`. -/
lemma mem_complexOrbit_of_invariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hG : IsComplexVarietyInvariant G F) {x : Fin n → ℂ} (hx : x ∈ complexVariety F)
    {y : Fin n → ℂ} :
    y ∈ complexOrbit G F x ↔ ∃ g ∈ G, y = (g.val.map (algebraMap ℝ ℂ)).mulVec x :=
  ⟨fun hy ↦ hy.2, fun ⟨g, hg, hy⟩ ↦ ⟨hy ▸ hG g hg x hx, g, hg, hy⟩⟩

private lemma complexAct_mul {n : ℕ} (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : Fin n → ℂ) :
    ((g₁ * g₂).val.map (algebraMap ℝ ℂ)).mulVec x =
      (g₁.val.map (algebraMap ℝ ℂ)).mulVec ((g₂.val.map (algebraMap ℝ ℂ)).mulVec x) := by
  rw [Units.val_mul, Matrix.map_mul, Matrix.mulVec_mulVec]

private lemma complexAct_one {n : ℕ} (x : Fin n → ℂ) :
    ((1 : Matrix.GeneralLinearGroup (Fin n) ℝ).val.map (algebraMap ℝ ℂ)).mulVec x = x := by simp

/-- Every `x ∈ complexVariety F` lies in its own `complexOrbit`. -/
theorem self_mem_complexOrbit {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x : Fin n → ℂ} (hx : x ∈ complexVariety F) :
    x ∈ complexOrbit G F x := ⟨hx, 1, G.one_mem, by simp⟩

/-- Symmetry of complex orbits for `y ∈ complexVariety F`. -/
theorem complexOrbit_symm {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y : Fin n → ℂ}
    (hy : y ∈ complexVariety F) (hxy : x ∈ complexOrbit G F y) : y ∈ complexOrbit G F x :=
  set_orbit_symm G _ complexAct_mul complexAct_one (complexVariety F) hy hxy

/-- Under `IsComplexVarietyInvariant G F`, `x ∈ complexOrbit G F y ↔ y ∈ complexOrbit G F x`. -/
theorem complexOrbit_symm_iff {n m : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsComplexVarietyInvariant G F) {x y : Fin n → ℂ} :
    x ∈ complexOrbit G F y ↔ y ∈ complexOrbit G F x := by
  refine ⟨fun ⟨hx, g, hg, hxy⟩ ↦ ?_, fun ⟨hy, g, hg, hyx⟩ ↦ ?_⟩
  · have hy : y ∈ complexVariety F := by
      simpa only [gl_map_mulVec_inv_mulVec_complex g y] using
        hG g⁻¹ (G.inv_mem hg) ((g.val.map (algebraMap ℝ ℂ)).mulVec y) (hxy ▸ hx)
    exact complexOrbit_symm G hy ⟨hx, g, hg, hxy⟩
  · have hx : x ∈ complexVariety F := by
      simpa only [gl_map_mulVec_inv_mulVec_complex g x] using
        hG g⁻¹ (G.inv_mem hg) ((g.val.map (algebraMap ℝ ℂ)).mulVec x) (hyx ▸ hy)
    exact complexOrbit_symm G hx ⟨hy, g, hg, hyx⟩

/-- Transitivity of `complexOrbit`. -/
theorem complexOrbit_trans {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y z : Fin n → ℂ}
    (hxy : x ∈ complexOrbit G F y) (hzx : z ∈ complexOrbit G F x) : z ∈ complexOrbit G F y :=
  set_orbit_trans G _ complexAct_mul (complexVariety F) hxy hzx

/-- Two points in the same complex orbit generate the same `complexOrbit`. -/
theorem complexOrbit_eq_of_mem {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y : Fin n → ℂ}
    (hy : y ∈ complexVariety F) (hxy : x ∈ complexOrbit G F y) :
    complexOrbit G F x = complexOrbit G F y :=
  set_orbit_eq_of_mem G _ complexAct_mul complexAct_one (complexVariety F) hy hxy

/-- Any two complex orbits of points in `complexVariety F` are equal or disjoint. -/
theorem complexOrbit_disjoint_or_eq {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) {F : Fin m → MvPolynomial (Fin n) ℝ}
    {x y : Fin n → ℂ} (hx : x ∈ complexVariety F) (hy : y ∈ complexVariety F) :
    complexOrbit G F x = complexOrbit G F y ∨ Disjoint (complexOrbit G F x) (complexOrbit G F y) :=
  set_orbit_disjoint_or_eq G _ complexAct_mul complexAct_one (complexVariety F) hx hy

/-- `complexVariety F` is covered by the union of its complex orbits. -/
theorem complexVariety_eq_iUnion_complexOrbit {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    complexVariety F = ⋃ x ∈ complexVariety F, complexOrbit G F x := by
  ext x; simp only [Set.mem_iUnion, mem_complexOrbit_iff]
  exact ⟨fun hx ↦ ⟨x, hx, hx, 1, G.one_mem, by simp⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩

/-- Existence of a set of complex orbit representatives partitioning `complexVariety F`. -/
theorem exists_complexOrbit_representatives {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    ∃ R ⊆ complexVariety F,
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → complexOrbit G F x ≠ complexOrbit G F y) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (complexOrbit G F x) (complexOrbit G F y)) ∧
      complexVariety F = ⋃ x ∈ R, complexOrbit G F x :=
  set_orbit_exists_rep G _ complexAct_mul complexAct_one (complexVariety F)

/-- Under `IsComplexVarietyInvariant G F`, there exists a representative set `R ⊆ complexVariety F`
with pairwise distinct (disjoint) orbits satisfying
$\mathcal{V}_{\mathbb{C}}(F) = \bigcup_{x \in R} \{g \cdot x : g \in G\}$. -/
theorem exists_complexOrbit_representatives_of_invariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hG : IsComplexVarietyInvariant G F) :
    ∃ R ⊆ complexVariety F,
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → complexOrbit G F x ≠ complexOrbit G F y) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (complexOrbit G F x) (complexOrbit G F y)) ∧
      complexVariety F =
        ⋃ x ∈ R, {y : Fin n → ℂ | ∃ g ∈ G, y = (g.val.map (algebraMap ℝ ℂ)).mulVec x} := by
  obtain ⟨R, hRsub, hne, hdisj, hcov⟩ := exists_complexOrbit_representatives G F
  refine ⟨R, hRsub, hne, hdisj, ?_⟩
  rw [hcov]
  refine Set.iUnion₂_congr fun x hx ↦ ?_
  ext y
  exact mem_complexOrbit_of_invariant hG (hRsub hx)

/-- The real orbit of `x` under `G ≤ GL_n(ℝ)` inside `realVariety F`. -/
noncomputable def realOrbit {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y ∈ realVariety F | ∃ g ∈ G, y = g.val.mulVec x}

/-- Definitional formula for `realOrbit`. -/
lemma realOrbit_def {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (F : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    realOrbit G F x = {y ∈ realVariety F | ∃ g ∈ G, y = g.val.mulVec x} := (rfl)

/-- Membership characterization for `realOrbit`. -/
@[simp] lemma mem_realOrbit_iff {n m : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y : Fin n → ℝ} :
    y ∈ realOrbit G F x ↔ y ∈ realVariety F ∧ ∃ g ∈ G, y = g.val.mulVec x := Iff.rfl

/-- Under `IsRealVarietyInvariant G F`, membership in `realOrbit G F x` reduces to
`y = g *ᵥ x`. -/
lemma mem_realOrbit_of_invariant {n m : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsRealVarietyInvariant G F)
    {x : Fin n → ℝ} (hx : x ∈ realVariety F) {y : Fin n → ℝ} :
    y ∈ realOrbit G F x ↔ ∃ g ∈ G, y = g.val.mulVec x :=
  ⟨fun hy ↦ hy.2, fun ⟨g, hg, hy⟩ ↦ ⟨hy ▸ hG g hg x hx, g, hg, hy⟩⟩

private lemma realAct_mul {n : ℕ} (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    (g₁ * g₂).val.mulVec x = g₁.val.mulVec (g₂.val.mulVec x) := by
  rw [Units.val_mul, Matrix.mulVec_mulVec]

private lemma realAct_one {n : ℕ} (x : Fin n → ℝ) :
    (1 : Matrix.GeneralLinearGroup (Fin n) ℝ).val.mulVec x = x := by simp

/-- Every `x ∈ realVariety F` lies in its own `realOrbit`. -/
theorem self_mem_realOrbit {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ} (hx : x ∈ realVariety F) :
    x ∈ realOrbit G F x := ⟨hx, 1, G.one_mem, by simp⟩

/-- Symmetry of real orbits for `y ∈ realVariety F`. -/
theorem realOrbit_symm {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y : Fin n → ℝ}
    (hy : y ∈ realVariety F) (hxy : x ∈ realOrbit G F y) : y ∈ realOrbit G F x :=
  set_orbit_symm G _ realAct_mul realAct_one (realVariety F) hy hxy

/-- Transitivity of `realOrbit`. -/
theorem realOrbit_trans {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y z : Fin n → ℝ}
    (hxy : x ∈ realOrbit G F y) (hzx : z ∈ realOrbit G F x) : z ∈ realOrbit G F y :=
  set_orbit_trans G _ realAct_mul (realVariety F) hxy hzx

/-- Two points in the same real orbit generate the same `realOrbit`. -/
theorem realOrbit_eq_of_mem {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y : Fin n → ℝ}
    (hy : y ∈ realVariety F) (hxy : x ∈ realOrbit G F y) :
    realOrbit G F x = realOrbit G F y :=
  set_orbit_eq_of_mem G _ realAct_mul realAct_one (realVariety F) hy hxy

/-- Any two real orbits of points in `realVariety F` are equal or disjoint. -/
theorem realOrbit_disjoint_or_eq {n m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    {F : Fin m → MvPolynomial (Fin n) ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ realVariety F) (hy : y ∈ realVariety F) :
    realOrbit G F x = realOrbit G F y ∨ Disjoint (realOrbit G F x) (realOrbit G F y) :=
  set_orbit_disjoint_or_eq G _ realAct_mul realAct_one (realVariety F) hx hy

/-- `realVariety F` is covered by the union of its real orbits. -/
theorem realVariety_eq_iUnion_realOrbit {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    realVariety F = ⋃ x ∈ realVariety F, realOrbit G F x := by
  ext x; simp only [Set.mem_iUnion, mem_realOrbit_iff]
  exact ⟨fun hx ↦ ⟨x, hx, hx, 1, G.one_mem, by simp⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩

/-- Existence of a set of real orbit representatives partitioning `realVariety F`. -/
theorem exists_realOrbit_representatives {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    ∃ R ⊆ realVariety F,
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → realOrbit G F x ≠ realOrbit G F y) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (realOrbit G F x) (realOrbit G F y)) ∧
      realVariety F = ⋃ x ∈ R, realOrbit G F x :=
  set_orbit_exists_rep G _ realAct_mul realAct_one (realVariety F)

end InvarianceAndOrbits

/-! ### Example 3.1: Central sign-reflection symmetry on symmetric quadrics -/

section Example31

/-- The single-equation symmetric quadric system $F(x) = x^\top A x - 1$. -/
noncomputable def exSymF {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) :
    Fin 1 → MvPolynomial (Fin n) ℝ :=
  ![quadPoly A.toMatrix 0 (-1)]

/-- Definitional formula for `exSymF`. -/
lemma exSymF_def {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) :
    exSymF A = ![quadPoly A.toMatrix 0 (-1)] := (rfl)

/-- Entry `0` of `exSymF A` is `quadPoly A.toMatrix 0 (-1)`. -/
@[simp] lemma exSymF_zero {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) :
    exSymF A 0 = quadPoly A.toMatrix 0 (-1) := (rfl)

/-- The central sign subgroup `{I, -I} ≤ GL_n(ℝ)`. -/
def signGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  carrier := {1, -1}
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by rintro a (rfl | rfl) <;> simp

/-- Membership characterization for `signGroup n`. -/
@[simp] lemma mem_signGroup_iff {n : ℕ} {g : Matrix.GeneralLinearGroup (Fin n) ℝ} :
    g ∈ signGroup n ↔ g = 1 ∨ g = -1 := Iff.rfl

/-- For `0 < n`, `signGroup n` has cardinality `2`. -/
theorem ncard_signGroup {n : ℕ} (hn : 0 < n) :
    (signGroup n : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)).ncard = 2 := by
  have hne : (1 : Matrix.GeneralLinearGroup (Fin n) ℝ) ≠ -1 := fun h ↦ by
    have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ g.val ⟨0, hn⟩ ⟨0, hn⟩) h
    simp only [Units.val_one, Units.val_neg, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  exact Set.ncard_pair hne

/-- For `0 < n`, `Nat.card (signGroup n) = 2`. -/
theorem natCard_signGroup {n : ℕ} (hn : 0 < n) : Nat.card (signGroup n) = 2 := by
  change Nat.card (signGroup n : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)) = 2
  rw [Nat.card_coe_set_eq, ncard_signGroup hn]

/-- For `n = 0`, `signGroup 0` is trivial and has cardinality `1`. -/
theorem natCard_signGroup_zero : Nat.card (signGroup 0) = 1 := by
  have : Subsingleton (signGroup 0) :=
    ⟨fun a b ↦ Subtype.ext (Matrix.GeneralLinearGroup.ext fun i ↦ Fin.elim0 i)⟩
  exact Nat.card_unique

/-- `signGroup n` leaves `exSymF A` pointwise invariant, hence linear-span invariant. -/
theorem isSpanInvariant_signGroup_exSymF {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) :
    IsSpanInvariant (signGroup n) (exSymF A) := by
  intro g hg i
  rw [Fin.eq_zero i]
  rcases mem_signGroup_iff.mp hg with rfl | rfl
  · rw [exSymF_zero, actPolyLeft_one]; exact Submodule.subset_span ⟨0, rfl⟩
  · have hact : actPolyLeft (-1 : Matrix.GeneralLinearGroup (Fin n) ℝ) (exSymF A 0) =
        exSymF A 0 := by rw [exSymF_zero, actPolyLeft_quadPoly]; simp
    rw [hact]; exact Submodule.subset_span ⟨0, rfl⟩

/-- `signGroup n` leaves `complexVariety (exSymF A)` invariant. -/
theorem isComplexVarietyInvariant_signGroup_exSymF {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) :
    IsComplexVarietyInvariant (signGroup n) (exSymF A) :=
  (isSpanInvariant_signGroup_exSymF A).isComplexVarietyInvariant

/-- Membership in `complexVariety (exSymF A)` is `∑ i, ∑ j, A_ij * x_i * x_j = 1`. -/
theorem mem_complexVariety_exSymF_iff {n : ℕ} (A : Matrix.SymmFrobenius (Fin n))
    (x : Fin n → ℂ) :
    x ∈ complexVariety (exSymF A) ↔
      (∑ i : Fin n, ∑ j : Fin n, (A.toMatrix i j : ℂ) * x i * x j) = 1 := by
  rw [mem_complexVariety_iff, Fin.forall_fin_one, exSymF_zero, quadPoly_def]
  simp only [Pi.zero_apply, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
    map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Complex.coe_algebraMap, map_neg, map_one, add_neg_eq_zero]

/-- Every point `x ∈ complexVariety (exSymF A)` satisfies `x ≠ -x`. -/
theorem ne_neg_of_mem_complexVariety_exSymF {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)}
    {x : Fin n → ℂ} (hx : x ∈ complexVariety (exSymF A)) : x ≠ -x := by
  intro hneg
  have hx0 : x = 0 := funext fun i ↦ by
    have hi := congrFun hneg i
    rw [Pi.neg_apply, eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero] at hi
    exact hi.resolve_left two_ne_zero
  rw [mem_complexVariety_exSymF_iff, hx0] at hx; simp at hx

private lemma neg_one_complex_mulVec {n : ℕ} (x : Fin n → ℂ) :
    (((-1 : Matrix.GeneralLinearGroup (Fin n) ℝ).val).map (algebraMap ℝ ℂ)).mulVec x = -x := by
  rw [Units.val_neg, Units.val_one, Matrix.map_neg (algebraMap ℝ ℂ) (map_neg _),
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _), Matrix.neg_mulVec,
    Matrix.one_mulVec]

/-- If `x ∈ complexVariety (exSymF A)`, then `-x ∈ complexVariety (exSymF A)`. -/
theorem neg_mem_complexVariety_exSymF {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)}
    {x : Fin n → ℂ} (hx : x ∈ complexVariety (exSymF A)) :
    -x ∈ complexVariety (exSymF A) := by
  simpa only [neg_one_complex_mulVec] using
    isComplexVarietyInvariant_signGroup_exSymF A (-1) (Or.inr rfl) x hx

/-- Under `signGroup n`, the complex orbit of `x ∈ complexVariety (exSymF A)` is `{x, -x}`. -/
theorem complexOrbit_signGroup_exSymF {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)}
    {x : Fin n → ℂ} (hx : x ∈ complexVariety (exSymF A)) :
    complexOrbit (signGroup n) (exSymF A) x = {x, -x} := by
  ext y
  rw [mem_complexOrbit_of_invariant (isComplexVarietyInvariant_signGroup_exSymF A) hx]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    rcases mem_signGroup_iff.mp hg with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Set.mem_singleton_iff.mpr (neg_one_complex_mulVec x))
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, (neg_one_complex_mulVec x).symm⟩

/-- Every complex orbit of `exSymF A` under `signGroup n` has cardinality `2`. -/
theorem ncard_complexOrbit_signGroup_exSymF {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)}
    {x : Fin n → ℂ} (hx : x ∈ complexVariety (exSymF A)) :
    (complexOrbit (signGroup n) (exSymF A) x).ncard = 2 := by
  rw [complexOrbit_signGroup_exSymF hx]
  exact Set.ncard_pair (ne_neg_of_mem_complexVariety_exSymF hx)

private lemma sum_eq_add_of_pair {n : ℕ} {α : Type*} [AddCommMonoid α]
    {i j : Fin n} (hij : i ≠ j) {f : Fin n → α} (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin n, f k = f i + f j := by
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hij]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact hf k hk.1 hk.2

private lemma quadSum_two_coords {n : ℕ} (A : Matrix.SymmFrobenius (Fin n))
    {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) {v : Fin n → ℂ} (hv : ∀ k, k ≠ i₀ → k ≠ j₀ → v k = 0) :
    (∑ i : Fin n, ∑ j : Fin n, (A.toMatrix i j : ℂ) * v i * v j) =
      (A.toMatrix i₀ i₀ : ℂ) * v i₀ ^ 2 + 2 * (A.toMatrix i₀ j₀ : ℂ) * v i₀ * v j₀ +
        (A.toMatrix j₀ j₀ : ℂ) * v j₀ ^ 2 := by
  have hinner : ∀ i : Fin n, (∑ j : Fin n, (A.toMatrix i j : ℂ) * v i * v j) =
      (A.toMatrix i i₀ : ℂ) * v i * v i₀ + (A.toMatrix i j₀ : ℂ) * v i * v j₀ := fun i ↦
    sum_eq_add_of_pair hij fun j hj1 hj2 ↦ by rw [hv j hj1 hj2, mul_zero]
  simp_rw [hinner]
  rw [sum_eq_add_of_pair hij _]
  · rw [A.toMatrix_apply_comm j₀ i₀]; ring
  · intro i hi1 hi2; simp [hv i hi1 hi2]

private lemma exists_seq_complexVariety_exSymF {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix.SymmFrobenius (Fin n)} (hA : A ≠ 0) :
    ∃ (k₀ : Fin n) (x : ℕ → Fin n → ℂ),
      (∀ k, x k ∈ complexVariety (exSymF A)) ∧ ∀ k, x k k₀ = (k : ℂ) + 1 := by
  classical
  by_cases hdiag : ∃ i₀ : Fin n, A.toMatrix i₀ i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hdiag
    have hn1 : 1 < n := by omega
    let k₀ : Fin n := if i₀ = ⟨0, by omega⟩ then ⟨1, hn1⟩ else ⟨0, by omega⟩
    have hk₀ : k₀ ≠ i₀ := by
      dsimp [k₀]; split_ifs with h
      · subst h; intro heq; exact absurd (congrArg Fin.val heq) (by simp)
      · exact Ne.symm h
    let a : ℂ := (A.toMatrix i₀ i₀ : ℂ)
    let b : ℂ := (A.toMatrix i₀ k₀ : ℂ)
    let c : ℂ := (A.toMatrix k₀ k₀ : ℂ)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hi₀
    have hw : ∀ k : ℕ, ∃ z : ℂ,
        z * z = (b * ((k : ℂ) + 1)) ^ 2 - a * (c * ((k : ℂ) + 1) ^ 2 - 1) := fun k ↦ by
      obtain ⟨z, hz⟩ := IsAlgClosed.isSquare
        ((b * ((k : ℂ) + 1)) ^ 2 - a * (c * ((k : ℂ) + 1) ^ 2 - 1))
      exact ⟨z, hz.symm⟩
    choose z hz using hw
    let x : ℕ → Fin n → ℂ := fun k i ↦
      if i = i₀ then (-b * ((k : ℂ) + 1) + z k) / a else if i = k₀ then (k : ℂ) + 1 else 0
    refine ⟨k₀, x, fun k ↦ ?_, fun k ↦ by simp [x, hk₀]⟩
    rw [mem_complexVariety_exSymF_iff, quadSum_two_coords A hk₀.symm
      (fun j hj1 hj2 ↦ by simp [x, hj1, hj2])]
    let s : ℂ := (-b * ((k : ℂ) + 1) + z k) / a
    let t : ℂ := (k : ℂ) + 1
    have hxi : x k i₀ = s := by simp [x, s]
    have hxk : x k k₀ = t := by simp [x, hk₀, t]
    rw [hxi, hxk]
    have has : a * s = -b * t + z k := by dsimp [s, t]; field_simp [ha]
    refine mul_left_cancel₀ ha ?_
    calc a * ((A.toMatrix i₀ i₀ : ℂ) * s ^ 2 + 2 * (A.toMatrix i₀ k₀ : ℂ) * s * t +
          (A.toMatrix k₀ k₀ : ℂ) * t ^ 2)
      _ = (a * s + b * t) * (a * s + b * t) - (b * t) ^ 2 + a * (c * t ^ 2) := by
          dsimp [a, b, c]; ring
      _ = z k * z k - (b * t) ^ 2 + a * (c * t ^ 2) := by rw [has]; ring
      _ = ((b * t) ^ 2 - a * (c * t ^ 2 - 1)) - (b * t) ^ 2 + a * (c * t ^ 2) := by rw [hz k]
      _ = a * 1 := by ring
  · push Not at hdiag
    have hAne : A.toMatrix ≠ 0 := fun h0 ↦ hA (Matrix.SymmFrobenius.toMatrix_injective h0)
    have hEx : ∃ i₀ j₀ : Fin n, A.toMatrix i₀ j₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hAne (Matrix.ext hnone)
    obtain ⟨i₀, j₀, hij⟩ := hEx
    have hij_ne : i₀ ≠ j₀ := fun h ↦ hij (h ▸ hdiag i₀)
    let b : ℂ := (A.toMatrix i₀ j₀ : ℂ)
    have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr hij
    let x : ℕ → Fin n → ℂ := fun k i ↦
      if i = i₀ then (2 * b * ((k : ℂ) + 1))⁻¹ else if i = j₀ then (k : ℂ) + 1 else 0
    refine ⟨j₀, x, fun k ↦ ?_, fun k ↦ by simp [x, hij_ne.symm]⟩
    rw [mem_complexVariety_exSymF_iff, quadSum_two_coords A hij_ne
      (fun j hj1 hj2 ↦ by simp [x, hj1, hj2]), hdiag i₀, hdiag j₀]
    let t : ℂ := (k : ℂ) + 1
    have ht : t ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0
      simp only [t, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxi : x k i₀ = (2 * b * t)⁻¹ := by simp [x, t]
    have hxj : x k j₀ = t := by simp [x, hij_ne.symm, t]
    rw [hxi, hxj]; simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
    change 2 * b * (2 * b * t)⁻¹ * t = 1
    field_simp [hb, ht]

/-- For `2 ≤ n` and `A ≠ 0`, `complexVariety (exSymF A)` is infinite. -/
theorem infinite_complexVariety_exSymF {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix.SymmFrobenius (Fin n)} (hA : A ≠ 0) :
    Set.Infinite (complexVariety (exSymF A)) := by
  obtain ⟨k₀, x, hxmem, hxk₀⟩ := exists_seq_complexVariety_exSymF hn hA
  refine Set.infinite_of_injective_forall_mem (f := x) ?_ hxmem
  intro k l hkl
  have hk := congrFun hkl k₀
  rw [hxk₀ k, hxk₀ l, add_right_cancel_iff] at hk
  exact Nat.cast_injective hk

/-- For `2 ≤ n` and `A ≠ 0`, `signGroup n` partitions `complexVariety (exSymF A)` into infinitely
many distinct orbits (each of cardinality `2`). -/
theorem infinite_orbits_signGroup_exSymF {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix.SymmFrobenius (Fin n)} (hA : A ≠ 0) :
    Set.Infinite (complexOrbit (signGroup n) (exSymF A) '' complexVariety (exSymF A)) := by
  obtain ⟨k₀, x, hxmem, hxk₀⟩ := exists_seq_complexVariety_exSymF hn hA
  refine Set.infinite_of_injective_forall_mem
    (f := fun k ↦ complexOrbit (signGroup n) (exSymF A) (x k)) ?_
    (fun k ↦ ⟨x k, hxmem k, rfl⟩)
  intro k l hkl
  have hkl' :
      complexOrbit (signGroup n) (exSymF A) (x k) =
        complexOrbit (signGroup n) (exSymF A) (x l) := hkl
  have hmem : x k ∈ complexOrbit (signGroup n) (exSymF A) (x l) := by
    rw [← hkl']; exact self_mem_complexOrbit (signGroup n) (hxmem k)
  rw [complexOrbit_signGroup_exSymF (hxmem l)] at hmem
  rcases hmem with h | h
  · have hk := congrFun h k₀; rw [hxk₀ k, hxk₀ l, add_right_cancel_iff] at hk
    exact Nat.cast_injective hk
  · exfalso
    have hk := congrFun h k₀; rw [Pi.neg_apply, hxk₀ k, hxk₀ l] at hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]

/-- Boundary case `n = 0`: `complexVariety (exSymF A)` is empty. -/
theorem complexVariety_exSymF_zero_dim (A : Matrix.SymmFrobenius (Fin 0)) :
    complexVariety (exSymF A) = ∅ := by
  ext x; rw [mem_complexVariety_exSymF_iff]; simp

/-- Boundary case `A = 0`: `complexVariety (exSymF 0)` is empty. -/
theorem complexVariety_exSymF_zero_matrix (n : ℕ) :
    complexVariety (exSymF (0 : Matrix.SymmFrobenius (Fin n))) = ∅ := by
  ext x; rw [mem_complexVariety_exSymF_iff]; simp

/-- Boundary case `n = 1, A = 1`: `complexVariety (exSymF A)` is `{![1], ![-1]}` with 1 orbit. -/
theorem complexVariety_exSymF_finOne_one :
    let A : Matrix.SymmFrobenius (Fin 1) :=
      Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isSymm_one
    complexVariety (exSymF A) = {![(1 : ℂ)], ![(-1 : ℂ)]} ∧
      (complexOrbit (signGroup 1) (exSymF A) '' complexVariety (exSymF A)).ncard = 1 := by
  intro A
  have hvar : complexVariety (exSymF A) = {![(1 : ℂ)], ![(-1 : ℂ)]} := by
    ext x; rw [mem_complexVariety_exSymF_iff]
    simp only [Fin.sum_univ_one, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply_eq,
      Complex.ofReal_one, one_mul, Set.mem_insert_iff, Set.mem_singleton_iff, A]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hsq : (x 0 - 1) * (x 0 + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hsq with h1 | h2
      · left; ext i; fin_cases i; exact sub_eq_zero.mp h1
      · right; ext i; fin_cases i; exact eq_neg_of_add_eq_zero_left h2
    · rcases hx with rfl | rfl <;> norm_num
  refine ⟨hvar, ?_⟩
  have horb :
      complexOrbit (signGroup 1) (exSymF A) '' complexVariety (exSymF A) =
        {complexOrbit (signGroup 1) (exSymF A) ![(1 : ℂ)]} := by
    ext S; simp only [Set.mem_image, hvar, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hS ↦ ⟨![(1 : ℂ)], Or.inl rfl, hS.symm⟩⟩
    rintro ⟨y, rfl | rfl, rfl⟩
    · rfl
    · have hm1mem : ![(-1 : ℂ)] ∈ complexVariety (exSymF A) := by rw [hvar]; simp
      have hm : ![(1 : ℂ)] ∈ complexOrbit (signGroup 1) (exSymF A) ![(-1 : ℂ)] := by
        rw [complexOrbit_signGroup_exSymF hm1mem]; right; ext i; fin_cases i; simp
      exact (complexOrbit_eq_of_mem (signGroup 1) hm1mem hm).symm
  rw [horb, Set.ncard_singleton]

end Example31


end Papers.arxiv_2211_05645
