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

public import PaperLib.NumberTheory.DiophantineApproximation.KleinPolyhedron
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Symmetries of Algebraic Continued Fractions

This module formalizes hyperbolic integer operators, algebraic continued fractions, integer
symmetry groups, induced eigenline permutations, Dirichlet/palindromic/cyclic/proper/improper
symmetries, projective `GL_n(ℤ)` vector equivalence, and the four-dimensional lattice-basis
predicates for I. A. Tlyustangelov, *On symmetries of 3-dimensional algebraic continued fractions*
(`arXiv:2212.04758v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.IsHyperbolicGL`, `Papers.arxiv_2212_04758.IsHyperbolicSL`
* `Papers.arxiv_2212_04758.IsEigenlineFrame`, `Papers.arxiv_2212_04758.IsAssociatedCF`,
  `Papers.arxiv_2212_04758.IsAlgebraicCF`, `Papers.arxiv_2212_04758.algebraicCFSet`
* `Papers.arxiv_2212_04758.symZ`, `Papers.arxiv_2212_04758.symPerm`,
  `Papers.arxiv_2212_04758.IsDirichletSymmetry`,
  `Papers.arxiv_2212_04758.IsPalindromicSymmetry`, `Papers.arxiv_2212_04758.IsPalindromicCF`,
  `Papers.arxiv_2212_04758.IsCyclicSymmetry`, `Papers.arxiv_2212_04758.IsProperSymmetry`,
  `Papers.arxiv_2212_04758.IsImproperSymmetry`,
  `Papers.arxiv_2212_04758.IsProperCyclicSymmetry`,
  `Papers.arxiv_2212_04758.reducedSymmetry`
* `Papers.arxiv_2212_04758.VecEquiv`, `Papers.arxiv_2212_04758.IsLatticeBasis4`,
  `Papers.arxiv_2212_04758.BasisCase22`, `Papers.arxiv_2212_04758.PrintedBasisCase22`,
  `Papers.arxiv_2212_04758.BasisCase4`, `Papers.arxiv_2212_04758.PrintedBasisCase4`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 1 (, lines 158–216), Section 2 (`main.tex:221`), Section 3
  (, lines 359–361), and Section 4 (,
  , lines 471–497 and 2244–2262).

## Formalization Notes

* In Lemma 7 item `(10)` (`main.tex:494`), the fourth vector is printed with `\frac{1}{2}\vec z_4`,
  whereas the proof of Lemma 7 (`main.tex:1960`) and the proof of Theorem 3 (`main.tex:3944`) use
  `\frac{1}{4}\vec z_4`; both `PrintedBasisCase22` and `BasisCase22` are defined here.
* In Lemma 8 (`main.tex:2249-2261`), the surviving seven subcases are printed as
  `{(4), (8), (7), (3), (10), (5), (1)}`, whereas the proof of Lemma 8 (`main.tex:2284`) eliminates
  cases `{(8), (9), (10), (11)}` and the proof of Theorem 4 (`main.tex:3964-4015`) uses cases
  `{(1), (2), (3), (4), (5), (6), (7)}`; both `PrintedBasisCase4` and `BasisCase4` are defined here.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix

/-! ### Hyperbolic integer operators and algebraic continued fractions -/

/-- An operator `A ∈ GL_n(ℤ)` is *hyperbolic* if its characteristic polynomial over `ℚ` is
irreducible and its characteristic polynomial over `ℝ` splits into linear factors (all eigenvalues
are real). -/
def IsHyperbolicGL {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  Irreducible ((A.1.map (Int.castRingHom ℚ)).charpoly) ∧
    ((A.1.map (Int.castRingHom ℝ)).charpoly).Splits

/-- Definitional expansion of `IsHyperbolicGL`. -/
theorem isHyperbolicGL_def {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsHyperbolicGL A ↔
      Irreducible ((A.1.map (Int.castRingHom ℚ)).charpoly) ∧
        ((A.1.map (Int.castRingHom ℝ)).charpoly).Splits := by rfl

@[simp]
theorem isHyperbolicGL_iff {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    IsHyperbolicGL A ↔
      Irreducible ((A.1.map (Int.castRingHom ℚ)).charpoly) ∧
        ((A.1.map (Int.castRingHom ℝ)).charpoly).Splits := by rfl

/-- Canonical embedding of `SL_n(ℤ)` into `GL_n(ℤ)`. -/
noncomputable def slToGL {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    Matrix.GeneralLinearGroup (Fin n) ℤ :=
  Matrix.GeneralLinearGroup.mk'' A.1 (by simp [A.2])

@[simp]
theorem slToGL_val {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    (slToGL A).1 = A.1 := by rfl

/-- An operator `A ∈ SL_n(ℤ)` is *hyperbolic* if it is hyperbolic as an element of `GL_n(ℤ)`. -/
def IsHyperbolicSL {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) : Prop :=
  IsHyperbolicGL (slToGL A)

/-- Definitional expansion of `IsHyperbolicSL`. -/
theorem isHyperbolicSL_def {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    IsHyperbolicSL A ↔ IsHyperbolicGL (slToGL A) := by rfl

@[simp]
theorem isHyperbolicSL_iff {n : ℕ} {A : Matrix.SpecialLinearGroup (Fin n) ℤ} :
    IsHyperbolicSL A ↔
      Irreducible ((A.1.map (Int.castRingHom ℚ)).charpoly) ∧
        ((A.1.map (Int.castRingHom ℝ)).charpoly).Splits := by rfl

/-- A family `l : Fin n → Submodule ℝ (Fin n → ℝ)` is an *eigenline frame* of `A ∈ GL_n(ℤ)` if `l`
is a line frame of `Fin n → ℝ` and each `l i` consists of eigenvectors of `A` for a real
eigenvalue. -/
def IsEigenlineFrame {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Prop :=
  IsLineFrame l ∧ ∀ i, ∃ μ : ℝ, ∀ x ∈ l i, glZLinearEquiv A x = μ • x

/-- Definitional expansion of `IsEigenlineFrame`. -/
theorem isEigenlineFrame_def {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsEigenlineFrame A l ↔
      IsLineFrame l ∧ ∀ i, ∃ μ : ℝ, ∀ x ∈ l i, glZLinearEquiv A x = μ • x := by rfl

@[simp]
theorem isEigenlineFrame_iff {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} :
    IsEigenlineFrame A l ↔
      IsLineFrame l ∧ ∀ i, ∃ μ : ℝ, ∀ x ∈ l i, glZLinearEquiv A x = μ • x := by rfl

/-- The continued fraction `CF(l)` is *associated* with `A ∈ GL_n(ℤ)` if `A` is hyperbolic and `l`
is an eigenline frame of `A`. -/
def IsAssociatedCF {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Prop :=
  IsHyperbolicGL A ∧ IsEigenlineFrame A l

/-- Definitional expansion of `IsAssociatedCF`. -/
theorem isAssociatedCF_def {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsAssociatedCF A l ↔ IsHyperbolicGL A ∧ IsEigenlineFrame A l := by rfl

@[simp]
theorem isAssociatedCF_iff {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} :
    IsAssociatedCF A l ↔ IsHyperbolicGL A ∧ IsEigenlineFrame A l := by rfl

/-- A line frame `l : Fin n → Submodule ℝ (Fin n → ℝ)` defines an *algebraic continued fraction* if
it is associated with some hyperbolic operator `A ∈ GL_n(ℤ)`. -/
def IsAlgebraicCF {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin n) ℤ, IsAssociatedCF A l

/-- Definitional expansion of `IsAlgebraicCF`. -/
theorem isAlgebraicCF_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsAlgebraicCF l ↔ ∃ A : Matrix.GeneralLinearGroup (Fin n) ℤ, IsAssociatedCF A l := by rfl

@[simp]
theorem isAlgebraicCF_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} :
    IsAlgebraicCF l ↔ ∃ A : Matrix.GeneralLinearGroup (Fin n) ℤ, IsAssociatedCF A l := by rfl

/-- The class `𝔄_d` of `d`-dimensional algebraic continued fractions in `Fin (d + 1) → ℝ`. -/
def algebraicCFSet (d : ℕ) : Set (Set (Fin (d + 1) → ℝ)) :=
  { S | ∃ l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ),
      IsAlgebraicCF l ∧ S = continuedFraction l }

/-- Definitional expansion of `algebraicCFSet`. -/
theorem algebraicCFSet_def (d : ℕ) :
    algebraicCFSet d =
      { S | ∃ l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ),
          IsAlgebraicCF l ∧ S = continuedFraction l } := by rfl

/-! ### Symmetry group `Sym_ℤ(CF)` and induced line permutations -/

/-- The integer symmetry group `Sym_ℤ(CF(l)) = { G ∈ GL_n(ℤ) | G(CF(l)) = CF(l) }`. -/
def symZ {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) where
  carrier := { G | glZLinearEquiv G '' continuedFraction l = continuedFraction l }
  one_mem' := by simp
  mul_mem' {G₁ G₂} h₁ h₂ := by
    change glZLinearEquiv (G₁ * G₂) '' continuedFraction l = continuedFraction l
    have hcomp : (glZLinearEquiv (G₁ * G₂) : (Fin n → ℝ) → (Fin n → ℝ)) =
        (glZLinearEquiv G₁) ∘ (glZLinearEquiv G₂) := by
      ext x; simp [glZLinearEquiv_mul]
    rw [hcomp, Set.image_comp]
    exact (congrArg (glZLinearEquiv G₁ '' ·) h₂).trans h₁
  inv_mem' {G} hG := by
    change glZLinearEquiv G⁻¹ '' continuedFraction l = continuedFraction l
    rw [← glZLinearEquiv_symm]
    ext x
    rw [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ glZLinearEquiv G '' continuedFraction l := hG.symm ▸ hy
      rcases hy' with ⟨z, hz, rfl⟩
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    · intro hx
      refine ⟨glZLinearEquiv G x, ?_, (glZLinearEquiv G).symm_apply_apply x⟩
      exact hG ▸ ⟨x, hx, rfl⟩

@[simp]
theorem mem_symZ_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    G ∈ symZ l ↔ glZLinearEquiv G '' continuedFraction l = continuedFraction l := by rfl

/-- The permutation `σ_G` of `Fin n` satisfying `G(l_i) = l_{σ_G(i)}` when such a permutation
exists (and `1` otherwise). -/
noncomputable def symPerm {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Equiv.Perm (Fin n) := by
  classical
  exact if h : ∃ σ : Equiv.Perm (Fin n),
      ∀ i, Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l (σ i)
    then h.choose else 1

/-- Specification of `symPerm` whenever `G` permutes the lines `l`. -/
theorem symPerm_spec {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (h : ∃ σ : Equiv.Perm (Fin n),
      ∀ i, Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l (σ i)) (i : Fin n) :
    Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l (symPerm l G i) := by
  unfold symPerm
  split_ifs
  exact h.choose_spec i

/-- Uniqueness of `symPerm` for a line frame `l`. -/
theorem symPerm_eq_of_map_eq {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsLineFrame l) {G : Matrix.GeneralLinearGroup (Fin n) ℤ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l (σ i)) :
    symPerm l G = σ := by
  refine Equiv.Perm.ext fun i ↦ ?_
  exact hl.injective ((symPerm_spec ⟨σ, hσ⟩ i).symm.trans (hσ i))

/-- For an irrational frame `l`, `G ∈ Sym_ℤ(CF(l))` if and only if `G` induces a unique permutation
`σ_G` of the frame lines. -/
theorem mem_symZ_iff_existsUnique_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    G ∈ symZ l ↔ ∃! σ : Equiv.Perm (Fin n),
      ∀ i, Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l (σ i) := by
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hl).1
  rw [mem_symZ_iff, glZLinearEquiv_image_continuedFraction_eq_iff hl G]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ, fun τ hτ ↦ ?_⟩, fun ⟨σ, hσ, _⟩ ↦ ⟨σ, hσ⟩⟩
  exact Equiv.Perm.ext fun i ↦ hlf.injective ((hτ i).symm.trans (hσ i))

/-- Every `G ∈ symZ l` of an irrational frame maps `l i` to `l (symPerm l G i)`. -/
theorem map_line_eq_symPerm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symZ l)
    (i : Fin n) :
    Submodule.map (glZLinearEquiv G).toLinearMap (l i) = l (symPerm l G i) :=
  symPerm_spec ((glZLinearEquiv_image_continuedFraction_eq_iff hl G).mp hG) i

/-- `symPerm` sends `1` to `1` on any line frame. -/
theorem symPerm_one {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsLineFrame l) :
    symPerm l 1 = 1 := by
  refine symPerm_eq_of_map_eq hl fun i ↦ ?_
  ext x; simp

/-- `symPerm` is multiplicative on `symZ l` for an irrational frame `l`. -/
theorem symPerm_mul {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsIrrationalFrame l)
    {G₁ G₂ : Matrix.GeneralLinearGroup (Fin n) ℤ} (h₁ : G₁ ∈ symZ l) (h₂ : G₂ ∈ symZ l) :
    symPerm l (G₁ * G₂) = symPerm l G₁ * symPerm l G₂ := by
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hl).1
  refine symPerm_eq_of_map_eq hlf fun i ↦ ?_
  have hlin : (glZLinearEquiv (G₁ * G₂)).toLinearMap =
      (glZLinearEquiv G₁).toLinearMap.comp (glZLinearEquiv G₂).toLinearMap := by
    ext x; simp [glZLinearEquiv_mul]
  rw [hlin, Submodule.map_comp, map_line_eq_symPerm hl h₂ i, map_line_eq_symPerm hl h₁]
  rfl

/-- `symPerm` commutes with natural powers on `symZ l` for an irrational frame `l`. -/
theorem symPerm_pow {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsIrrationalFrame l)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symZ l) (k : ℕ) :
    symPerm l (G ^ k) = (symPerm l G) ^ k := by
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hl).1
  induction k with
  | zero => simp [symPerm_one hlf]
  | succ k ih => rw [pow_succ, pow_succ, symPerm_mul hl ((symZ l).pow_mem hG k) hG, ih]

/-! ### Dirichlet, palindromic, cyclic, proper, and improper symmetries -/

/-- `G` is a *Dirichlet symmetry* of `CF(l)` if `G ∈ Sym_ℤ(CF(l))` and `σ_G = id`. -/
def IsDirichletSymmetry {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  G ∈ symZ l ∧ symPerm l G = 1

/-- Definitional expansion of `IsDirichletSymmetry`. -/
theorem isDirichletSymmetry_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsDirichletSymmetry l G ↔ G ∈ symZ l ∧ symPerm l G = 1 := by rfl

@[simp]
theorem isDirichletSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    IsDirichletSymmetry l G ↔ G ∈ symZ l ∧ symPerm l G = 1 := by rfl

/-- `G` is a *palindromic symmetry* of `CF(l)` if `G ∈ Sym_ℤ(CF(l))` and `G` is not a Dirichlet
symmetry (`σ_G ≠ id`). -/
def IsPalindromicSymmetry {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  G ∈ symZ l ∧ ¬ IsDirichletSymmetry l G

/-- Definitional expansion of `IsPalindromicSymmetry`. -/
theorem isPalindromicSymmetry_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsPalindromicSymmetry l G ↔ G ∈ symZ l ∧ ¬ IsDirichletSymmetry l G := by rfl

@[simp]
theorem isPalindromicSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    IsPalindromicSymmetry l G ↔ G ∈ symZ l ∧ symPerm l G ≠ 1 :=
  ⟨fun ⟨hG, hnd⟩ ↦ ⟨hG, fun h1 ↦ hnd ⟨hG, h1⟩⟩,
    fun ⟨hG, hne⟩ ↦ ⟨hG, fun ⟨_, h1⟩ ↦ hne h1⟩⟩

/-- A continued fraction `CF(l)` is *palindromic* if its set of palindromic symmetries is
nonempty. -/
def IsPalindromicCF {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ G : Matrix.GeneralLinearGroup (Fin n) ℤ, IsPalindromicSymmetry l G

/-- Definitional expansion of `IsPalindromicCF`. -/
theorem isPalindromicCF_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsPalindromicCF l ↔ ∃ G : Matrix.GeneralLinearGroup (Fin n) ℤ, IsPalindromicSymmetry l G := by
  rfl

/-- `G` is a *cyclic symmetry* of `CF(l)` if `G ∈ Sym_ℤ(CF(l))` and `σ_G` is a full `n`-cycle on
`Fin n`. -/
def IsCyclicSymmetry {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  G ∈ symZ l ∧ (symPerm l G).IsCycle ∧ (symPerm l G).support.card = n

/-- Definitional expansion of `IsCyclicSymmetry`. -/
theorem isCyclicSymmetry_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsCyclicSymmetry l G ↔
      G ∈ symZ l ∧ (symPerm l G).IsCycle ∧ (symPerm l G).support.card = n := by rfl

@[simp]
theorem isCyclicSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    IsCyclicSymmetry l G ↔
      G ∈ symZ l ∧ (symPerm l G).IsCycle ∧ (symPerm l G).support.card = n := by rfl

/-- Every cyclic symmetry of `CF(l)` is a palindromic symmetry. -/
theorem IsCyclicSymmetry.isPalindromicSymmetry {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : IsCyclicSymmetry l G) :
    IsPalindromicSymmetry l G :=
  isPalindromicSymmetry_iff.mpr ⟨hG.1, hG.2.1.ne_one⟩

/-- A palindromic symmetry `G` of `CF(l)` is *proper* if `G` has a fixed point on some Klein sail of
`CF(l)`. -/
def IsProperSymmetry {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  IsPalindromicSymmetry l G ∧
    ∃ C ∈ simplicialCones l, ∃ x ∈ kleinSail C, glZLinearEquiv G x = x

/-- Definitional expansion of `IsProperSymmetry`. -/
theorem isProperSymmetry_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperSymmetry l G ↔
      IsPalindromicSymmetry l G ∧
        ∃ C ∈ simplicialCones l, ∃ x ∈ kleinSail C, glZLinearEquiv G x = x := by rfl

/-- A palindromic symmetry `G` of `CF(l)` is *improper* if it is not proper. -/
def IsImproperSymmetry {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  IsPalindromicSymmetry l G ∧ ¬ IsProperSymmetry l G

/-- Definitional expansion of `IsImproperSymmetry`. -/
theorem isImproperSymmetry_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsImproperSymmetry l G ↔ IsPalindromicSymmetry l G ∧ ¬ IsProperSymmetry l G := by rfl

/-- `G` is a *proper cyclic symmetry* of `CF(l)` if it is both proper and cyclic. -/
def IsProperCyclicSymmetry {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  IsProperSymmetry l G ∧ IsCyclicSymmetry l G

/-- Definitional expansion of `IsProperCyclicSymmetry`. -/
theorem isProperCyclicSymmetry_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperCyclicSymmetry l G ↔ IsProperSymmetry l G ∧ IsCyclicSymmetry l G := by rfl

@[simp]
theorem isProperCyclicSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    IsProperCyclicSymmetry l G ↔ IsProperSymmetry l G ∧ IsCyclicSymmetry l G := by rfl

/-- The reduced involution symmetry associated with `G`, defined as `G^2` when `ord(σ_G) = 4` and
`G` otherwise. -/
noncomputable def reducedSymmetry (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin 4) ℤ) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  if orderOf (symPerm l G) = 4 then G ^ 2 else G

/-- Definitional expansion of `reducedSymmetry`. -/
theorem reducedSymmetry_def (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ))
    (G : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    reducedSymmetry l G = (if orderOf (symPerm l G) = 4 then G ^ 2 else G) := by rfl

/-! ### Projective `GL_n(ℤ)` equivalence of vectors -/

/-- Two vectors `v₁, v₂ ∈ ℝ^n` are projectively `GL_n(ℤ)`-equivalent (`v₁ ∼ v₂`) if there exist
`X ∈ GL_n(ℤ)` and `μ ≠ 0` in `ℝ` such that `X v₁ = μ v₂`. -/
def VecEquiv {n : ℕ} (v₁ v₂ : Fin n → ℝ) : Prop :=
  ∃ X : Matrix.GeneralLinearGroup (Fin n) ℤ, ∃ μ : ℝ, μ ≠ 0 ∧ glZLinearEquiv X v₁ = μ • v₂

/-- Definitional expansion of `VecEquiv`. -/
theorem vecEquiv_def {n : ℕ} (v₁ v₂ : Fin n → ℝ) :
    VecEquiv v₁ v₂ ↔
      ∃ X : Matrix.GeneralLinearGroup (Fin n) ℤ, ∃ μ : ℝ, μ ≠ 0 ∧
        glZLinearEquiv X v₁ = μ • v₂ := by rfl

/-- `VecEquiv` is reflexive. -/
theorem VecEquiv.refl {n : ℕ} (v : Fin n → ℝ) : VecEquiv v v :=
  ⟨1, 1, one_ne_zero, by simp [glZLinearEquiv_one]⟩

/-- `VecEquiv` is symmetric. -/
theorem VecEquiv.symm {n : ℕ} {v₁ v₂ : Fin n → ℝ} (h : VecEquiv v₁ v₂) : VecEquiv v₂ v₁ := by
  rcases h with ⟨X, μ, hμ, hX⟩
  refine ⟨X⁻¹, μ⁻¹, inv_ne_zero hμ, ?_⟩
  rw [← glZLinearEquiv_symm]
  have h1 : (glZLinearEquiv X).symm (μ • v₂) = v₁ := by
    rw [← hX, ContinuousLinearEquiv.symm_apply_apply]
  rw [map_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hμ] using congrArg (μ⁻¹ • ·) h1

/-- `VecEquiv` is transitive. -/
theorem VecEquiv.trans {n : ℕ} {v₁ v₂ v₃ : Fin n → ℝ}
    (h₁₂ : VecEquiv v₁ v₂) (h₂₃ : VecEquiv v₂ v₃) : VecEquiv v₁ v₃ := by
  rcases h₁₂ with ⟨X₁, μ₁, hμ₁, hX₁⟩
  rcases h₂₃ with ⟨X₂, μ₂, hμ₂, hX₂⟩
  refine ⟨X₂ * X₁, μ₂ * μ₁, mul_ne_zero hμ₂ hμ₁, ?_⟩
  calc glZLinearEquiv (X₂ * X₁) v₁
      = glZLinearEquiv X₂ (glZLinearEquiv X₁ v₁) := by simp [glZLinearEquiv_mul]
    _ = glZLinearEquiv X₂ (μ₁ • v₂) := by rw [hX₁]
    _ = μ₁ • (μ₂ • v₃) := by rw [map_smul, hX₂]
    _ = (μ₂ * μ₁) • v₃ := by rw [smul_smul, mul_comm]

/-! ### Four-dimensional lattice bases and Section 4 cases -/

/-- Four vectors `b : Fin 4 → (Fin 4 → ℝ)` form a `ℤ`-basis of the standard lattice `ℤ^4` in `ℝ^4`
if their `ℤ`-span coincides with `integerLattice (Fin 4)`. -/
def IsLatticeBasis4 (b : Fin 4 → (Fin 4 → ℝ)) : Prop :=
  (Submodule.span ℤ (Set.range b) : Set (Fin 4 → ℝ)) = integerLattice (Fin 4)

/-- Definitional expansion of `IsLatticeBasis4`. -/
theorem isLatticeBasis4_def (b : Fin 4 → (Fin 4 → ℝ)) :
    IsLatticeBasis4 b ↔
      (Submodule.span ℤ (Set.range b) : Set (Fin 4 → ℝ)) = integerLattice (Fin 4) := by rfl

/-- Characterization of `IsLatticeBasis4` via `GL_4(ℤ)` column matrices. -/
theorem isLatticeBasis4_iff_exists_glZ (b : Fin 4 → (Fin 4 → ℝ)) :
    IsLatticeBasis4 b ↔
      ∃ B : Matrix.GeneralLinearGroup (Fin 4) ℤ, ∀ i j, b i j = (B.1 j i : ℝ) := by
  constructor
  · intro hb
    have hb_mem : ∀ i, ∃ col : Fin 4 → ℤ, (fun j ↦ (col j : ℝ)) = b i := fun i ↦ by
      rw [← mem_integerLattice_iff, ← hb]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose col hcol using hb_mem
    let Bmat : Matrix (Fin 4) (Fin 4) ℤ := fun j i ↦ col i j
    let eInt : Fin 4 → Fin 4 → ℤ := fun k ↦ Pi.single k 1
    have he_mem : ∀ k : Fin 4, ∃ c : Fin 4 → ℤ,
        ∑ i, c i • b i = fun j ↦ (eInt k j : ℝ) := fun k ↦ by
      have hk : (fun j : Fin 4 ↦ (eInt k j : ℝ)) ∈ Submodule.span ℤ (Set.range b) := by
        change _ ∈ (Submodule.span ℤ (Set.range b) : Set (Fin 4 → ℝ))
        rw [hb]
        exact intCast_mem_integerLattice (eInt k)
      rwa [Submodule.mem_span_range_iff_exists_fun] at hk
    choose c hc using he_mem
    let Cmat : Matrix (Fin 4) (Fin 4) ℤ := fun i k ↦ c k i
    have hBC : Bmat * Cmat = 1 := by
      ext j k
      have hjk := congr_fun (hc k) j
      simp only [Finset.sum_apply, zsmul_eq_mul, ← hcol] at hjk
      have hcast : ((∑ i, Bmat j i * Cmat i k : ℤ) : ℝ) = (eInt k j : ℝ) := by
        simpa [Bmat, Cmat, mul_comm] using hjk
      have hint : (∑ i, Bmat j i * Cmat i k) = eInt k j := Int.cast_injective hcast
      simpa [eInt, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hint
    have hCB : Cmat * Bmat = 1 := mul_eq_one_comm.mp hBC
    exact ⟨⟨Bmat, Cmat, hBC, hCB⟩, fun i j ↦ (congr_fun (hcol i) j).symm⟩
  · rintro ⟨B, hB⟩
    ext x
    change x ∈ Submodule.span ℤ (Set.range b) ↔ x ∈ integerLattice (Fin 4)
    rw [Submodule.mem_span_range_iff_exists_fun, mem_integerLattice_iff]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨B.1.mulVec c, ?_⟩
      ext j
      simp [Matrix.mulVec, dotProduct, hB, mul_comm]
    · rintro ⟨z, rfl⟩
      refine ⟨B⁻¹.1.mulVec z, ?_⟩
      ext j
      have hmul : B.1.mulVec (B⁻¹.1.mulVec z) j = z j := by
        rw [Matrix.mulVec_mulVec]; simp
      have hexp : ∑ i, B.1 j i * (B⁻¹.1.mulVec z i) = z j := by
        simpa [Matrix.mulVec, dotProduct] using hmul
      have hcast : ((∑ i, B.1 j i * (B⁻¹.1.mulVec z i) : ℤ) : ℝ) = (z j : ℝ) :=
        congrArg Int.cast hexp
      simpa [Finset.sum_apply, zsmul_eq_mul, hB, mul_comm] using hcast

/-- The `11` candidate 4-tuples of rational linear combinations of `z 0, z 1, z 2, z 3` for
`(2, 2)`-symmetry lattice bases, with coefficient `1 / 4` on `z 3` in the fourth vector at
index `9`. -/
@[expose] noncomputable def basisVecs22 (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) :
    Fin 4 → (Fin 4 → ℝ) :=
  match i with
  | ⟨0, _⟩ => ![z 0, z 1, z 2, (1 / 4 : ℝ) • (z 0 + z 1 + z 2 + z 3)]
  | ⟨1, _⟩ => ![z 0, z 1, z 2, z 3]
  | ⟨2, _⟩ => ![z 0, (1 / 2 : ℝ) • (z 0 + z 1), (1 / 2 : ℝ) • (z 0 + z 2),
      (1 / 2 : ℝ) • (z 0 + z 3)]
  | ⟨3, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2), (1 / 4 : ℝ) • (z 0 + z 1 + z 2 + z 3)]
  | ⟨4, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2), (1 / 2 : ℝ) • (z 1 + z 3)]
  | ⟨5, _⟩ => ![z 0, z 1, z 2, (1 / 2 : ℝ) • (z 0 + z 2 + z 3 - z 1)]
  | ⟨6, _⟩ => ![z 0, z 1, z 2,
      (1 / 2 : ℝ) • (z 0 + z 1) + (1 / 4 : ℝ) • (z 0 + z 3 - z 2 - z 1)]
  | ⟨7, _⟩ => ![z 0, z 1, z 2, (1 / 2 : ℝ) • (z 1 + z 3)]
  | ⟨8, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2),
      (1 / 4 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1 - (1 / 4 : ℝ) • z 2 + (1 / 2 : ℝ) • z 3]
  | ⟨9, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2),
      (1 / 2 : ℝ) • z 0 + (1 / 4 : ℝ) • z 1 + (1 / 4 : ℝ) • z 3]
  | ⟨10, _⟩ => ![z 0, (1 / 2 : ℝ) • (z 0 + z 1), z 2, (1 / 2 : ℝ) • (z 0 + z 2 + z 3 - z 1)]

/-- Definitional expansion of `basisVecs22`. -/
theorem basisVecs22_def (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) :
    basisVecs22 i z =
      match i with
      | ⟨0, _⟩ => ![z 0, z 1, z 2, (1 / 4 : ℝ) • (z 0 + z 1 + z 2 + z 3)]
      | ⟨1, _⟩ => ![z 0, z 1, z 2, z 3]
      | ⟨2, _⟩ => ![z 0, (1 / 2 : ℝ) • (z 0 + z 1), (1 / 2 : ℝ) • (z 0 + z 2),
          (1 / 2 : ℝ) • (z 0 + z 3)]
      | ⟨3, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2), (1 / 4 : ℝ) • (z 0 + z 1 + z 2 + z 3)]
      | ⟨4, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2), (1 / 2 : ℝ) • (z 1 + z 3)]
      | ⟨5, _⟩ => ![z 0, z 1, z 2, (1 / 2 : ℝ) • (z 0 + z 2 + z 3 - z 1)]
      | ⟨6, _⟩ => ![z 0, z 1, z 2,
          (1 / 2 : ℝ) • (z 0 + z 1) + (1 / 4 : ℝ) • (z 0 + z 3 - z 2 - z 1)]
      | ⟨7, _⟩ => ![z 0, z 1, z 2, (1 / 2 : ℝ) • (z 1 + z 3)]
      | ⟨8, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2),
          (1 / 4 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1 - (1 / 4 : ℝ) • z 2 + (1 / 2 : ℝ) • z 3]
      | ⟨9, _⟩ => ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2),
          (1 / 2 : ℝ) • z 0 + (1 / 4 : ℝ) • z 1 + (1 / 4 : ℝ) • z 3]
      | ⟨10, _⟩ => ![z 0, (1 / 2 : ℝ) • (z 0 + z 1), z 2,
          (1 / 2 : ℝ) • (z 0 + z 2 + z 3 - z 1)] := by
  rfl

/-- The four vectors `basisVecs22 i z` form a `ℤ`-basis of `ℤ^4`. -/
def BasisCase22 (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) : Prop :=
  IsLatticeBasis4 (basisVecs22 i z)

/-- Definitional expansion of `BasisCase22`. -/
theorem basisCase22_def (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) :
    BasisCase22 i z ↔ IsLatticeBasis4 (basisVecs22 i z) := by rfl

/-- Variant of `basisVecs22` with coefficient `1 / 2` on `z 3` in the fourth vector at index `9`. -/
@[expose] noncomputable def printedBasisVecs22 (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) :
    Fin 4 → (Fin 4 → ℝ) :=
  if i = ⟨9, by decide⟩ then
    ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2),
      (1 / 2 : ℝ) • z 0 + (1 / 4 : ℝ) • z 1 + (1 / 2 : ℝ) • z 3]
  else
    basisVecs22 i z

/-- Definitional expansion of `printedBasisVecs22`. -/
theorem printedBasisVecs22_def (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) :
    printedBasisVecs22 i z =
      if i = ⟨9, by decide⟩ then
        ![z 0, z 1, (1 / 2 : ℝ) • (z 0 + z 2),
          (1 / 2 : ℝ) • z 0 + (1 / 4 : ℝ) • z 1 + (1 / 2 : ℝ) • z 3]
      else
        basisVecs22 i z := by rfl

/-- The four vectors `printedBasisVecs22 i z` form a `ℤ`-basis of `ℤ^4`. -/
def PrintedBasisCase22 (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) : Prop :=
  IsLatticeBasis4 (printedBasisVecs22 i z)

/-- Definitional expansion of `PrintedBasisCase22`. -/
theorem printedBasisCase22_def (i : Fin 11) (z : Fin 4 → (Fin 4 → ℝ)) :
    PrintedBasisCase22 i z ↔ IsLatticeBasis4 (printedBasisVecs22 i z) := by rfl

/-- The first seven lattice-basis conditions `BasisCase22 0` through `BasisCase22 6` for order-4
cyclic symmetries. -/
def BasisCase4 (i : Fin 7) (z : Fin 4 → (Fin 4 → ℝ)) : Prop :=
  BasisCase22 ⟨i.1, by omega⟩ z

/-- Definitional expansion of `BasisCase4`. -/
theorem basisCase4_def (i : Fin 7) (z : Fin 4 → (Fin 4 → ℝ)) :
    BasisCase4 i z ↔ BasisCase22 ⟨i.1, by omega⟩ z := by rfl

/-- The seven-element index map `![3, 7, 6, 2, 9, 4, 0]` into `Fin 11`. -/
@[expose] def printedCase4Index : Fin 7 → Fin 11 :=
  ![⟨3, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩,
    ⟨9, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩]

/-- Definitional expansion of `printedCase4Index`. -/
theorem printedCase4Index_def (i : Fin 7) :
    printedCase4Index i =
      (![⟨3, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩,
        ⟨9, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩] : Fin 7 → Fin 11) i := by rfl

/-- Variant of `BasisCase4` indexing `PrintedBasisCase22` via `printedCase4Index`. -/
def PrintedBasisCase4 (i : Fin 7) (z : Fin 4 → (Fin 4 → ℝ)) : Prop :=
  PrintedBasisCase22 (printedCase4Index i) z

/-- Definitional expansion of `PrintedBasisCase4`. -/
theorem printedBasisCase4_def (i : Fin 7) (z : Fin 4 → (Fin 4 → ℝ)) :
    PrintedBasisCase4 i z ↔ PrintedBasisCase22 (printedCase4Index i) z := by rfl

end Papers.arxiv_2212_04758
