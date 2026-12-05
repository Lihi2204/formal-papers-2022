module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Nagami Coregliano, Fernando Granha
   Jeronimo, Chris Jones, "Exact Completeness of LP Hierarchies for Linear Codes",
   arXiv:2211.01248 (v1), https://arxiv.org/abs/2211.01248. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import Papers.arxiv_2211_01248.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Additive Characters, $\mathrm{GL}_\ell(F)$ Action, and Krawtchouk LP Formulations

This module formalizes the additive Fourier characters, partial Fourier tensor basis, tuple spans,
basis-change $\mathrm{GL}_\ell(F)$ group action, true and integral solutions, and all seven linear
programming formulations studied in Leonardo Nagami Coregliano, Fernando Granha Jeronimo, and
Chris Jones, *Exact Completeness of LP Hierarchies for Linear Codes* (`arXiv:2211.01248v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01248.fourierChar`, `Papers.arxiv_2211_01248.tupleFourierChar`,
  `Papers.arxiv_2211_01248.wordIndicator`, `Papers.arxiv_2211_01248.partialFourierBasis`:
  additive Fourier characters $\chi_\alpha$ and partial Fourier tensor basis functions
  $\theta_\alpha$ on $(F^n)^\ell$.
- `Papers.arxiv_2211_01248.tupleSpan`, `Papers.arxiv_2211_01248.subsetTupleSpan`,
  `Papers.arxiv_2211_01248.glAction`, `Papers.arxiv_2211_01248.IsGLInvariant`,
  `Papers.arxiv_2211_01248.trueSolution`, `Papers.arxiv_2211_01248.subspaceTrueSolution`,
  `Papers.arxiv_2211_01248.IsIntegralSubspaceSolution`,
  `Papers.arxiv_2211_01248.IsIntegralTupleSolution`: tuple spans, $\mathrm{GL}_\ell(F)$
  basis-change action, true code indicators $a^{\mathcal{C}}$, and integral solutions.
- `Papers.arxiv_2211_01248.IsKrawtchoukLPFeasible`,
  `Papers.arxiv_2211_01248.IsKrawtchoukPseudoprobOrigFeasible`,
  `Papers.arxiv_2211_01248.IsKrawtchoukPseudoprobDimFeasible`,
  `Papers.arxiv_2211_01248.IsPartialKrawtchoukLPFeasible`,
  `Papers.arxiv_2211_01248.IsFullKrawtchoukLPFeasible`,
  `Papers.arxiv_2211_01248.IsFullKrawtchoukPseudoprobDimFeasible`,
  `Papers.arxiv_2211_01248.IsPartialKrawtchoukPseudoprobOrigFeasible`: the seven unsymmetrized
  and pseudoprobability LP formulations together with their objective functions and optimal values
  `krawtchoukLPVal` and `partialKrawtchoukLPVal`.

## Source correspondence

- `prelim.tex` lines 17–23 (`arXiv:2211.01248v1`): additive characters and word indicators.
- `kraw_completeness.tex` Figures `\label{lp:unsym_klp}`, equation `\eqref{eq:aCcalt}`, and
  lines 50–76: unsymmetrized
  and pseudoprobability formulations of
  $\mathrm{KrawtchoukLP}^{\mathbb{F}_q}_{\mathrm{Lin}}(n,d,\ell)$, true solutions, and
  $\mathrm{GL}_\ell(\mathbb{F}_q)$-invariance.
- `partial_completeness.tex` Figures `\label{program:partial_kt}`,
  `\label{fig:pseudoprobabilities_partial_orig}`
  and lines 6–23, 212–255: partial Fourier basis, subset spans, and unsymmetrized and
  pseudoprobability formulations of
  $\mathrm{PartialKrawtchoukLP}^{\mathbb{F}_q}_{\mathrm{Lin}}(n,d,\ell)$ and
  $\mathrm{FullKrawtchoukLP}^{\mathbb{F}_q}_{\mathrm{Lin}}(n,d,\ell)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_01248

open TauCeti

/-! ### 1. Additive Characters, Spans, $\mathrm{GL}_\ell(F)$ Action, and True Solutions -/

section CharactersAndSymmetry

/-- Additive Fourier character $\chi_\alpha(x) = \psi(\alpha \cdot x) \in \mathbb{C}$ on $F^n$
induced by the canonical primitive additive character $\psi : F \to \mathbb{C}$. -/
noncomputable def fourierChar {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (α x : Fin n → F) : ℂ :=
  AddChar.FiniteField.primitiveChar_to_Complex F (α ⬝ᵥ x)

theorem fourierChar_def {F : Type*} [Field F] [Fintype F] {n : ℕ} (α x : Fin n → F) :
    fourierChar α x = AddChar.FiniteField.primitiveChar_to_Complex F (α ⬝ᵥ x) := by rfl

/-- Additive Fourier character $\chi_\alpha(x) = \prod_{j=1}^\ell \chi_{\alpha_j}(x_j)$ on
$(F^n)^\ell$. -/
noncomputable def tupleFourierChar {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (α x : Fin ℓ → Fin n → F) : ℂ :=
  ∏ j : Fin ℓ, fourierChar (α j) (x j)

theorem tupleFourierChar_def {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (α x : Fin ℓ → Fin n → F) :
    tupleFourierChar α x = ∏ j : Fin ℓ, fourierChar (α j) (x j) := by rfl

/-- Pointwise indicator function $\mathbf{1}_\alpha : F^n \to \mathbb{C}$ taking value $1$ at
$x = \alpha$ and $0$ otherwise. -/
def wordIndicator {F : Type*} [DecidableEq F] {n : ℕ} (α x : Fin n → F) : ℂ :=
  if x = α then 1 else 0

theorem wordIndicator_def {F : Type*} [DecidableEq F] {n : ℕ} (α x : Fin n → F) :
    wordIndicator α x = if x = α then 1 else 0 := by rfl

@[simp]
theorem wordIndicator_self {F : Type*} [DecidableEq F] {n : ℕ} (α : Fin n → F) :
    wordIndicator α α = 1 := by
  simp [wordIndicator]

@[simp]
theorem wordIndicator_of_ne {F : Type*} [DecidableEq F] {n : ℕ} {α x : Fin n → F} (h : x ≠ α) :
    wordIndicator α x = 0 := by
  simp [wordIndicator, h]

/-- Partial Fourier tensor factor $\theta_{\mathcal{I}, \alpha, i}(x_i)$, equal to
$\chi_{\alpha_i}(x_i)$ when $i \in \mathcal{I}$ and $\mathbf{1}_{\alpha_i}(x_i)$ when
$i \notin \mathcal{I}$. -/
noncomputable def partialFourierFactor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F) (i : Fin ℓ) (v : Fin n → F) : ℂ :=
  if i ∈ I then fourierChar (α i) v else wordIndicator (α i) v

theorem partialFourierFactor_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F) (i : Fin ℓ) (v : Fin n → F) :
    partialFourierFactor I α i v =
      if i ∈ I then fourierChar (α i) v else wordIndicator (α i) v := by rfl

@[simp]
theorem partialFourierFactor_of_mem {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    {I : Finset (Fin ℓ)} {α : Fin ℓ → Fin n → F} {i : Fin ℓ} (hi : i ∈ I) (v : Fin n → F) :
    partialFourierFactor I α i v = fourierChar (α i) v := by
  simp [partialFourierFactor, hi]

@[simp]
theorem partialFourierFactor_of_notMem {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} {I : Finset (Fin ℓ)} {α : Fin ℓ → Fin n → F} {i : Fin ℓ} (hi : i ∉ I)
    (v : Fin n → F) :
    partialFourierFactor I α i v = wordIndicator (α i) v := by
  simp [partialFourierFactor, hi]

/-- Tensor-product partial Fourier basis function
$\theta_{\mathcal{I}, \alpha}(x) = \prod_{i=1}^\ell \theta_{\mathcal{I}, \alpha, i}(x_i)$ on
$(F^n)^\ell$. -/
noncomputable def partialFourierBasis {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} (I : Finset (Fin ℓ)) (α x : Fin ℓ → Fin n → F) : ℂ :=
  ∏ i : Fin ℓ, partialFourierFactor I α i (x i)

theorem partialFourierBasis_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (I : Finset (Fin ℓ)) (α x : Fin ℓ → Fin n → F) :
    partialFourierBasis I α x = ∏ i : Fin ℓ, partialFourierFactor I α i (x i) := by rfl

/-- Subspace $\mathrm{span}(x_1, \dots, x_\ell) \le F^n$ spanned by the components of an
$\ell$-tuple $x \in (F^n)^\ell$. -/
def tupleSpan {F : Type*} [Field F] {n ℓ : ℕ} (x : Fin ℓ → Fin n → F) : LinearCode F (Fin n) :=
  Submodule.span F (Set.range x)

theorem tupleSpan_def {F : Type*} [Field F] {n ℓ : ℕ} (x : Fin ℓ → Fin n → F) :
    tupleSpan x = Submodule.span F (Set.range x) := by rfl

@[simp]
theorem tupleSpan_zero {F : Type*} [Field F] {n ℓ : ℕ} :
    tupleSpan (0 : Fin ℓ → Fin n → F) = ⊥ := by
  rw [tupleSpan_def, Submodule.span_eq_bot]
  rintro v ⟨j, rfl⟩
  rfl

@[simp]
theorem tupleSpan_le_iff {F : Type*} [Field F] {n ℓ : ℕ} {x : Fin ℓ → Fin n → F}
    {S : LinearCode F (Fin n)} :
    tupleSpan x ≤ S ↔ ∀ j : Fin ℓ, x j ∈ S := by
  rw [tupleSpan_def, Submodule.span_le, Set.range_subset_iff]
  rfl

/-- Subset-indexed span $\mathrm{span}(x_i : i \in \mathcal{I}) \le F^n$ of selected coordinates of
an $\ell$-tuple $x \in (F^n)^\ell$. -/
def subsetTupleSpan {F : Type*} [Field F] {n ℓ : ℕ} (I : Finset (Fin ℓ))
    (x : Fin ℓ → Fin n → F) : LinearCode F (Fin n) :=
  Submodule.span F (x '' (I : Set (Fin ℓ)))

theorem subsetTupleSpan_def {F : Type*} [Field F] {n ℓ : ℕ} (I : Finset (Fin ℓ))
    (x : Fin ℓ → Fin n → F) :
    subsetTupleSpan I x = Submodule.span F (x '' (I : Set (Fin ℓ))) := by rfl

@[simp]
theorem subsetTupleSpan_le_iff {F : Type*} [Field F] {n ℓ : ℕ} {I : Finset (Fin ℓ)}
    {x : Fin ℓ → Fin n → F} {S : LinearCode F (Fin n)} :
    subsetTupleSpan I x ≤ S ↔ ∀ i ∈ I, x i ∈ S := by
  rw [subsetTupleSpan_def, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h i hi ↦ h hi, fun h i hi ↦ h i hi⟩

/-- Embedding $x_1 \mapsto (x_1, 0, \dots, 0) \in (F^n)^\ell$ into the first coordinate of an
$\ell$-tuple. -/
def firstCoordWord {F : Type*} [Zero F] {n : ℕ} (ℓ : ℕ) (x₁ : Fin n → F) :
    Fin ℓ → Fin n → F :=
  fun j ↦ if (j : ℕ) = 0 then x₁ else 0

theorem firstCoordWord_def {F : Type*} [Zero F] {n : ℕ} (ℓ : ℕ) (x₁ : Fin n → F) :
    firstCoordWord ℓ x₁ = fun j : Fin ℓ ↦ if (j : ℕ) = 0 then x₁ else 0 := by rfl

@[simp]
theorem firstCoordWord_apply {F : Type*} [Zero F] {n : ℕ} (ℓ : ℕ) (x₁ : Fin n → F) (j : Fin ℓ) :
    firstCoordWord ℓ x₁ j = if (j : ℕ) = 0 then x₁ else 0 := by rfl

/-- Natural basis-change left action of $g \in \mathrm{GL}_\ell(F)$ on $x \in (F^n)^\ell$:
$(g \cdot x)_i = \sum_{j=1}^\ell g_{i j} x_j$. -/
def glAction {F : Type*} [Field F] {n ℓ : ℕ} (g : Matrix.GeneralLinearGroup (Fin ℓ) F)
    (x : Fin ℓ → Fin n → F) : Fin ℓ → Fin n → F :=
  fun i ↦ ∑ j : Fin ℓ, g.val i j • x j

theorem glAction_def {F : Type*} [Field F] {n ℓ : ℕ} (g : Matrix.GeneralLinearGroup (Fin ℓ) F)
    (x : Fin ℓ → Fin n → F) :
    glAction g x = fun i ↦ ∑ j : Fin ℓ, g.val i j • x j := by rfl

@[simp]
theorem glAction_apply {F : Type*} [Field F] {n ℓ : ℕ} (g : Matrix.GeneralLinearGroup (Fin ℓ) F)
    (x : Fin ℓ → Fin n → F) (i : Fin ℓ) :
    glAction g x i = ∑ j : Fin ℓ, g.val i j • x j := by rfl

/-- A function $a : (F^n)^\ell \to \mathbb{R}$ is $\mathrm{GL}_\ell(F)$-invariant if
$a(g \cdot x) = a(x)$ for every $g \in \mathrm{GL}_\ell(F)$ and $x \in (F^n)^\ell$. -/
def IsGLInvariant {F : Type*} [Field F] {n ℓ : ℕ} (a : (Fin ℓ → Fin n → F) → ℝ) : Prop :=
  ∀ g : Matrix.GeneralLinearGroup (Fin ℓ) F, ∀ x : Fin ℓ → Fin n → F, a (glAction g x) = a x

theorem isGLInvariant_def {F : Type*} [Field F] {n ℓ : ℕ} (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsGLInvariant a =
      (∀ g : Matrix.GeneralLinearGroup (Fin ℓ) F, ∀ x : Fin ℓ → Fin n → F,
        a (glAction g x) = a x) := by rfl

@[simp]
theorem isGLInvariant_iff {F : Type*} [Field F] {n ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} :
    IsGLInvariant a ↔
      ∀ g : Matrix.GeneralLinearGroup (Fin ℓ) F, ∀ x : Fin ℓ → Fin n → F,
        a (glAction g x) = a x := by rfl

/-- True tuple solution
$a^{\mathcal{C}}_x = \mathbf{1}[\forall j \in [\ell],\; x_j \in \mathcal{C}]$
associated with a linear code $\mathcal{C} \le F^n$. -/
noncomputable def trueSolution {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n)) (ℓ : ℕ)
    (x : Fin ℓ → Fin n → F) : ℝ := by
  classical exact if ∀ j : Fin ℓ, x j ∈ C then 1 else 0

theorem trueSolution_eq_ite_span {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n))
    (ℓ : ℕ) (x : Fin ℓ → Fin n → F) :
    trueSolution C ℓ x = by classical exact if tupleSpan x ≤ C then 1 else 0 := by
  classical simp [trueSolution]

@[simp]
theorem trueSolution_of_forall_mem {F : Type*} [Field F] {n ℓ : ℕ} {C : LinearCode F (Fin n)}
    {x : Fin ℓ → Fin n → F} (h : ∀ j : Fin ℓ, x j ∈ C) :
    trueSolution C ℓ x = 1 := by
  classical simp [trueSolution, h]

@[simp]
theorem trueSolution_of_not_forall_mem {F : Type*} [Field F] {n ℓ : ℕ}
    {C : LinearCode F (Fin n)} {x : Fin ℓ → Fin n → F} (h : ¬ ∀ j : Fin ℓ, x j ∈ C) :
    trueSolution C ℓ x = 0 := by
  classical simp [trueSolution, h]

/-- Symmetrized subspace true solution $a^{\mathcal{C}}_S = \mathbf{1}[S \le \mathcal{C}]$. -/
noncomputable def subspaceTrueSolution {F : Type*} [Field F] {n : ℕ}
    (C S : LinearCode F (Fin n)) : ℝ := by
  classical exact if S ≤ C then 1 else 0

@[simp]
theorem subspaceTrueSolution_of_le {F : Type*} [Field F] {n : ℕ} {C S : LinearCode F (Fin n)}
    (h : S ≤ C) :
    subspaceTrueSolution C S = 1 := by
  classical simp [subspaceTrueSolution, h]

@[simp]
theorem subspaceTrueSolution_of_not_le {F : Type*} [Field F] {n : ℕ}
    {C S : LinearCode F (Fin n)} (h : ¬ S ≤ C) :
    subspaceTrueSolution C S = 0 := by
  classical simp [subspaceTrueSolution, h]

@[simp]
theorem subspaceTrueSolution_tupleSpan {F : Type*} [Field F] {n ℓ : ℕ}
    (C : LinearCode F (Fin n)) (x : Fin ℓ → Fin n → F) :
    subspaceTrueSolution C (tupleSpan x) = trueSolution C ℓ x := by
  classical simp [subspaceTrueSolution, trueSolution]

/-- A real-valued function $p$ on the subspaces of $F^n$ is a probability distribution if it is
pointwise nonnegative and sums to $1$. -/
def IsSubspaceProbDist {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) : Prop :=
  (∀ S : LinearCode F (Fin n), 0 ≤ p S) ∧ ∑ S : LinearCode F (Fin n), p S = 1

theorem isSubspaceProbDist_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) :
    IsSubspaceProbDist p =
      ((∀ S : LinearCode F (Fin n), 0 ≤ p S) ∧ ∑ S : LinearCode F (Fin n), p S = 1) := by rfl

@[simp]
theorem isSubspaceProbDist_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {p : LinearCode F (Fin n) → ℝ} :
    IsSubspaceProbDist p ↔
      (∀ S : LinearCode F (Fin n), 0 ≤ p S) ∧ ∑ S : LinearCode F (Fin n), p S = 1 := by rfl

/-- A subspace-indexed solution $f : \mathrm{Sub}(F^n) \to \mathbb{R}$ is integral if it is a
convex combination of subspace true solutions $a^T$. -/
def IsIntegralSubspaceSolution {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : LinearCode F (Fin n) → ℝ) : Prop :=
  ∃ w : LinearCode F (Fin n) → ℝ,
    IsSubspaceProbDist w ∧
      ∀ S : LinearCode F (Fin n), f S = ∑ T : LinearCode F (Fin n), w T * subspaceTrueSolution T S

theorem isIntegralSubspaceSolution_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : LinearCode F (Fin n) → ℝ) :
    IsIntegralSubspaceSolution f =
      (∃ w : LinearCode F (Fin n) → ℝ,
        IsSubspaceProbDist w ∧
          ∀ S : LinearCode F (Fin n),
            f S = ∑ T : LinearCode F (Fin n), w T * subspaceTrueSolution T S) := by rfl

/-- A tuple-indexed solution $a : (F^n)^\ell \to \mathbb{R}$ is integral for minimum distance $d$
if it is a convex combination of true solutions $a^{\mathcal{C}}$ of linear codes
$\mathcal{C} \le F^n$ of minimum distance at least $d$. -/
def IsIntegralTupleSolution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) : Prop :=
  ∃ w : LinearCode F (Fin n) → ℝ,
    IsSubspaceProbDist w ∧
      (∀ C : LinearCode F (Fin n), w C ≠ 0 → HasMinDistAtLeast d C) ∧
      ∀ x : Fin ℓ → Fin n → F, a x = ∑ C : LinearCode F (Fin n), w C * trueSolution C ℓ x

theorem isIntegralTupleSolution_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsIntegralTupleSolution d a =
      (∃ w : LinearCode F (Fin n) → ℝ,
        IsSubspaceProbDist w ∧
          (∀ C : LinearCode F (Fin n), w C ≠ 0 → HasMinDistAtLeast d C) ∧
          ∀ x : Fin ℓ → Fin n → F, a x = ∑ C : LinearCode F (Fin n), w C * trueSolution C ℓ x) := by
  rfl

end CharactersAndSymmetry

/-! ### 2. The Seven Linear Programming Formulations -/

section LPFormulations

/-- Objective $\sum_{x \in (F^n)^\ell} a_x$ of the unsymmetrized Krawtchouk LP. -/
def krawtchoukLPObj {F : Type*} [Fintype F] {n ℓ : ℕ} (a : (Fin ℓ → Fin n → F) → ℝ) : ℝ :=
  ∑ x : Fin ℓ → Fin n → F, a x

theorem krawtchoukLPObj_def {F : Type*} [Fintype F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) :
    krawtchoukLPObj a = ∑ x : Fin ℓ → Fin n → F, a x := by rfl

/-- Feasibility for the unsymmetrized higher-order Krawtchouk LP
$\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$: normalization, distance constraints,
nonnegative Fourier coefficients, reflection invariance $a_x = a_{-x}$, and pointwise
nonnegativity. -/
def IsKrawtchoukLPFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) : Prop :=
  a 0 = 1 ∧
    (∀ x : Fin ℓ → Fin n → F,
      (∃ w ∈ tupleSpan x, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → a x = 0) ∧
    (∀ α : Fin ℓ → Fin n → F,
      0 ≤ (∑ x : Fin ℓ → Fin n → F, (a x : ℂ) * tupleFourierChar α x).re) ∧
    (∀ x : Fin ℓ → Fin n → F, a x = a (-x)) ∧
    (∀ x : Fin ℓ → Fin n → F, 0 ≤ a x)

theorem isKrawtchoukLPFeasible_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsKrawtchoukLPFeasible d a =
      (a 0 = 1 ∧
        (∀ x : Fin ℓ → Fin n → F,
          (∃ w ∈ tupleSpan x, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → a x = 0) ∧
        (∀ α : Fin ℓ → Fin n → F,
          0 ≤ (∑ x : Fin ℓ → Fin n → F, (a x : ℂ) * tupleFourierChar α x).re) ∧
        (∀ x : Fin ℓ → Fin n → F, a x = a (-x)) ∧
        (∀ x : Fin ℓ → Fin n → F, 0 ≤ a x)) := by rfl

/-- Optimal value $\mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))$. -/
noncomputable def krawtchoukLPVal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
    IsKrawtchoukLPFeasible d a ∧ krawtchoukLPObj a = v}

theorem krawtchoukLPVal_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d ℓ : ℕ) :
    krawtchoukLPVal F n d ℓ =
      sSup {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
        IsKrawtchoukLPFeasible d a ∧ krawtchoukLPObj a = v} := by rfl

/-- Optimality of a solution $a$ for $\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$. -/
def IsKrawtchoukLPOptimal {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) : Prop :=
  IsKrawtchoukLPFeasible d a ∧
    ∀ b : (Fin ℓ → Fin n → F) → ℝ, IsKrawtchoukLPFeasible d b →
      krawtchoukLPObj b ≤ krawtchoukLPObj a

theorem isKrawtchoukLPOptimal_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsKrawtchoukLPOptimal d a =
      (IsKrawtchoukLPFeasible d a ∧
        ∀ b : (Fin ℓ → Fin n → F) → ℝ, IsKrawtchoukLPFeasible d b →
          krawtchoukLPObj b ≤ krawtchoukLPObj a) := by rfl

/-- Objective $\sum_{S \le F^n} |S|^\ell \widetilde{\mathbb{P}}[S]$ of the Krawtchouk
pseudoprobability programs. -/
noncomputable def krawtchoukPseudoprobObj {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : ℝ :=
  ∑ S : LinearCode F (Fin n), (Nat.card S : ℝ) ^ ℓ * p S

theorem krawtchoukPseudoprobObj_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    krawtchoukPseudoprobObj ℓ p = ∑ S : LinearCode F (Fin n), (Nat.card S : ℝ) ^ ℓ * p S := by rfl

/-- Feasibility for the distance-constrained Krawtchouk pseudoprobability LP. -/
def IsKrawtchoukPseudoprobOrigFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : Prop :=
  ∑ S : LinearCode F (Fin n), p S = 1 ∧
    (∀ S : LinearCode F (Fin n), (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0) ∧
    (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesLe U, (Nat.card S : ℝ) ^ ℓ * p S) ∧
    (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesGe U, p S)

theorem isKrawtchoukPseudoprobOrigFeasible_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    IsKrawtchoukPseudoprobOrigFeasible d ℓ p =
      (∑ S : LinearCode F (Fin n), p S = 1 ∧
        (∀ S : LinearCode F (Fin n),
          (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0) ∧
        (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesLe U, (Nat.card S : ℝ) ^ ℓ * p S) ∧
        (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesGe U, p S)) := by rfl

/-- Optimal value of the distance-constrained Krawtchouk pseudoprobability LP. -/
noncomputable def krawtchoukPseudoprobOrigVal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
    IsKrawtchoukPseudoprobOrigFeasible d ℓ p ∧ krawtchoukPseudoprobObj ℓ p = v}

theorem krawtchoukPseudoprobOrigVal_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) :
    krawtchoukPseudoprobOrigVal F n d ℓ =
      sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
        IsKrawtchoukPseudoprobOrigFeasible d ℓ p ∧ krawtchoukPseudoprobObj ℓ p = v} := by rfl

/-- Optimality of $p$ for the distance-constrained Krawtchouk pseudoprobability LP. -/
def IsKrawtchoukPseudoprobOrigOptimal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : Prop :=
  IsKrawtchoukPseudoprobOrigFeasible d ℓ p ∧
    ∀ q : LinearCode F (Fin n) → ℝ, IsKrawtchoukPseudoprobOrigFeasible d ℓ q →
      krawtchoukPseudoprobObj ℓ q ≤ krawtchoukPseudoprobObj ℓ p

theorem isKrawtchoukPseudoprobOrigOptimal_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    IsKrawtchoukPseudoprobOrigOptimal d ℓ p =
      (IsKrawtchoukPseudoprobOrigFeasible d ℓ p ∧
        ∀ q : LinearCode F (Fin n) → ℝ, IsKrawtchoukPseudoprobOrigFeasible d ℓ q →
          krawtchoukPseudoprobObj ℓ q ≤ krawtchoukPseudoprobObj ℓ p) := by rfl

/-- Feasibility for the dimension-weakened Krawtchouk pseudoprobability LP: normalization,
vanishing above dimension $k_0$, nonnegative subspace Fourier sums, and nonnegative upper-set
sums. -/
def IsKrawtchoukPseudoprobDimFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : Prop :=
  ∑ S : LinearCode F (Fin n), p S = 1 ∧
    (∀ S : LinearCode F (Fin n), maxLinearCodeDim F n d < Module.finrank F S → p S = 0) ∧
    (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesLe U, (Nat.card S : ℝ) ^ ℓ * p S) ∧
    (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesGe U, p S)

theorem isKrawtchoukPseudoprobDimFeasible_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    IsKrawtchoukPseudoprobDimFeasible d ℓ p =
      (∑ S : LinearCode F (Fin n), p S = 1 ∧
        (∀ S : LinearCode F (Fin n), maxLinearCodeDim F n d < Module.finrank F S → p S = 0) ∧
        (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesLe U, (Nat.card S : ℝ) ^ ℓ * p S) ∧
        (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesGe U, p S)) := by rfl

/-- Optimal value of the dimension-weakened Krawtchouk pseudoprobability LP. -/
noncomputable def krawtchoukPseudoprobDimVal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
    IsKrawtchoukPseudoprobDimFeasible d ℓ p ∧ krawtchoukPseudoprobObj ℓ p = v}

theorem krawtchoukPseudoprobDimVal_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) :
    krawtchoukPseudoprobDimVal F n d ℓ =
      sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
        IsKrawtchoukPseudoprobDimFeasible d ℓ p ∧ krawtchoukPseudoprobObj ℓ p = v} := by rfl

/-- Optimality of $p$ for the dimension-weakened Krawtchouk pseudoprobability LP. -/
def IsKrawtchoukPseudoprobDimOptimal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : Prop :=
  IsKrawtchoukPseudoprobDimFeasible d ℓ p ∧
    ∀ q : LinearCode F (Fin n) → ℝ, IsKrawtchoukPseudoprobDimFeasible d ℓ q →
      krawtchoukPseudoprobObj ℓ q ≤ krawtchoukPseudoprobObj ℓ p

theorem isKrawtchoukPseudoprobDimOptimal_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    IsKrawtchoukPseudoprobDimOptimal d ℓ p =
      (IsKrawtchoukPseudoprobDimFeasible d ℓ p ∧
        ∀ q : LinearCode F (Fin n) → ℝ, IsKrawtchoukPseudoprobDimFeasible d ℓ q →
          krawtchoukPseudoprobObj ℓ q ≤ krawtchoukPseudoprobObj ℓ p) := by rfl

/-- First-coordinate objective $\sum_{x_1 \in F^n} a_{(x_1, 0, \dots, 0)}$ of
$\mathrm{PartialKrawtchoukLP}$ and $\mathrm{FullKrawtchoukLP}$. -/
def partialKrawtchoukLPObj {F : Type*} [Zero F] [Fintype F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) : ℝ :=
  ∑ x₁ : Fin n → F, a (firstCoordWord ℓ x₁)

theorem partialKrawtchoukLPObj_def {F : Type*} [Zero F] [Fintype F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) :
    partialKrawtchoukLPObj a = ∑ x₁ : Fin n → F, a (firstCoordWord ℓ x₁) := by rfl

/-- Feasibility for the unsymmetrized partial Krawtchouk LP
$\mathrm{PartialKrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$: normalization, distance constraints,
partial Fourier constraints over all subsets $\mathcal{I} \subseteq [\ell]$, span-invariance, and
pointwise nonnegativity. -/
def IsPartialKrawtchoukLPFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) : Prop :=
  a 0 = 1 ∧
    (∀ x : Fin ℓ → Fin n → F,
      (∃ w ∈ tupleSpan x, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → a x = 0) ∧
    (∀ (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F),
      0 ≤ (∑ x : Fin ℓ → Fin n → F, (a x : ℂ) * partialFourierBasis I α x).re) ∧
    (∀ x y : Fin ℓ → Fin n → F, tupleSpan x = tupleSpan y → a x = a y) ∧
    (∀ x : Fin ℓ → Fin n → F, 0 ≤ a x)

theorem isPartialKrawtchoukLPFeasible_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsPartialKrawtchoukLPFeasible d a =
      (a 0 = 1 ∧
        (∀ x : Fin ℓ → Fin n → F,
          (∃ w ∈ tupleSpan x, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → a x = 0) ∧
        (∀ (I : Finset (Fin ℓ)) (α : Fin ℓ → Fin n → F),
          0 ≤ (∑ x : Fin ℓ → Fin n → F, (a x : ℂ) * partialFourierBasis I α x).re) ∧
        (∀ x y : Fin ℓ → Fin n → F, tupleSpan x = tupleSpan y → a x = a y) ∧
        (∀ x : Fin ℓ → Fin n → F, 0 ≤ a x)) := by rfl

/-- Optimal value $\mathsf{val}(\mathrm{PartialKrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))$. -/
noncomputable def partialKrawtchoukLPVal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
    IsPartialKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v}

theorem partialKrawtchoukLPVal_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) :
    partialKrawtchoukLPVal F n d ℓ =
      sSup {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
        IsPartialKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v} := by rfl

/-- Optimality of $a$ for $\mathrm{PartialKrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$. -/
def IsPartialKrawtchoukLPOptimal {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) : Prop :=
  IsPartialKrawtchoukLPFeasible d a ∧
    ∀ b : (Fin ℓ → Fin n → F) → ℝ, IsPartialKrawtchoukLPFeasible d b →
      partialKrawtchoukLPObj b ≤ partialKrawtchoukLPObj a

theorem isPartialKrawtchoukLPOptimal_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsPartialKrawtchoukLPOptimal d a =
      (IsPartialKrawtchoukLPFeasible d a ∧
        ∀ b : (Fin ℓ → Fin n → F) → ℝ, IsPartialKrawtchoukLPFeasible d b →
          partialKrawtchoukLPObj b ≤ partialKrawtchoukLPObj a) := by rfl

/-- Feasibility for $\mathrm{FullKrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$, weakening
$\mathrm{PartialKrawtchoukLP}$ to only full Fourier constraints. -/
def IsFullKrawtchoukLPFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) : Prop :=
  a 0 = 1 ∧
    (∀ x : Fin ℓ → Fin n → F,
      (∃ w ∈ tupleSpan x, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → a x = 0) ∧
    (∀ α : Fin ℓ → Fin n → F,
      0 ≤ (∑ x : Fin ℓ → Fin n → F, (a x : ℂ) * tupleFourierChar α x).re) ∧
    (∀ x y : Fin ℓ → Fin n → F, tupleSpan x = tupleSpan y → a x = a y) ∧
    (∀ x : Fin ℓ → Fin n → F, 0 ≤ a x)

theorem isFullKrawtchoukLPFeasible_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} (d : ℕ) (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsFullKrawtchoukLPFeasible d a =
      (a 0 = 1 ∧
        (∀ x : Fin ℓ → Fin n → F,
          (∃ w ∈ tupleSpan x, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → a x = 0) ∧
        (∀ α : Fin ℓ → Fin n → F,
          0 ≤ (∑ x : Fin ℓ → Fin n → F, (a x : ℂ) * tupleFourierChar α x).re) ∧
        (∀ x y : Fin ℓ → Fin n → F, tupleSpan x = tupleSpan y → a x = a y) ∧
        (∀ x : Fin ℓ → Fin n → F, 0 ≤ a x)) := by rfl

/-- Optimal value $\mathsf{val}(\mathrm{FullKrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))$. -/
noncomputable def fullKrawtchoukLPVal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
    IsFullKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v}

theorem fullKrawtchoukLPVal_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d ℓ : ℕ) :
    fullKrawtchoukLPVal F n d ℓ =
      sSup {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
        IsFullKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v} := by rfl

/-- Objective $\sum_{S \le F^n} |S|\,\widetilde{\mathbb{P}}[S]$ of the partial Krawtchouk
pseudoprobability programs. -/
noncomputable def partialKrawtchoukPseudoprobObj {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) : ℝ :=
  ∑ S : LinearCode F (Fin n), (Nat.card S : ℝ) * p S

theorem partialKrawtchoukPseudoprobObj_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) :
    partialKrawtchoukPseudoprobObj p = ∑ S : LinearCode F (Fin n), (Nat.card S : ℝ) * p S := by
  rfl

/-- Feasibility for the dimension-weakened full-Fourier partial Krawtchouk pseudoprobability
program. -/
def IsFullKrawtchoukPseudoprobDimFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : Prop :=
  IsKrawtchoukPseudoprobDimFeasible d ℓ p

theorem isFullKrawtchoukPseudoprobDimFeasible_def {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    IsFullKrawtchoukPseudoprobDimFeasible d ℓ p = IsKrawtchoukPseudoprobDimFeasible d ℓ p := by
  rfl

/-- Optimal value of the dimension-weakened full-Fourier partial Krawtchouk pseudoprobability
program. -/
noncomputable def fullKrawtchoukPseudoprobDimVal (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n d ℓ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
    IsFullKrawtchoukPseudoprobDimFeasible d ℓ p ∧ partialKrawtchoukPseudoprobObj p = v}

theorem fullKrawtchoukPseudoprobDimVal_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) :
    fullKrawtchoukPseudoprobDimVal F n d ℓ =
      sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
        IsFullKrawtchoukPseudoprobDimFeasible d ℓ p ∧ partialKrawtchoukPseudoprobObj p = v} := by
  rfl

/-- Optimality of $p$ for the dimension-weakened full-Fourier partial Krawtchouk
pseudoprobability program. -/
def IsFullKrawtchoukPseudoprobDimOptimal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : Prop :=
  IsFullKrawtchoukPseudoprobDimFeasible d ℓ p ∧
    ∀ q : LinearCode F (Fin n) → ℝ, IsFullKrawtchoukPseudoprobDimFeasible d ℓ q →
      partialKrawtchoukPseudoprobObj q ≤ partialKrawtchoukPseudoprobObj p

theorem isFullKrawtchoukPseudoprobDimOptimal_def {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    IsFullKrawtchoukPseudoprobDimOptimal d ℓ p =
      (IsFullKrawtchoukPseudoprobDimFeasible d ℓ p ∧
        ∀ q : LinearCode F (Fin n) → ℝ, IsFullKrawtchoukPseudoprobDimFeasible d ℓ q →
          partialKrawtchoukPseudoprobObj q ≤ partialKrawtchoukPseudoprobObj p) := by rfl

/-- Feasibility for the distance-constrained partial-Fourier pseudoprobability program:
normalization, distance constraints, partial-Fourier interval constraints over
$T \le S \le U$ with $n - \dim U \le r \le \ell$ and $\dim T \le \ell - r$, and upper-set
nonnegativity. -/
def IsPartialKrawtchoukPseudoprobOrigFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) : Prop :=
  ∑ S : LinearCode F (Fin n), p S = 1 ∧
    (∀ S : LinearCode F (Fin n), (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0) ∧
    (∀ (T U : LinearCode F (Fin n)) (r : ℕ),
      T ≤ U → n - Module.finrank F U ≤ r → r ≤ ℓ → Module.finrank F T ≤ ℓ - r →
        0 ≤ ∑ S ∈ subspacesIcc T U, (Nat.card S : ℝ) ^ r * p S) ∧
    (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesGe U, p S)

theorem isPartialKrawtchoukPseudoprobOrigFeasible_def {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (d ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) :
    IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p =
      (∑ S : LinearCode F (Fin n), p S = 1 ∧
        (∀ S : LinearCode F (Fin n),
          (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0) ∧
        (∀ (T U : LinearCode F (Fin n)) (r : ℕ),
          T ≤ U → n - Module.finrank F U ≤ r → r ≤ ℓ → Module.finrank F T ≤ ℓ - r →
            0 ≤ ∑ S ∈ subspacesIcc T U, (Nat.card S : ℝ) ^ r * p S) ∧
        (∀ U : LinearCode F (Fin n), 0 ≤ ∑ S ∈ subspacesGe U, p S)) := by rfl

/-- Optimal value of the distance-constrained partial-Fourier pseudoprobability program. -/
noncomputable def partialKrawtchoukPseudoprobOrigVal (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n d ℓ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
    IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p ∧ partialKrawtchoukPseudoprobObj p = v}

theorem partialKrawtchoukPseudoprobOrigVal_def (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n d ℓ : ℕ) :
    partialKrawtchoukPseudoprobOrigVal F n d ℓ =
      sSup {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
        IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p ∧
          partialKrawtchoukPseudoprobObj p = v} := by rfl

end LPFormulations

end Papers.arxiv_2211_01248
