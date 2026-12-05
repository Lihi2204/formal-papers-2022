module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hader A. Elgendy, "On the irreducible
   representations of the Jordan triple system of $p \times q$ matrices", arXiv:2202.02517,
   https://arxiv.org/abs/2202.02517, DOI: https://doi.org/10.24330/ieja.1226320. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.SpecialUniversalEnvelope
public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import Mathlib.Data.Matrix.Basis

import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The Rectangular Matrix Jordan Triple System and Its Universal Associative Envelope

Definitions and basic properties for the special Jordan triple system $\mathcal{J}_{\mathbb{F}}$ of
$p \times q$ rectangular matrices over a commutative ring (in particular, a field $\mathbb{F}$ of
characteristic $0$) with triple product $\{x, y, z\} = x y^t z + z y^t x$, together with its
universal associative envelope $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) = \mathfrak{F} / I$, where
$\mathfrak{F}$ is the non-unital free associative algebra on $p \times q$ generators.

## Main declarations

- `Papers.arxiv_2202_02517.assocTriple`, `Papers.arxiv_2202_02517.rectTriple`: the Jordan
  triple products on associative rings and on rectangular matrices.
- `Papers.arxiv_2202_02517.IsJordanTripleHom`, `Papers.arxiv_2202_02517.IsJordanTripleRep`,
  `Papers.arxiv_2202_02517.IsInvariantSubspace`, `Papers.arxiv_2202_02517.IsIrreducibleRep`,
  `Papers.arxiv_2202_02517.RepEquiv`, `Papers.arxiv_2202_02517.IsSpecialJordanTriple`:
  Jordan triple homomorphisms, representations, irreducibility, equivalence, and specialty.
- `Papers.arxiv_2202_02517.rectBasisUnit`: standard matrix unit $E_{i,j}$ in $M_{p \times q}(F)$.
- `Papers.arxiv_2202_02517.phi`, `Papers.arxiv_2202_02517.relIdeal`,
  `Papers.arxiv_2202_02517.UniversalEnvelope`: the universal associative envelope
  $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) = \mathfrak{F} / I$ as the quotient of the non-unital
  free associative algebra on $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$ by the $F$-invariant
  two-sided ideal of Jordan triple relations.
- `Papers.arxiv_2202_02517.pi`, `Papers.arxiv_2202_02517.iota`,
  `Papers.arxiv_2202_02517.gen`: canonical projection, linear embedding $\iota$, and generators
  $G_{i,j}$.
- `Papers.arxiv_2202_02517.liftNonUnitalAlgHom`, `Papers.arxiv_2202_02517.nonUnitalAlgHom_ext`:
  universal property and uniqueness of lifts out of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$.

## Source correspondence

- `Jpqxx2New.tex` (`arXiv:2202.02517`):
  - Section 1 (Jordan triple system axioms, special Jordan triple systems, representations,
    invariant subspaces, and irreducibility) — `assocTriple`, `rectTriple`,
    `assocTriple_fundamental`, `rectTriple_fundamental`, `IsJordanTripleHom`,
    `IsJordanTripleRep`, `IsInvariantSubspace`, `IsIrreducibleRep`, `RepEquiv`,
    `IsSpecialJordanTriple`.
  - Definition 2.1 — `rectTriple` on `Matrix (Fin p) (Fin q) F`.
  - Definition 2.2 & Notation 2.3 — `rectBasisUnit`, `phi`, `relIdeal`, `UniversalEnvelope`,
    `pi`, `iota`, `gen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02517

open Matrix

section TripleProducts

variable {F : Type*} [CommRing F]

/-- The triple product $\{a, b, c\} = a b c + c b a$ induced on a possibly non-unital,
possibly non-associative ring $A$. -/
def assocTriple {A : Type*} [NonUnitalNonAssocRing A] (a b c : A) : A :=
  a * b * c + c * b * a

/-- Definitional unfolding of `assocTriple`. -/
theorem assocTriple_def {A : Type*} [NonUnitalNonAssocRing A] (a b c : A) :
    assocTriple a b c = a * b * c + c * b * a := by rfl

/-- Outer symmetry $\{a, b, c\} = \{c, b, a\}$ of `assocTriple`. -/
theorem assocTriple_comm {A : Type*} [NonUnitalNonAssocRing A] (a b c : A) :
    assocTriple a b c = assocTriple c b a := by
  simp only [assocTriple_def, add_comm]

/-- Fundamental Jordan triple identity for `assocTriple` in a possibly non-unital associative
ring. -/
theorem assocTriple_fundamental {A : Type*} [NonUnitalRing A] (u v x y z : A) :
    assocTriple u v (assocTriple x y z) =
      assocTriple (assocTriple u v x) y z - assocTriple x (assocTriple v u y) z +
        assocTriple x y (assocTriple u v z) := by
  simp only [assocTriple_def, mul_add, add_mul, mul_assoc]
  abel_nf

/-- The Jordan triple product $\{x, y, z\} = x y^t z + z y^t x$ on $p \times q$ rectangular
matrices over $F$. -/
def rectTriple {p q : ℕ} (x y z : Matrix (Fin p) (Fin q) F) : Matrix (Fin p) (Fin q) F :=
  x * yᵀ * z + z * yᵀ * x

/-- Definitional unfolding of `rectTriple`. -/
theorem rectTriple_def {p q : ℕ} (x y z : Matrix (Fin p) (Fin q) F) :
    rectTriple x y z = x * yᵀ * z + z * yᵀ * x := by rfl

/-- Outer symmetry $\{x, y, z\} = \{z, y, x\}$ of `rectTriple`. -/
theorem rectTriple_comm {p q : ℕ} (x y z : Matrix (Fin p) (Fin q) F) :
    rectTriple x y z = rectTriple z y x := by
  simp only [rectTriple_def, add_comm]

/-- Left additivity of `rectTriple`. -/
theorem rectTriple_add_left {p q : ℕ} (x₁ x₂ y z : Matrix (Fin p) (Fin q) F) :
    rectTriple (x₁ + x₂) y z = rectTriple x₁ y z + rectTriple x₂ y z := by
  simp only [rectTriple_def, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Middle additivity of `rectTriple`. -/
theorem rectTriple_add_mid {p q : ℕ} (x y₁ y₂ z : Matrix (Fin p) (Fin q) F) :
    rectTriple x (y₁ + y₂) z = rectTriple x y₁ z + rectTriple x y₂ z := by
  simp only [rectTriple_def, transpose_add, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Right additivity of `rectTriple`. -/
theorem rectTriple_add_right {p q : ℕ} (x y z₁ z₂ : Matrix (Fin p) (Fin q) F) :
    rectTriple x y (z₁ + z₂) = rectTriple x y z₁ + rectTriple x y z₂ := by
  simp only [rectTriple_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Left scalar linearity of `rectTriple`. -/
theorem rectTriple_smul_left {p q : ℕ} (c : F) (x y z : Matrix (Fin p) (Fin q) F) :
    rectTriple (c • x) y z = c • rectTriple x y z := by
  simp only [rectTriple_def, Matrix.smul_mul, Matrix.mul_smul, smul_add]

/-- Middle scalar linearity of `rectTriple`. -/
theorem rectTriple_smul_mid {p q : ℕ} (c : F) (x y z : Matrix (Fin p) (Fin q) F) :
    rectTriple x (c • y) z = c • rectTriple x y z := by
  simp only [rectTriple_def, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Right scalar linearity of `rectTriple`. -/
theorem rectTriple_smul_right {p q : ℕ} (c : F) (x y z : Matrix (Fin p) (Fin q) F) :
    rectTriple x y (c • z) = c • rectTriple x y z := by
  simp only [rectTriple_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Fundamental Jordan triple identity
$\{u, v, \{x, y, z\}\} = \{\{u, v, x\}, y, z\} - \{x, \{v, u, y\}, z\} + \{x, y, \{u, v, z\}\}$
for rectangular matrices under `rectTriple`. -/
theorem rectTriple_fundamental {p q : ℕ} (u v x y z : Matrix (Fin p) (Fin q) F) :
    rectTriple u v (rectTriple x y z) =
      rectTriple (rectTriple u v x) y z - rectTriple x (rectTriple v u y) z +
        rectTriple x y (rectTriple u v z) := by
  simp only [rectTriple_def, transpose_add, transpose_mul, transpose_transpose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel_nf

/-- An $F$-linear map $\Theta : M_{p \times q}(F) \to A$ into a possibly non-unital associative
$F$-algebra $A$ is a Jordan triple homomorphism into $A_-$ if
$\Theta(\{x, y, z\}) = \Theta(x)\Theta(y)\Theta(z) + \Theta(z)\Theta(y)\Theta(x)$ for all
$x, y, z$. -/
def IsJordanTripleHom {p q : ℕ} {A : Type*} [NonUnitalRing A] [Module F A]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] A) : Prop :=
  ∀ x y z, Θ (rectTriple x y z) = assocTriple (Θ x) (Θ y) (Θ z)

/-- Characterization of `IsJordanTripleHom`. -/
@[simp]
theorem isJordanTripleHom_iff {p q : ℕ} {A : Type*} [NonUnitalRing A] [Module F A]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] A) :
    IsJordanTripleHom Θ ↔ ∀ x y z, Θ (rectTriple x y z) = assocTriple (Θ x) (Θ y) (Θ z) := by
  rfl

/-- A representation of the rectangular matrix Jordan triple system on an $F$-module $V$ is a
Jordan triple homomorphism $\Theta : M_{p \times q}(F) \to (\mathrm{End}_F(V))_-$. -/
def IsJordanTripleRep {p q : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V) : Prop :=
  IsJordanTripleHom Θ

/-- Characterization of `IsJordanTripleRep`. -/
@[simp]
theorem isJordanTripleRep_iff {p q : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V) :
    IsJordanTripleRep Θ ↔ IsJordanTripleHom Θ := by
  rfl

/-- A subspace $W \le V$ is invariant under a representation $\Theta$ if $\Theta(x)(w) \in W$ for
all $x \in M_{p \times q}(F)$ and $w \in W$. -/
def IsInvariantSubspace {p q : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V) (W : Submodule F V) : Prop :=
  ∀ x : Matrix (Fin p) (Fin q) F, ∀ w ∈ W, Θ x w ∈ W

/-- Characterization of `IsInvariantSubspace`. -/
@[simp]
theorem isInvariantSubspace_iff {p q : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V) (W : Submodule F V) :
    IsInvariantSubspace Θ W ↔ ∀ x : Matrix (Fin p) (Fin q) F, ∀ w ∈ W, Θ x w ∈ W := by
  rfl

/-- A representation $\Theta$ on $V$ is irreducible if $V$ is nontrivial and its only invariant
subspaces are $\{0\}$ and $V$. -/
def IsIrreducibleRep {p q : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V) : Prop :=
  IsJordanTripleRep Θ ∧ Nontrivial V ∧ ∀ W : Submodule F V, IsInvariantSubspace Θ W → W = ⊥ ∨ W = ⊤

/-- Characterization of `IsIrreducibleRep`. -/
@[simp]
theorem isIrreducibleRep_iff {p q : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V) :
    IsIrreducibleRep Θ ↔
      IsJordanTripleRep Θ ∧ Nontrivial V ∧
        ∀ W : Submodule F V, IsInvariantSubspace Θ W → W = ⊥ ∨ W = ⊤ := by
  rfl

/-- Two representations $\Theta_1$ on $V_1$ and $\Theta_2$ on $V_2$ are equivalent if there exists
an $F$-linear isomorphism $e : V_1 \simeq_F V_2$ intertwining $\Theta_1$ and $\Theta_2$. -/
def RepEquiv {p q : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (Θ₁ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V₁)
    (Θ₂ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V₂) : Prop :=
  ∃ e : V₁ ≃ₗ[F] V₂, ∀ x v, e (Θ₁ x v) = Θ₂ x (e v)

/-- Characterization of `RepEquiv`. -/
@[simp]
theorem repEquiv_iff {p q : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (Θ₁ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V₁)
    (Θ₂ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V₂) :
    RepEquiv Θ₁ Θ₂ ↔ ∃ e : V₁ ≃ₗ[F] V₂, ∀ x v, e (Θ₁ x v) = Θ₂ x (e v) := by
  rfl

/-- Symmetry of representation equivalence. -/
theorem RepEquiv.symm {p q : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    {Θ₁ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V₁}
    {Θ₂ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V₂}
    (h : RepEquiv Θ₁ Θ₂) : RepEquiv Θ₂ Θ₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun x v ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

end TripleProducts

section Specialty

universe u

/-- The rectangular matrix Jordan triple system $M_{p \times q}(F)$ is special if it admits an
injective Jordan triple homomorphism into $A_-$ for some associative $F$-algebra $A$. -/
def IsSpecialJordanTriple (F : Type u) [CommRing F] (p q : ℕ) : Prop :=
  ∃ (A : Type u) (_ : Ring A) (_ : Algebra F A) (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] A),
    IsJordanTripleHom Θ ∧ Function.Injective Θ

/-- Characterization of `IsSpecialJordanTriple`. -/
@[simp]
theorem isSpecialJordanTriple_iff (F : Type u) [CommRing F] (p q : ℕ) :
    IsSpecialJordanTriple F p q ↔
      ∃ (A : Type u) (_ : Ring A) (_ : Algebra F A) (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] A),
        IsJordanTripleHom Θ ∧ Function.Injective Θ := by
  rfl

end Specialty

section BasisAndEnvelope

variable (F : Type*) [CommRing F] (p q : ℕ)

/-- The standard matrix basis unit $E_{i, j} \in M_{p \times q}(F)$ with $1$ in entry $(i, j)$ and
$0$ elsewhere. -/
noncomputable def rectBasisUnit (i : Fin p) (j : Fin q) : Matrix (Fin p) (Fin q) F :=
  Matrix.single i j 1

/-- Definitional unfolding of `rectBasisUnit`. -/
theorem rectBasisUnit_def (i : Fin p) (j : Fin q) :
    rectBasisUnit F p q i j = Matrix.single i j 1 := by rfl

/-- Entry evaluation of `rectBasisUnit`. -/
@[simp]
theorem rectBasisUnit_apply (i i' : Fin p) (j j' : Fin q) :
    rectBasisUnit F p q i j i' j' = if i = i' ∧ j = j' then 1 else 0 := by
  simp [rectBasisUnit, Matrix.single_apply]

/-- Expansion of any rectangular matrix $M \in M_{p \times q}(F)$ in the standard basis
$\{E_{i,j}\}$. -/
theorem matrix_eq_sum_rectBasisUnit (M : Matrix (Fin p) (Fin q) F) :
    M = ∑ i : Fin p, ∑ j : Fin q, M i j • rectBasisUnit F p q i j := by
  ext i' j'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rectBasisUnit_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [hj]
    · intro hj; exact absurd (Finset.mem_univ j') hj
  · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
  · intro hi; exact absurd (Finset.mem_univ i') hi

/-- Triple product of standard basis units:
$\{E_{i,j}, E_{k,\ell}, E_{s,t}\} = \delta_{j,\ell}\delta_{k,s} E_{i,t} +
\delta_{t,\ell}\delta_{k,i} E_{s,j}$. -/
theorem rectTriple_rectBasisUnit (i k s : Fin p) (j l t : Fin q) :
    rectTriple (rectBasisUnit F p q i j) (rectBasisUnit F p q k l) (rectBasisUnit F p q s t) =
      (if j = l ∧ k = s then rectBasisUnit F p q i t else 0) +
        (if t = l ∧ k = i then rectBasisUnit F p q s j else 0) := by
  ext a b
  have h1 : ((rectBasisUnit F p q i j * (rectBasisUnit F p q k l)ᵀ *
      rectBasisUnit F p q s t) a b) =
      (if j = l ∧ k = s then rectBasisUnit F p q i t else 0) a b := by
    simp only [Matrix.mul_apply, transpose_apply, rectBasisUnit_apply]
    by_cases hia : i = a <;> by_cases htb : t = b <;> by_cases hjl : j = l <;>
      by_cases hks : k = s <;> simp [hia, htb, hjl, hks]
  have h2 : ((rectBasisUnit F p q s t * (rectBasisUnit F p q k l)ᵀ *
      rectBasisUnit F p q i j) a b) =
      (if t = l ∧ k = i then rectBasisUnit F p q s j else 0) a b := by
    simp only [Matrix.mul_apply, transpose_apply, rectBasisUnit_apply]
    by_cases hsa : s = a <;> by_cases hjb : j = b <;> by_cases htl : t = l <;>
      by_cases hki : k = i <;> simp [hsa, hjb, htl, hki]
  rw [rectTriple_def, Matrix.add_apply, h1, h2, Matrix.add_apply]

/-- The $F$-linear map $\Phi : M_{p \times q}(F) \to \mathfrak{F}$ sending $E_{i,j}$ to the free
generator $G_{i,j} \in \mathrm{NonUnitalFreeAlgebra}\,F\,(\mathrm{Fin}\,p \times \mathrm{Fin}\,q)$.
-/
noncomputable def phi :
    Matrix (Fin p) (Fin q) F →ₗ[F] NonUnitalFreeAlgebra F (Fin p × Fin q) where
  toFun M := ∑ i : Fin p, ∑ j : Fin q, M i j • NonUnitalFreeAlgebra.of (i, j)
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation of `phi` on a matrix $M$. -/
theorem phi_apply (M : Matrix (Fin p) (Fin q) F) :
    phi F p q M = ∑ i : Fin p, ∑ j : Fin q, M i j • NonUnitalFreeAlgebra.of (i, j) := by rfl

/-- Evaluation of `phi` on a standard matrix unit $E_{i, j}$. -/
@[simp]
theorem phi_rectBasisUnit (i : Fin p) (j : Fin q) :
    phi F p q (rectBasisUnit F p q i j) = NonUnitalFreeAlgebra.of (i, j) := by
  simp only [phi_apply, rectBasisUnit_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'; apply Finset.sum_eq_zero; intro j' _; simp [Ne.symm hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The $F$-scalar-closed generating set of defining relation elements in
$\mathrm{NonUnitalFreeAlgebra}\,F\,(\mathrm{Fin}\,p \times \mathrm{Fin}\,q)$:
$r \cdot (G_{i,j} G_{k,\ell} G_{s,t} + G_{s,t} G_{k,\ell} G_{i,j} -
\Phi(\{E_{i,j}, E_{k,\ell}, E_{s,t}\}))$. -/
noncomputable def relSet : Set (NonUnitalFreeAlgebra F (Fin p × Fin q)) :=
  { z | ∃ (r : F) (i k s : Fin p) (j l t : Fin q),
    r • (NonUnitalFreeAlgebra.of (i, j) * NonUnitalFreeAlgebra.of (k, l) *
          NonUnitalFreeAlgebra.of (s, t) +
        NonUnitalFreeAlgebra.of (s, t) * NonUnitalFreeAlgebra.of (k, l) *
          NonUnitalFreeAlgebra.of (i, j) -
        phi F p q (rectTriple (rectBasisUnit F p q i j) (rectBasisUnit F p q k l)
          (rectBasisUnit F p q s t))) = z }

/-- The $F$-scalar-invariant two-sided ideal $I \trianglelefteq \mathfrak{F}$ generated by the
Jordan triple relations. -/
noncomputable def relIdeal : TwoSidedIdeal (NonUnitalFreeAlgebra F (Fin p × Fin q)) :=
  TwoSidedIdeal.span (relSet F p q)

/-- `relIdeal F p q` is $F$-scalar-invariant. -/
instance instIsSMulInvariantRelIdeal : (relIdeal F p q).IsSMulInvariant F := by
  refine TwoSidedIdeal.isSMulInvariant_span_of_forall fun s _ hu ↦ ?_
  rcases hu with ⟨r, i, k, s', j, l, t, rfl⟩
  exact TwoSidedIdeal.subset_span ⟨s * r, i, k, s', j, l, t, mul_smul s r _⟩

/-- The universal associative envelope $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) = \mathfrak{F} / I$
of the rectangular matrix Jordan triple system, as a non-unital associative $F$-algebra. -/
noncomputable abbrev UniversalEnvelope : Type _ :=
  NonUnitalFreeAlgebra F (Fin p × Fin q) ⧸ relIdeal F p q

/-- The canonical projection $\pi : \mathfrak{F} \to \mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
noncomputable def pi :
    NonUnitalFreeAlgebra F (Fin p × Fin q) →ₙₐ[F] UniversalEnvelope F p q :=
  TwoSidedIdeal.Quotient.mkNonUnitalAlgHom F (relIdeal F p q)

/-- Definitional formula for `pi`. -/
theorem pi_apply (x : NonUnitalFreeAlgebra F (Fin p × Fin q)) :
    pi F p q x = TwoSidedIdeal.Quotient.mk (relIdeal F p q) x := by rfl

/-- The canonical $F$-linear map $\iota = \pi \circ \Phi : M_{p \times q}(F) \to
\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
noncomputable def iota : Matrix (Fin p) (Fin q) F →ₗ[F] UniversalEnvelope F p q :=
  ((pi F p q) : NonUnitalFreeAlgebra F (Fin p × Fin q) →ₗ[F] UniversalEnvelope F p q).comp
    (phi F p q)

/-- Evaluation of `iota` in terms of `pi` and `phi`. -/
theorem iota_eq_pi_phi (M : Matrix (Fin p) (Fin q) F) :
    iota F p q M = pi F p q (phi F p q M) := by rfl

/-- The generator $G_{i, j} = \iota(E_{i, j}) \in \mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
noncomputable def gen (i : Fin p) (j : Fin q) : UniversalEnvelope F p q :=
  iota F p q (rectBasisUnit F p q i j)

/-- Definitional unfolding of `gen`. -/
theorem gen_def (i : Fin p) (j : Fin q) :
    gen F p q i j = iota F p q (rectBasisUnit F p q i j) := by rfl

/-- `gen i j` equals `pi (NonUnitalFreeAlgebra.of (i, j))`. -/
theorem gen_eq_pi_of (i : Fin p) (j : Fin q) :
    gen F p q i j = pi F p q (NonUnitalFreeAlgebra.of (i, j)) := by
  rw [gen_def, iota_eq_pi_phi, phi_rectBasisUnit]

/-- Expansion of `iota M` in terms of the generators `gen i j`. -/
theorem iota_apply (M : Matrix (Fin p) (Fin q) F) :
    iota F p q M = ∑ i : Fin p, ∑ j : Fin q, M i j • gen F p q i j := by
  rw [iota_eq_pi_phi, phi_apply]
  simp only [map_sum, map_smul, gen_eq_pi_of]

/-- Fundamental defining relation in $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$:
$G_{i,j} G_{k,\ell} G_{s,t} + G_{s,t} G_{k,\ell} G_{i,j} = \iota(\{E_{i,j}, E_{k,\ell}, E_{s,t}\})$.
-/
theorem gen_triple_rel (i k s : Fin p) (j l t : Fin q) :
    gen F p q i j * gen F p q k l * gen F p q s t +
      gen F p q s t * gen F p q k l * gen F p q i j =
      iota F p q (rectTriple (rectBasisUnit F p q i j) (rectBasisUnit F p q k l)
        (rectBasisUnit F p q s t)) := by
  have hmem : NonUnitalFreeAlgebra.of (R := F) (i, j) * NonUnitalFreeAlgebra.of (k, l) *
        NonUnitalFreeAlgebra.of (s, t) +
      NonUnitalFreeAlgebra.of (s, t) * NonUnitalFreeAlgebra.of (k, l) *
        NonUnitalFreeAlgebra.of (i, j) -
      phi F p q (rectTriple (rectBasisUnit F p q i j) (rectBasisUnit F p q k l)
        (rectBasisUnit F p q s t)) ∈ relIdeal F p q :=
    TwoSidedIdeal.subset_span ⟨1, i, k, s, j, l, t, one_smul F _⟩
  rw [← sub_eq_zero, gen_eq_pi_of, gen_eq_pi_of, gen_eq_pi_of, iota_eq_pi_phi,
    ← map_mul (pi F p q), ← map_mul (pi F p q), ← map_mul (pi F p q), ← map_mul (pi F p q),
    ← map_add (pi F p q), ← map_sub (pi F p q), pi_apply]
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hmem

/-- Explicit Kronecker-delta form of the defining relation in
$\mathcal{U}(\mathcal{J}_{\mathbb{F}})$:
$G_{i,j} G_{k,\ell} G_{s,t} + G_{s,t} G_{k,\ell} G_{i,j} =
\delta_{j,\ell}\delta_{k,s} G_{i,t} + \delta_{t,\ell}\delta_{k,i} G_{s,j}$. -/
theorem gen_triple_rel_ite (i k s : Fin p) (j l t : Fin q) :
    gen F p q i j * gen F p q k l * gen F p q s t +
      gen F p q s t * gen F p q k l * gen F p q i j =
      (if j = l ∧ k = s then gen F p q i t else 0) +
        (if t = l ∧ k = i then gen F p q s j else 0) := by
  rw [gen_triple_rel, rectTriple_rectBasisUnit, map_add]
  congr 1 <;> split_ifs <;> simp [gen_def]

private theorem matrix_span_induction (P : Matrix (Fin p) (Fin q) F → Prop)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : F) a, P a → P (c • a))
    (hbasis : ∀ i j, P (rectBasisUnit F p q i j)) (M : Matrix (Fin p) (Fin q) F) : P M := by
  rw [matrix_eq_sum_rectBasisUnit F p q M]
  exact Finset.sum_induction _ P hadd h0 fun i _ ↦
    Finset.sum_induction _ P hadd h0 fun j _ ↦ hsmul _ _ (hbasis i j)

/-- `iota` is a Jordan triple homomorphism from $M_{p \times q}(F)$ into
$(\mathcal{U}(\mathcal{J}_{\mathbb{F}}))_-$. -/
theorem isJordanTripleHom_iota : IsJordanTripleHom (iota F p q) := by
  intro x y z
  refine matrix_span_induction F p q (fun x ↦ iota F p q (rectTriple x y z) =
      assocTriple (iota F p q x) (iota F p q y) (iota F p q z))
    (by simp [rectTriple_def, assocTriple_def])
    (fun a b ha hb ↦ by
      rw [rectTriple_add_left, map_add, ha, hb, map_add]
      simp only [assocTriple_def, add_mul, mul_add]; abel)
    (fun c a ha ↦ by
      rw [rectTriple_smul_left, map_smul, ha, map_smul]
      simp only [assocTriple_def, smul_mul_assoc, mul_smul_comm, smul_add])
    (fun i j ↦ ?_) x
  refine matrix_span_induction F p q
    (fun y ↦ iota F p q (rectTriple (rectBasisUnit F p q i j) y z) =
      assocTriple (iota F p q (rectBasisUnit F p q i j)) (iota F p q y) (iota F p q z))
    (by simp [rectTriple_def, assocTriple_def])
    (fun a b ha hb ↦ by
      rw [rectTriple_add_mid, map_add, ha, hb, map_add]
      simp only [assocTriple_def, add_mul, mul_add]; abel)
    (fun c a ha ↦ by
      rw [rectTriple_smul_mid, map_smul, ha, map_smul]
      simp only [assocTriple_def, smul_mul_assoc, mul_smul_comm, smul_add])
    (fun k l ↦ ?_) y
  refine matrix_span_induction F p q
    (fun z ↦ iota F p q (rectTriple (rectBasisUnit F p q i j) (rectBasisUnit F p q k l) z) =
      assocTriple (iota F p q (rectBasisUnit F p q i j))
        (iota F p q (rectBasisUnit F p q k l)) (iota F p q z))
    (by simp [rectTriple_def, assocTriple_def])
    (fun a b ha hb ↦ by
      rw [rectTriple_add_right, map_add, ha, hb, map_add]
      simp only [assocTriple_def, add_mul, mul_add]; abel)
    (fun c a ha ↦ by
      rw [rectTriple_smul_right, map_smul, ha, map_smul]
      simp only [assocTriple_def, smul_mul_assoc, mul_smul_comm, smul_add])
    (fun s t ↦ by
      rw [assocTriple_def, ← gen_def, ← gen_def, ← gen_def]
      exact (gen_triple_rel F p q i k s j l t).symm) z

/-- Universal property of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$: any Jordan triple homomorphism
$\Theta : M_{p \times q}(F) \to A_-$ into a possibly non-unital associative $F$-algebra $A$ lifts
uniquely to a non-unital $F$-algebra homomorphism
$\widehat{\Theta} : \mathcal{U}(\mathcal{J}_{\mathbb{F}}) \to_{F\text{-nu}} A$ satisfying
$\widehat{\Theta}(\iota(x)) = \Theta(x)$. -/
noncomputable def liftNonUnitalAlgHom {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] A) (hΘ : IsJordanTripleHom Θ) :
    UniversalEnvelope F p q →ₙₐ[F] A :=
  TwoSidedIdeal.Quotient.liftNonUnitalAlgHom (relIdeal F p q)
    (NonUnitalFreeAlgebra.eval (R := F) fun ij : Fin p × Fin q ↦ Θ (rectBasisUnit F p q ij.1 ij.2))
    (by
      let ev := NonUnitalFreeAlgebra.eval (R := F)
        (fun ij : Fin p × Fin q ↦ Θ (rectBasisUnit F p q ij.1 ij.2))
      have hev_phi : ∀ M, ev (phi F p q M) = Θ M := by
        intro M
        conv_rhs => rw [matrix_eq_sum_rectBasisUnit F p q M]
        simp [ev, phi_apply]
      intro z hz
      rw [← TwoSidedIdeal.mem_ker]
      revert z hz
      rw [← IsConcreteLE.le_iff, relIdeal, TwoSidedIdeal.span_le]
      rintro _ ⟨r, i, k, s, j, l, t, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, NonUnitalAlgHom.map_smul, MonoidHom.id_apply,
        map_sub, map_add, map_mul, map_mul, map_mul, map_mul,
        NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of]
      change r • (Θ (rectBasisUnit F p q i j) * Θ (rectBasisUnit F p q k l) *
          Θ (rectBasisUnit F p q s t) +
        Θ (rectBasisUnit F p q s t) * Θ (rectBasisUnit F p q k l) *
          Θ (rectBasisUnit F p q i j) -
        ev (phi F p q (rectTriple (rectBasisUnit F p q i j) (rectBasisUnit F p q k l)
          (rectBasisUnit F p q s t)))) = 0
      rw [hev_phi, hΘ, assocTriple_def, sub_self, smul_zero])

/-- Evaluating `liftNonUnitalAlgHom` on a generator `gen i j`. -/
@[simp]
theorem liftNonUnitalAlgHom_gen {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] A) (hΘ : IsJordanTripleHom Θ) (i : Fin p) (j : Fin q) :
    liftNonUnitalAlgHom F p q Θ hΘ (gen F p q i j) = Θ (rectBasisUnit F p q i j) := by
  rw [gen_eq_pi_of, pi_apply, liftNonUnitalAlgHom, TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk,
    NonUnitalFreeAlgebra.eval_of]

/-- Evaluating `liftNonUnitalAlgHom` on `iota M`. -/
@[simp]
theorem liftNonUnitalAlgHom_iota {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (Θ : Matrix (Fin p) (Fin q) F →ₗ[F] A) (hΘ : IsJordanTripleHom Θ)
    (M : Matrix (Fin p) (Fin q) F) :
    liftNonUnitalAlgHom F p q Θ hΘ (iota F p q M) = Θ M := by
  conv_rhs => rw [matrix_eq_sum_rectBasisUnit F p q M]
  simp [iota_apply]

/-- Extensionality for non-unital $F$-algebra homomorphisms out of
$\mathcal{U}(\mathcal{J}_{\mathbb{F}})$: two homomorphisms agreeing on all generators `gen i j`
are equal. -/
theorem nonUnitalAlgHom_ext {A : Type*} [NonUnitalRing A] [Module F A]
    {f g : UniversalEnvelope F p q →ₙₐ[F] A}
    (h : ∀ i j, f (gen F p q i j) = g (gen F p q i j)) : f = g := by
  apply TwoSidedIdeal.Quotient.nonUnitalAlgHom_ext
  apply NonUnitalFreeAlgebra.hom_ext
  rintro ⟨i, j⟩
  simpa only [NonUnitalAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkNonUnitalAlgHom_apply,
    ← pi_apply, ← gen_eq_pi_of] using h i j

end BasisAndEnvelope

end Papers.arxiv_2202_02517
