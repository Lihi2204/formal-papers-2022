module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Deh A. Huang, "On product
   decomposition", arXiv:2201.00653, https://arxiv.org/abs/2201.00653. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Separable

/-!
# Algebraic Preliminaries and Technical Lemmas on Product Decomposition

This module formalizes the foundational definitions and technical lemmas for the algebraic
characterization of product decompositions of finite affine point sets under standard Lean axioms,
following Ming-Deh A. Huang, *On product decomposition* (`arXiv:2201.00653v1`).

## Main declarations

* `Papers.«arxiv-2201.00653».zeroSet`, `Papers.«arxiv-2201.00653».zeroSetOver`,
  `Papers.«arxiv-2201.00653».vanishingIdeal`, `Papers.«arxiv-2201.00653».idealDegreeSubmodule`,
  `Papers.«arxiv-2201.00653».vanishingIdealDeg`: affine zero loci, vanishing ideals, and bounded
  total-degree $K$-submodules $I_d$ and $I(W)_d$.
* `Papers.«arxiv-2201.00653».applyGL`, `Papers.«arxiv-2201.00653».pullbackGL`: linear
  $\mathrm{GL}_n$ actions on points and degree-preserving $\mathrm{GL}_\sigma$ algebra pullbacks.
* `Papers.«arxiv-2201.00653».inCoord`,
  `Papers.«arxiv-2201.00653».prodBox`, `Papers.«arxiv-2201.00653».IsProductDecomposition`:
  coordinate polynomial embeddings, nodal polynomial lemmas on `Lagrange.nodal`, Cartesian boxes,
  and product decompositions.
* `Papers.«arxiv-2201.00653».exists_productDecomposition_iff_exists_zeroSet`: simple
  characterization of product decompositions via root-distinct coordinate polynomials.
* `Papers.«arxiv-2201.00653».eq_zero_of_degreeOf_lt_card_of_eval_prodBox_eq_zero`,
  `Papers.«arxiv-2201.00653».exists_coord_mod_monic`,
  `Papers.«arxiv-2201.00653».vanishingIdeal_prodBox_eq_span`: vanishing on product boxes and
  total-degree-nonincreasing coordinate remainder reduction.
* `Papers.«arxiv-2201.00653».basisIdealDegOfMonicNodup`,
  `Papers.«arxiv-2201.00653».basisIdealDegOfMonicSquarefree`,
  `Papers.«arxiv-2201.00653».basisVanishingIdealDegProdBox`: bases of $I_d$ and $I(V)_d$.
* `Papers.«arxiv-2201.00653».pullbackGLVanishingIdealEquiv`,
  `Papers.«arxiv-2201.00653».pullbackGLVanishingIdealDegEquiv`: pullback isomorphisms on
  vanishing ideals and their degree-bounded submodules.
* `Papers.«arxiv-2201.00653».eq_term_of_aeval_linear_eq_sum_inCoord`,
  `Papers.«arxiv-2201.00653».exists_eq_C_mul_X_of_aeval_linear_eq_sum_inCoord`: single-variable
  rigidity of linear forms under monic univariate pullbacks.

## Source correspondence

* Section `\label{alg-char}` (`arXiv:2201.00653v1`): `zeroSet`, `vanishingIdeal`,
  `idealDegreeSubmodule`, `vanishingIdealDeg`, `prodBox`, `IsProductDecomposition`.
* `\label{simple-main}`: `exists_productDecomposition_iff_exists_zeroSet`,
  `exists_productDecomposition_iff_exists_zeroSet_squarefree`.
* `\label{f=0}`: `eq_zero_of_degreeOf_lt_card_of_eval_prodBox_eq_zero`.
* `\label{Id}`: `basisIdealDegOfMonicNodup`, `basisIdealDegOfMonicSquarefree`,
  `vanishingIdeal_prodBox_eq_span`.
* `\label{IV}`: `pullbackGLVanishingIdealEquiv`, `pullbackGLVanishingIdealDegEquiv`,
  `map_pullbackGL_vanishingIdealDeg`.
* `\label{mixed}`: `mul_eq_zero_of_aeval_linear_eq_sum_inCoord`,
  `eq_term_of_aeval_linear_eq_sum_inCoord`, `exists_eq_C_mul_X_of_aeval_linear_eq_sum_inCoord`.
-/

public section

namespace Papers.arxiv_2201_00653

open scoped Matrix

/-! ### Affine zero sets, vanishing ideals, and bounded-degree filtration -/

section ZeroSetAndVanishingIdeal

variable {n : ℕ} {K : Type*} [Field K]

/-- The affine zero locus $Z(S) = \{x \in K^n \mid \forall f \in S,\; f(x) = 0\}$ of a set $S$ of
multivariate polynomials in $n$ variables over $K$. -/
noncomputable def zeroSet (S : Set (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  MvPolynomial.zeroLocus K (Ideal.span S)

theorem zeroSet_def (S : Set (MvPolynomial (Fin n) K)) :
    zeroSet S = MvPolynomial.zeroLocus K (Ideal.span S) := by rfl

@[simp] theorem mem_zeroSet_iff {S : Set (MvPolynomial (Fin n) K)} {x : Fin n → K} :
    x ∈ zeroSet S ↔ ∀ f ∈ S, MvPolynomial.eval x f = 0 := by
  simp [zeroSet, MvPolynomial.zeroLocus_span]

/-- Two polynomial sets with the same $K$-linear span cut out the same affine zero locus. -/
theorem zeroSet_eq_of_span_eq {S₁ S₂ : Set (MvPolynomial (Fin n) K)}
    (h : Submodule.span K S₁ = Submodule.span K S₂) :
    zeroSet S₁ = zeroSet S₂ := by
  ext x
  have hker (S : Set (MvPolynomial (Fin n) K)) :
      (∀ f ∈ S, MvPolynomial.eval x f = 0) ↔
        Submodule.span K S ≤ LinearMap.ker (MvPolynomial.aeval (R := K) x).toLinearMap := by
    rw [Submodule.span_le]; simp [Set.subset_def]
  simp [hker, h]

/-- The affine zero locus in $L^n$ of a set $S \subseteq k[X_0, \ldots, X_{n-1}]$ over a base
field $k$ equipped with an algebra structure $k \to L$. -/
noncomputable def zeroSetOver {k : Type*} [Field k] (L : Type*) [Field L] [Algebra k L]
    (S : Set (MvPolynomial (Fin n) k)) : Set (Fin n → L) :=
  MvPolynomial.zeroLocus L (Ideal.span S)

theorem zeroSetOver_def {k : Type*} [Field k] (L : Type*) [Field L] [Algebra k L]
    (S : Set (MvPolynomial (Fin n) k)) :
    zeroSetOver L S = MvPolynomial.zeroLocus L (Ideal.span S) := by rfl

@[simp] theorem mem_zeroSetOver_iff {k : Type*} [Field k] [Algebra k K]
    {S : Set (MvPolynomial (Fin n) k)} {x : Fin n → K} :
    x ∈ zeroSetOver K S ↔ ∀ f ∈ S, MvPolynomial.aeval x f = 0 := by
  simp [zeroSetOver, MvPolynomial.zeroLocus_span]

theorem zeroSetOver_eq_zeroSet_image_map {k : Type*} [Field k] [Algebra k K]
    (S : Set (MvPolynomial (Fin n) k)) :
    zeroSetOver K S = zeroSet (MvPolynomial.map (algebraMap k K) '' S) := by
  ext x; simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

/-- The vanishing ideal $I(W) = \{f \in K[X_0, \ldots, X_{n-1}] \mid \forall x \in W,\; f(x) = 0\}$
of a subset $W \subseteq K^n$. -/
noncomputable def vanishingIdeal (W : Set (Fin n → K)) : Ideal (MvPolynomial (Fin n) K) :=
  MvPolynomial.vanishingIdeal K W

theorem vanishingIdeal_def (W : Set (Fin n → K)) :
    vanishingIdeal W = MvPolynomial.vanishingIdeal K W := by rfl

@[simp] theorem mem_vanishingIdeal_iff {W : Set (Fin n → K)} {f : MvPolynomial (Fin n) K} :
    f ∈ vanishingIdeal W ↔ ∀ x ∈ W, MvPolynomial.eval x f = 0 := by simp [vanishingIdeal]

theorem span_le_vanishingIdeal_iff {S : Set (MvPolynomial (Fin n) K)} {W : Set (Fin n → K)} :
    Ideal.span S ≤ vanishingIdeal W ↔ W ⊆ zeroSet S :=
  MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.symm

theorem vanishingIdeal_zeroSet_eq_radical [IsAlgClosed K] (S : Set (MvPolynomial (Fin n) K)) :
    vanishingIdeal (zeroSet S) = (Ideal.span S).radical :=
  MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (Ideal.span S)

/-- The filtered $K$-submodule $I_d = \{f \in I \mid \deg f \le d\}$ of polynomials in an ideal $I$
of total degree at most $d$. -/
noncomputable def idealDegreeSubmodule (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  I.restrictScalars K ⊓ MvPolynomial.restrictTotalDegree (Fin n) K d

theorem idealDegreeSubmodule_def (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    idealDegreeSubmodule I d =
      I.restrictScalars K ⊓ MvPolynomial.restrictTotalDegree (Fin n) K d := by rfl

@[simp] theorem mem_idealDegreeSubmodule_iff {I : Ideal (MvPolynomial (Fin n) K)} {d : ℕ}
    {f : MvPolynomial (Fin n) K} :
    f ∈ idealDegreeSubmodule I d ↔ f ∈ I ∧ f.totalDegree ≤ d := by
  simp [idealDegreeSubmodule, MvPolynomial.mem_restrictTotalDegree]

theorem idealDegreeSubmodule_mono_deg {I : Ideal (MvPolynomial (Fin n) K)} {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : idealDegreeSubmodule I d₁ ≤ idealDegreeSubmodule I d₂ :=
  inf_le_inf_left _ (MvPolynomial.restrictTotalDegree_mono (Fin n) K h)

/-- Every bounded-degree piece $I_d$ of an ideal in $K[X_0, \ldots, X_{n-1}]$ is
finite-dimensional over $K$. -/
instance instModuleFiniteIdealDegreeSubmodule (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Module.Finite K (idealDegreeSubmodule I d) := by
  have _ : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin n) K d) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) K d)
  exact Module.Finite.of_injective (Submodule.inclusion inf_le_right)
    (Submodule.inclusion_injective inf_le_right)

/-- The $K$-submodule $I(W)_d = \{f \in I(W) \mid \deg f \le d\}$ of polynomials vanishing on $W$
of total degree at most $d$. -/
noncomputable def vanishingIdealDeg (W : Set (Fin n → K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  idealDegreeSubmodule (vanishingIdeal W) d

theorem vanishingIdealDeg_def (W : Set (Fin n → K)) (d : ℕ) :
    vanishingIdealDeg W d = idealDegreeSubmodule (vanishingIdeal W) d := by rfl

@[simp] theorem mem_vanishingIdealDeg_iff {W : Set (Fin n → K)} {d : ℕ}
    {f : MvPolynomial (Fin n) K} :
    f ∈ vanishingIdealDeg W d ↔
      (∀ x ∈ W, MvPolynomial.eval x f = 0) ∧ f.totalDegree ≤ d := by
  simp [vanishingIdealDeg]

/-- Counterexample showing that exact-degree subsets $\{f \in I \mid f = 0 \lor \deg f = 2\}$
need not be closed under subtraction: for $I = \langle X_0 \rangle \subseteq K[X_0]$, both
$X_0^2 + X_0$ and $X_0^2$ have degree $2$ in $I$, yet $(X_0^2 + X_0) - X_0^2 = X_0$ has degree
$1 \ne 2$. -/
theorem idealDegreeSubmodule_exactDeg_not_closed_sub :
    let I : Ideal (MvPolynomial (Fin 1) K) := Ideal.span {MvPolynomial.X 0}
    let S : Set (MvPolynomial (Fin 1) K) := {f ∈ I | f = 0 ∨ f.totalDegree = 2}
    ∃ f ∈ S, ∃ g ∈ S, f - g ∉ S := by
  intro I S
  let f : MvPolynomial (Fin 1) K := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0
  let g : MvPolynomial (Fin 1) K := MvPolynomial.X 0 ^ 2
  have hfI : f ∈ I := by
    have hmul : f = MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) := by ring
    rw [hmul]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  have hgI : g ∈ I := by
    have hmul : g = MvPolynomial.X 0 * MvPolynomial.X 0 := by ring
    rw [hmul]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  have hf_deg : f.totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt, MvPolynomial.totalDegree_X_pow]
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]; omega
  have hg_deg : g.totalDegree = 2 := MvPolynomial.totalDegree_X_pow (0 : Fin 1) 2
  have hsub_eq : f - g = MvPolynomial.X (0 : Fin 1) := by dsimp only [f, g]; ring
  refine ⟨f, ⟨hfI, Or.inr hf_deg⟩, g, ⟨hgI, Or.inr hg_deg⟩, ?_⟩
  rintro ⟨_, h0 | h2⟩
  · exact MvPolynomial.X_ne_zero 0 (hsub_eq ▸ h0)
  · rw [hsub_eq, MvPolynomial.totalDegree_X] at h2
    omega

end ZeroSetAndVanishingIdeal

/-! ### General linear action and polynomial pullbacks -/

section GLAction

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The standard left linear action of $g \in \mathrm{GL}_n(R)$ on coordinate vectors $x \in R^n$
by matrix-vector multiplication $g x$. -/
def applyGL (g : Matrix.GeneralLinearGroup (Fin n) R) (x : Fin n → R) : Fin n → R :=
  g.1 *ᵥ x

theorem applyGL_def (g : Matrix.GeneralLinearGroup (Fin n) R) (x : Fin n → R) :
    applyGL g x = g.1 *ᵥ x := by rfl

@[simp] theorem applyGL_one (x : Fin n → R) :
    applyGL (1 : Matrix.GeneralLinearGroup (Fin n) R) x = x := by simp [applyGL]

@[simp] theorem applyGL_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) R) (x : Fin n → R) :
    applyGL (g₁ * g₂) x = applyGL g₁ (applyGL g₂ x) := by
  rw [applyGL, applyGL, applyGL, Units.val_mul, Matrix.mulVec_mulVec]

@[simp] theorem applyGL_inv_cancel (g : Matrix.GeneralLinearGroup (Fin n) R) (x : Fin n → R) :
    applyGL g⁻¹ (applyGL g x) = x := by rw [← applyGL_mul, inv_mul_cancel, applyGL_one]

@[simp] theorem applyGL_cancel_inv (g : Matrix.GeneralLinearGroup (Fin n) R) (x : Fin n → R) :
    applyGL g (applyGL g⁻¹ x) = x := by rw [← applyGL_mul, mul_inv_cancel, applyGL_one]

theorem mulVec_inv_mulVec (g : Matrix.GeneralLinearGroup (Fin n) R) (x : Fin n → R) :
    g⁻¹.1 *ᵥ (g.1 *ᵥ x) = x := applyGL_inv_cancel g x

theorem mulVec_mulVec_inv (g : Matrix.GeneralLinearGroup (Fin n) R) (x : Fin n → R) :
    g.1 *ᵥ (g⁻¹.1 *ᵥ x) = x := applyGL_cancel_inv g x

theorem applyGL_bijective (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Function.Bijective (applyGL g) :=
  (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.bijective

theorem applyGL_injective (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Function.Injective (applyGL g) := (applyGL_bijective g).1

theorem image_applyGL_symm (g : Matrix.GeneralLinearGroup (Fin n) R) (W V : Set (Fin n → R)) :
    applyGL g '' W = V ↔ W = applyGL g⁻¹ '' V := by
  constructor <;> (rintro rfl; ext x; simp)

end GLAction

section PullbackGL

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

/-- The algebra automorphism $\lambda^*(f) = f \circ \lambda$ of $R[X_\sigma]$ induced by
$g \in \mathrm{GL}_\sigma(R)$ via linear substitution $X_i \mapsto \sum_j g_{ij} X_j$. -/
noncomputable def pullbackGL (g : Matrix.GeneralLinearGroup σ R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (MvPolynomial.linearSubst g.1) (MvPolynomial.linearSubst g⁻¹.1)
    (by
      rw [← MvPolynomial.linearSubst_mul]
      change MvPolynomial.linearSubst ((g⁻¹ * g).1) = _
      rw [inv_mul_cancel, Units.val_one, MvPolynomial.linearSubst_one])
    (by
      rw [← MvPolynomial.linearSubst_mul]
      change MvPolynomial.linearSubst ((g * g⁻¹).1) = _
      rw [mul_inv_cancel, Units.val_one, MvPolynomial.linearSubst_one])

theorem pullbackGL_def (g : Matrix.GeneralLinearGroup σ R) (f : MvPolynomial σ R) :
    pullbackGL g f = MvPolynomial.linearSubst g.1 f := by rfl

@[simp] theorem pullbackGL_X (g : Matrix.GeneralLinearGroup σ R) (i : σ) :
    pullbackGL g (MvPolynomial.X i) = ∑ j, MvPolynomial.C (g.1 i j) * MvPolynomial.X j := by
  exact MvPolynomial.linearSubst_X g.1 i

@[simp] theorem aeval_pullbackGL {S : Type*} [CommSemiring S] [Algebra R S]
    (g : Matrix.GeneralLinearGroup σ R) (x : σ → S) (p : MvPolynomial σ R) :
    MvPolynomial.aeval x (pullbackGL g p) =
      MvPolynomial.aeval (g.1.map (algebraMap R S) *ᵥ x) p :=
  MvPolynomial.aeval_linearSubst g.1 x p

@[simp] theorem eval_pullbackGL (g : Matrix.GeneralLinearGroup σ R)
    (f : MvPolynomial σ R) (x : σ → R) :
    MvPolynomial.eval x (pullbackGL g f) = MvPolynomial.eval (g.1 *ᵥ x) f := by
  exact MvPolynomial.eval_linearSubst g.1 x f

@[simp] theorem pullbackGL_one :
    pullbackGL (1 : Matrix.GeneralLinearGroup σ R) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun p ↦ ?_
  change MvPolynomial.linearSubst (1 : Matrix σ σ R) p = p; simp

theorem pullbackGL_mul (g₁ g₂ : Matrix.GeneralLinearGroup σ R)
    (f : MvPolynomial σ R) :
    pullbackGL (g₁ * g₂) f = pullbackGL g₂ (pullbackGL g₁ f) := by
  exact MvPolynomial.linearSubst_mul_apply g₁.1 g₂.1 f

@[simp, grind =] theorem pullbackGL_symm (g : Matrix.GeneralLinearGroup σ R) :
    (pullbackGL g).symm = pullbackGL g⁻¹ := by ext f; rfl

@[simp] theorem pullbackGL_inv_apply (g : Matrix.GeneralLinearGroup σ R)
    (f : MvPolynomial σ R) :
    pullbackGL g⁻¹ (pullbackGL g f) = f := by exact (pullbackGL g).symm_apply_apply f

@[simp] theorem pullbackGL_apply_inv (g : Matrix.GeneralLinearGroup σ R)
    (f : MvPolynomial σ R) :
    pullbackGL g (pullbackGL g⁻¹ f) = f := by exact (pullbackGL g).apply_symm_apply f

@[simp, grind =] theorem totalDegree_pullbackGL (g : Matrix.GeneralLinearGroup σ R)
    (f : MvPolynomial σ R) :
    (pullbackGL g f).totalDegree = f.totalDegree := by
  have hle (h : Matrix.GeneralLinearGroup σ R) (p : MvPolynomial σ R) :
      (pullbackGL h p).totalDegree ≤ p.totalDegree := by
    rw [pullbackGL_def, MvPolynomial.linearSubst_eq_aeval, ← MvPolynomial.mem_restrictTotalDegree]
    refine MvPolynomial.aeval_mem_restrictTotalDegree (fun i ↦ ?_)
      ((MvPolynomial.mem_restrictTotalDegree σ p.totalDegree p).mpr le_rfl)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans
      (Finsupp.sum_single_index (a := j) (b := 1) rfl).le
  refine le_antisymm (hle g f) ?_
  calc f.totalDegree
      = (pullbackGL g⁻¹ (pullbackGL g f)).totalDegree := by rw [pullbackGL_inv_apply]
    _ ≤ (pullbackGL g f).totalDegree := hle g⁻¹ (pullbackGL g f)

end PullbackGL

/-! ### Coordinate embeddings, nodal polynomials, product boxes, and decompositions -/

section CoordAndProdBox

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Embedding $R[X] \to R[X_0, \ldots, X_{n-1}]$ sending a univariate polynomial $p(X)$ to
$p(X_i)$ in the $i$-th coordinate variable. -/
noncomputable def inCoord (i : Fin n) : Polynomial R →ₐ[R] MvPolynomial (Fin n) R :=
  Polynomial.aeval (MvPolynomial.X i)

theorem inCoord_def (i : Fin n) : inCoord (R := R) i = Polynomial.aeval (MvPolynomial.X i) := by rfl

@[simp] theorem inCoord_X (i : Fin n) : inCoord (R := R) i Polynomial.X = MvPolynomial.X i := by
  exact Polynomial.aeval_X (MvPolynomial.X i)

@[simp] theorem inCoord_C (i : Fin n) (c : R) :
    inCoord i (Polynomial.C c) = MvPolynomial.C c := by
  exact Polynomial.aeval_C (MvPolynomial.X i) c

theorem inCoord_monomial (i : Fin n) (k : ℕ) (c : R) :
    inCoord i (Polynomial.monomial k c) = MvPolynomial.monomial (Finsupp.single i k) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, inCoord_C, inCoord_X,
    MvPolynomial.C_mul_X_pow_eq_monomial]

/-- The monomial coefficients of `inCoord i p` are supported on pure powers of $X_i$. -/
theorem coeff_inCoord (i : Fin n) (p : Polynomial R) (m : Fin n →₀ ℕ) :
    (inCoord i p).coeff m = if m = Finsupp.single i (m i) then p.coeff (m i) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (inCoord i (p + q)).coeff m = (inCoord i p).coeff m + (inCoord i q).coeff m := by
      rw [map_add]; rfl
    rw [hadd, hp, hq, Polynomial.coeff_add]; split_ifs <;> ring
  | monomial k c =>
    rw [inCoord_monomial, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hm : m = Finsupp.single i (m i)
    · by_cases hk : k = m i
      · subst hk
        rw [ite_eq_left hm.symm, ite_eq_left hm, Finsupp.single_eq_same]
      · have hne : Finsupp.single i k ≠ m := fun h ↦ hk (by simpa using DFunLike.congr_fun h i)
        rw [ite_eq_right hne, ite_eq_left hm, Finsupp.single_eq_of_ne (Ne.symm hk)]
    · have hne : Finsupp.single i k ≠ m := fun h ↦ hm (by rw [← h, Finsupp.single_eq_same])
      rw [ite_eq_right hne, ite_eq_right hm]

@[simp] theorem coeff_inCoord_single (i : Fin n) (p : Polynomial R) (k : ℕ) :
    (inCoord i p).coeff (Finsupp.single i k) = p.coeff k := by
  rw [coeff_inCoord]
  split_ifs with h
  · rw [Finsupp.single_eq_same]
  · exfalso; apply h; rw [Finsupp.single_eq_same]

theorem inCoord_injective (i : Fin n) : Function.Injective (inCoord (R := R) i) := by
  intro p q hpq; ext k; rw [← coeff_inCoord_single i p k, ← coeff_inCoord_single i q k, hpq]

@[simp] theorem eval_inCoord (i : Fin n) (p : Polynomial R) (x : Fin n → R) :
    MvPolynomial.eval x (inCoord i p) = p.eval (x i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c =>
    rw [inCoord_monomial, MvPolynomial.eval_monomial, Polynomial.eval_monomial]
    simp [Finsupp.prod_single_index]

theorem pullbackGL_inCoord (g : Matrix.GeneralLinearGroup (Fin n) R) (i : Fin n)
    (p : Polynomial R) :
    pullbackGL g (inCoord i p) =
      Polynomial.aeval (∑ j, MvPolynomial.C (g.1 i j) * MvPolynomial.X j) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c =>
    have hC : pullbackGL g (MvPolynomial.C c) = MvPolynomial.C c := by
      simp [pullbackGL_def, MvPolynomial.linearSubst_eq_aeval]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, inCoord_C, inCoord_X,
      map_mul, map_pow, hC, pullbackGL_X, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, MvPolynomial.algebraMap_eq]

@[simp] theorem totalDegree_inCoord (i : Fin n) (p : Polynomial R) :
    (inCoord i p).totalDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · refine le_antisymm ?_ ?_
    · rw [MvPolynomial.totalDegree_eq]
      refine Finset.sup_le fun m hm ↦ ?_
      rw [MvPolynomial.mem_support_iff, coeff_inCoord] at hm
      split_ifs at hm with hms
      · rw [hms]; simpa using Polynomial.le_natDegree_of_ne_zero hm
      · exact absurd rfl hm
    · have hmem : Finsupp.single i p.natDegree ∈ (inCoord i p).support := by
        rw [MvPolynomial.mem_support_iff, coeff_inCoord_single]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp
      simpa using MvPolynomial.le_totalDegree hmem

theorem degreeOf_inCoord_eq (i : Fin n) (p : Polynomial R) :
    (inCoord i p).degreeOf i = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · refine le_antisymm ?_ ?_
    · rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      rw [MvPolynomial.mem_support_iff, coeff_inCoord] at hm
      split_ifs at hm
      · exact Polynomial.le_natDegree_of_ne_zero hm
      · exact absurd rfl hm
    · rw [MvPolynomial.degreeOf_eq_sup]
      have hmem : Finsupp.single i p.natDegree ∈ (inCoord i p).support := by
        rw [MvPolynomial.mem_support_iff, coeff_inCoord_single]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp
      simpa using Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m i) hmem

theorem degreeOf_inCoord_of_ne {i j : Fin n} (h : j ≠ i) (p : Polynomial R) :
    (inCoord i p).degreeOf j = 0 := by
  refine Nat.eq_zero_of_le_zero ?_; rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, coeff_inCoord] at hm
  split_ifs at hm with hms
  · conv_lhs => rw [hms]
    simp [h]
  · exact absurd rfl hm

@[scoped simp] theorem eval_nodal_id_eq_zero_iff [IsDomain R] (S : Finset R) (x : R) :
    (Lagrange.nodal S id).eval x = 0 ↔ x ∈ S := by
  simp [Lagrange.eval_nodal, Finset.prod_eq_zero_iff, sub_eq_zero]

private lemma separable_nodal_id {K : Type*} [Field K] (S : Finset K) :
    (Lagrange.nodal S id).Separable :=
  Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h

private lemma squarefree_nodal_id {K : Type*} [Field K] (S : Finset K) :
    Squarefree (Lagrange.nodal S id) :=
  (separable_nodal_id S).squarefree

/-- The Cartesian product box $\prod_{i=1}^n V_i \subseteq R^n$ of finite coordinate sets. -/
def prodBox {α : Type*} (V : Fin n → Finset α) : Set (Fin n → α) := {x | ∀ i, x i ∈ V i}

theorem prodBox_def {α : Type*} (V : Fin n → Finset α) : prodBox V = {x | ∀ i, x i ∈ V i} := by rfl

@[simp] theorem mem_prodBox_iff {α : Type*} {V : Fin n → Finset α} {x : Fin n → α} :
    x ∈ prodBox V ↔ ∀ i, x i ∈ V i := by rfl

theorem coe_piFinset_eq_prodBox {α : Type*} (V : Fin n → Finset α) :
    (Fintype.piFinset V : Set (Fin n → α)) = prodBox V := by ext x; simp

theorem finite_prodBox {α : Type*} (V : Fin n → Finset α) : (prodBox V).Finite := by
  rw [← coe_piFinset_eq_prodBox]; exact Finset.finite_toSet _

@[simp] theorem ncard_prodBox {α : Type*} (V : Fin n → Finset α) :
    (prodBox V).ncard = ∏ i, (V i).card := by
  rw [← coe_piFinset_eq_prodBox, Set.ncard_coe_finset, Fintype.card_piFinset]

/-- A subset $W \subseteq R^n$ has *product decomposition* $(g, V)$ if $g \in \mathrm{GL}_n(R)$
maps $W$ onto the Cartesian product box $\prod_{i=1}^n V_i$. -/
def IsProductDecomposition (W : Set (Fin n → R)) (g : Matrix.GeneralLinearGroup (Fin n) R)
    (V : Fin n → Finset R) : Prop :=
  (fun x ↦ g.1 *ᵥ x) '' W = prodBox V

theorem isProductDecomposition_def (W : Set (Fin n → R))
    (g : Matrix.GeneralLinearGroup (Fin n) R) (V : Fin n → Finset R) :
    IsProductDecomposition W g V ↔ (fun x ↦ g.1 *ᵥ x) '' W = prodBox V := by rfl

theorem isProductDecomposition_iff_applyGL (W : Set (Fin n → R))
    (g : Matrix.GeneralLinearGroup (Fin n) R) (V : Fin n → Finset R) :
    IsProductDecomposition W g V ↔ applyGL g '' W = prodBox V := by rfl

theorem isProductDecomposition_iff_eq_inv_image (W : Set (Fin n → R))
    (g : Matrix.GeneralLinearGroup (Fin n) R) (V : Fin n → Finset R) :
    IsProductDecomposition W g V ↔ W = (fun x ↦ g⁻¹.1 *ᵥ x) '' prodBox V := by
  exact image_applyGL_symm g W (prodBox V)

theorem isProductDecomposition_iff_forall_mem (W : Set (Fin n → R))
    (g : Matrix.GeneralLinearGroup (Fin n) R) (V : Fin n → Finset R) :
    IsProductDecomposition W g V ↔ ∀ x, x ∈ W ↔ g.1 *ᵥ x ∈ prodBox V := by
  rw [isProductDecomposition_iff_eq_inv_image]
  constructor
  · rintro rfl x
    exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ by simpa using hy,
      fun hx ↦ ⟨g.1 *ᵥ x, hx, mulVec_inv_mulVec g x⟩⟩
  · intro h; ext x; rw [h]
    exact ⟨fun hx ↦ ⟨g.1 *ᵥ x, hx, mulVec_inv_mulVec g x⟩,
      fun ⟨y, hy, hx⟩ ↦ hx ▸ by simpa using hy⟩

theorem IsProductDecomposition.finite {W : Set (Fin n → R)}
    {g : Matrix.GeneralLinearGroup (Fin n) R} {V : Fin n → Finset R}
    (h : IsProductDecomposition W g V) : W.Finite := by
  rw [isProductDecomposition_iff_eq_inv_image] at h
  exact h ▸ (finite_prodBox V).image _

theorem IsProductDecomposition.ncard_eq {W : Set (Fin n → R)}
    {g : Matrix.GeneralLinearGroup (Fin n) R} {V : Fin n → Finset R}
    (h : IsProductDecomposition W g V) : W.ncard = ∏ i, (V i).card := by
  have hinj : Function.Injective (fun x : Fin n → R ↦ g.1 *ᵥ x) := applyGL_injective g
  rw [← Set.ncard_image_of_injective W hinj, (isProductDecomposition_def W g V).mp h, ncard_prodBox]

end CoordAndProdBox

/-! ### Simple algebraic characterization of product decomposition -/

section SimpleCharacterization

variable {n : ℕ} {K : Type*} [Field K]

private lemma squarefree_iff_ne_zero_and_nodup_roots [IsAlgClosed K] {p : Polynomial K} :
    Squarefree p ↔ p ≠ 0 ∧ p.roots.Nodup :=
  ⟨fun hs ↦ ⟨hs.ne_zero, Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr hs)⟩,
    fun ⟨hp0, hnodup⟩ ↦
      ((Polynomial.nodup_roots_iff_of_splits hp0 (IsAlgClosed.splits p)).mp hnodup).squarefree⟩

/-- Every monic polynomial without multiple roots over an algebraically closed field coincides
with the nodal polynomial of its root finset. -/
theorem nodal_roots_toFinset_of_monic_nodup [IsAlgClosed K] [DecidableEq K] {p : Polynomial K}
    (hm : p.Monic) (hn : p.roots.Nodup) :
    Lagrange.nodal p.roots.toFinset id = p := by
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hm]
  rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hn]; rfl

/-- Every monic squarefree polynomial over an algebraically closed field coincides with the nodal
polynomial of its root finset. -/
theorem nodal_roots_toFinset_of_monic_squarefree [IsAlgClosed K] [DecidableEq K]
    {p : Polynomial K} (hm : p.Monic) (hs : Squarefree p) :
    Lagrange.nodal p.roots.toFinset id = p :=
  nodal_roots_toFinset_of_monic_nodup hm (squarefree_iff_ne_zero_and_nodup_roots.mp hs).2

/-- Every Cartesian product box $\prod_{i=1}^n V_i$ is the affine zero locus of the coordinate
nodal polynomials $f_i(X_i) = \prod_{a \in V_i} (X_i - a)$. -/
theorem prodBox_eq_zeroSet_nodal (V : Fin n → Finset K) :
    prodBox V = zeroSet (Set.range fun i ↦ inCoord i (Lagrange.nodal (V i) id)) := by
  ext x; simp

/-- **Simple algebraic characterization of product decomposition** (squarefree form): over an
algebraically closed field $K$, a subset $W \subseteq K^n$ admits a product decomposition
$g(W) = \prod_{i=1}^n V_i$ into finite sets $V_i \subseteq K$ if and only if there exist
$g \in \mathrm{GL}_n(K)$ and squarefree univariate polynomials $f_1, \ldots, f_n \in K[X]$ such
that $W = Z(\{f_1 \circ g, \ldots, f_n \circ g\})$. -/
theorem exists_productDecomposition_iff_exists_zeroSet_squarefree [IsAlgClosed K]
    (W : Set (Fin n → K)) :
    (∃ (g : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      IsProductDecomposition W g V) ↔
    ∃ (g : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
      (∀ i, Squarefree (f i)) ∧
      W = zeroSet (Set.range fun i ↦ pullbackGL g (inCoord i (f i))) := by
  classical
  constructor
  · rintro ⟨g, V, hW⟩
    refine ⟨g, fun i ↦ Lagrange.nodal (V i) id, fun i ↦ squarefree_nodal_id (V i), ?_⟩
    ext x; rw [isProductDecomposition_iff_forall_mem] at hW; simp [hW x]
  · rintro ⟨g, f, hsq, rfl⟩
    refine ⟨g, fun i ↦ (f i).roots.toFinset, ?_⟩
    rw [isProductDecomposition_iff_forall_mem]
    intro x
    simp only [mem_zeroSet_iff, Set.forall_mem_range, eval_pullbackGL, eval_inCoord,
      mem_prodBox_iff, Multiset.mem_toFinset]
    refine forall_congr' fun i ↦ ?_
    rw [Polynomial.mem_roots (squarefree_iff_ne_zero_and_nodup_roots.mp (hsq i)).1,
      Polynomial.IsRoot.def]

/-- **Simple algebraic characterization of product decomposition** (distinct-roots form): over an
algebraically closed field $K$, a subset $W \subseteq K^n$ admits a product decomposition
$g(W) = \prod_{i=1}^n V_i$ into finite sets $V_i \subseteq K$ if and only if there exist
$g \in \mathrm{GL}_n(K)$ and nonzero univariate polynomials $f_1, \ldots, f_n \in K[X]$ without
multiple roots such that $W = Z(\{f_1 \circ g, \ldots, f_n \circ g\})$. -/
theorem exists_productDecomposition_iff_exists_zeroSet [IsAlgClosed K] (W : Set (Fin n → K)) :
    (∃ (g : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      IsProductDecomposition W g V) ↔
    ∃ (g : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
      (∀ i, f i ≠ 0 ∧ (f i).roots.Nodup) ∧
      W = zeroSet (Set.range fun i ↦ pullbackGL g (inCoord i (f i))) := by
  simp_rw [← squarefree_iff_ne_zero_and_nodup_roots]
  exact exists_productDecomposition_iff_exists_zeroSet_squarefree W

end SimpleCharacterization

/-! ### Vanishing on product boxes and multivariate coordinate remainder reduction -/

section ProductBoxVanishingAndReduction

/-- If a multivariate polynomial $f$ over an integral domain has coordinate degree
$\deg_{X_i} f < |V_i|$ for every $i$ and vanishes at all points of $\prod_{i=1}^n V_i$, then
$f = 0$. -/
theorem eq_zero_of_degreeOf_lt_card_of_eval_prodBox_eq_zero {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {V : Fin n → Finset R} {f : MvPolynomial (Fin n) R}
    (hdeg : ∀ i, f.degreeOf i < (V i).card)
    (heval : ∀ x ∈ prodBox V, MvPolynomial.eval x f = 0) :
    f = 0 :=
  MvPolynomial.eq_zero_of_eval_zero_at_prod_finset f V hdeg fun x hx ↦ heval x hx

/-- Any polynomial in the vanishing ideal $I(\prod_{i=1}^n V_i)$ over a field $K$ whose coordinate
degrees satisfy $\deg_{X_i} f < |V_i|$ for every $i$ is zero. -/
theorem eq_zero_of_degreeOf_lt_card_of_mem_vanishingIdeal_prodBox {n : ℕ} {K : Type*} [Field K]
    {V : Fin n → Finset K} {f : MvPolynomial (Fin n) K}
    (hdeg : ∀ i, f.degreeOf i < (V i).card)
    (hf : f ∈ vanishingIdeal (prodBox V)) :
    f = 0 :=
  eq_zero_of_degreeOf_lt_card_of_eval_prodBox_eq_zero hdeg (mem_vanishingIdeal_iff.mp hf)

section CoordReduction

variable {n : ℕ} {K : Type*} [Field K]

private lemma exists_pow_div_mod_monic {f : Polynomial K} (hf : f.Monic)
    (hpos : 0 < f.natDegree) (e : ℕ) :
    ∃ a b : Polynomial K,
      (Polynomial.X : Polynomial K) ^ e = a * f + b ∧
      b.natDegree < f.natDegree ∧
      b.natDegree ≤ e ∧
      (a = 0 ∨ a.natDegree + f.natDegree ≤ e) := by
  let a := (Polynomial.X : Polynomial K) ^ e /ₘ f
  let b := (Polynomial.X : Polynomial K) ^ e %ₘ f
  have heq : (Polynomial.X : Polynomial K) ^ e = a * f + b := by
    rw [mul_comm, add_comm]; exact (Polynomial.modByMonic_add_div _ f).symm
  have hblt : b.natDegree < f.natDegree := by
    by_cases hb0 : b = 0
    · simpa [hb0] using hpos
    · exact (Polynomial.natDegree_lt_natDegree hb0)
        (Polynomial.degree_modByMonic_lt ((Polynomial.X : Polynomial K) ^ e) hf)
  have hble : b.natDegree ≤ e := by
    by_cases hle : f.natDegree ≤ e
    · exact hblt.le.trans hle
    · push Not at hle
      have hdeg : ((Polynomial.X : Polynomial K) ^ e).degree < f.degree := by
        rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf.ne_zero]
        exact WithBot.coe_lt_coe.mpr hle
      simp [(Polynomial.modByMonic_eq_self_iff hf).mpr hdeg, b]
  have ha : a = 0 ∨ a.natDegree + f.natDegree ≤ e := by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      rw [← Polynomial.natDegree_mul ha0 hf.ne_zero, eq_sub_of_add_eq heq.symm]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simpa using hble)
  exact ⟨a, b, heq, hblt, hble, ha⟩

private lemma exists_single_coord_mod_monic {f : Polynomial K} (hf : f.Monic)
    (hpos : 0 < f.natDegree) (i₀ : Fin n) (p : MvPolynomial (Fin n) K) :
    ∃ q r : MvPolynomial (Fin n) K,
      p = q * inCoord i₀ f + r ∧ r.totalDegree ≤ p.totalDegree ∧
      (∀ j : Fin n, r.degreeOf j ≤ p.degreeOf j) ∧ r.degreeOf i₀ < f.natDegree ∧
      (q = 0 ∨ q.totalDegree + f.natDegree ≤ p.totalDegree) := by
  classical
  have hmon : ∀ m ∈ p.support, ∃ s t : MvPolynomial (Fin n) K,
      MvPolynomial.monomial m (p.coeff m) = s * inCoord i₀ f + t ∧
      t.totalDegree ≤ p.totalDegree ∧ (∀ j : Fin n, t.degreeOf j ≤ p.degreeOf j) ∧
      t.degreeOf i₀ < f.natDegree ∧ (s = 0 ∨ s.totalDegree + f.natDegree ≤ p.totalDegree) := by
    intro m hm
    obtain ⟨a, b, hab, hblt, hble, ha⟩ := exists_pow_div_mod_monic hf hpos (m i₀)
    let m' : Fin n →₀ ℕ := m.erase i₀
    have hm_split : m' + Finsupp.single i₀ (m i₀) = m := Finsupp.erase_add_single i₀ m
    have hm_deg : m'.sum (fun _ e ↦ e) + m i₀ ≤ p.totalDegree := by
      have hsum : (m' + Finsupp.single i₀ (m i₀)).sum (fun _ e ↦ e) =
          m'.sum (fun _ e ↦ e) + m i₀ := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rw [← hsum, hm_split]; exact MvPolynomial.le_totalDegree hm
    let u : MvPolynomial (Fin n) K := MvPolynomial.monomial m' (p.coeff m)
    have hu_tot : u.totalDegree ≤ m'.sum (fun _ e ↦ e) :=
      MvPolynomial.totalDegree_monomial_le m' (p.coeff m)
    have hu_degOf : ∀ j : Fin n, u.degreeOf j ≤ m' j := fun j ↦ by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun x hx ↦ ?_
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx)]
    refine ⟨u * inCoord i₀ a, u * inCoord i₀ b, ?_, ?_, ?_, ?_, ?_⟩
    · have hXpow : inCoord i₀ ((Polynomial.X : Polynomial K) ^ (m i₀)) =
          MvPolynomial.monomial (Finsupp.single i₀ (m i₀)) (1 : K) := by
        rw [map_pow, inCoord_X, MvPolynomial.X_pow_eq_monomial]
      have hm_mon : MvPolynomial.monomial m (p.coeff m) =
          u * MvPolynomial.monomial (Finsupp.single i₀ (m i₀)) 1 := by
        dsimp only [u]; rw [MvPolynomial.monomial_mul_monomial, mul_one, hm_split]
      rw [hm_mon, ← hXpow, hab, map_add, map_mul]; ring
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        ((totalDegree_inCoord i₀ b ▸ add_le_add hu_tot hble).trans hm_deg)
    · intro j
      have hpm : m j ≤ p.degreeOf j := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun x : Fin n →₀ ℕ ↦ x j) hm
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rcases eq_or_ne j i₀ with rfl | hj
      · rw [degreeOf_inCoord_eq]
        exact (add_le_add (hu_degOf j) hble).trans (by simpa [m'] using hpm)
      · rw [degreeOf_inCoord_of_ne hj, add_zero]
        exact (hu_degOf j).trans (by simpa [m', hj] using hpm)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans_lt ?_
      rw [degreeOf_inCoord_eq]
      have hu0 : u.degreeOf i₀ ≤ 0 := (hu_degOf i₀).trans (by simp [m'])
      omega
    · rcases ha with rfl | ha_deg
      · exact Or.inl (by simp)
      · exact Or.inr <| (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans <| by
          rw [totalDegree_inCoord, add_assoc]
          exact (add_le_add hu_tot ha_deg).trans hm_deg
  choose s t h_eq ht_tot ht_degOf ht_lt hs_deg using fun m (hm : m ∈ p.support) ↦ hmon m hm
  let q := ∑ m ∈ p.support.attach, s m.1 m.2
  let r := ∑ m ∈ p.support.attach, t m.1 m.2
  refine ⟨q, r, ?_, (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m _ ↦ ht_tot m.1 m.2),
    fun j ↦ (MvPolynomial.degreeOf_sum_le j _ _).trans
      (Finset.sup_le fun m _ ↦ ht_degOf m.1 m.2 j),
    (MvPolynomial.degreeOf_sum_le i₀ _ _).trans_lt
      ((Finset.sup_lt_iff hpos).mpr fun m _ ↦ ht_lt m.1 m.2), ?_⟩
  · conv_lhs => rw [p.as_sum]
    rw [← Finset.sum_attach p.support (fun m ↦ MvPolynomial.monomial m (p.coeff m))]
    simp only [q, r, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ h_eq m.1 m.2
  · by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      have hq_le : q.totalDegree ≤ p.support.attach.sup (fun m ↦ (s m.1 m.2).totalDegree) :=
        MvPolynomial.totalDegree_finsetSum _ _
      obtain ⟨m₀, _, hne0⟩ : ∃ m ∈ p.support.attach, s m.1 m.2 ≠ 0 := by
        by_contra! hall; exact hq0 (Finset.sum_eq_zero hall)
      have hm0_deg := (hs_deg m₀.1 m₀.2).resolve_left hne0
      have hsup_le : p.support.attach.sup (fun m ↦ (s m.1 m.2).totalDegree) ≤
          p.totalDegree - f.natDegree := Finset.sup_le fun m _ ↦ by
        rcases hs_deg m.1 m.2 with hs0 | hsd
        · simp [hs0]
        · omega
      omega

private lemma exists_coord_mod_monic_step (f : Fin n → Polynomial K)
    (hf_monic : ∀ i, (f i).Monic) (hf_pos : ∀ i, 0 < (f i).natDegree) :
    ∀ k ≤ n, ∀ p : MvPolynomial (Fin n) K,
      ∃ (q : Fin n → MvPolynomial (Fin n) K) (r : MvPolynomial (Fin n) K),
        p = ∑ i, q i * inCoord i (f i) + r ∧ r.totalDegree ≤ p.totalDegree ∧
        (∀ j : Fin n, r.degreeOf j ≤ p.degreeOf j) ∧
        (∀ j : Fin n, j.1 < k → r.degreeOf j < (f j).natDegree) ∧
        (∀ i : Fin n, q i = 0 ∨ (q i).totalDegree + (f i).natDegree ≤ p.totalDegree) := by
  intro k
  induction k with
  | zero =>
    exact fun _ p ↦ ⟨0, p, by simp, le_rfl, fun _ ↦ le_rfl,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ ↦ Or.inl rfl⟩
  | succ k ih =>
    intro hk p
    obtain ⟨q₁, r₁, hp₁, hr₁_tot, hr₁_deg, hr₁_lt, hq₁_deg⟩ := ih (Nat.le_of_succ_le hk) p
    let i₀ : Fin n := ⟨k, hk⟩
    obtain ⟨q₀, r₂, hr₁_eq, hr₂_tot, hr₂_deg, hr₂_lt, hq₀_deg⟩ :=
      exists_single_coord_mod_monic (hf_monic i₀) (hf_pos i₀) i₀ r₁
    let q₂ : Fin n → MvPolynomial (Fin n) K := Function.update q₁ i₀ (q₁ i₀ + q₀)
    refine ⟨q₂, r₂, ?_, hr₂_tot.trans hr₁_tot, fun j ↦ (hr₂_deg j).trans (hr₁_deg j), ?_, ?_⟩
    · have hsum : ∑ i, q₂ i * inCoord i (f i) =
          (∑ i, q₁ i * inCoord i (f i)) + q₀ * inCoord i₀ (f i₀) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ (fun i ↦ q₁ i * inCoord i (f i)) (Finset.mem_univ i₀)]
        have hrest : ∑ x ∈ Finset.univ.erase i₀, q₂ x * inCoord x (f x) =
            ∑ x ∈ Finset.univ.erase i₀, q₁ x * inCoord x (f x) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [q₂, (Finset.mem_erase.mp hx).1]
        rw [hrest]; simp [q₂, add_mul]; ring
      rw [hsum, add_assoc, ← hr₁_eq, ← hp₁]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact (hr₂_deg j).trans_lt (hr₁_lt j hlt)
      · have hji : j = i₀ := Fin.ext heq
        exact hji ▸ hr₂_lt
    · intro i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp only [q₂, Function.update_self]
        rcases hq₁_deg i₀ with h10 | h1d
        · rw [h10, zero_add]; exact hq₀_deg.imp id fun h0d ↦ h0d.trans hr₁_tot
        · rcases hq₀_deg with h00 | h0d
          · rw [h00, add_zero]; exact Or.inr h1d
          · by_cases hsum0 : q₁ i₀ + q₀ = 0
            · exact Or.inl hsum0
            · have hmax := MvPolynomial.totalDegree_add (q₁ i₀) q₀
              have h0d' := h0d.trans hr₁_tot
              exact Or.inr (by omega)
      · simp only [q₂, Function.update_of_ne hi]; exact hq₁_deg i

/-- **Total-degree-nonincreasing coordinate remainder reduction**: given monic univariate
polynomials $f_1, \ldots, f_n \in K[X]$, every $p \in K[X_0, \ldots, X_{n-1}]$ decomposes as
$p = \sum_{i=1}^n q_i f_i(X_i) + r$ with $\deg r \le \deg p$,
$\deg(q_i) + \deg(f_i) \le \deg p$ whenever $q_i \ne 0$, and either $r = 0$ or
$\deg_{X_i} r < \deg(f_i)$ for all $i$. -/
theorem exists_coord_mod_monic (f : Fin n → Polynomial K) (hf_monic : ∀ i, (f i).Monic)
    (p : MvPolynomial (Fin n) K) :
    ∃ (q : Fin n → MvPolynomial (Fin n) K) (r : MvPolynomial (Fin n) K),
      p = ∑ i, q i * inCoord i (f i) + r ∧
      r.totalDegree ≤ p.totalDegree ∧
      (∀ i : Fin n, r = 0 ∨ r.degreeOf i < (f i).natDegree) ∧
      (∀ i : Fin n, q i = 0 ∨ (q i).totalDegree + (f i).natDegree ≤ p.totalDegree) := by
  by_cases hzero : ∃ i₀ : Fin n, (f i₀).natDegree = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hf1 : f i₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hf_monic i₀) hi₀
    refine ⟨Pi.single i₀ p, 0, by simp [hf1, Pi.single_apply], by simp,
      fun _ ↦ Or.inl rfl, fun i ↦ ?_⟩
    rcases eq_or_ne i i₀ with rfl | hi
    · by_cases hp0 : p = 0
      · exact Or.inl (by simp [hp0])
      · exact Or.inr (by simp [hi₀])
    · exact Or.inl (by simp [hi])
  · push Not at hzero
    obtain ⟨q, r, hp, hr_tot, _, hr_lt, hq_deg⟩ :=
      exists_coord_mod_monic_step f hf_monic (fun i ↦ Nat.pos_of_ne_zero (hzero i)) n le_rfl p
    exact ⟨q, r, hp, hr_tot, fun i ↦ Or.inr (hr_lt i i.2), hq_deg⟩

/-- The vanishing ideal $I(\prod_{i=1}^n V_i)$ of any finite Cartesian product box over a field $K$
is generated by the coordinate nodal polynomials $\prod_{a \in V_i} (X_i - a)$. -/
theorem vanishingIdeal_prodBox_eq_span (V : Fin n → Finset K) :
    vanishingIdeal (prodBox V) =
      Ideal.span (Set.range fun i ↦ inCoord i (Lagrange.nodal (V i) id)) := by
  refine le_antisymm ?_ (span_le_vanishingIdeal_iff.mpr (prodBox_eq_zeroSet_nodal V).le)
  intro p hp
  obtain ⟨q, r, hp_eq, _, hr_deg, _⟩ :=
    exists_coord_mod_monic (fun i ↦ Lagrange.nodal (V i) id)
      (fun i ↦ Lagrange.nodal_monic (v := id)) p
  have hsum_mem : (∑ i, q i * inCoord i (Lagrange.nodal (V i) id)) ∈
      Ideal.span (Set.range fun i ↦ inCoord i (Lagrange.nodal (V i) id)) :=
    Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hr_van : r ∈ vanishingIdeal (prodBox V) := by
    rw [eq_sub_of_add_eq' hp_eq.symm]
    refine Ideal.sub_mem _ hp (Ideal.span_le.mpr ?_ hsum_mem)
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    exact fun x hx ↦ by rw [eval_inCoord, eval_nodal_id_eq_zero_iff]; exact hx i
  have hr0 : r = 0 := by
    by_cases hzero : ∃ i, (V i).card = 0
    · obtain ⟨i, hi⟩ := hzero
      exact (hr_deg i).resolve_right fun hlt ↦ by rw [Lagrange.natDegree_nodal, hi] at hlt; omega
    · push Not at hzero
      refine eq_zero_of_degreeOf_lt_card_of_mem_vanishingIdeal_prodBox (fun i ↦ ?_) hr_van
      rcases hr_deg i with rfl | hlt
      · simpa using Nat.pos_of_ne_zero (hzero i)
      · simpa using hlt
  rw [hp_eq, hr0, add_zero]; exact hsum_mem

end CoordReduction

end ProductBoxVanishingAndReduction

/-! ### Basis of the degree-$d$ ideal submodule generated by univariate polynomials -/

section IdealDegreeBasis

variable {n : ℕ} {K : Type*} [Field K]

/-- For $d \ge 1$, any family of monic degree-$d$ univariate polynomials $f_i(X_i)$ in distinct
variables is $K$-linearly independent in $K[X_0, \ldots, X_{n-1}]$. -/
theorem linearIndependent_inCoord_of_monic_natDegree_eq {d : ℕ} (hd : 1 ≤ d)
    {f : Fin n → Polynomial K} (hf_monic : ∀ i, (f i).Monic)
    (hf_deg : ∀ i, (f i).natDegree = d) :
    LinearIndependent K (fun i : Fin n ↦ inCoord i (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcoeff : (∑ i, c i • inCoord i (f i)).coeff (Finsupp.single j d) = 0 := by
    rw [hc]; rfl
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · rw [coeff_inCoord_single, ← hf_deg j, (hf_monic j).coeff_natDegree, mul_one] at hcoeff
    exact hcoeff
  · intro i _ hij
    rw [coeff_inCoord]
    split_ifs with hEq
    · exfalso
      have hval := DFunLike.congr_fun hEq j
      simp [hij] at hval; omega
    · simp
  · simp

private noncomputable def basisIdealDegAux {d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin n) K)} {f : Fin n → Polynomial K} {V : Fin n → Finset K}
    (hf_monic : ∀ i, (f i).Monic) (hf_deg : ∀ i, (f i).natDegree = d)
    (hV_card : ∀ i, (V i).card = d) (hf_mem : ∀ i, inCoord i (f i) ∈ I)
    (hI_van : ∀ p ∈ I, ∀ x ∈ prodBox V, MvPolynomial.eval x p = 0) :
    Module.Basis (Fin n) K (idealDegreeSubmodule I d) := by
  let v : Fin n → idealDegreeSubmodule I d := fun i ↦
    ⟨inCoord i (f i), mem_idealDegreeSubmodule_iff.mpr
      ⟨hf_mem i, by rw [totalDegree_inCoord, hf_deg i]⟩⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (idealDegreeSubmodule I d).subtype
      (linearIndependent_inCoord_of_monic_natDegree_eq hd hf_monic hf_deg)
  refine Module.Basis.mk hli ?_
  rintro ⟨p, hp⟩ -
  rcases mem_idealDegreeSubmodule_iff.mp hp with ⟨hpI, _⟩
  obtain ⟨q, r, hp_eq, _, hr_deg, hq_deg⟩ := exists_coord_mod_monic f hf_monic p
  have hq_const : ∀ i, q i = MvPolynomial.C (MvPolynomial.constantCoeff (q i)) := fun i ↦ by
    rcases hq_deg i with hq0 | hqd
    · simp [hq0]
    · rw [hf_deg i] at hqd; exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hrI : r ∈ I := by
    rw [eq_sub_of_add_eq' hp_eq.symm]
    exact Ideal.sub_mem I hpI (Ideal.sum_mem I fun i _ ↦ Ideal.mul_mem_left I _ (hf_mem i))
  have hr0 : r = 0 := by
    refine eq_zero_of_degreeOf_lt_card_of_eval_prodBox_eq_zero (V := V) (fun i ↦ ?_)
      (hI_van r hrI)
    rw [hV_card i]
    rcases hr_deg i with rfl | hlt
    · simp; omega
    · rwa [hf_deg i] at hlt
  have hp_sum : p = ∑ i, MvPolynomial.constantCoeff (q i) • inCoord i (f i) := by
    rw [hp_eq, hr0, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hq_const i]
    rw [MvPolynomial.smul_eq_C_mul]
  have hsub_eq : (⟨p, hp⟩ : idealDegreeSubmodule I d) =
      ∑ i, MvPolynomial.constantCoeff (q i) • v i := by ext1; simpa [v] using hp_sum
  rw [hsub_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma coe_basisIdealDegAux {d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin n) K)} {f : Fin n → Polynomial K} {V : Fin n → Finset K}
    (hf_monic : ∀ i, (f i).Monic) (hf_deg : ∀ i, (f i).natDegree = d)
    (hV_card : ∀ i, (V i).card = d) (hf_mem : ∀ i, inCoord i (f i) ∈ I)
    (hI_van : ∀ p ∈ I, ∀ x ∈ prodBox V, MvPolynomial.eval x p = 0) (i : Fin n) :
    ((basisIdealDegAux hd hf_monic hf_deg hV_card hf_mem hI_van i : idealDegreeSubmodule I d) :
      MvPolynomial (Fin n) K) = inCoord i (f i) := by
  simp [basisIdealDegAux]

/-- For monic polynomials $f_i \in K[X]$ of degree $d \ge 1$ without multiple roots over an
algebraically closed field $K$, the coordinate polynomials $f_1(X_1), \ldots, f_n(X_n)$ form a
$K$-basis of $I_d$ where $I = \langle f_1(X_1), \ldots, f_n(X_n) \rangle$. -/
noncomputable def basisIdealDegOfMonicNodup [IsAlgClosed K] {d : ℕ} (hd : 1 ≤ d)
    {f : Fin n → Polynomial K} (hf_monic : ∀ i, (f i).Monic)
    (hf_deg : ∀ i, (f i).natDegree = d) (hf_nodup : ∀ i, (f i).roots.Nodup) :
    Module.Basis (Fin n) K
      (idealDegreeSubmodule (Ideal.span (Set.range fun i ↦ inCoord i (f i))) d) := by
  classical
  refine basisIdealDegAux hd (V := fun i ↦ (f i).roots.toFinset) hf_monic hf_deg
    (fun i ↦ by
      rw [Multiset.toFinset_card_of_nodup (hf_nodup i), IsAlgClosed.card_roots_eq_natDegree,
        hf_deg i])
    (fun i ↦ Ideal.subset_span ⟨i, rfl⟩) ?_
  have hle : Ideal.span (Set.range fun i ↦ inCoord i (f i)) ≤
      vanishingIdeal (prodBox fun i ↦ (f i).roots.toFinset) := by
    rw [span_le_vanishingIdeal_iff]
    intro x hx; rw [mem_zeroSet_iff]; rintro _ ⟨i, rfl⟩
    rw [eval_inCoord]
    exact (Polynomial.mem_roots (hf_monic i).ne_zero).mp (Multiset.mem_toFinset.mp (hx i))
  exact fun p hp ↦ mem_vanishingIdeal_iff.mp (hle hp)

@[simp] theorem coe_basisIdealDegOfMonicNodup [IsAlgClosed K] {d : ℕ} (hd : 1 ≤ d)
    {f : Fin n → Polynomial K} (hf_monic : ∀ i, (f i).Monic)
    (hf_deg : ∀ i, (f i).natDegree = d) (hf_nodup : ∀ i, (f i).roots.Nodup) (i : Fin n) :
    ((basisIdealDegOfMonicNodup hd hf_monic hf_deg hf_nodup i :
        idealDegreeSubmodule (Ideal.span (Set.range fun j ↦ inCoord j (f j))) d) :
      MvPolynomial (Fin n) K) = inCoord i (f i) := by
  simp [basisIdealDegOfMonicNodup, basisIdealDegAux]

/-- Squarefree formulation of the $K$-basis $f_1(X_1), \ldots, f_n(X_n)$ of $I_d$ for monic
degree-$d$ squarefree univariate polynomials ($d \ge 1$) over an algebraically closed field. -/
noncomputable def basisIdealDegOfMonicSquarefree [IsAlgClosed K] {d : ℕ}
    (hd : 1 ≤ d) {f : Fin n → Polynomial K} (hf_monic : ∀ i, (f i).Monic)
    (hf_deg : ∀ i, (f i).natDegree = d) (hf_sq : ∀ i, Squarefree (f i)) :
    Module.Basis (Fin n) K
      (idealDegreeSubmodule (Ideal.span (Set.range fun i ↦ inCoord i (f i))) d) :=
  basisIdealDegOfMonicNodup hd hf_monic hf_deg fun i ↦
    (squarefree_iff_ne_zero_and_nodup_roots.mp (hf_sq i)).2

@[simp] theorem coe_basisIdealDegOfMonicSquarefree [IsAlgClosed K] {d : ℕ}
    (hd : 1 ≤ d) {f : Fin n → Polynomial K} (hf_monic : ∀ i, (f i).Monic)
    (hf_deg : ∀ i, (f i).natDegree = d) (hf_sq : ∀ i, Squarefree (f i)) (i : Fin n) :
    ((basisIdealDegOfMonicSquarefree hd hf_monic hf_deg hf_sq i :
        idealDegreeSubmodule (Ideal.span (Set.range fun j ↦ inCoord j (f j))) d) :
      MvPolynomial (Fin n) K) = inCoord i (f i) := by
  simp [basisIdealDegOfMonicSquarefree]

theorem finrank_idealDegreeSubmodule_of_monic_squarefree [IsAlgClosed K] {d : ℕ} (hd : 1 ≤ d)
    {f : Fin n → Polynomial K} (hf_monic : ∀ i, (f i).Monic)
    (hf_deg : ∀ i, (f i).natDegree = d) (hf_sq : ∀ i, Squarefree (f i)) :
    Module.finrank K
      (idealDegreeSubmodule (Ideal.span (Set.range fun i ↦ inCoord i (f i))) d) = n := by
  rw [Module.finrank_eq_card_basis
    (basisIdealDegOfMonicSquarefree hd hf_monic hf_deg hf_sq), Fintype.card_fin]

/-- For monic squarefree polynomials $f_i \in K[X]$ over an algebraically closed field $K$, the
vanishing ideal of the product of their root finsets equals $\langle f_1(X_1), \ldots,
f_n(X_n) \rangle$. -/
theorem vanishingIdeal_prodBox_roots_eq_span [IsAlgClosed K] [DecidableEq K]
    {f : Fin n → Polynomial K} (hf_monic : ∀ i, (f i).Monic) (hf_sq : ∀ i, Squarefree (f i)) :
    vanishingIdeal (prodBox fun i ↦ (f i).roots.toFinset) =
      Ideal.span (Set.range fun i ↦ inCoord i (f i)) := by
  rw [vanishingIdeal_prodBox_eq_span]
  congr 1; ext p; simp only [Set.mem_range]
  exact exists_congr fun i ↦ by
    rw [nodal_roots_toFinset_of_monic_squarefree (hf_monic i) (hf_sq i)]

/-- For a product box $\prod_{i=1}^n V_i$ with $|V_i| = d \ge 1$ over any field $K$, the nodal
polynomials $\prod_{a \in V_i} (X_i - a)$ form a $K$-basis of $I(\prod_{i=1}^n V_i)_d$. -/
noncomputable def basisVanishingIdealDegProdBox {d : ℕ} (hd : 1 ≤ d)
    {V : Fin n → Finset K} (hcard : ∀ i, (V i).card = d) :
    Module.Basis (Fin n) K (vanishingIdealDeg (prodBox V) d) :=
  basisIdealDegAux hd (f := fun i ↦ Lagrange.nodal (V i) id) (V := V)
    (fun _ ↦ Lagrange.nodal_monic (v := id))
    (fun i ↦ (Lagrange.natDegree_nodal (s := V i) (v := id)).trans (hcard i)) hcard
    (fun i ↦ mem_vanishingIdeal_iff.mpr fun x hx ↦ by
      rw [eval_inCoord, eval_nodal_id_eq_zero_iff]; exact hx i)
    (fun _ hp ↦ mem_vanishingIdeal_iff.mp hp)

@[simp] theorem coe_basisVanishingIdealDegProdBox {d : ℕ} (hd : 1 ≤ d)
    {V : Fin n → Finset K} (hcard : ∀ i, (V i).card = d) (i : Fin n) :
    ((basisVanishingIdealDegProdBox hd hcard i : vanishingIdealDeg (prodBox V) d) :
      MvPolynomial (Fin n) K) = inCoord i (Lagrange.nodal (V i) id) := by
  exact coe_basisIdealDegAux hd (fun _ ↦ Lagrange.nodal_monic (v := id))
    (fun j ↦ (Lagrange.natDegree_nodal (s := V j) (v := id)).trans (hcard j)) hcard
    (fun j ↦ mem_vanishingIdeal_iff.mpr fun x hx ↦ by
      rw [eval_inCoord, eval_nodal_id_eq_zero_iff]; exact hx j)
    (fun _ hp ↦ mem_vanishingIdeal_iff.mp hp) i

theorem finrank_vanishingIdealDeg_prodBox {d : ℕ} (hd : 1 ≤ d)
    {V : Fin n → Finset K} (hcard : ∀ i, (V i).card = d) :
    Module.finrank K (vanishingIdealDeg (prodBox V) d) = n := by
  rw [Module.finrank_eq_card_basis (basisVanishingIdealDegProdBox hd hcard), Fintype.card_fin]

/-- Counterexample at $d = 0, n = 2$: the unique monic degree-$0$ squarefree polynomials
$f_0 = 1, f_1 = 1$ in $K[X_0, X_1]$ satisfy all hypotheses except $1 \le d$, yet $(f_0(X_0),
f_1(X_1)) = (1, 1)$ is linearly dependent over $K$. -/
theorem not_linearIndependent_inCoord_monic_deg_zero :
    ∃ f : Fin 2 → Polynomial K,
      (∀ i, (f i).Monic) ∧
      (∀ i, (f i).natDegree = 0) ∧
      (∀ i, Squarefree (f i)) ∧
      (∀ i, (f i).roots.Nodup) ∧
      ¬ LinearIndependent K (fun i : Fin 2 ↦ inCoord i (f i)) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ Polynomial.monic_one, fun _ ↦ Polynomial.natDegree_one,
    fun _ ↦ squarefree_one, fun _ ↦ by simp, fun hli ↦ ?_⟩
  have heq : inCoord (0 : Fin 2) (1 : Polynomial K) = inCoord (1 : Fin 2) (1 : Polynomial K) := by
    simp
  exact absurd (hli.injective heq) (by decide)

end IdealDegreeBasis

/-! ### Linear pullback isomorphisms on vanishing ideals and bounded-degree pieces -/

section VanishingIdealPullback

variable {n : ℕ} {K : Type*} [Field K]

theorem mem_vanishingIdeal_of_pullbackGL {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W)
    {f : MvPolynomial (Fin n) K} (hf : f ∈ vanishingIdeal V) :
    pullbackGL g f ∈ vanishingIdeal W := by
  rw [mem_vanishingIdeal_iff] at hf ⊢
  exact fun x hx ↦ eval_pullbackGL g f x ▸ hf (g.1 *ᵥ x) (hVW ▸ ⟨x, hx, rfl⟩)

theorem mem_vanishingIdeal_inv_of_pullbackGL {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W)
    {f : MvPolynomial (Fin n) K} (hf : f ∈ vanishingIdeal W) :
    pullbackGL g⁻¹ f ∈ vanishingIdeal V := by
  rw [mem_vanishingIdeal_iff] at hf ⊢; subst hVW
  rintro _ ⟨x, hx, rfl⟩; rw [eval_pullbackGL, mulVec_inv_mulVec]; exact hf x hx

/-- When $V = g(W)$ for $g \in \mathrm{GL}_n(K)$, the pullback $f \mapsto f \circ g$ restricts to a
$K$-linear isomorphism $I(V) \simeq_K I(W)$. -/
noncomputable def pullbackGLVanishingIdealEquiv {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W) :
    vanishingIdeal V ≃ₗ[K] vanishingIdeal W where
  toFun f := ⟨pullbackGL g f.1, mem_vanishingIdeal_of_pullbackGL g hVW f.2⟩
  map_add' f₁ f₂ := by ext1; exact map_add (pullbackGL g) f₁.1 f₂.1
  map_smul' c f := by ext1; exact map_smul (pullbackGL g) c f.1
  invFun f := ⟨pullbackGL g⁻¹ f.1, mem_vanishingIdeal_inv_of_pullbackGL g hVW f.2⟩
  left_inv f := by ext1; exact pullbackGL_inv_apply g f.1
  right_inv f := by ext1; exact pullbackGL_apply_inv g f.1

@[simp] theorem coe_pullbackGLVanishingIdealEquiv_apply {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W)
    (f : vanishingIdeal V) :
    (pullbackGLVanishingIdealEquiv g hVW f : MvPolynomial (Fin n) K) = pullbackGL g f.1 := by rfl

@[simp] theorem coe_pullbackGLVanishingIdealEquiv_symm_apply {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W)
    (f : vanishingIdeal W) :
    ((pullbackGLVanishingIdealEquiv g hVW).symm f : MvPolynomial (Fin n) K) =
      pullbackGL g⁻¹ f.1 := by rfl

/-- When $V = g(W)$ for $g \in \mathrm{GL}_n(K)$, the pullback $f \mapsto f \circ g$ maps
$I(V)_i$ onto $I(W)_i$ for every degree bound $i \ge 0$. -/
theorem map_pullbackGL_vanishingIdealDeg {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W) (i : ℕ) :
    (vanishingIdealDeg V i).map (pullbackGL g).toLinearMap = vanishingIdealDeg W i := by
  ext f; simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩; rw [mem_vanishingIdealDeg_iff] at hh ⊢
    exact ⟨mem_vanishingIdeal_iff.mp
      (mem_vanishingIdeal_of_pullbackGL g hVW (mem_vanishingIdeal_iff.mpr hh.1)),
      (totalDegree_pullbackGL g h).trans_le hh.2⟩
  · intro hf; refine ⟨pullbackGL g⁻¹ f, ?_, pullbackGL_apply_inv g f⟩
    rw [mem_vanishingIdealDeg_iff] at hf ⊢
    exact ⟨mem_vanishingIdeal_iff.mp
      (mem_vanishingIdeal_inv_of_pullbackGL g hVW (mem_vanishingIdeal_iff.mpr hf.1)),
      (totalDegree_pullbackGL g⁻¹ f).trans_le hf.2⟩

/-- When $V = g(W)$ for $g \in \mathrm{GL}_n(K)$, the pullback $f \mapsto f \circ g$ restricts to a
$K$-linear isomorphism $I(V)_i \simeq_K I(W)_i$ for every $i \ge 0$. -/
noncomputable def pullbackGLVanishingIdealDegEquiv {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W) (i : ℕ) :
    vanishingIdealDeg V i ≃ₗ[K] vanishingIdealDeg W i where
  toFun f := ⟨pullbackGL g f.1,
    map_pullbackGL_vanishingIdealDeg g hVW i ▸ Submodule.mem_map_of_mem f.2⟩
  map_add' f₁ f₂ := by ext1; exact map_add (pullbackGL g) f₁.1 f₂.1
  map_smul' c f := by ext1; exact map_smul (pullbackGL g) c f.1
  invFun f := ⟨pullbackGL g⁻¹ f.1, by
    have hWV : W = (fun x ↦ g⁻¹.1 *ᵥ x) '' V := by rw [hVW]; ext x; simp
    exact map_pullbackGL_vanishingIdealDeg g⁻¹ hWV i ▸ Submodule.mem_map_of_mem f.2⟩
  left_inv f := by ext1; exact pullbackGL_inv_apply g f.1
  right_inv f := by ext1; exact pullbackGL_apply_inv g f.1

@[simp] theorem coe_pullbackGLVanishingIdealDegEquiv_apply {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W) (i : ℕ)
    (f : vanishingIdealDeg V i) :
    (pullbackGLVanishingIdealDegEquiv g hVW i f : MvPolynomial (Fin n) K) =
      pullbackGL g f.1 := by rfl

@[simp] theorem coe_pullbackGLVanishingIdealDegEquiv_symm_apply {V W : Set (Fin n → K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hVW : V = (fun x ↦ g.1 *ᵥ x) '' W) (i : ℕ)
    (f : vanishingIdealDeg W i) :
    ((pullbackGLVanishingIdealDegEquiv g hVW i).symm f : MvPolynomial (Fin n) K) =
      pullbackGL g⁻¹ f.1 := by rfl

end VanishingIdealPullback

/-! ### Mixed-monomial rigidity of univariate pullbacks along linear forms -/

section MixedMonomialRigidity

variable {n : ℕ} {K : Type*} [Field K]

private lemma cast_ne_zero_iff_not_ringChar_dvd (L : Type*) [Field L] (d : ℕ) :
    (d : L) ≠ 0 ↔ ¬ ringChar L ∣ d := by
  rw [not_iff_not, CharP.cast_eq_zero_iff L (ringChar L) d]

private lemma coeff_mixed_pow_two_vars {d : ℕ} (hd : 2 ≤ d) (a₀ a₁ : K) :
    ((MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C a₁ * MvPolynomial.X (1 : Fin 2)) ^ d).coeff
      (Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single (1 : Fin 2) 1) =
    (d : K) * a₀ ^ (d - 1) * a₁ := by
  have hCX (r : K) (i : Fin 2) :
      MvPolynomial.C r * MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) r := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  have hMC (u : Fin 2 →₀ ℕ) (r q : K) :
      MvPolynomial.monomial u r * MvPolynomial.C q = MvPolynomial.monomial u (r * q) := by
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_comm]
  have hnat (m : ℕ) : (m : MvPolynomial (Fin 2) K) = MvPolynomial.C (m : K) := by simp
  rw [hCX a₀ 0, hCX a₁ 1, add_pow]
  simp_rw [MvPolynomial.monomial_pow, Finsupp.smul_single', mul_one,
    MvPolynomial.monomial_mul_monomial, hnat, hMC]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (d - 1)]
  · have hsub : d - (d - 1) = 1 := by omega
    have hchoose : d.choose (d - 1) = d := by
      have h1 : d - 1 ≤ d := by omega
      rw [← Nat.choose_symm h1, hsub, Nat.choose_one_right]
    rw [hsub]
    split_ifs with heq
    · rw [hchoose]; simp [pow_one, mul_comm, mul_left_comm]
    · exact absurd rfl heq
  · intro k _ hne
    split_ifs with hEq
    · exfalso
      have h0 := DFunLike.congr_fun hEq 0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
      exact hne h0
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma coeff_aeval_monic_mixed_two_vars {d : ℕ} (hd : 2 ≤ d)
    {g : Polynomial K} (hg_monic : g.Monic) (hg_deg : g.natDegree = d) (a₀ a₁ : K) :
    (Polynomial.aeval
      (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C a₁ * MvPolynomial.X (1 : Fin 2)) g).coeff
      (Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single (1 : Fin 2) 1) =
    (d : K) * a₀ ^ (d - 1) * a₁ := by
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 (d - 1) + Finsupp.single 1 1
  let u : MvPolynomial (Fin 2) K :=
    MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1
  let r : Polynomial K := g - Polynomial.X ^ d
  have hg_split : g = Polynomial.X ^ d + r := by simp [r]
  have hr_natDeg : r.natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    have hkd : d ≤ k := by omega
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hkd with rfl | hgt
    · simp [← hg_deg, hg_monic.coeff_natDegree]
    · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hgt)]
  have hu_le : u.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      (by rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans
            (Finsupp.sum_single_index (a := _) (b := 1) rfl).le)
      (by rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans
            (Finsupp.sum_single_index (a := _) (b := 1) rfl).le))
  have hr_tot : (Polynomial.aeval u r).totalDegree < d := by
    conv_lhs => rw [r.as_sum_range_C_mul_X_pow, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by omega : 0 < d)]
    intro k hk; rw [Finset.mem_range] at hk
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    have hmul : (MvPolynomial.C (r.coeff k) * u ^ k).totalDegree ≤ k := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left k hu_le)
    omega
  have hr_coeff : (Polynomial.aeval u r).coeff s = 0 := by
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    have hs_sum : ∑ x ∈ s.support, s x = d := by
      change s.sum (fun _ e ↦ e) = d; simp only [s]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; omega
    rw [hs_sum]; exact hr_tot
  have haeval : Polynomial.aeval u g = u ^ d + Polynomial.aeval u r := by
    rw [hg_split, map_add, map_pow, Polynomial.aeval_X]
  have hadd : (Polynomial.aeval u g).coeff s =
      (u ^ d).coeff s + (Polynomial.aeval u r).coeff s := by rw [haeval]; rfl
  rw [hadd, hr_coeff, add_zero]
  exact coeff_mixed_pow_two_vars hd a₀ a₁

/-- **Pairwise mixed-monomial vanishing**: if $g \in K[X]$ is monic of degree $d \ge 2$ with
$\mathrm{char}(K) \nmid d$, and $g(\sum_k a_k X_k) = \sum_k \beta_k f_k(X_k)$, then for every pair
of distinct indices $i \ne j$ one has $a_i = 0$ or $a_j = 0$. -/
theorem mul_eq_zero_of_aeval_linear_eq_sum_inCoord {d : ℕ} (hd : 2 ≤ d)
    (hchar : ¬ ringChar K ∣ d) {g : Polynomial K} (hg_monic : g.Monic)
    (hg_deg : g.natDegree = d) (a β : Fin n → K) (f : Fin n → Polynomial K)
    (h : Polynomial.aeval (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) g =
      ∑ k : Fin n, MvPolynomial.C (β k) * inCoord k (f k))
    {i j : Fin n} (hij : i ≠ j) :
    a i = 0 ∨ a j = 0 := by
  classical
  let π : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval fun k : Fin n ↦
      if k = i then MvPolynomial.X 0 else if k = j then MvPolynomial.X 1 else 0
  have hπ_lin : π (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) =
      MvPolynomial.C (a i) * MvPolynomial.X 0 + MvPolynomial.C (a j) * MvPolynomial.X 1 := by
    let term : Fin n → MvPolynomial (Fin 2) K := fun k ↦
      MvPolynomial.C (a k) *
        (if k = i then MvPolynomial.X 0 else if k = j then MvPolynomial.X 1 else 0)
    have hmap : π (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) = ∑ k, term k := by
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [π, term]
    rw [hmap, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, term x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hxj, hx'⟩
        simp [term, (Finset.mem_erase.mp hx').1, hxj]
    rw [hrest, add_zero]; simp [term, hij.symm]
  have hπ_lhs : π (Polynomial.aeval (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) g) =
      Polynomial.aeval
        (MvPolynomial.C (a i) * MvPolynomial.X 0 + MvPolynomial.C (a j) * MvPolynomial.X 1) g := by
    rw [← Polynomial.aeval_algHom_apply π, hπ_lin]
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 (d - 1) + Finsupp.single 1 1
  have hs0 : s 0 = d - 1 := by simp [s, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hs1 : s 1 = 1 := by simp [s, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hs_ne0 : s ≠ 0 := fun hs_zero ↦ by
    have := DFunLike.congr_fun hs_zero 1; simp [hs1] at this
  have hπ_rhs_coeff :
      (π (∑ k : Fin n, MvPolynomial.C (β k) * inCoord k (f k))).coeff s = 0 := by
    rw [map_sum, MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcomp : π (inCoord k (f k)) =
        Polynomial.aeval (if k = i then MvPolynomial.X 0
          else if k = j then MvPolynomial.X 1 else 0) (f k) := by
      rw [inCoord_def, ← Polynomial.aeval_algHom_apply π]; simp [π]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, hcomp]
    rcases eq_or_ne k i with rfl | hki
    · simp only [↓reduceIte]; change β k * (inCoord (0 : Fin 2) (f k)).coeff s = 0
      rw [coeff_inCoord]; split_ifs with hEq
      · exfalso; have hval := DFunLike.congr_fun hEq 1; simp [hs1] at hval
      · simp
    · rcases eq_or_ne k j with rfl | hkj
      · simp only [hki, ↓reduceIte]; change β k * (inCoord (1 : Fin 2) (f k)).coeff s = 0
        rw [coeff_inCoord]; split_ifs with hEq
        · exfalso; have hval := DFunLike.congr_fun hEq 0; simp [hs0] at hval; omega
        · simp
      · simp only [hki, hkj, ↓reduceIte]
        have haeval0 : Polynomial.aeval (0 : MvPolynomial (Fin 2) K) (f k) =
            MvPolynomial.C ((f k).coeff 0) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, MvPolynomial.algebraMap_eq]
        rw [haeval0, MvPolynomial.coeff_C]; split_ifs with h0s
        · exact absurd h0s.symm hs_ne0
        · simp
  have hcoeff_eq := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff s) (congrArg π h)
  rw [hπ_lhs, hπ_rhs_coeff, coeff_aeval_monic_mixed_two_vars hd hg_monic hg_deg] at hcoeff_eq
  have hd_ne : (d : K) ≠ 0 := (cast_ne_zero_iff_not_ringChar_dvd K d).mpr hchar
  have hprod : a i ^ (d - 1) * a j = 0 := by
    rw [mul_assoc] at hcoeff_eq; exact (mul_eq_zero.mp hcoeff_eq).resolve_left hd_ne
  exact (mul_eq_zero.mp hprod).imp eq_zero_of_pow_eq_zero id

/-- **Single-variable rigidity of linear pullbacks**: for $n \ge 1$ and $d \ge 2$ with
$\mathrm{char}(K) \nmid d$, if $g \in K[X]$ is monic of degree $d$ and
$g(\sum_{k=1}^n a_k X_k) = \sum_{k=1}^n \beta_k f_k(X_k)$, then there exists a coordinate index $i$
such that $a_j = 0$ for all $j \ne i$ and $\sum_{k=1}^n a_k X_k = a_i X_i$. -/
theorem eq_term_of_aeval_linear_eq_sum_inCoord {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hchar : ¬ ringChar K ∣ d) {g : Polynomial K} (hg_monic : g.Monic)
    (hg_deg : g.natDegree = d) (a β : Fin n → K) (f : Fin n → Polynomial K)
    (h : Polynomial.aeval (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) g =
      ∑ k : Fin n, MvPolynomial.C (β k) * inCoord k (f k)) :
    ∃ i : Fin n, (∀ j : Fin n, j ≠ i → a j = 0) ∧
      (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) =
        MvPolynomial.C (a i) * MvPolynomial.X i := by
  by_cases hne : ∃ i : Fin n, a i ≠ 0
  · obtain ⟨i, hi⟩ := hne
    have hall : ∀ j : Fin n, j ≠ i → a j = 0 := fun j hji ↦
      (mul_eq_zero_of_aeval_linear_eq_sum_inCoord hd hchar hg_monic hg_deg a β f h
        hji.symm).resolve_left hi
    exact ⟨i, hall, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hall j hji]) (by simp)⟩
  · push Not at hne; exact ⟨⟨0, hn⟩, fun j _ ↦ hne j, by simp [hne]⟩

/-- Under $n \ge 1$, $d \ge 2$, and $\mathrm{char}(K) \nmid d$, if $g \circ \ell = \sum_k \beta_k
f_k(X_k)$ for monic $g$ of degree $d$ and $\ell = \sum_k a_k X_k$, then $\ell = a_i X_i$ for some
coordinate index $i$. -/
theorem exists_eq_C_mul_X_of_aeval_linear_eq_sum_inCoord {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hchar : ¬ ringChar K ∣ d) {g : Polynomial K} (hg_monic : g.Monic)
    (hg_deg : g.natDegree = d) (a β : Fin n → K) (f : Fin n → Polynomial K)
    (h : Polynomial.aeval (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) g =
      ∑ k : Fin n, MvPolynomial.C (β k) * inCoord k (f k)) :
    ∃ i : Fin n, (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) =
      MvPolynomial.C (a i) * MvPolynomial.X i :=
  let ⟨i, _, hlin⟩ := eq_term_of_aeval_linear_eq_sum_inCoord hn hd hchar hg_monic hg_deg a β f h
  ⟨i, hlin⟩

/-- Variant of single-variable rigidity accepting $(d : K) \ne 0$ directly. -/
theorem eq_term_of_aeval_linear_eq_sum_inCoord_of_cast_ne_zero {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd0 : (d : K) ≠ 0) {g : Polynomial K} (hg_monic : g.Monic)
    (hg_deg : g.natDegree = d) (a β : Fin n → K) (f : Fin n → Polynomial K)
    (h : Polynomial.aeval (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) g =
      ∑ k : Fin n, MvPolynomial.C (β k) * inCoord k (f k)) :
    ∃ i : Fin n, (∀ j : Fin n, j ≠ i → a j = 0) ∧
      (∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k) =
        MvPolynomial.C (a i) * MvPolynomial.X i :=
  eq_term_of_aeval_linear_eq_sum_inCoord hn hd
    ((cast_ne_zero_iff_not_ringChar_dvd K d).mp hd0) hg_monic hg_deg a β f h

private lemma not_exists_eq_single_coord_ones :
    ¬ ∃ i : Fin 2, (∑ k : Fin 2, MvPolynomial.C ((1 : K)) * MvPolynomial.X k) =
      MvPolynomial.C (1 : K) * MvPolynomial.X i := by
  rintro ⟨i, hi⟩; fin_cases i
  · have heval := congrArg (MvPolynomial.eval ![0, 1]) hi; simp [Fin.sum_univ_two] at heval
  · have heval := congrArg (MvPolynomial.eval ![1, 0]) hi; simp [Fin.sum_univ_two] at heval

/-- **Genuine counterexample at $d = 1, n = 2$**: over every field $K$, $g(X) = X$ is monic of
degree $d = 1$ with $\mathrm{char}(K) \nmid 1$, and for $\ell = X_0 + X_1$ one has
$g \circ \ell = X_0 + X_1$, yet $\ell$ is not of the form $a_i X_i$. -/
theorem lemma_mixed_counterexample_deg_one :
    ∃ (g : Polynomial K) (a β : Fin 2 → K) (f : Fin 2 → Polynomial K),
      g.Monic ∧ g.natDegree = 1 ∧ ¬ ringChar K ∣ 1 ∧
      Polynomial.aeval (∑ k : Fin 2, MvPolynomial.C (a k) * MvPolynomial.X k) g =
        ∑ k : Fin 2, MvPolynomial.C (β k) * inCoord k (f k) ∧
      ¬ ∃ i : Fin 2, (∑ k : Fin 2, MvPolynomial.C (a k) * MvPolynomial.X k) =
        MvPolynomial.C (a i) * MvPolynomial.X i :=
  ⟨Polynomial.X, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Polynomial.X,
    Polynomial.monic_X, Polynomial.natDegree_X,
    (cast_ne_zero_iff_not_ringChar_dvd K 1).mp (by simp),
    by simp [Fin.sum_univ_two], not_exists_eq_single_coord_ones⟩

/-- **Characteristic-divisibility sharpness counterexample at $d = 2$**: over any field $K$ of
characteristic $2$, $g(X) = X^2$ is monic of degree $d = 2 \ge 2$ and for $\ell = X_0 + X_1$ one
has $g \circ \ell = (X_0 + X_1)^2 = X_0^2 + X_1^2$, yet $\ell$ is not of the form $a_i X_i$. -/
theorem lemma_mixed_counterexample_char_dvd [CharP K 2] :
    ∃ (g : Polynomial K) (a β : Fin 2 → K) (f : Fin 2 → Polynomial K),
      g.Monic ∧ g.natDegree = 2 ∧ ringChar K ∣ 2 ∧
      Polynomial.aeval (∑ k : Fin 2, MvPolynomial.C (a k) * MvPolynomial.X k) g =
        ∑ k : Fin 2, MvPolynomial.C (β k) * inCoord k (f k) ∧
      ¬ ∃ i : Fin 2, (∑ k : Fin 2, MvPolynomial.C (a k) * MvPolynomial.X k) =
        MvPolynomial.C (a i) * MvPolynomial.X i := by
  refine ⟨Polynomial.X ^ 2, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Polynomial.X ^ 2,
    Polynomial.monic_X_pow 2, Polynomial.natDegree_X_pow 2, by rw [ringChar.eq K 2], ?_,
    not_exists_eq_single_coord_ones⟩
  simp only [Fin.sum_univ_two, map_one, one_mul, map_pow, Polynomial.aeval_X, inCoord_X]
  have htwo : (2 : MvPolynomial (Fin 2) K) = 0 := by
    have h2K : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    rw [← map_ofNat MvPolynomial.C 2, h2K, map_zero]
  rw [add_sq', htwo, zero_mul, zero_mul, add_zero]

/-- Concrete witness over $\mathbb{F}_2$ (`ZMod 2`) showing that single-variable rigidity fails at
$d = 2$ when $\mathrm{char}(K) \mid d$. -/
theorem lemma_mixed_counterexample_zmod_two :
    ∃ (g : Polynomial (ZMod 2)) (a β : Fin 2 → ZMod 2) (f : Fin 2 → Polynomial (ZMod 2)),
      g.Monic ∧ g.natDegree = 2 ∧ ringChar (ZMod 2) ∣ 2 ∧
      Polynomial.aeval (∑ k : Fin 2, MvPolynomial.C (a k) * MvPolynomial.X k) g =
        ∑ k : Fin 2, MvPolynomial.C (β k) * inCoord k (f k) ∧
      ¬ ∃ i : Fin 2, (∑ k : Fin 2, MvPolynomial.C (a k) * MvPolynomial.X k) =
        MvPolynomial.C (a i) * MvPolynomial.X i := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact lemma_mixed_counterexample_char_dvd (K := ZMod 2)

end MixedMonomialRigidity

end Papers.arxiv_2201_00653

end
