module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho V. N. Phuong, Quang Hoa Tran, "A new
   proof of Stanley's theorem on the strong Lefschetz property", arXiv:2211.13548,
   https://arxiv.org/abs/2211.13548. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedAlgebra.StrongLefschetz
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Data.Finsupp.Fintype
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.Lattice.Nat

/-!
# Graded Monomial Complete Intersections, Box Bases, and Strong Lefschetz Definitions

This module develops the graded algebra, Hilbert-function, and monomial-basis foundations under
standard Lean axioms for the elementary linear-algebraic proof of Stanley's theorem on the strong
Lefschetz property of Artinian monomial complete intersections due to Ho V. N. Phuong and
Quang Hoa Tran (`arXiv:2211.13548`).

## Main declarations

- `Papers.arxiv_2211_13548.IsStrongLefschetzElem`,
  `Papers.arxiv_2211_13548.HasStrongLefschetzProperty`: the strong Lefschetz element and strong
  Lefschetz property predicates for `ℕ`-graded algebras over a field `k`, together with symmetry
  criteria (`isStrongLefschetzElement_of_symm_maximalRank`,
  `isStrongLefschetzElement_of_symm_bijective`) and bridges to
  `GradedAlgebra.IsStrongLefschetzElement` and `GradedAlgebra.HasStrongLefschetzNarrow`.
- `Papers.arxiv_2211_13548.hilbertFunction`, `Papers.arxiv_2211_13548.IsSocleDegree`,
  `Papers.arxiv_2211_13548.socleDegree`, `Papers.arxiv_2211_13548.hVector`,
  `Papers.arxiv_2211_13548.IsUnimodalFinSeq`, `Papers.arxiv_2211_13548.IsSymmetricFinSeq`:
  Hilbert functions, socle degrees, `h`-vectors, unimodality, and symmetry.
- `Papers.arxiv_2211_13548.monomialCIIdeal`, `Papers.arxiv_2211_13548.MonomialCIQuotient`,
  `Papers.arxiv_2211_13548.monomialCIGrading`,
  `Papers.arxiv_2211_13548.monomialCILefschetzElem`: monomial complete intersection ideals
  `(x_1^{d_1}, ..., x_n^{d_n})`, their standard graded Artinian quotient algebras, and the linear
  form `x_1 + ... + x_n`.
- `Papers.arxiv_2211_13548.MonomialBox`, `Papers.arxiv_2211_13548.monomialCIBasis`,
  `Papers.arxiv_2211_13548.monomialCIGradeBasis`: the monomial-box `k`-basis of a monomial
  complete intersection quotient and its homogeneous components, yielding finite-dimensionality,
  Artinianity, socle degree `(∑ i, d i) - n` (`sum_ge_n_of_one_le`, `sum_sub_one_eq_sum_sub_n`),
  Hilbert-function symmetry, and the top-degree socle decomposition
  (`eq_smul_topMonomial_add_mem_of_isHomogeneous_top`).
- `Papers.arxiv_2211_13548.quadraticIdeal`, `Papers.arxiv_2211_13548.QuadraticCIQuotient`,
  `Papers.arxiv_2211_13548.quadraticGrading`,
  `Papers.arxiv_2211_13548.quadraticLefschetzElem`: specializations to Artinian quadratic
  monomial complete intersections `k[x_1, ..., x_n] / (x_1^2, ..., x_n^2)`.

## Source correspondence

- Section 1 (`main.tex`, lines 84–87): `IsStrongLefschetzElem`, `HasStrongLefschetzProperty`,
  `isStrongLefschetzElem_iff_injective_or_surjective`.
- Section 2, Definition 2.1 (`main.tex`, lines 107–115): `hilbertFunction`, `IsSocleDegree`,
  `socleDegree`, `hVector`, `IsUnimodalFinSeq`, `IsSymmetricFinSeq`.
- Section 2, Lemma 2.2 and Proposition 2.3 (`main.tex`, lines 118–158): `quadraticIdeal`,
  `QuadraticCIQuotient`, `monomialCIBasis`, `monomialCIGradeBasis`,
  `isStrongLefschetzElement_of_symm_maximalRank`.
- Section 3 (`main.tex`, lines 237–260): `monomialCIIdeal`, `MonomialCIQuotient`,
  `isSocleDegree_monomialCI`, `mk_prod_X_pow_sub_one_ne_zero`,
  `eq_smul_topMonomial_add_mem_of_isHomogeneous_top`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_13548

/-! ### Strong Lefschetz property and symmetric middle-map reductions -/

section StrongLefschetz

/-- An element `ℓ` of an `ℕ`-graded algebra `(A, 𝒜)` over a field `k` is a *strong Lefschetz
element* if `ℓ ∈ 𝒜 1` and left multiplication by `ℓ ^ s : 𝒜 i →ₗ[k] 𝒜 (i + s)` has maximal rank
for all `i, s : ℕ`. -/
def IsStrongLefschetzElem (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜] (ℓ : A) : Prop :=
  ∃ hℓ : ℓ ∈ 𝒜 1, ∀ i s : ℕ, (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i s).HasMaximalRank

/-- Definitional formula for `IsStrongLefschetzElem`. -/
theorem isStrongLefschetzElem_def (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜] (ℓ : A) :
    IsStrongLefschetzElem k 𝒜 ℓ ↔
      ∃ hℓ : ℓ ∈ 𝒜 1, ∀ i s : ℕ, (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i s).HasMaximalRank :=
  Iff.rfl

/-- Over finite-dimensional graded pieces, `ℓ` is a strong Lefschetz element if and only if `ℓ` has
degree `1` and multiplication by `ℓ ^ s` on `𝒜 i` is injective or surjective for every `i` and
`s`. -/
@[simp, grind =]
theorem isStrongLefschetzElem_iff_injective_or_surjective (k : Type*) {A : Type*} [Field k]
    [Ring A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜]
    [∀ i, Module.Finite k (𝒜 i)] (ℓ : A) :
    IsStrongLefschetzElem k 𝒜 ℓ ↔
      ∃ hℓ : ℓ ∈ 𝒜 1, ∀ i s : ℕ,
        Function.Injective (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i s) ∨
          Function.Surjective (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i s) := by
  simp [IsStrongLefschetzElem]

/-- An `ℕ`-graded `k`-algebra `(A, 𝒜)` has the *strong Lefschetz property* if it admits a strong
Lefschetz element `ℓ ∈ 𝒜 1`. -/
def HasStrongLefschetzProperty (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜] : Prop :=
  ∃ ℓ : A, IsStrongLefschetzElem k 𝒜 ℓ

/-- Definitional formula for `HasStrongLefschetzProperty`. -/
theorem hasStrongLefschetzProperty_def (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜] :
    HasStrongLefschetzProperty k 𝒜 ↔ ∃ ℓ : A, IsStrongLefschetzElem k 𝒜 ℓ :=
  Iff.rfl

/-- Any strong Lefschetz element witnesses `HasStrongLefschetzProperty`. -/
theorem IsStrongLefschetzElem.hasStrongLefschetzProperty {k A : Type*} [Field k] [Ring A]
    [Algebra k A] {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜] {ℓ : A}
    (h : IsStrongLefschetzElem k 𝒜 ℓ) : HasStrongLefschetzProperty k 𝒜 :=
  ⟨ℓ, h⟩

/-- Every narrow strong Lefschetz element of top degree `m` is a strong Lefschetz element. -/
theorem isStrongLefschetzElem_of_isStrongLefschetzElement {k A : Type*} [Field k] [Ring A]
    [Algebra k A] {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {m : ℕ} {ℓ : A}
    (h : GradedAlgebra.IsStrongLefschetzElement k 𝒜 m ℓ) :
    IsStrongLefschetzElem k 𝒜 ℓ :=
  ⟨h.mem_one, h.maximal_rank⟩

/-- The narrow strong Lefschetz property of top degree `m` implies `HasStrongLefschetzProperty`. -/
theorem hasStrongLefschetzProperty_of_hasStrongLefschetzNarrow {k A : Type*} [Field k] [Ring A]
    [Algebra k A] {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {m : ℕ}
    (h : GradedAlgebra.HasStrongLefschetzNarrow k 𝒜 m) :
    HasStrongLefschetzProperty k 𝒜 := by
  obtain ⟨ℓ, hℓ⟩ := h
  exact (isStrongLefschetzElem_of_isStrongLefschetzElement hℓ).hasStrongLefschetzProperty

/-- On a subsingleton algebra, every element of `𝒜 1` is a strong Lefschetz element. -/
theorem isStrongLefschetzElem_of_subsingleton (k : Type*) {A : Type*} [Field k] [Ring A]
    [Algebra k A] [Subsingleton A] (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜]
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) : IsStrongLefschetzElem k 𝒜 ℓ := by
  have hfin : ∀ j : ℕ, Module.Finite k (𝒜 j) := fun j ↦
    Module.Finite.of_fg_top (by
      rw [Submodule.eq_bot_of_subsingleton (p := (⊤ : Submodule k (𝒜 j)))]
      exact Submodule.fg_bot)
  refine ⟨hℓ, fun i s ↦ ?_⟩
  have _ := hfin i
  have _ := hfin (i + s)
  rw [LinearMap.hasMaximalRank_iff_injective_or_surjective]
  exact Or.inl (Function.injective_of_subsingleton _)

/-- Every subsingleton graded algebra satisfies `HasStrongLefschetzProperty` via `0 ∈ 𝒜 1`. -/
theorem hasStrongLefschetzProperty_of_subsingleton (k : Type*) {A : Type*} [Field k] [Ring A]
    [Algebra k A] [Subsingleton A] (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜] :
    HasStrongLefschetzProperty k 𝒜 :=
  ⟨0, isStrongLefschetzElem_of_subsingleton k 𝒜 (𝒜 1).zero_mem⟩

/-- Symmetry reduction: on a finite-dimensional graded algebra with symmetric Hilbert function of
top degree `m`, if `× ℓ ^ (m - 2 * i) : 𝒜 i →ₗ[k] 𝒜 (m - i)` has maximal rank for all `2 * i < m`,
then `ℓ` is a narrow strong Lefschetz element of top degree `m`. -/
theorem isStrongLefschetzElement_of_symm_maximalRank {k A : Type*} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℕ)
    (hbot : ∀ j, m < j → 𝒜 j = ⊥)
    (hsym : ∀ j ≤ m, Module.finrank k (𝒜 j) = Module.finrank k (𝒜 (m - j)))
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1)
    (hmid : ∀ i, 2 * i < m → (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i (m - 2 * i)).HasMaximalRank) :
    GradedAlgebra.IsStrongLefschetzElement k 𝒜 m ℓ := by
  have hbij : ∀ i, 2 * i ≤ m →
      Function.Bijective (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i (m - 2 * i)) := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with h2i | h2i
    · rw [show m - 2 * i = 0 by omega, GradedAlgebra.mulPowLinearMap_zero]
      exact LinearEquiv.refl k (𝒜 i) |>.bijective
    · have heq : Module.finrank k (𝒜 i) = Module.finrank k (𝒜 (i + (m - 2 * i))) := by
        rw [show i + (m - 2 * i) = m - i by omega]
        exact hsym i (by omega)
      rcases (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mp (hmid i h2i) with
        hinj | hsurj
      · exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩
      · exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj, hsurj⟩
  refine (GradedAlgebra.isStrongLefschetzElement_iff k 𝒜 m).mpr ⟨hbot, hℓ, fun j d ↦ ?_, hsym⟩
  by_cases hjd : 2 * j + d ≤ m
  · left
    intro x y hxy
    apply (hbij j (by omega)).1
    ext1
    have hcalc (z : 𝒜 j) :
        (GradedAlgebra.mulPowLinearMap 𝒜 hℓ j (m - 2 * j) z : A) =
          (GradedAlgebra.mulPowLinearMap 𝒜 hℓ (j + d) (m - 2 * j - d)
            (GradedAlgebra.mulPowLinearMap 𝒜 hℓ j d z) : A) := by
      rw [GradedAlgebra.coe_mulPowLinearMap_mulPowLinearMap,
        show d + (m - 2 * j - d) = m - 2 * j by omega]
    rw [hcalc x, hcalc y, hxy]
  · right
    intro z
    by_cases htop : m < j + d
    · refine ⟨0, Subtype.ext ?_⟩
      simp only [map_zero, ZeroMemClass.coe_zero]
      exact ((Submodule.mem_bot k).mp (hbot (j + d) htop ▸ z.2)).symm
    · set j' := m - (j + d)
      obtain ⟨w, hw⟩ := (hbij j' (by omega)).2
        ⟨(z : A), by simpa only [show j' + (m - 2 * j') = j + d by omega] using z.2⟩
      refine ⟨⟨(GradedAlgebra.mulPowLinearMap 𝒜 hℓ j' (j - j') w : A), by
        simpa only [show j' + (j - j') = j by omega] using
          (GradedAlgebra.mulPowLinearMap 𝒜 hℓ j' (j - j') w).2⟩, Subtype.ext ?_⟩
      have hfac := GradedAlgebra.coe_mulPowLinearMap_mulPowLinearMap 𝒜 hℓ j' (j - j') d w
      simp only [GradedAlgebra.coe_mulPowLinearMap] at hfac ⊢
      rw [hfac, show (j - j') + d = m - 2 * j' by omega]
      exact congrArg Subtype.val hw

/-- Symmetry reduction for `IsStrongLefschetzElem` from maximal rank of the symmetric middle maps
`× ℓ ^ (m - 2 * i)` for `2 * i < m`. -/
theorem isStrongLefschetzElem_of_symm_maximalRank {k A : Type*} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℕ)
    (hbot : ∀ j, m < j → 𝒜 j = ⊥)
    (hsym : ∀ j ≤ m, Module.finrank k (𝒜 j) = Module.finrank k (𝒜 (m - j)))
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1)
    (hmid : ∀ i, 2 * i < m → (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i (m - 2 * i)).HasMaximalRank) :
    IsStrongLefschetzElem k 𝒜 ℓ :=
  isStrongLefschetzElem_of_isStrongLefschetzElement
    (isStrongLefschetzElement_of_symm_maximalRank 𝒜 m hbot hsym hℓ hmid)

/-- Symmetry reduction from bijectivity of the symmetric middle maps `× ℓ ^ (m - 2 * i)` for
`2 * i < m`. -/
theorem isStrongLefschetzElement_of_symm_bijective {k A : Type*} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℕ)
    (hbot : ∀ j, m < j → 𝒜 j = ⊥)
    (hsym : ∀ j ≤ m, Module.finrank k (𝒜 j) = Module.finrank k (𝒜 (m - j)))
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1)
    (hmid : ∀ i, 2 * i < m →
      Function.Bijective (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i (m - 2 * i))) :
    GradedAlgebra.IsStrongLefschetzElement k 𝒜 m ℓ :=
  isStrongLefschetzElement_of_symm_maximalRank 𝒜 m hbot hsym hℓ fun i hi ↦
    (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mpr (Or.inl (hmid i hi).1)

end StrongLefschetz

/-! ### Hilbert function, socle degree, `h`-vector, unimodality, and symmetry -/

section HilbertAndHVector

/-- The *Hilbert function* `h_A(t) = finrank k (𝒜 t)` of an `ℕ`-graded `k`-algebra `(A, 𝒜)`. -/
noncomputable def hilbertFunction (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (t : ℕ) : ℕ :=
  Module.finrank k (𝒜 t)

/-- Definitional formula for `hilbertFunction`. -/
theorem hilbertFunction_def (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (t : ℕ) :
    hilbertFunction k 𝒜 t = Module.finrank k (𝒜 t) :=
  rfl

/-- A vanishing graded component has Hilbert function value `0` over a nontrivial base semiring. -/
@[simp]
theorem hilbertFunction_eq_zero_of_eq_bot {k A : Type*} [CommSemiring k] [Nontrivial k] [Ring A]
    [Algebra k A] {𝒜 : ℕ → Submodule k A} {t : ℕ} (ht : 𝒜 t = ⊥) :
    hilbertFunction k 𝒜 t = 0 := by
  rw [hilbertFunction_def, ht, finrank_bot]

/-- An integer `d : ℕ` is the *socle degree* of `(A, 𝒜)` if `hilbertFunction k 𝒜 i > 0` for all
`i ≤ d` and `𝒜 j = ⊥` for all `j > d`. -/
def IsSocleDegree (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (d : ℕ) : Prop :=
  (∀ i ≤ d, 0 < hilbertFunction k 𝒜 i) ∧ ∀ j, d < j → 𝒜 j = ⊥

/-- Definitional formula for `IsSocleDegree`. -/
theorem isSocleDegree_def (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (d : ℕ) :
    IsSocleDegree k 𝒜 d ↔ (∀ i ≤ d, 0 < hilbertFunction k 𝒜 i) ∧ ∀ j, d < j → 𝒜 j = ⊥ :=
  Iff.rfl

/-- At the socle degree `d`, the Hilbert function `hilbertFunction k 𝒜 d` is strictly positive. -/
theorem IsSocleDegree.pos_last {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} {d : ℕ} (hd : IsSocleDegree k 𝒜 d) :
    0 < hilbertFunction k 𝒜 d :=
  hd.1 d le_rfl

/-- Uniqueness of the socle degree of `(A, 𝒜)` over a nontrivial base semiring. -/
theorem IsSocleDegree.eq {k A : Type*} [CommSemiring k] [Nontrivial k] [Ring A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} {d₁ d₂ : ℕ}
    (h₁ : IsSocleDegree k 𝒜 d₁) (h₂ : IsSocleDegree k 𝒜 d₂) : d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · have h0 := hilbertFunction_eq_zero_of_eq_bot (k := k) (h₁.2 d₂ hlt)
    exact absurd h₂.pos_last (by omega)
  · rfl
  · have h0 := hilbertFunction_eq_zero_of_eq_bot (k := k) (h₂.2 d₁ hgt)
    exact absurd h₁.pos_last (by omega)

/-- The *socle degree* of `(A, 𝒜)`, defined as `sSup {i : ℕ | 0 < hilbertFunction k 𝒜 i}`. -/
noncomputable def socleDegree (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) : ℕ :=
  sSup {i : ℕ | 0 < hilbertFunction k 𝒜 i}

/-- Definitional formula for `socleDegree`. -/
theorem socleDegree_def (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) :
    socleDegree k 𝒜 = sSup {i : ℕ | 0 < hilbertFunction k 𝒜 i} :=
  rfl

/-- Whenever `IsSocleDegree k 𝒜 d` holds over a nontrivial base semiring, `socleDegree k 𝒜`
equals `d`. -/
theorem IsSocleDegree.socleDegree_eq {k A : Type*} [CommSemiring k] [Nontrivial k] [Ring A]
    [Algebra k A] {𝒜 : ℕ → Submodule k A} {d : ℕ} (hd : IsSocleDegree k 𝒜 d) :
    socleDegree k 𝒜 = d := by
  rw [socleDegree_def]
  have hle : ∀ i ∈ {i : ℕ | 0 < hilbertFunction k 𝒜 i}, i ≤ d := fun i hi ↦ by
    change 0 < hilbertFunction k 𝒜 i at hi
    by_contra hnot
    have h0 := hilbertFunction_eq_zero_of_eq_bot (k := k) (hd.2 i (Nat.lt_of_not_ge hnot))
    exact absurd hi (by omega)
  exact le_antisymm (csSup_le ⟨d, hd.pos_last⟩ hle) (le_csSup ⟨d, hle⟩ hd.pos_last)

/-- The *`h`-vector* `(h_0, h_1, ..., h_d)` of `(A, 𝒜)` up to degree `d`. -/
noncomputable def hVector (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (d : ℕ) : Fin (d + 1) → ℕ :=
  fun i ↦ hilbertFunction k 𝒜 i.1

/-- Definitional formula for `hVector`. -/
theorem hVector_def (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (d : ℕ) :
    hVector k 𝒜 d = fun i ↦ hilbertFunction k 𝒜 i.1 :=
  rfl

/-- Evaluation of `hVector k 𝒜 d` at `i : Fin (d + 1)`. -/
@[simp, grind =]
theorem hVector_apply (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (d : ℕ) (i : Fin (d + 1)) :
    hVector k 𝒜 d i = hilbertFunction k 𝒜 i.1 :=
  rfl

/-- A finite sequence `h : Fin (d + 1) → ℕ` is *unimodal* if there exists a peak index `t` up to
which `h` is weakly increasing and from which `h` is weakly decreasing. -/
def IsUnimodalFinSeq {d : ℕ} (h : Fin (d + 1) → ℕ) : Prop :=
  ∃ t : Fin (d + 1),
    (∀ i j : Fin (d + 1), i ≤ j → j ≤ t → h i ≤ h j) ∧
      (∀ i j : Fin (d + 1), t ≤ i → i ≤ j → h j ≤ h i)

/-- Definitional formula for `IsUnimodalFinSeq`. -/
theorem isUnimodalFinSeq_def {d : ℕ} (h : Fin (d + 1) → ℕ) :
    IsUnimodalFinSeq h ↔
      ∃ t : Fin (d + 1),
        (∀ i j : Fin (d + 1), i ≤ j → j ≤ t → h i ≤ h j) ∧
          (∀ i j : Fin (d + 1), t ≤ i → i ≤ j → h j ≤ h i) :=
  Iff.rfl

/-- When `1 ≤ d` and `h_0 ≤ h_1`, unimodality of `h` is equivalent to the existence of a peak index
`t ≥ 1` (matching the condition `t ≥ 1` for non-trivial standard graded Artinian algebras). -/
theorem isUnimodalFinSeq_iff_exists_ge_one {d : ℕ} (hd : 1 ≤ d) {h : Fin (d + 1) → ℕ}
    (h01 : h ⟨0, by omega⟩ ≤ h ⟨1, by omega⟩) :
    IsUnimodalFinSeq h ↔
      ∃ t : Fin (d + 1), 1 ≤ t.1 ∧
        (∀ i j : Fin (d + 1), i ≤ j → j ≤ t → h i ≤ h j) ∧
          (∀ i j : Fin (d + 1), t ≤ i → i ≤ j → h j ≤ h i) := by
  constructor
  · rintro ⟨t, hinc, hdec⟩
    by_cases ht1 : 1 ≤ t.1
    · exact ⟨t, ht1, hinc, hdec⟩
    · have ht0 : t = 0 := Fin.ext (by change t.1 = 0; omega)
      refine ⟨⟨1, by omega⟩, le_rfl, fun i j hij hjt ↦ ?_,
        fun i j _ hij ↦ hdec i j (ht0 ▸ Fin.zero_le i) hij⟩
      have hi : i.1 ≤ 1 := le_trans (Fin.le_iff_val_le_val.mp hij) (Fin.le_iff_val_le_val.mp hjt)
      have hj : j.1 ≤ 1 := Fin.le_iff_val_le_val.mp hjt
      rcases eq_or_lt_of_le hi with hi1 | hi0
      · have hij_eq : i = j := Fin.ext (by omega)
        rw [hij_eq]
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by change i.1 = 0; omega)
        rw [hi_eq]
        rcases eq_or_lt_of_le hj with hj1 | hj0
        · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext (by change j.1 = 1; omega)
          rw [hj_eq]; exact h01
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by change j.1 = 0; omega)
          rw [hj_eq]
  · rintro ⟨t, _, hinc, hdec⟩
    exact ⟨t, hinc, hdec⟩

/-- Every narrow strong Lefschetz algebra of top degree `m` has unimodal `h`-vector up to degree
`m` (with peak `m / 2`). -/
theorem isUnimodalFinSeq_hVector_of_isStrongLefschetzElement {k A : Type*}
    [Field k] [Ring A] [Algebra k A] {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {m : ℕ} {ℓ : A}
    (h : GradedAlgebra.IsStrongLefschetzElement k 𝒜 m ℓ) :
    IsUnimodalFinSeq (hVector k 𝒜 m) := by
  refine ⟨⟨m / 2, by omega⟩, fun i j hij hjt ↦ ?_, fun i j hti hij ↦ ?_⟩
  · simp only [hVector_apply, hilbertFunction_def]
    rcases i with ⟨ii, hii⟩
    rcases j with ⟨jj, hjj⟩
    have hij_val : ii ≤ jj := Fin.mk_le_mk.mp hij
    have hjt_val : jj ≤ m / 2 := Fin.mk_le_mk.mp hjt
    have hle := h.finrank_le_of_add_le (j := ii) (d := jj - ii) (by omega)
    rwa [show ii + (jj - ii) = jj by omega] at hle
  · simp only [hVector_apply, hilbertFunction_def]
    rcases i with ⟨ii, hii⟩
    rcases j with ⟨jj, hjj⟩
    have hti_val : m / 2 ≤ ii := Fin.mk_le_mk.mp hti
    have hij_val : ii ≤ jj := Fin.mk_le_mk.mp hij
    rcases eq_or_lt_of_le hij_val with rfl | hij_lt
    · exact le_rfl
    · rw [h.hilbert_symm jj (by omega), h.hilbert_symm ii (by omega)]
      have hle := h.finrank_le_of_add_le (j := m - jj) (d := jj - ii) (by omega)
      rwa [show (m - jj) + (jj - ii) = m - ii by omega] at hle

/-- A finite sequence `h : Fin (d + 1) → ℕ` is *symmetric* if `h (Fin.rev i) = h i` for all `i`. -/
def IsSymmetricFinSeq {d : ℕ} (h : Fin (d + 1) → ℕ) : Prop :=
  ∀ i : Fin (d + 1), h (Fin.rev i) = h i

/-- Definitional formula for `IsSymmetricFinSeq`. -/
theorem isSymmetricFinSeq_def {d : ℕ} (h : Fin (d + 1) → ℕ) :
    IsSymmetricFinSeq h ↔ ∀ i : Fin (d + 1), h (Fin.rev i) = h i :=
  Iff.rfl

/-- Symmetry of `h : Fin (d + 1) → ℕ` is equivalent to `h_{d - i} = h_i` for `0 ≤ i ≤ d / 2`. -/
theorem isSymmetricFinSeq_iff_le_half {d : ℕ} (h : Fin (d + 1) → ℕ) :
    IsSymmetricFinSeq h ↔
      ∀ i : ℕ, (hi : i ≤ d / 2) → h ⟨d - i, by omega⟩ = h ⟨i, by omega⟩ := by
  constructor
  · intro hsym i hi
    have hrev : Fin.rev (⟨i, by omega⟩ : Fin (d + 1)) = ⟨d - i, by omega⟩ :=
      Fin.ext (by simp [Fin.rev])
    rw [← hrev]
    exact hsym ⟨i, by omega⟩
  · intro hhalf i
    have hi_lt : i.1 < d + 1 := i.2
    by_cases hi : i.1 ≤ d / 2
    · have hrev : Fin.rev i = ⟨d - i.1, by omega⟩ := Fin.ext (by simp [Fin.rev])
      rw [hrev]
      exact hhalf i.1 hi
    · set j := d - i.1
      have hj : j ≤ d / 2 := by omega
      have hij : (⟨d - j, by omega⟩ : Fin (d + 1)) = i :=
        Fin.ext (by change d - j = i.1; omega)
      have hrev : Fin.rev i = ⟨j, by omega⟩ := Fin.ext (by simp [Fin.rev, j])
      rw [hrev, ← hhalf j hj, hij]

end HilbertAndHVector

/-! ### Monomial complete intersection ideals, quotients, and box bases -/

section MonomialCI

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The monomial complete intersection ideal `(x_1^{d_1}, ..., x_n^{d_n})` in
`MvPolynomial (Fin n) k`. -/
noncomputable def monomialCIIdeal (k : Type*) [CommSemiring k] {n : ℕ} (d : Fin n → ℕ) :
    Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ d i)

/-- Definitional formula for `monomialCIIdeal`. -/
theorem monomialCIIdeal_def (k : Type*) [CommSemiring k] {n : ℕ} (d : Fin n → ℕ) :
    monomialCIIdeal k d =
      Ideal.span (Set.range fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ d i) :=
  rfl

/-- Each generator `X i ^ d i` belongs to `monomialCIIdeal k d`. -/
theorem X_pow_mem_monomialCIIdeal (k : Type*) [CommSemiring k] {n : ℕ} (d : Fin n → ℕ)
    (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ d i ∈ monomialCIIdeal k d :=
  Ideal.subset_span ⟨i, rfl⟩

/-- A multivariate polynomial `f` belongs to `(x_1^{d_1}, ..., x_n^{d_n})` if and only if every
exponent vector `m ∈ f.support` satisfies `d i ≤ m i` for some variable `i`. -/
@[simp, grind =]
theorem mem_monomialCIIdeal_iff {k : Type*} [CommSemiring k] {n : ℕ} {d : Fin n → ℕ}
    {f : MvPolynomial (Fin n) k} :
    f ∈ monomialCIIdeal k d ↔ ∀ m ∈ f.support, ∃ i : Fin n, d i ≤ m i := by
  have hset :
      (Set.range fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ d i) =
        (fun s : Fin n →₀ ℕ ↦ MvPolynomial.monomial s (1 : k)) ''
          Set.range (fun i : Fin n ↦ Finsupp.single i (d i)) := by
    ext g
    simp [Set.mem_image, Set.mem_range, MvPolynomial.X_pow_eq_monomial]
  rw [monomialCIIdeal_def, hset, MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hle⟩
    exact ⟨i, by simpa using hle i⟩
  · rintro ⟨i, hi⟩
    refine ⟨Finsupp.single i (d i), ⟨i, rfl⟩, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using hi
    · rw [Finsupp.single_eq_of_ne hji]
      exact Nat.zero_le _

/-- If some exponent `d i` is `0`, the monomial ideal `monomialCIIdeal k d` is the unit ideal. -/
theorem monomialCIIdeal_eq_top_of_exists_eq_zero {k : Type*} [CommSemiring k] {n : ℕ}
    {d : Fin n → ℕ} (hd : ∃ i : Fin n, d i = 0) :
    monomialCIIdeal k d = ⊤ := by
  obtain ⟨i, hi⟩ := hd
  rw [Ideal.eq_top_iff_one]
  simpa [hi] using X_pow_mem_monomialCIIdeal k d i

/-- The monomial complete intersection ideal `(x_1^{d_1}, ..., x_n^{d_n})` is homogeneous with
respect to the standard polynomial grading. -/
theorem isHomogeneous_monomialCIIdeal (k : Type*) [CommSemiring k] {n : ℕ} (d : Fin n → ℕ) :
    (monomialCIIdeal k d).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k) := by
  rw [monomialCIIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨d i, MvPolynomial.isHomogeneous_X_pow i (d i)⟩

/-- `monomialCIIdeal k d` bundled as a `HomogeneousIdeal` of `MvPolynomial (Fin n) k`. -/
noncomputable def monomialCIHomogeneousIdeal (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin n) k) :=
  ⟨monomialCIIdeal k d, isHomogeneous_monomialCIIdeal k d⟩

/-- The monomial complete intersection quotient algebra
`k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})`. -/
abbrev MonomialCIQuotient (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :=
  MvPolynomial (Fin n) k ⧸ monomialCIIdeal k d

/-- The standard `ℕ`-grading descended to `MonomialCIQuotient k d`. -/
noncomputable def monomialCIGrading (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    ℕ → Submodule k (MonomialCIQuotient k d) :=
  (monomialCIHomogeneousIdeal k d).quotientGrading

/-- Definitional formula for `monomialCIGrading`. -/
theorem monomialCIGrading_def (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    monomialCIGrading k d =
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (monomialCIIdeal k d) :=
  rfl

/-- `MonomialCIQuotient k d` is a `GradedAlgebra` under `monomialCIGrading k d`. -/
noncomputable instance instGradedAlgebraMonomialCIGrading (k : Type*) [CommRing k] {n : ℕ}
    (d : Fin n → ℕ) : GradedAlgebra (monomialCIGrading k d) :=
  inferInstanceAs (GradedAlgebra (monomialCIHomogeneousIdeal k d).quotientGrading)

/-- The standard linear form `x_1 + x_2 + ... + x_n` in `MvPolynomial (Fin n) k`. -/
noncomputable def sumLinearForm (k : Type*) [CommSemiring k] (n : ℕ) : MvPolynomial (Fin n) k :=
  ∑ i : Fin n, MvPolynomial.X i

/-- Definitional formula for `sumLinearForm`. -/
theorem sumLinearForm_def (k : Type*) [CommSemiring k] (n : ℕ) :
    sumLinearForm k n = ∑ i : Fin n, MvPolynomial.X i :=
  rfl

/-- `sumLinearForm k n` is homogeneous of degree `1`. -/
theorem isHomogeneous_sumLinearForm (k : Type*) [CommSemiring k] (n : ℕ) :
    (sumLinearForm k n).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X k i

/-- The image of `x_1 + ... + x_n` in `MonomialCIQuotient k d`. -/
noncomputable def monomialCILefschetzElem (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    MonomialCIQuotient k d :=
  Ideal.Quotient.mk (monomialCIIdeal k d) (sumLinearForm k n)

/-- Definitional formula for `monomialCILefschetzElem`. -/
theorem monomialCILefschetzElem_def (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    monomialCILefschetzElem k d = Ideal.Quotient.mk (monomialCIIdeal k d) (sumLinearForm k n) :=
  rfl

/-- `monomialCILefschetzElem k d` lies in the degree-`1` graded piece `monomialCIGrading k d 1`. -/
theorem monomialCILefschetzElem_mem_one (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    monomialCILefschetzElem k d ∈ monomialCIGrading k d 1 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_sumLinearForm k n)

/-- The finite box of exponent vectors `e : Fin n →₀ ℕ` satisfying `e i < d i` for all `i`. -/
def MonomialBox {n : ℕ} (d : Fin n → ℕ) : Type :=
  {e : Fin n →₀ ℕ // ∀ i : Fin n, e i < d i}

/-- Equivalence between `MonomialBox d` and `∀ i : Fin n, Fin (d i)`. -/
noncomputable def monomialBoxEquivPiFin {n : ℕ} (d : Fin n → ℕ) :
    MonomialBox d ≃ ∀ i : Fin n, Fin (d i) where
  toFun e i := ⟨e.1 i, e.2 i⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  left_inv e := Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply e.1)
  right_inv _ := funext fun _ ↦ Fin.ext rfl

/-- `MonomialBox d` is a `Fintype` of cardinality `∏ i, d i`. -/
noncomputable instance instFintypeMonomialBox {n : ℕ} (d : Fin n → ℕ) :
    Fintype (MonomialBox d) :=
  Fintype.ofEquiv (∀ i : Fin n, Fin (d i)) (monomialBoxEquivPiFin d).symm

/-- Decidable equality on `MonomialBox d`. -/
instance instDecidableEqMonomialBox {n : ℕ} (d : Fin n → ℕ) : DecidableEq (MonomialBox d) :=
  inferInstanceAs (DecidableEq {e : Fin n →₀ ℕ // ∀ i : Fin n, e i < d i})

private theorem degree_eq_of_isHomogeneous {k : Type*} [CommSemiring k] {n t : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous t) {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    m.degree = t := by
  have hmem : f ∈ AddMonoidAlgebra.supported k k {e : Fin n →₀ ℕ | e.degree = t} := by
    rw [← MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    exact hf
  exact (AddMonoidAlgebra.mem_supported.mp hmem) hm

private theorem monomial_mem_monomialCIIdeal_of_not_forall_lt {k : Type*} [CommSemiring k]
    {n : ℕ} {d : Fin n → ℕ} {m : Fin n →₀ ℕ} (hm : ¬ ∀ i : Fin n, m i < d i) (c : k) :
    MvPolynomial.monomial m c ∈ monomialCIIdeal k d := by
  classical
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  rw [mem_monomialCIIdeal_iff]
  intro m' hm'
  have hm_eq : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  subst hm_eq
  exact ⟨i, hi⟩

private theorem linearIndependent_monomialCIBasisFun (k : Type*) [CommRing k] {n : ℕ}
    (d : Fin n → ℕ) :
    LinearIndependent k (fun e : MonomialBox d ↦
      Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1 (1 : k))) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc e₀ he₀
  have hsmul_eq : ∀ e : MonomialBox d,
      c e • Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1 (1 : k)) =
        Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1 (c e)) := fun e ↦ by
    rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hmem :
      (∑ e ∈ s, MvPolynomial.monomial e.1 (c e)) ∈ monomialCIIdeal k d := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simpa only [hsmul_eq] using hc
  by_contra hc0
  have hcoeff :
      (∑ e ∈ s, MvPolynomial.monomial e.1 (c e)).coeff e₀.1 = c e₀ := by
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne
      exact ite_eq_right_iff.mpr fun hval ↦ absurd (Subtype.ext hval) hne
    · intro hnot
      exact absurd he₀ hnot
  have hsupp : e₀.1 ∈ (∑ e ∈ s, MvPolynomial.monomial e.1 (c e)).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact hc0
  obtain ⟨i, hi⟩ := mem_monomialCIIdeal_iff.mp hmem e₀.1 hsupp
  exact Nat.not_lt_of_ge hi (e₀.2 i)

private theorem span_monomialCIBasisFun_eq_top (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    ⊤ ≤ Submodule.span k (Set.range fun e : MonomialBox d ↦
      Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1 (1 : k))) := by
  classical
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hm : ∀ i : Fin n, m i < d i
  · have hmk :
        Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m (f.coeff m)) =
          f.coeff m • Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m 1) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul,
        mul_one]
    rw [hmk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
  · have hzero :
        Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m (f.coeff m)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (monomial_mem_monomialCIIdeal_of_not_forall_lt hm _)
    rw [hzero]
    exact Submodule.zero_mem _

/-- The `k`-basis of `MonomialCIQuotient k d` indexed by `MonomialBox d`, given by residue classes
of monomials `x^e` with `e i < d i` for all `i`. -/
noncomputable def monomialCIBasis (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) :
    Module.Basis (MonomialBox d) k (MonomialCIQuotient k d) :=
  Module.Basis.mk
    (v := fun e : MonomialBox d ↦
      Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1 (1 : k)))
    (by exact linearIndependent_monomialCIBasisFun k d)
    (by exact span_monomialCIBasisFun_eq_top k d)

/-- Evaluating `monomialCIBasis k d` at `e : MonomialBox d` yields the residue class of
`monomial e.1 1`. -/
@[simp]
theorem monomialCIBasis_apply (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ)
    (e : MonomialBox d) :
    monomialCIBasis k d e =
      Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1 (1 : k)) :=
  Module.Basis.mk_apply _ _ e

private noncomputable def monomialCIGradeBasisFun (k : Type*) [CommRing k] {n : ℕ}
    (d : Fin n → ℕ) (t : ℕ) (e : {e : MonomialBox d // e.1.degree = t}) :
    monomialCIGrading k d t :=
  ⟨Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1.1 (1 : k)),
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_monomial 1 e.2)⟩

private theorem linearIndependent_monomialCIGradeBasisFun (k : Type*) [CommRing k] {n : ℕ}
    (d : Fin n → ℕ) (t : ℕ) :
    LinearIndependent k (monomialCIGradeBasisFun k d t) := by
  have hcomp :
      (monomialCIGrading k d t).subtype ∘ monomialCIGradeBasisFun k d t =
        (fun e : MonomialBox d ↦
          Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1 (1 : k))) ∘
          Subtype.val := rfl
  exact LinearIndependent.of_comp (monomialCIGrading k d t).subtype
    (hcomp ▸ (linearIndependent_monomialCIBasisFun k d).comp Subtype.val Subtype.val_injective)

private theorem span_monomialCIGradeBasisFun_eq_top (k : Type*) [CommRing k] {n : ℕ}
    (d : Fin n → ℕ) (t : ℕ) :
    ⊤ ≤ Submodule.span k (Set.range (monomialCIGradeBasisFun k d t)) := by
  classical
  rintro ⟨x, hx⟩ -
  obtain ⟨f, hf, rfl⟩ :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (monomialCIIdeal k d)).mp hx
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf
  have hsum_val :
      (⟨Ideal.Quotient.mk (monomialCIIdeal k d) f, hx⟩ : monomialCIGrading k d t) =
        ∑ m ∈ f.support.attach,
          ⟨Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m.1 (f.coeff m.1)),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
              (MvPolynomial.isHomogeneous_monomial (f.coeff m.1)
                (degree_eq_of_isHomogeneous hf m.2))⟩ := by
    apply Subtype.ext
    change Ideal.Quotient.mk (monomialCIIdeal k d) f = _
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach f.support fun m ↦
      Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m (f.coeff m))]
    conv_lhs => rw [f.as_sum]
    exact map_sum (Ideal.Quotient.mk (monomialCIIdeal k d)) _ _
  rw [hsum_val]
  refine Submodule.sum_mem _ fun ⟨m, hm_supp⟩ _ ↦ ?_
  have hdeg : m.degree = t := degree_eq_of_isHomogeneous hf hm_supp
  by_cases hm : ∀ i : Fin n, m i < d i
  · have hsmul :
        (⟨Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m (f.coeff m)),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
              (MvPolynomial.isHomogeneous_monomial (f.coeff m) hdeg)⟩ :
          monomialCIGrading k d t) =
          f.coeff m • monomialCIGradeBasisFun k d t ⟨⟨m, hm⟩, hdeg⟩ := by
      ext1
      change Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m (f.coeff m)) =
        f.coeff m • Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m 1)
      rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul,
        mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨m, hm⟩, hdeg⟩, rfl⟩)
  · have hzero :
        (⟨Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial m (f.coeff m)),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
              (MvPolynomial.isHomogeneous_monomial (f.coeff m) hdeg)⟩ :
          monomialCIGrading k d t) = 0 := by
      ext1
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (monomial_mem_monomialCIIdeal_of_not_forall_lt hm _)
    rw [hzero]
    exact Submodule.zero_mem _

/-- The `k`-basis of the degree-`t` homogeneous component `monomialCIGrading k d t` given by
residue classes of monomials in `MonomialBox d` of total degree `t`. -/
noncomputable def monomialCIGradeBasis (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) (t : ℕ) :
    Module.Basis {e : MonomialBox d // e.1.degree = t} k (monomialCIGrading k d t) :=
  Module.Basis.mk
    (v := fun e : {e : MonomialBox d // e.1.degree = t} ↦
      (⟨Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1.1 (1 : k)),
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
          (MvPolynomial.isHomogeneous_monomial 1 e.2)⟩ : monomialCIGrading k d t))
    (by exact linearIndependent_monomialCIGradeBasisFun k d t)
    (by exact span_monomialCIGradeBasisFun_eq_top k d t)

/-- Evaluating `monomialCIGradeBasis k d t` at `e` yields the residue class of `monomial e.1.1 1`
in `monomialCIGrading k d t`. -/
@[simp]
theorem monomialCIGradeBasis_apply (k : Type*) [CommRing k] {n : ℕ} (d : Fin n → ℕ) (t : ℕ)
    (e : {e : MonomialBox d // e.1.degree = t}) :
    (monomialCIGradeBasis k d t e : MonomialCIQuotient k d) =
      Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e.1.1 (1 : k)) :=
  congrArg Subtype.val (Module.Basis.mk_apply _ _ e)

/-- `MonomialCIQuotient k d` is finite-dimensional over any field `k`. -/
instance instFiniteDimensionalMonomialCIQuotient {k : Type*} [Field k] {n : ℕ} (d : Fin n → ℕ) :
    FiniteDimensional k (MonomialCIQuotient k d) :=
  Module.Finite.of_basis (monomialCIBasis k d)

/-- `MonomialCIQuotient k d` is an Artinian ring over any field `k`. -/
instance instIsArtinianRingMonomialCIQuotient {k : Type*} [Field k] {n : ℕ} (d : Fin n → ℕ) :
    IsArtinianRing (MonomialCIQuotient k d) :=
  IsArtinianRing.of_finite k (MonomialCIQuotient k d)

/-- When `1 ≤ d i` for all `i`, `MonomialCIQuotient k d` is nontrivial over any field `k`. -/
theorem nontrivial_monomialCIQuotient {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i) :
    Nontrivial (MonomialCIQuotient k d) := by
  have he : ∀ i : Fin n, (0 : Fin n →₀ ℕ) i < d i := fun i ↦ by
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    exact hd i
  exact ⟨monomialCIBasis k d ⟨0, he⟩, 0, (monomialCIBasis k d).ne_zero ⟨0, he⟩⟩

/-- When `1 ≤ d i` for all `i : Fin n`, `n ≤ ∑ i, d i`. -/
theorem sum_ge_n_of_one_le {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i : Fin n, 1 ≤ d i) :
    n ≤ ∑ i : Fin n, d i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hd i

/-- When `1 ≤ d i` for all `i : Fin n`, `∑ i, (d i - 1) = (∑ i, d i) - n`. -/
theorem sum_sub_one_eq_sum_sub_n {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i : Fin n, 1 ≤ d i) :
    ∑ i : Fin n, (d i - 1) = (∑ i : Fin n, d i) - n := by
  have hadd : (∑ i : Fin n, (d i - 1)) + n = ∑ i : Fin n, d i := by
    calc
      (∑ i : Fin n, (d i - 1)) + n = (∑ i : Fin n, (d i - 1)) + ∑ _i : Fin n, 1 := by simp
      _ = ∑ i : Fin n, (d i - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, d i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hd i)
  omega

/-- Above degree `(∑ i, d i) - n`, all homogeneous components of `MonomialCIQuotient k d` vanish
whenever `1 ≤ d i` for all `i`. -/
theorem monomialCIGrading_eq_bot_of_gt {k : Type*} [CommRing k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i) {j : ℕ} (hj : (∑ i : Fin n, d i) - n < j) :
    monomialCIGrading k d j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have htop := span_monomialCIGradeBasisFun_eq_top k d j (Submodule.mem_top : ⟨x, hx⟩ ∈ ⊤)
  have hempty : Set.range (monomialCIGradeBasisFun k d j) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨⟨e, he⟩, hdeg⟩, rfl⟩
    have hle : e.degree ≤ ∑ i : Fin n, (d i - 1) := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (he i)
    rw [hdeg, sum_sub_one_eq_sum_sub_n hd] at hle
    omega
  rw [hempty, Submodule.span_empty, Submodule.mem_bot] at htop
  exact congrArg Subtype.val htop

private noncomputable def monomialBoxRev {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i : Fin n, 1 ≤ d i)
    (e : MonomialBox d) : MonomialBox d :=
  ⟨Finsupp.equivFunOnFinite.symm fun i ↦ d i - 1 - e.1 i, fun i ↦ by
    change d i - 1 - e.1 i < d i
    have := hd i
    omega⟩

private theorem monomialBoxRev_involutive {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i : Fin n, 1 ≤ d i) :
    Function.Involutive (monomialBoxRev hd) := fun e ↦ by
  apply Subtype.ext
  ext i
  change d i - 1 - (d i - 1 - e.1 i) = e.1 i
  have := e.2 i
  have := hd i
  omega

private theorem degree_monomialBoxRev {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i : Fin n, 1 ≤ d i)
    (e : MonomialBox d) :
    (monomialBoxRev hd e).1.degree = (∑ i : Fin n, d i) - n - e.1.degree := by
  have hsum : (monomialBoxRev hd e).1.degree + e.1.degree = ∑ i : Fin n, (d i - 1) := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (d i - 1 - e.1 i) + e.1 i = d i - 1
    have := e.2 i
    omega
  rw [sum_sub_one_eq_sum_sub_n hd] at hsum
  omega

/-- Symmetry of the Hilbert function of `MonomialCIQuotient k d` about `((∑ i, d i) - n) / 2` when
`1 ≤ d i` for all `i`. -/
theorem hilbertFunction_monomialCI_symm {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i) {j : ℕ} (hj : j ≤ (∑ i : Fin n, d i) - n) :
    hilbertFunction k (monomialCIGrading k d) j =
      hilbertFunction k (monomialCIGrading k d) ((∑ i : Fin n, d i) - n - j) := by
  classical
  rw [hilbertFunction_def, hilbertFunction_def,
    Module.finrank_eq_card_basis (monomialCIGradeBasis k d j),
    Module.finrank_eq_card_basis (monomialCIGradeBasis k d ((∑ i : Fin n, d i) - n - j))]
  refine Fintype.card_congr
    { toFun := fun e ↦ ⟨monomialBoxRev hd e.1, by
        rw [degree_monomialBoxRev hd, e.2]⟩
      invFun := fun e ↦ ⟨monomialBoxRev hd e.1, by
        rw [degree_monomialBoxRev hd, e.2]
        omega⟩
      left_inv := fun e ↦ Subtype.ext (monomialBoxRev_involutive hd e.1)
      right_inv := fun e ↦ Subtype.ext (monomialBoxRev_involutive hd e.1) }

private theorem exists_fun_le_and_sum_eq :
    ∀ {n : ℕ} (b : Fin n → ℕ) {j : ℕ}, j ≤ ∑ i : Fin n, b i →
      ∃ f : Fin n → ℕ, (∀ i : Fin n, f i ≤ b i) ∧ ∑ i : Fin n, f i = j
  | 0, _, j, hj => by
    have hj0 : j = 0 := Nat.le_zero.mp (by simpa using hj)
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hj0]⟩
  | n + 1, b, j, hj => by
    rw [Fin.sum_univ_succ] at hj
    set t := min j (b 0)
    have hrem : j - t ≤ ∑ i : Fin n, b i.succ := by omega
    obtain ⟨g, hg_le, hg_sum⟩ := exists_fun_le_and_sum_eq (fun i : Fin n ↦ b i.succ) hrem
    refine ⟨Fin.cons t g, fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun i' ↦ hg_le i') i
      exact min_le_right j (b 0)
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hg_sum]
      omega

/-- The socle degree of `MonomialCIQuotient k d` is `(∑ i, d i) - n` whenever `1 ≤ d i` for all
`i`. -/
theorem isSocleDegree_monomialCI {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i) :
    IsSocleDegree k (monomialCIGrading k d) ((∑ i : Fin n, d i) - n) := by
  classical
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ monomialCIGrading_eq_bot_of_gt hd hj⟩
  rw [hilbertFunction_def, Module.finrank_eq_card_basis (monomialCIGradeBasis k d j)]
  rw [← sum_sub_one_eq_sum_sub_n hd] at hj
  obtain ⟨f, hf_le, hf_sum⟩ := exists_fun_le_and_sum_eq (fun i : Fin n ↦ d i - 1) hj
  let e : MonomialBox d :=
    ⟨Finsupp.equivFunOnFinite.symm f, fun i ↦ by
      change f i < d i
      have := hf_le i
      have := hd i
      omega⟩
  have hdeg : e.1.degree = j := by
    rw [Finsupp.degree_eq_sum]
    exact hf_sum
  exact Fintype.card_pos_iff.mpr ⟨⟨e, hdeg⟩⟩

/-- Formula for `socleDegree` of `MonomialCIQuotient k d` when `1 ≤ d i` for all `i`. -/
theorem socleDegree_monomialCI {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i) :
    socleDegree k (monomialCIGrading k d) = (∑ i : Fin n, d i) - n :=
  (isSocleDegree_monomialCI (k := k) hd).socleDegree_eq

/-- The `h`-vector of `MonomialCIQuotient k d` up to its socle degree `(∑ i, d i) - n` is
symmetric whenever `1 ≤ d i` for all `i`. -/
theorem isSymmetricFinSeq_hVector_monomialCI {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i) :
    IsSymmetricFinSeq (hVector k (monomialCIGrading k d) ((∑ i : Fin n, d i) - n)) := by
  intro i
  simp only [hVector_apply, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  exact (hilbertFunction_monomialCI_symm (k := k) hd (Nat.le_of_lt_succ i.2)).symm

private noncomputable def topExponent {n : ℕ} (d : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ d i - 1

private theorem prod_X_pow_sub_one_eq_monomial {k : Type*} [CommSemiring k] {n : ℕ}
    (d : Fin n → ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ (d i - 1)) =
      MvPolynomial.monomial (topExponent d) (1 : k) := by
  classical
  rw [MvPolynomial.prod_X_pow]
  apply congrArg (fun e ↦ MvPolynomial.monomial e (1 : k))
  ext i
  simp [topExponent, Finsupp.indicator]

/-- In `MonomialCIQuotient k d` over a field `k` with `1 ≤ d i` for all `i`, the top-degree socle
monomial `∏ i, X_i^{d_i - 1}` has nonzero residue class. -/
theorem mk_prod_X_pow_sub_one_ne_zero {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i) :
    Ideal.Quotient.mk (monomialCIIdeal k d)
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ (d i - 1)) ≠ 0 := by
  let topBox : MonomialBox d :=
    ⟨topExponent d, fun i ↦ by
      change d i - 1 < d i
      have := hd i
      omega⟩
  rw [prod_X_pow_sub_one_eq_monomial, ← monomialCIBasis_apply k d topBox]
  exact (monomialCIBasis k d).ne_zero topBox

/-- Every homogeneous polynomial `f` of top degree `∑ i, (d i - 1)` decomposes as
`C c * (∏ i, X_i^{d_i - 1}) + g` with `g ∈ monomialCIIdeal k d`, and `c ≠ 0` whenever
`f ∉ monomialCIIdeal k d`. -/
theorem eq_smul_topMonomial_add_mem_of_isHomogeneous_top {k : Type*} [CommRing k] {n : ℕ}
    {d : Fin n → ℕ} {f : MvPolynomial (Fin n) k}
    (hf : f.IsHomogeneous (∑ i : Fin n, (d i - 1))) :
    ∃ c : k, ∃ g ∈ monomialCIIdeal k d,
      f = MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ (d i - 1)) + g ∧
        (f ∉ monomialCIIdeal k d → c ≠ 0) := by
  classical
  let eTop : Fin n →₀ ℕ := topExponent d
  let c : k := f.coeff eTop
  let g : MvPolynomial (Fin n) k :=
    f - MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ (d i - 1))
  have hprod :
      MvPolynomial.C c * (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ (d i - 1)) =
        MvPolynomial.monomial eTop c := by
    rw [prod_X_pow_sub_one_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hg_mem : g ∈ monomialCIIdeal k d := by
    rw [mem_monomialCIIdeal_iff]
    intro m hm
    have hm_ne : m ≠ eTop := by
      intro hmeq
      subst hmeq
      rw [MvPolynomial.mem_support_iff] at hm
      apply hm
      simp [g, hprod, c]
    have hm_f : m ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hfc
      apply hm
      rw [show g = f - MvPolynomial.monomial eTop c from by rw [← hprod]]
      rw [MvPolynomial.coeff_sub, hfc, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm_ne, sub_zero]
    have hdeg : ∑ i : Fin n, m i = ∑ i : Fin n, (d i - 1) := by
      rw [← Finsupp.degree_eq_sum]
      exact degree_eq_of_isHomogeneous hf hm_f
    by_contra hlt
    push Not at hlt
    have hle : ∀ i : Fin n, m i ≤ d i - 1 := fun i ↦ Nat.le_sub_one_of_lt (hlt i)
    have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), m i = d i - 1 :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hdeg
    apply hm_ne
    ext i
    exact heq i (Finset.mem_univ i)
  refine ⟨c, g, hg_mem, ?_, fun hf_not hc0 ↦ ?_⟩
  · simp [g]
  · apply hf_not
    have hfeq : f = g := by simp [g, hc0]
    rw [hfeq]
    exact hg_mem

/-! ### Quadratic monomial complete intersection specializations -/

/-- The Artinian quadratic monomial complete intersection ideal `(x_1^2, ..., x_n^2)` in
`MvPolynomial (Fin n) k`. -/
noncomputable abbrev quadraticIdeal (k : Type*) [CommSemiring k] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) k) :=
  monomialCIIdeal k (fun _ : Fin n ↦ 2)

/-- The Artinian quadratic monomial complete intersection quotient algebra
`k[x_1, ..., x_n] / (x_1^2, ..., x_n^2)`. -/
abbrev QuadraticCIQuotient (k : Type*) [CommRing k] (n : ℕ) :=
  MonomialCIQuotient k (fun _ : Fin n ↦ 2)

/-- The standard `ℕ`-grading on `QuadraticCIQuotient k n`. -/
noncomputable abbrev quadraticGrading (k : Type*) [CommRing k] (n : ℕ) :
    ℕ → Submodule k (QuadraticCIQuotient k n) :=
  monomialCIGrading k (fun _ : Fin n ↦ 2)

/-- The residue class of `x_1 + x_2 + ... + x_n` in `QuadraticCIQuotient k n`. -/
noncomputable abbrev quadraticLefschetzElem (k : Type*) [CommRing k] (n : ℕ) :
    QuadraticCIQuotient k n :=
  monomialCILefschetzElem k (fun _ : Fin n ↦ 2)

end MonomialCI

end Papers.arxiv_2211_13548
