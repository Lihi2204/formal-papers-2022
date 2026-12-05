module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactAbelianHardy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags

/-!
# Preliminaries, Generalized Semicharacters, and $(\mu;\nu)$-Hankel Operators

This module formalizes Section 2 (`arXiv:2208.06215v1`, `main.tex:99-185`) on compact Abelian
groups $G$ whose Pontryagin dual $\widehat{G}$ carries a translation-invariant total order,
building on the canonical Hardy spaces `HardySpace G` and `NegHardySpace G` from
`PaperLib.Analysis.Fourier.CompactAbelianHardy` under standard Lean axioms:

1. **Generalized semicharacters**: `IsSemiCharacter`, its unital characterization
   `isSemiCharacter_iff`, `IsSemiCharacter.toMonoidHom`, `isSemiCharacter_const_one`, and
   `isSemiCharacter_div`.
2. **Dense character span and $(\mu;\nu)$-Hankel operators**: the trigonometric span
   `hardyTrigSpan G` and its density `dense_hardyTrigSpan G`, positive-cone indexing helpers
   `posConeMulStrict` and `posConeStrictToPos`, the predicates `IsMuNuHankelOnSpan`,
   `IsMuNuHankel`, `IsMuHankel`, `IsMuHankelOnSpan`, `IsNuHankel`, and `IsNuHankelOnSpan`,
   density uniqueness (`eq_of_comp_hardyTrigSpan_eq`, `eq_of_isMuNuHankelOnSpan_dense`,
   `eq_of_isMuNuHankel_eq`), and the reduction `isMuNuHankel_iff_isMuHankel_div`.
3. **Rank-one operator identities**: properties `(i)`–`(iii)` for `InnerProductSpace.rankOne ℂ`
   (`rankOne_eq_smul_apply`, `comp_rankOne_comp`, `adjoint_rankOne`, `norm_rankOne_eq`).
4. **Definition 2 (`P_+`) source erratum**: the literal formula
   `def2LiteralHankel G φ` ($f \mapsto P_+(\varphi f)$) satisfies
   `projMinus G ∘L def2LiteralHankel G φ = 0` for every $\varphi$, and on `Circle` with the
   standard integer order (`def2_literal_counterexample`) we have
   `projMinus Circle (def2LiteralHankel Circle φ f) = 0` whereas the repaired operator
   `def2RepairedHankel` ($f \mapsto P_-(\varphi f)$) satisfies
   `projMinus Circle (Lp.multiplicationOperator φ f.1) ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Generalized Semicharacters and Positive-Cone Indexing -/

section SemiCharacters

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- A generalized semicharacter on the positive cone $\widehat{G}_+$ is a non-null multiplicative
map $\mu : \widehat{G}_+ \to \mathbb{C}$. -/
def IsSemiCharacter (μ : positiveCone G → ℂ) : Prop :=
  (∀ χ ψ : positiveCone G, μ (χ * ψ) = μ χ * μ ψ) ∧ ∃ χ : positiveCone G, μ χ ≠ 0

/-- Definitional unfolding of `IsSemiCharacter`. -/
theorem isSemiCharacter_def (μ : positiveCone G → ℂ) :
    IsSemiCharacter μ ↔
      (∀ χ ψ : positiveCone G, μ (χ * ψ) = μ χ * μ ψ) ∧ ∃ χ : positiveCone G, μ χ ≠ 0 := by
  rfl

/-- A map $\mu : \widehat{G}_+ \to \mathbb{C}$ is a generalized semicharacter iff $\mu(1) = 1$
and $\mu(\chi\psi) = \mu(\chi)\mu(\psi)$ for all $\chi, \psi \in \widehat{G}_+$. -/
@[simp]
theorem isSemiCharacter_iff (μ : positiveCone G → ℂ) :
    IsSemiCharacter μ ↔ μ 1 = 1 ∧ ∀ χ ψ : positiveCone G, μ (χ * ψ) = μ χ * μ ψ := by
  constructor
  · rintro ⟨hmul, χ₀, hχ₀⟩
    refine ⟨?_, hmul⟩
    exact (mul_left_cancel₀ hχ₀ (by rw [mul_one, ← hmul χ₀ 1, mul_one])).symm
  · rintro ⟨h1, hmul⟩
    exact ⟨hmul, 1, by rw [h1]; exact one_ne_zero⟩

/-- Every generalized semicharacter maps the identity character `1` to `1`. -/
theorem IsSemiCharacter.map_one {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ) :
    μ 1 = 1 :=
  ((isSemiCharacter_iff μ).mp hμ).1

/-- Every generalized semicharacter is multiplicative on `positiveCone G`. -/
theorem IsSemiCharacter.map_mul {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (χ ψ : positiveCone G) : μ (χ * ψ) = μ χ * μ ψ :=
  ((isSemiCharacter_def μ).mp hμ).1 χ ψ

/-- Bundle a generalized semicharacter as a monoid homomorphism `positiveCone G →* ℂ`. -/
def IsSemiCharacter.toMonoidHom {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ) :
    positiveCone G →* ℂ where
  toFun := μ
  map_one' := hμ.map_one
  map_mul' := hμ.map_mul

/-- Definitional unfolding of `IsSemiCharacter.toMonoidHom`. -/
theorem IsSemiCharacter.toMonoidHom_def {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ) :
    (hμ.toMonoidHom : positiveCone G → ℂ) = μ := by
  rfl

/-- Evaluation of `IsSemiCharacter.toMonoidHom`. -/
@[simp]
theorem IsSemiCharacter.toMonoidHom_apply {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (χ : positiveCone G) : hμ.toMonoidHom χ = μ χ := by
  rfl

/-- The constant map `1` on `positiveCone G` is a generalized semicharacter. -/
theorem isSemiCharacter_const_one :
    IsSemiCharacter (fun _ : positiveCone G ↦ (1 : ℂ)) :=
  (isSemiCharacter_iff _).mpr ⟨rfl, fun _ _ ↦ (one_mul 1).symm⟩

/-- The pointwise quotient `μ / ν` of two generalized semicharacters is a generalized
semicharacter whenever `ν` never vanishes on `positiveCone G`. -/
theorem isSemiCharacter_div {μ ν : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hν : IsSemiCharacter ν) (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0) :
    IsSemiCharacter (fun χ ↦ μ χ / ν χ) := by
  refine (isSemiCharacter_iff _).mpr ⟨?_, fun χ ψ ↦ ?_⟩
  · rw [hμ.map_one, hν.map_one, div_one]
  · rw [hμ.map_mul, hν.map_mul, div_eq_iff (mul_ne_zero (hν_ne χ) (hν_ne ψ)),
      show (μ χ / ν χ) * (μ ψ / ν ψ) * (ν χ * ν ψ) =
        ((μ χ / ν χ) * ν χ) * ((μ ψ / ν ψ) * ν ψ) by ring,
      div_mul_cancel₀ _ (hν_ne χ), div_mul_cancel₀ _ (hν_ne ψ)]

/-- Product of a nonnegative character $\chi \in \widehat{G}_+$ and a strictly positive
character $\xi > 1$ in the strictly positive cone. -/
def posConeMulStrict (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    {ζ : PontryaginDual G // 1 < ζ} :=
  ⟨χ.1 * ξ.1, lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.2))⟩

/-- Definitional unfolding of `posConeMulStrict`. -/
theorem posConeMulStrict_def (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    posConeMulStrict χ ξ =
      ⟨χ.1 * ξ.1,
        lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.2))⟩ := by
  rfl

/-- Coercion of `posConeMulStrict χ ξ` to `PontryaginDual G`. -/
@[simp]
theorem coe_posConeMulStrict (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    (posConeMulStrict χ ξ : PontryaginDual G) = χ.1 * ξ.1 := by
  rfl

/-- Inclusion of a strictly positive character $\xi > 1$ into `positiveCone G`. -/
def posConeStrictToPos (ξ : {ξ : PontryaginDual G // 1 < ξ}) : positiveCone G :=
  ⟨ξ.1, (mem_positiveCone_iff G ξ.1).mpr ξ.2.le⟩

/-- Definitional unfolding of `posConeStrictToPos`. -/
theorem posConeStrictToPos_def (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    posConeStrictToPos ξ = ⟨ξ.1, (mem_positiveCone_iff G ξ.1).mpr ξ.2.le⟩ := by
  rfl

/-- Coercion of `posConeStrictToPos ξ` to `PontryaginDual G`. -/
@[simp]
theorem coe_posConeStrictToPos (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    (posConeStrictToPos ξ : PontryaginDual G) = ξ.1 := by
  rfl

/-- Compatibility of `posConeStrictToPos` with `posConeMulStrict`. -/
@[simp]
theorem posConeStrictToPos_posConeMulStrict (χ : positiveCone G)
    (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    posConeStrictToPos (posConeMulStrict χ ξ) = χ * posConeStrictToPos ξ := by
  ext; rfl

end SemiCharacters

/-! ### 2. Dense Character Span and $(\mu;\nu)$-Hankel Operators -/

section HankelOperators

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- The algebraic $\mathbb{C}$-linear span $\mathrm{span}(X_+)$ of nonnegative characters inside
`HardySpace G`. -/
def hardyTrigSpan : Submodule ℂ (HardySpace G) :=
  Submodule.span ℂ (Set.range (hardyBasis G))

/-- Definitional unfolding of `hardyTrigSpan`. -/
theorem hardyTrigSpan_def :
    hardyTrigSpan G = Submodule.span ℂ (Set.range (hardyBasis G)) := by
  rfl

/-- The linear span `hardyTrigSpan G` is dense in `HardySpace G`. -/
theorem dense_hardyTrigSpan :
    Dense ((hardyTrigSpan G : Submodule ℂ (HardySpace G)) : Set (HardySpace G)) := by
  rw [hardyTrigSpan_def, Submodule.dense_iff_topologicalClosure_eq_top]
  exact (hardyBasis G).dense_span

variable {G}

/-- Every basis character `hardyBasis G χ` lies in `hardyTrigSpan G`. -/
@[simp]
theorem hardyBasis_mem_hardyTrigSpan (χ : positiveCone G) :
    hardyBasis G χ ∈ hardyTrigSpan G :=
  Submodule.subset_span ⟨χ, rfl⟩

/-- A linear operator $A : \mathrm{span}(X_+) \to H^2_-(G)$ is $(\mu;\nu)$-Hankel with symbol
$a$ if $\langle \overline{\xi}, A \chi \rangle$ equals
$\mu(\chi)\nu(\xi)a(\chi\xi)$ for all $\chi \in \widehat{G}_+$ and $\xi > 1$. -/
def IsMuNuHankelOnSpan (μ ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) : Prop :=
  ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
    ⟪negHardyBasis G ξ, A ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩⟫_ℂ =
      μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ)

/-- Definitional unfolding of `IsMuNuHankelOnSpan`. -/
theorem isMuNuHankelOnSpan_def (μ ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) :
    IsMuNuHankelOnSpan μ ν a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩⟫_ℂ =
          μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
  rfl

/-- Matrix-entry characterization of `IsMuNuHankelOnSpan`. -/
@[simp]
theorem isMuNuHankelOnSpan_iff (μ ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) :
    IsMuNuHankelOnSpan μ ν a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩⟫_ℂ =
          μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
  rfl

/-- A bounded linear operator $A : H^2(G) \to H^2_-(G)$ is $(\mu;\nu)$-Hankel with symbol $a$
if $\langle \overline{\xi}, A \chi \rangle = \mu(\chi)\nu(\xi)a(\chi\xi)$ for all
$\chi \in \widehat{G}_+$ and $\xi > 1$. -/
def IsMuNuHankel (μ ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) : Prop :=
  ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
    ⟪negHardyBasis G ξ, A (hardyBasis G χ)⟫_ℂ =
      μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ)

/-- Definitional unfolding of `IsMuNuHankel`. -/
theorem isMuNuHankel_def (μ ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsMuNuHankel μ ν a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A (hardyBasis G χ)⟫_ℂ =
          μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
  rfl

/-- Matrix-entry characterization of `IsMuNuHankel`. -/
@[simp]
theorem isMuNuHankel_iff (μ ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsMuNuHankel μ ν a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A (hardyBasis G χ)⟫_ℂ =
          μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
  rfl

/-- A bounded $\mu$-Hankel operator is a $(\mu;1)$-Hankel operator. -/
def IsMuHankel (μ : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) : Prop :=
  IsMuNuHankel μ (fun _ ↦ 1) a A

/-- Definitional unfolding of `IsMuHankel`. -/
theorem isMuHankel_def (μ : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsMuHankel μ a A ↔ IsMuNuHankel μ (fun _ ↦ 1) a A := by
  rfl

/-- Matrix-entry characterization of `IsMuHankel`. -/
@[simp]
theorem isMuHankel_iff (μ : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsMuHankel μ a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A (hardyBasis G χ)⟫_ℂ = μ χ * a (posConeMulStrict χ ξ) := by
  simp [isMuHankel_def]

/-- A linear operator on `hardyTrigSpan G` is $\mu$-Hankel if it is $(\mu;1)$-Hankel. -/
def IsMuHankelOnSpan (μ : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) : Prop :=
  IsMuNuHankelOnSpan μ (fun _ ↦ 1) a A

/-- Definitional unfolding of `IsMuHankelOnSpan`. -/
theorem isMuHankelOnSpan_def (μ : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) :
    IsMuHankelOnSpan μ a A ↔ IsMuNuHankelOnSpan μ (fun _ ↦ 1) a A := by
  rfl

/-- Matrix-entry characterization of `IsMuHankelOnSpan`. -/
@[simp]
theorem isMuHankelOnSpan_iff (μ : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) :
    IsMuHankelOnSpan μ a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩⟫_ℂ =
          μ χ * a (posConeMulStrict χ ξ) := by
  simp [isMuHankelOnSpan_def]

/-- A bounded $\nu$-Hankel operator is a $(1;\nu)$-Hankel operator. -/
def IsNuHankel (ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) : Prop :=
  IsMuNuHankel (fun _ ↦ 1) ν a A

/-- Definitional unfolding of `IsNuHankel`. -/
theorem isNuHankel_def (ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsNuHankel ν a A ↔ IsMuNuHankel (fun _ ↦ 1) ν a A := by
  rfl

/-- Matrix-entry characterization of `IsNuHankel`. -/
@[simp]
theorem isNuHankel_iff (ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsNuHankel ν a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A (hardyBasis G χ)⟫_ℂ =
          ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
  simp [isNuHankel_def]

/-- A linear operator on `hardyTrigSpan G` is $\nu$-Hankel if it is $(1;\nu)$-Hankel. -/
def IsNuHankelOnSpan (ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) : Prop :=
  IsMuNuHankelOnSpan (fun _ ↦ 1) ν a A

/-- Definitional unfolding of `IsNuHankelOnSpan`. -/
theorem isNuHankelOnSpan_def (ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) :
    IsNuHankelOnSpan ν a A ↔ IsMuNuHankelOnSpan (fun _ ↦ 1) ν a A := by
  rfl

/-- Matrix-entry characterization of `IsNuHankelOnSpan`. -/
@[simp]
theorem isNuHankelOnSpan_iff (ν : positiveCone G → ℂ)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ)
    (A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) :
    IsNuHankelOnSpan ν a A ↔
      ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, A ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩⟫_ℂ =
          ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
  simp [isNuHankelOnSpan_def]

/-- A bounded operator $A$ is $(\mu;\nu)$-Hankel iff its restriction to `hardyTrigSpan G` is
$(\mu;\nu)$-Hankel. -/
theorem isMuNuHankel_iff_isMuNuHankelOnSpan {μ ν : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G} :
    IsMuNuHankel μ ν a A ↔
      IsMuNuHankelOnSpan μ ν a (A.toLinearMap.comp (hardyTrigSpan G).subtype) := by
  simp [isMuNuHankel_iff, isMuNuHankelOnSpan_iff]

/-- A bounded operator $A$ is $\mu$-Hankel iff its restriction to `hardyTrigSpan G` is
$\mu$-Hankel. -/
theorem isMuHankel_iff_isMuHankelOnSpan {μ : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G} :
    IsMuHankel μ a A ↔
      IsMuHankelOnSpan μ a (A.toLinearMap.comp (hardyTrigSpan G).subtype) := by
  simp [isMuHankel_iff, isMuHankelOnSpan_iff]

/-- A bounded operator $A$ is $\nu$-Hankel iff its restriction to `hardyTrigSpan G` is
$\nu$-Hankel. -/
theorem isNuHankel_iff_isNuHankelOnSpan {ν : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G} :
    IsNuHankel ν a A ↔
      IsNuHankelOnSpan ν a (A.toLinearMap.comp (hardyTrigSpan G).subtype) := by
  simp [isNuHankel_iff, isNuHankelOnSpan_iff]

/-- Two bounded operators from `HardySpace G` to `NegHardySpace G` extending the same linear map
on `hardyTrigSpan G` are equal. -/
theorem eq_of_comp_hardyTrigSpan_eq {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    {A₁ A₂ : HardySpace G →L[ℂ] NegHardySpace G}
    (h₁ : A₁.toLinearMap.comp (hardyTrigSpan G).subtype = A₀)
    (h₂ : A₂.toLinearMap.comp (hardyTrigSpan G).subtype = A₀) :
    A₁ = A₂ := by
  refine ContinuousLinearMap.ext_on (by
    rw [← hardyTrigSpan_def]
    exact dense_hardyTrigSpan G) ?_
  rintro _ ⟨χ, rfl⟩
  have h1 := LinearMap.congr_fun h₁ ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩
  have h2 := LinearMap.congr_fun h₂ ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩
  exact h1.trans h2.symm

/-- Two bounded operators from `HardySpace G` to `NegHardySpace G` with identical matrix entries
with respect to `hardyBasis G` and `negHardyBasis G` are equal. -/
theorem eq_of_hardyBasis_inner_eq {A₁ A₂ : HardySpace G →L[ℂ] NegHardySpace G}
    (h : ∀ (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
      ⟪negHardyBasis G ξ, A₁ (hardyBasis G χ)⟫_ℂ =
        ⟪negHardyBasis G ξ, A₂ (hardyBasis G χ)⟫_ℂ) :
    A₁ = A₂ := by
  refine ContinuousLinearMap.ext_on (by
    rw [← hardyTrigSpan_def]
    exact dense_hardyTrigSpan G) ?_
  rintro _ ⟨χ, rfl⟩
  apply (negHardyBasis G).repr.injective
  apply lp.ext
  funext ξ
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  exact h χ ξ

/-- Two bounded operators whose restrictions to `hardyTrigSpan G` satisfy `IsMuNuHankelOnSpan`
with the same parameters are equal. -/
theorem eq_of_isMuNuHankelOnSpan_dense {μ ν : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    {A₁ A₂ : HardySpace G →L[ℂ] NegHardySpace G}
    (h₁ : IsMuNuHankelOnSpan μ ν a (A₁.toLinearMap.comp (hardyTrigSpan G).subtype))
    (h₂ : IsMuNuHankelOnSpan μ ν a (A₂.toLinearMap.comp (hardyTrigSpan G).subtype)) :
    A₁ = A₂ := by
  refine eq_of_hardyBasis_inner_eq fun χ ξ ↦ ?_
  have h1 := (isMuNuHankelOnSpan_iff _ _ _ _).mp h₁ χ ξ
  have h2 := (isMuNuHankelOnSpan_iff _ _ _ _).mp h₂ χ ξ
  simpa using h1.trans h2.symm

/-- Two bounded $(\mu;\nu)$-Hankel operators with the same symbol $a$ are equal. -/
theorem eq_of_isMuNuHankel_eq {μ ν : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    {A₁ A₂ : HardySpace G →L[ℂ] NegHardySpace G}
    (h₁ : IsMuNuHankel μ ν a A₁) (h₂ : IsMuNuHankel μ ν a A₂) :
    A₁ = A₂ :=
  eq_of_isMuNuHankelOnSpan_dense
    (isMuNuHankel_iff_isMuNuHankelOnSpan.mp h₁)
    (isMuNuHankel_iff_isMuNuHankelOnSpan.mp h₂)

/-- Reduction of $(\mu;\nu)$-Hankel operators on `hardyTrigSpan G` to $\mu/\nu$-Hankel operators
when $\nu$ is a nonvanishing generalized semicharacter. -/
theorem isMuNuHankelOnSpan_iff_isMuHankelOnSpan_div {μ ν : positiveCone G → ℂ}
    (hν : IsSemiCharacter ν) (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G} :
    IsMuNuHankelOnSpan μ ν a A ↔
      IsMuHankelOnSpan (fun χ ↦ μ χ / ν χ) (fun ξ ↦ a ξ * ν (posConeStrictToPos ξ)) A := by
  simp only [isMuNuHankelOnSpan_iff, isMuHankelOnSpan_iff, posConeStrictToPos_posConeMulStrict,
    hν.map_mul]
  refine forall₂_congr fun χ ξ ↦ ?_
  have hmul : (μ χ / ν χ) * (a (posConeMulStrict χ ξ) * (ν χ * ν (posConeStrictToPos ξ))) =
      μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
    rw [show (μ χ / ν χ) * (a (posConeMulStrict χ ξ) * (ν χ * ν (posConeStrictToPos ξ))) =
        ((μ χ / ν χ) * ν χ) * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) by ring,
      div_mul_cancel₀ _ (hν_ne χ)]
  rw [hmul]

/-- Reduction of bounded $(\mu;\nu)$-Hankel operators to bounded $\mu/\nu$-Hankel operators
when $\nu$ is a nonvanishing generalized semicharacter: $A_{(\mu;\nu),a} = A_{\mu/\nu, a\nu}$. -/
theorem isMuNuHankel_iff_isMuHankel_div {μ ν : positiveCone G → ℂ}
    (hν : IsSemiCharacter ν) (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G} :
    IsMuNuHankel μ ν a A ↔
      IsMuHankel (fun χ ↦ μ χ / ν χ) (fun ξ ↦ a ξ * ν (posConeStrictToPos ξ)) A := by
  simp only [isMuNuHankel_iff, isMuHankel_iff, posConeStrictToPos_posConeMulStrict, hν.map_mul]
  refine forall₂_congr fun χ ξ ↦ ?_
  have hmul : (μ χ / ν χ) * (a (posConeMulStrict χ ξ) * (ν χ * ν (posConeStrictToPos ξ))) =
      μ χ * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) := by
    rw [show (μ χ / ν χ) * (a (posConeMulStrict χ ξ) * (ν χ * ν (posConeStrictToPos ξ))) =
        ((μ χ / ν χ) * ν χ) * ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ) by ring,
      div_mul_cancel₀ _ (hν_ne χ)]
  rw [hmul]

end HankelOperators

/-! ### 3. Rank-One Operator Properties -/

section RankOne

variable {H₁ H₁' H₂ H₂' : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁']
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']

/-- Action of a rank-one operator `(f ⊗ y) x = ⟪y, x⟫_ℂ • f`. -/
theorem rankOne_eq_smul_apply (f : H₂) (y : H₁) (x : H₁) :
    InnerProductSpace.rankOne ℂ f y x = ⟪y, x⟫_ℂ • f :=
  InnerProductSpace.rankOne_apply f y x

/-- Left and right composition of a rank-one operator:
$A (f \otimes y) B = (A f) \otimes (B^* y)$. -/
theorem comp_rankOne_comp [CompleteSpace H₁] [CompleteSpace H₁']
    (A : H₂ →L[ℂ] H₂') (f : H₂) (y : H₁) (B : H₁' →L[ℂ] H₁) :
    A ∘L InnerProductSpace.rankOne ℂ f y ∘L B =
      InnerProductSpace.rankOne ℂ (A f) (ContinuousLinearMap.adjoint B y) := by
  rw [InnerProductSpace.rankOne_comp, InnerProductSpace.comp_rankOne]

/-- Adjoint of a rank-one operator: $(f \otimes y)^* = y \otimes f$. -/
theorem adjoint_rankOne [CompleteSpace H₁] [CompleteSpace H₂] (f : H₂) (y : H₁) :
    ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ f y) =
      InnerProductSpace.rankOne ℂ y f :=
  InnerProductSpace.adjoint_rankOne f y

/-- Operator norm of a rank-one operator: $\|f \otimes y\| = \|f\| \|y\|$. -/
theorem norm_rankOne_eq (f : H₂) (y : H₁) :
    ‖InnerProductSpace.rankOne ℂ f y‖ = ‖f‖ * ‖y‖ :=
  InnerProductSpace.norm_rankOne f y

end RankOne

/-! ### 4. Definition 2 (`P_+`) Source Discrepancy and Repair -/

section Def2Erratum

section GeneralGroup

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]

/-- Literal positive-projection operator $f \mapsto P_+(\varphi f)$ mapping $H^2(G)$ into
$L^2(G, \mu_G)$. Its image lies in $H^2(G)$ rather than $H^2_-(G)$. -/
def def2LiteralHankel (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    HardySpace G →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  (hardySubmodule G).subtypeL ∘L projPlus G ∘L Lp.multiplicationOperator φ ∘L
    (hardySubmodule G).subtypeL

/-- Definitional unfolding of `def2LiteralHankel`. -/
theorem def2LiteralHankel_def (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    def2LiteralHankel G φ =
      (hardySubmodule G).subtypeL ∘L projPlus G ∘L Lp.multiplicationOperator φ ∘L
        (hardySubmodule G).subtypeL := by
  rfl

/-- The repaired Hankel operator $H_\varphi : H^2(G) \to H^2_-(G)$ defined by
$H_\varphi f = P_-(\varphi f)$ for $\varphi \in L^\infty(G, \mu_G)$. -/
def def2RepairedHankel (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    HardySpace G →L[ℂ] NegHardySpace G :=
  projMinus G ∘L Lp.multiplicationOperator φ ∘L (hardySubmodule G).subtypeL

/-- Definitional unfolding of `def2RepairedHankel`. -/
theorem def2RepairedHankel_def (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    def2RepairedHankel G φ =
      projMinus G ∘L Lp.multiplicationOperator φ ∘L (hardySubmodule G).subtypeL := by
  rfl

variable {G}

/-- Pointwise evaluation of `def2LiteralHankel G φ`. -/
@[simp]
theorem def2LiteralHankel_apply (φ : Lp ℂ ∞ (TauCeti.haarProb G)) (f : HardySpace G) :
    def2LiteralHankel G φ f =
      ((projPlus G (Lp.multiplicationOperator φ f.1) : HardySpace G) :
        Lp ℂ 2 (TauCeti.haarProb G)) := by
  rfl

/-- The `H^2_-(G)` projection of `def2LiteralHankel G φ` vanishes identically for every
symbol $\varphi \in L^\infty(G, \mu_G)$. -/
theorem projMinus_def2LiteralHankel_eq_zero (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    projMinus G ∘L def2LiteralHankel G φ = 0 := by
  ext f
  rw [ContinuousLinearMap.comp_apply, zero_apply, def2LiteralHankel_apply]
  have hmem :
      (projPlus G (Lp.multiplicationOperator φ f.1) : Lp ℂ 2 (TauCeti.haarProb G)) ∈
        (negHardySubmodule G)ᗮ := by
    rw [negHardySubmodule_def]
    exact (hardySubmodule G).le_orthogonal_orthogonal (Subtype.coe_prop _)
  rw [projMinus_def, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hmem]

/-- Pointwise evaluation of `def2RepairedHankel G φ`. -/
@[simp]
theorem def2RepairedHankel_apply (φ : Lp ℂ ∞ (TauCeti.haarProb G)) (f : HardySpace G) :
    def2RepairedHankel G φ f = projMinus G (Lp.multiplicationOperator φ f.1) := by
  rfl

/-- The repaired Hankel operator `def2RepairedHankel G φ` is a $1$-Hankel operator with symbol
$\xi \mapsto \widehat{\varphi}(\xi^{-1})$. -/
theorem isMuHankel_def2RepairedHankel [IsOrderedMonoid (PontryaginDual G)]
    (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    IsMuHankel (fun _ ↦ (1 : ℂ))
      (fun ξ ↦ PontryaginDual.fourierCoeff (φ : G → ℂ) ξ.1⁻¹) (def2RepairedHankel G φ) := by
  rw [isMuHankel_iff]
  intro χ ξ
  rw [def2RepairedHankel_apply, one_mul, projMinus_def,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, coe_negHardyBasis, coe_hardyBasis,
    L2.inner_def, PontryaginDual.fourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [PontryaginDual.coeFn_toLp ξ.1⁻¹,
    Lp.multiplicationOperator_ae φ (PontryaginDual.toLp χ.1),
    PontryaginDual.coeFn_toLp χ.1] with g hξ hm hχ
  rw [RCLike.inner_apply, hm, hξ, smul_eq_mul, hχ, coe_posConeMulStrict]
  have h1 : (starRingEnd ℂ) ((ξ.1⁻¹ g : Circle) : ℂ) = (ξ.1 g : ℂ) := by
    rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
  have h2 : star (((χ.1 * ξ.1)⁻¹ g : Circle) : ℂ) = (χ.1 g : ℂ) * (ξ.1 g : ℂ) := by
    rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star,
      PontryaginDual.mul_apply, Circle.coe_mul]
  rw [h1, h2]
  ring

end GeneralGroup

/-- On `Circle`, under any translation-invariant total dual order making `zpowHom (-1) < 1`,
`def2LiteralHankel` vanishes on `1 ∈ H²(Circle)` under `P_-`, whereas the repaired operator
`P_-(φ · 1)` is nonzero for `φ = charToLinfty (zpowHom (-1))`. -/
theorem def2_literal_counterexample_of_lt (ord : LinearOrder (PontryaginDual Circle))
    (hord : let _ := ord; IsOrderedMonoid (PontryaginDual Circle))
    (hneg : let _ := ord; PontryaginDual.zpowHom (-1) < 1) :
    let _ := ord
    let _ := hord
    let φ : Lp ℂ ∞ (TauCeti.haarProb Circle) := charToLinfty (PontryaginDual.zpowHom (-1))
    let f : HardySpace Circle := hardyBasis Circle 1
    projMinus Circle (def2LiteralHankel Circle φ f) = 0 ∧
      projMinus Circle (Lp.multiplicationOperator φ f.1) ≠ 0 := by
  let _ := ord
  let _ := hord
  dsimp only
  refine ⟨?_, ?_⟩
  · have h0 := congrArg (fun T : HardySpace Circle →L[ℂ] NegHardySpace Circle ↦
        T (hardyBasis Circle 1))
      (projMinus_def2LiteralHankel_eq_zero (charToLinfty (PontryaginDual.zpowHom (-1))))
    simpa using h0
  · intro hzero
    have hmul : Lp.multiplicationOperator (charToLinfty (PontryaginDual.zpowHom (-1)))
        (hardyBasis Circle 1 : Lp ℂ 2 (TauCeti.haarProb Circle)) =
        PontryaginDual.toLp (PontryaginDual.zpowHom (-1)) := by
      rw [coe_hardyBasis, ← bilateralShift_def, bilateralShift_toLp, OneMemClass.coe_one, mul_one]
    rw [hmul] at hzero
    have hmem : PontryaginDual.toLp (PontryaginDual.zpowHom (-1)) ∈ negHardySubmodule Circle :=
      toLp_mem_negHardySubmodule hneg
    have hfix : projMinus Circle (PontryaginDual.toLp (PontryaginDual.zpowHom (-1))) =
        ⟨PontryaginDual.toLp (PontryaginDual.zpowHom (-1)), hmem⟩ :=
      projMinus_mem_subspace_eq_self ⟨_, hmem⟩
    rw [hfix] at hzero
    have hcoe : PontryaginDual.toLp (PontryaginDual.zpowHom (-1)) = 0 :=
      congrArg Subtype.val hzero
    have hnorm := PontryaginDual.orthonormal_toLp.norm_eq_one (PontryaginDual.zpowHom (-1))
    rw [hcoe, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- Concrete counterexample on `Circle` equipped with the standard integer-exponent dual order
induced by `PontryaginDual.zpowEquiv`: `def2LiteralHankel` collapses to zero under `P_-`,
whereas `P_-(φ · 1)` is nonzero. -/
theorem def2_literal_counterexample :
    ∃ (ord : LinearOrder (PontryaginDual Circle)) (hord : IsOrderedMonoid (PontryaginDual Circle)),
      let _ := ord
      let _ := hord
      PontryaginDual.zpowHom (-1) < 1 ∧
        let φ : Lp ℂ ∞ (TauCeti.haarProb Circle) := charToLinfty (PontryaginDual.zpowHom (-1))
        let f : HardySpace Circle := hardyBasis Circle 1
        projMinus Circle (def2LiteralHankel Circle φ f) = 0 ∧
          projMinus Circle (Lp.multiplicationOperator φ f.1) ≠ 0 := by
  let ord : LinearOrder (PontryaginDual Circle) := LinearOrder.lift'
    (fun χ : PontryaginDual Circle ↦ Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm χ))
    (Multiplicative.toAdd.injective.comp PontryaginDual.zpowEquiv.symm.injective)
  let _ := ord
  have hord : IsOrderedMonoid (PontryaginDual Circle) :=
    { mul_le_mul_left := fun a b hab c ↦ by
        change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (a * c)) ≤
          Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (b * c))
        simp only [map_mul, toAdd_mul]
        exact add_le_add hab le_rfl }
  have hsym (k : ℤ) : PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom k) =
      Multiplicative.ofAdd k :=
    PontryaginDual.zpowEquiv.symm_apply_eq.mpr <|
      PontryaginDual.ext fun z ↦ by
        rw [PontryaginDual.zpowEquiv_apply, toAdd_ofAdd, PontryaginDual.zpowHom_apply]
  have hneg : PontryaginDual.zpowHom (-1) < 1 := by
    rw [← PontryaginDual.zpowHom_zero]
    change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom (-1))) <
      Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom 0))
    rw [hsym (-1), hsym 0, toAdd_ofAdd, toAdd_ofAdd]
    norm_num
  exact ⟨ord, hord, hneg, def2_literal_counterexample_of_lt ord hord hneg⟩

end Def2Erratum

end Papers.arxiv_2208_06215
