module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Burdzy, Adam J. Ostaszewski,
   "Freezing in space-time: A functional equation linked with a PDE system", arXiv:2205.03141,
   https://arxiv.org/abs/2205.03141, DOI: https://doi.org/10.1016/j.jmaa.2023.127018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.IntervalInvolution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Freezing Functional Equation: Core Definitions and Symmetries

Foundational definitions, involution correspondence, Gołąb–Schinzel comparison, and elementary
scaling, shift, and reflection symmetries for the composite single-variable functional equation
$$F(x + F(x)) = -F(x)$$
from Sections 1 and 2 of Burdzy and Ostaszewski, *"Freezing in space-time: A functional equation
linked with a PDE system"* (`arXiv:2205.03141`).

## Main declarations

- `freezingAssocMap`, `freezingOfInvolution`:
  the bijective correspondence between $F \colon \mathbb{R} \to \mathbb{R}$ and
  $\varphi(x) = x + F(x)$ with inverse $F(x) = \varphi(x) - x$.
- `SolvesFreezingEqOn`, `IsFreezingEqOn`, `IsFreezingEq`:
  pointwise solutions of $F(x + F(x)) = -F(x)$ on $S \subseteq \mathbb{R}$, domain-invariant
  solutions on $A \subseteq \mathbb{R}$ (`x ∈ A → x + F x ∈ A`), and global solutions on `ℝ`,
  together with `isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap` and automatic dual
  satisfaction on `freezingAssocMap F '' S`.
- `IsGolabSchinzel`, `isGolabSchinzel_zero`, `isGolabSchinzel_one_add_mul`,
  `isGolabSchinzel_max_one_add_mul`,
  `IsGolabSchinzel.isFreezingEq_of_apply_one_eq_neg_one`,
  `isFreezingEq_one_add_mul_iff`:
  the Gołąb–Schinzel functional equation `(1.2)`, its three continuous solution families, and
  the special solution $F_{-2}(x) = 1 - 2x$ solving `(1.1)`.
- `freezingScale`, `freezingShift`, `freezingReflect`,
  `IsFreezingEqOn.freezingScale`, `IsFreezingEqOn.freezingShift`,
  `IsFreezingEqOn.freezingReflect`:
  conjugacy/scaling, shift, and reflection invariance (Lemma 2.6).

## Source correspondence

- `main.tex`:
  - Section 1 (Eq. (1.1), lines 138–142; Eq. (1.2), lines 145–150).
  - Section 2, lines 162–169 ($\varphi(x) = x + F(x)$ and zero witness) and Lemma 2.6
    (lines 242–261).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Proposition 2.1(v),
Proposition 2.5, and Theorem 4.1).
-/

public section

namespace Papers.arxiv_2205_03141

open Real

section CoreDefinitions

/-- The associated map $\varphi(x) = x + F(x)$ attached to a function $F \colon \mathbb{R} \to
\mathbb{R}$ in connection with the functional equation $F(x + F(x)) = -F(x)$. -/
@[expose, nolint defsWithUnderscore]
def freezingAssocMap (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  x + F x

/-- Definitional unfolding of `freezingAssocMap`. -/
theorem freezingAssocMap_def (F : ℝ → ℝ) :
    freezingAssocMap F = fun x ↦ x + F x :=
  rfl

/-- Pointwise evaluation of `freezingAssocMap`. -/
@[simp, grind =]
theorem freezingAssocMap_apply (F : ℝ → ℝ) (x : ℝ) :
    freezingAssocMap F x = x + F x :=
  rfl

/-- Reconstruction $F(x) = \varphi(x) - x$ of a candidate solution to $F(x + F(x)) = -F(x)$ from
an involution $\varphi \colon \mathbb{R} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def freezingOfInvolution (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  φ x - x

/-- Definitional unfolding of `freezingOfInvolution`. -/
theorem freezingOfInvolution_def (φ : ℝ → ℝ) :
    freezingOfInvolution φ = fun x ↦ φ x - x :=
  rfl

/-- Pointwise evaluation of `freezingOfInvolution`. -/
@[simp, grind =]
theorem freezingOfInvolution_apply (φ : ℝ → ℝ) (x : ℝ) :
    freezingOfInvolution φ x = φ x - x :=
  rfl

/-- Taking `freezingAssocMap` of `freezingOfInvolution φ` recovers `φ`. -/
@[simp]
theorem freezingAssocMap_freezingOfInvolution (φ : ℝ → ℝ) :
    freezingAssocMap (freezingOfInvolution φ) = φ := by
  ext x
  simp [freezingAssocMap, freezingOfInvolution]

/-- Taking `freezingOfInvolution` of `freezingAssocMap F` recovers `F`. -/
@[simp]
theorem freezingOfInvolution_freezingAssocMap (F : ℝ → ℝ) :
    freezingOfInvolution (freezingAssocMap F) = F := by
  ext x
  simp [freezingAssocMap, freezingOfInvolution]

/-- A function $F \colon \mathbb{R} \to \mathbb{R}$ solves the freezing functional equation
$F(x + F(x)) = -F(x)$ pointwise on a subset $S \subseteq \mathbb{R}$ (allowing the image
$x + F(x)$ to lie outside $S$, as in Proposition 2.1 when $J = \varphi(I)$ is disjoint from $I$). -/
@[expose, nolint defsWithUnderscore]
def SolvesFreezingEqOn (F : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, F (x + F x) = -F x

/-- Definitional unfolding of `SolvesFreezingEqOn`. -/
theorem solvesFreezingEqOn_def (F : ℝ → ℝ) (S : Set ℝ) :
    SolvesFreezingEqOn F S = ∀ x ∈ S, F (x + F x) = -F x :=
  rfl

/-- Pointwise characterization of `SolvesFreezingEqOn`. -/
@[simp, grind =]
theorem solvesFreezingEqOn_iff {F : ℝ → ℝ} {S : Set ℝ} :
    SolvesFreezingEqOn F S ↔ ∀ x ∈ S, F (x + F x) = -F x :=
  Iff.rfl

/-- Monotonicity of `SolvesFreezingEqOn` with respect to set inclusion. -/
theorem SolvesFreezingEqOn.mono {F : ℝ → ℝ} {S T : Set ℝ} (h : SolvesFreezingEqOn F T)
    (hST : S ⊆ T) : SolvesFreezingEqOn F S :=
  fun x hx ↦ h x (hST hx)

/-- Union closure for `SolvesFreezingEqOn`. -/
theorem SolvesFreezingEqOn.union {F : ℝ → ℝ} {S T : Set ℝ} (hS : SolvesFreezingEqOn F S)
    (hT : SolvesFreezingEqOn F T) : SolvesFreezingEqOn F (S ∪ T) := by
  rintro x (hx | hx)
  · exact hS x hx
  · exact hT x hx

/-- If $F(x + F(x)) = -F(x)$ holds for $x \in S$, then $\varphi(\varphi(x)) = x$ for $x \in S$,
where $\varphi(x) = x + F(x)$. -/
theorem SolvesFreezingEqOn.freezingAssocMap_apply_apply {F : ℝ → ℝ} {S : Set ℝ}
    (hF : SolvesFreezingEqOn F S) {x : ℝ} (hx : x ∈ S) :
    freezingAssocMap F (freezingAssocMap F x) = x := by
  simp only [freezingAssocMap_apply]
  linarith [hF x hx]

/-- If $F$ solves $F(x + F(x)) = -F(x)$ pointwise on $S$, then $F$ also solves
$F(z + F(z)) = -F(z)$ pointwise on $J = \varphi '' S$ and $\varphi(z) \in S$ for all $z \in J$. -/
theorem SolvesFreezingEqOn.image_freezingAssocMap {F : ℝ → ℝ} {S : Set ℝ}
    (hF : SolvesFreezingEqOn F S) :
    SolvesFreezingEqOn F (freezingAssocMap F '' S) := by
  rintro z ⟨x, hx, rfl⟩
  have h1 : F (x + F x) = -F x := hF x hx
  have h2 : x + F x + F (x + F x) = x := by linarith
  rw [freezingAssocMap_apply, h2, h1, neg_neg]

/-- If $F$ solves $F(x + F(x)) = -F(x)$ pointwise on $S$, then $\varphi(x) = x + F(x)$ is an
involution on $S \cup \varphi '' S$. -/
theorem SolvesFreezingEqOn.isInvolutionOn_union_image {F : ℝ → ℝ} {S : Set ℝ}
    (hF : SolvesFreezingEqOn F S) :
    IsInvolutionOn (freezingAssocMap F) (S ∪ freezingAssocMap F '' S) := by
  refine ⟨?_, ?_⟩
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · exact Or.inr ⟨z, hz, rfl⟩
    · left
      rw [hF.freezingAssocMap_apply_apply hx]
      exact hx
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · exact hF.freezingAssocMap_apply_apply hz
    · exact (hF.image_freezingAssocMap).freezingAssocMap_apply_apply ⟨x, hx, rfl⟩

/-- A function $F \colon \mathbb{R} \to \mathbb{R}$ is a domain-invariant solution of the freezing
functional equation on $A \subseteq \mathbb{R}$ if $x + F(x) \in A$ and $F(x + F(x)) = -F(x)$ for
every $x \in A$. -/
@[expose, nolint defsWithUnderscore]
def IsFreezingEqOn (F : ℝ → ℝ) (A : Set ℝ) : Prop :=
  Set.MapsTo (freezingAssocMap F) A A ∧ ∀ x ∈ A, F (x + F x) = -F x

/-- Definitional unfolding of `IsFreezingEqOn`. -/
theorem isFreezingEqOn_def (F : ℝ → ℝ) (A : Set ℝ) :
    IsFreezingEqOn F A = (Set.MapsTo (freezingAssocMap F) A A ∧ ∀ x ∈ A, F (x + F x) = -F x) :=
  rfl

/-- Characterization of `IsFreezingEqOn`. -/
@[simp, grind =]
theorem isFreezingEqOn_iff {F : ℝ → ℝ} {A : Set ℝ} :
    IsFreezingEqOn F A ↔ Set.MapsTo (freezingAssocMap F) A A ∧ ∀ x ∈ A, F (x + F x) = -F x :=
  Iff.rfl

/-- Domain invariance of `freezingAssocMap F` from `IsFreezingEqOn F A`. -/
theorem IsFreezingEqOn.mapsTo {F : ℝ → ℝ} {A : Set ℝ} (h : IsFreezingEqOn F A) :
    Set.MapsTo (freezingAssocMap F) A A :=
  h.1

/-- Underlying pointwise equation from `IsFreezingEqOn F A`. -/
theorem IsFreezingEqOn.solvesFreezingEqOn {F : ℝ → ℝ} {A : Set ℝ} (h : IsFreezingEqOn F A) :
    SolvesFreezingEqOn F A :=
  h.2

/-- Exact equivalence between `IsFreezingEqOn F A` and `IsInvolutionOn (freezingAssocMap F) A`. -/
theorem isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap {F : ℝ → ℝ} {A : Set ℝ} :
    IsFreezingEqOn F A ↔ IsInvolutionOn (freezingAssocMap F) A := by
  simp only [isFreezingEqOn_iff, isInvolutionOn_iff, freezingAssocMap_apply]
  refine ⟨fun ⟨hM, hE⟩ ↦ ⟨hM, fun x hx ↦ by linarith [hE x hx]⟩,
    fun ⟨hM, hI⟩ ↦ ⟨hM, fun x hx ↦ by linarith [hI x hx]⟩⟩

/-- Exact equivalence for `freezingOfInvolution φ`: `IsFreezingEqOn (freezingOfInvolution φ) A`
holds if and only if `φ` is an involution on `A`. -/
theorem isFreezingEqOn_freezingOfInvolution_iff {φ : ℝ → ℝ} {A : Set ℝ} :
    IsFreezingEqOn (freezingOfInvolution φ) A ↔ IsInvolutionOn φ A := by
  rw [isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap, freezingAssocMap_freezingOfInvolution]

/-- A function $F \colon \mathbb{R} \to \mathbb{R}$ solves the freezing functional equation
globally on $\mathbb{R}$ if $F(x + F(x)) = -F(x)$ for all $x \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsFreezingEq (F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, F (x + F x) = -F x

/-- Definitional unfolding of `IsFreezingEq`. -/
theorem isFreezingEq_def (F : ℝ → ℝ) :
    IsFreezingEq F = ∀ x : ℝ, F (x + F x) = -F x :=
  rfl

/-- Pointwise characterization of `IsFreezingEq`. -/
@[simp, grind =]
theorem isFreezingEq_iff {F : ℝ → ℝ} :
    IsFreezingEq F ↔ ∀ x : ℝ, F (x + F x) = -F x :=
  Iff.rfl

/-- Equivalence of `IsFreezingEq F` with `IsFreezingEqOn F Set.univ`. -/
theorem isFreezingEq_iff_isFreezingEqOn_univ {F : ℝ → ℝ} :
    IsFreezingEq F ↔ IsFreezingEqOn F Set.univ := by
  simp [IsFreezingEq, IsFreezingEqOn, Set.MapsTo]

/-- Equivalence of `IsFreezingEq F` with `SolvesFreezingEqOn F Set.univ`. -/
theorem isFreezingEq_iff_solvesFreezingEqOn_univ {F : ℝ → ℝ} :
    IsFreezingEq F ↔ SolvesFreezingEqOn F Set.univ := by
  simp [IsFreezingEq, SolvesFreezingEqOn]

/-- A global solution `IsFreezingEq F` restricts to `SolvesFreezingEqOn F S` on every subset `S`. -/
theorem IsFreezingEq.solvesFreezingEqOn {F : ℝ → ℝ} (hF : IsFreezingEq F) (S : Set ℝ) :
    SolvesFreezingEqOn F S :=
  fun x _ ↦ hF x

/-- The zero function $F \equiv 0$ solves $F(x + F(x)) = -F(x)$ on $\mathbb{R}$
(Section 2, line 163). -/
theorem isFreezingEq_zero : IsFreezingEq 0 := by
  intro x
  simp

/-- The constant one function $F \equiv 1$ does not solve $F(x + F(x)) = -F(x)$ on $\mathbb{R}$. -/
theorem not_isFreezingEq_const_one : ¬ IsFreezingEq (fun _ ↦ (1 : ℝ)) := by
  intro h
  have h0 := h 0
  norm_num at h0

end CoreDefinitions

section GolabSchinzel

/-- A function $F \colon \mathbb{R} \to \mathbb{R}$ satisfies the **Gołąb–Schinzel functional
equation** (Section 1, equation `(1.2)`) if $F(x + y F(x)) = F(x) F(y)$ for all
$x, y \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsGolabSchinzel (F : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, F (x + y * F x) = F x * F y

/-- Definitional unfolding of `IsGolabSchinzel`. -/
theorem isGolabSchinzel_def (F : ℝ → ℝ) :
    IsGolabSchinzel F = ∀ x y : ℝ, F (x + y * F x) = F x * F y :=
  rfl

/-- Pointwise characterization of `IsGolabSchinzel`. -/
@[simp, grind =]
theorem isGolabSchinzel_iff {F : ℝ → ℝ} :
    IsGolabSchinzel F ↔ ∀ x y : ℝ, F (x + y * F x) = F x * F y :=
  Iff.rfl

/-- The identically zero function satisfies the Gołąb–Schinzel equation (Section 1, line 148). -/
theorem isGolabSchinzel_zero : IsGolabSchinzel 0 := by
  intro x y
  simp

/-- For every $\rho \in \mathbb{R}$, the affine function $F_\rho(x) = 1 + \rho x$ satisfies the
Gołąb–Schinzel equation (Section 1, line 148). -/
theorem isGolabSchinzel_one_add_mul (ρ : ℝ) :
    IsGolabSchinzel (fun x ↦ 1 + ρ * x) := by
  intro x y
  ring

/-- For every $\rho \in \mathbb{R}$, the truncated affine function
$F(x) = \max(1 + \rho x, 0)$ satisfies the Gołąb–Schinzel equation (Section 1, line 148). -/
theorem isGolabSchinzel_max_one_add_mul (ρ : ℝ) :
    IsGolabSchinzel (fun x ↦ max (1 + ρ * x) 0) := by
  intro x y
  change max (1 + ρ * (x + y * max (1 + ρ * x) 0)) 0 =
    max (1 + ρ * x) 0 * max (1 + ρ * y) 0
  rcases le_or_gt (1 + ρ * x) 0 with hx | hx
  · simp [max_eq_right hx]
  · rw [max_eq_left (le_of_lt hx)]
    have hmul : (1 + ρ * x) * max (1 + ρ * y) 0 =
        max ((1 + ρ * x) * (1 + ρ * y)) ((1 + ρ * x) * 0) :=
      mul_max_of_nonneg (1 + ρ * y) 0 (le_of_lt hx)
    rw [hmul, mul_zero]
    congr 1
    ring

/-- Any solution $F$ of the Gołąb–Schinzel equation satisfying $F(1) = -1$ is a global solution
of $F(x + F(x)) = -F(x)$ (Section 1, line 149). -/
theorem IsGolabSchinzel.isFreezingEq_of_apply_one_eq_neg_one {F : ℝ → ℝ}
    (hGS : IsGolabSchinzel F) (h1 : F 1 = -1) : IsFreezingEq F := by
  intro x
  simpa [h1] using hGS x 1

/-- In particular, the Gołąb–Schinzel affine family member $F_{-2}(x) = 1 - 2x$ solves
$F(x + F(x)) = -F(x)$ on $\mathbb{R}$, whereas for $\rho \neq -2$ the affine Gołąb–Schinzel
member $F_\rho(x) = 1 + \rho x$ solves $F(x + F(x)) = -F(x)$ if and only if $\rho = -2$
(Section 1, line 149). -/
theorem isFreezingEq_one_add_mul_iff (ρ : ℝ) :
    IsFreezingEq (fun x ↦ 1 + ρ * x) ↔ ρ = -2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h 0
    have h1 := h 1
    nlinarith
  · subst h
    have hGS := isGolabSchinzel_one_add_mul (-2)
    exact hGS.isFreezingEq_of_apply_one_eq_neg_one (by norm_num)

end GolabSchinzel

section Symmetries

/-- The scaling conjugacy transform $F_a^\times(x) = a^{-1} F(a x)$ from Lemma 2.6. -/
@[expose, nolint defsWithUnderscore]
noncomputable def freezingScale (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  a⁻¹ * F (a * x)

/-- Definitional unfolding of `freezingScale`. -/
theorem freezingScale_def (a : ℝ) (F : ℝ → ℝ) :
    freezingScale a F = fun x ↦ a⁻¹ * F (a * x) :=
  rfl

/-- Pointwise evaluation of `freezingScale`. -/
@[simp, grind =]
theorem freezingScale_apply (a : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    freezingScale a F x = a⁻¹ * F (a * x) :=
  rfl

/-- The shift transform $F_a^+(x) = F(a + x)$ from Lemma 2.6. -/
@[expose, nolint defsWithUnderscore]
def freezingShift (a : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  F (a + x)

/-- Definitional unfolding of `freezingShift`. -/
theorem freezingShift_def (a : ℝ) (F : ℝ → ℝ) :
    freezingShift a F = fun x ↦ F (a + x) :=
  rfl

/-- Pointwise evaluation of `freezingShift`. -/
@[simp, grind =]
theorem freezingShift_apply (a : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    freezingShift a F x = F (a + x) :=
  rfl

/-- The reflection transform $F^-(x) = -F(-x)$ from Lemma 2.6. -/
@[expose, nolint defsWithUnderscore]
def freezingReflect (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -F (-x)

/-- Definitional unfolding of `freezingReflect`. -/
theorem freezingReflect_def (F : ℝ → ℝ) :
    freezingReflect F = fun x ↦ -F (-x) :=
  rfl

/-- Pointwise evaluation of `freezingReflect`. -/
@[simp, grind =]
theorem freezingReflect_apply (F : ℝ → ℝ) (x : ℝ) :
    freezingReflect F x = -F (-x) :=
  rfl

/-- `freezingReflect F` agrees with `freezingScale (-1) F`. -/
theorem freezingReflect_eq_freezingScale_neg_one (F : ℝ → ℝ) :
    freezingReflect F = freezingScale (-1) F := by
  ext x
  simp [freezingReflect, freezingScale]

/-- **Lemma 2.6 (scaling conjugacy, pointwise form)**: If $F$ solves
$F(x + F(x)) = -F(x)$ on $A$ and $a \neq 0$, then $F_a^\times(x) = a^{-1} F(a x)$ solves
$F_a^\times(x + F_a^\times(x)) = -F_a^\times(x)$ on $A / a = \{y \in \mathbb{R} \mid y a \in A\}$.
-/
theorem SolvesFreezingEqOn.freezingScale {F : ℝ → ℝ} {A : Set ℝ}
    (hF : SolvesFreezingEqOn F A) {a : ℝ} (ha : a ≠ 0) :
    SolvesFreezingEqOn (freezingScale a F) {y : ℝ | y * a ∈ A} := by
  intro x hx
  have hax : a * x ∈ A := by simpa [mul_comm] using hx
  have harg : a * (x + a⁻¹ * F (a * x)) = a * x + F (a * x) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  simp only [freezingScale_apply, harg, hF (a * x) hax, mul_neg]

/-- **Lemma 2.6 (scaling conjugacy, domain-invariant form)**: If $F$ is a
domain-invariant solution of $F(x + F(x)) = -F(x)$ on $A$ and $a \neq 0$, then
$F_a^\times(x) = a^{-1} F(a x)$ is a domain-invariant solution on
$A / a = \{y \in \mathbb{R} \mid y a \in A\}$. -/
theorem IsFreezingEqOn.freezingScale {F : ℝ → ℝ} {A : Set ℝ}
    (hF : IsFreezingEqOn F A) {a : ℝ} (ha : a ≠ 0) :
    IsFreezingEqOn (freezingScale a F) {y : ℝ | y * a ∈ A} := by
  refine ⟨?_, hF.solvesFreezingEqOn.freezingScale ha⟩
  intro x hx
  have hax : a * x ∈ A := by simpa [mul_comm] using hx
  have hmem : a * x + F (a * x) ∈ A := hF.mapsTo hax
  change (x + a⁻¹ * F (a * x)) * a ∈ A
  have harg : (x + a⁻¹ * F (a * x)) * a = a * x + F (a * x) := by
    calc (x + a⁻¹ * F (a * x)) * a
        = x * a + a⁻¹ * F (a * x) * a := add_mul x (a⁻¹ * F (a * x)) a
      _ = a * x + F (a * x) * (a⁻¹ * a) := by ring
      _ = a * x + F (a * x) := by rw [inv_mul_cancel₀ ha, mul_one]
  rwa [harg]

/-- Global scaling invariance on $\mathbb{R}$ (Lemma 2.6). -/
theorem IsFreezingEq.freezingScale {F : ℝ → ℝ} (hF : IsFreezingEq F) {a : ℝ} (ha : a ≠ 0) :
    IsFreezingEq (freezingScale a F) := by
  intro x
  have h := (hF.solvesFreezingEqOn Set.univ).freezingScale ha x (Set.mem_univ _)
  exact h

/-- **Lemma 2.6 (shift invariance, pointwise form)**: If $F$ solves
$F(x + F(x)) = -F(x)$ on $A$, then $F_a^+(x) = F(a + x)$ solves
$F_a^+(x + F_a^+(x)) = -F_a^+(x)$ on $A - a = \{y \in \mathbb{R} \mid y + a \in A\}$. -/
theorem SolvesFreezingEqOn.freezingShift {F : ℝ → ℝ} {A : Set ℝ}
    (hF : SolvesFreezingEqOn F A) (a : ℝ) :
    SolvesFreezingEqOn (freezingShift a F) {y : ℝ | y + a ∈ A} := by
  intro x hx
  have hax : a + x ∈ A := by simpa [add_comm] using hx
  have harg : a + (x + F (a + x)) = a + x + F (a + x) := by ring
  simp only [freezingShift_apply, harg, hF (a + x) hax]

/-- **Lemma 2.6 (shift invariance, domain-invariant form)**: If $F$ is a
domain-invariant solution of $F(x + F(x)) = -F(x)$ on $A$, then $F_a^+(x) = F(a + x)$ is a
domain-invariant solution on $A - a = \{y \in \mathbb{R} \mid y + a \in A\}$. -/
theorem IsFreezingEqOn.freezingShift {F : ℝ → ℝ} {A : Set ℝ}
    (hF : IsFreezingEqOn F A) (a : ℝ) :
    IsFreezingEqOn (freezingShift a F) {y : ℝ | y + a ∈ A} := by
  refine ⟨?_, hF.solvesFreezingEqOn.freezingShift a⟩
  intro x hx
  have hax : a + x ∈ A := by simpa [add_comm] using hx
  have hmem : a + x + F (a + x) ∈ A := hF.mapsTo hax
  change x + F (a + x) + a ∈ A
  have harg : x + F (a + x) + a = a + x + F (a + x) := by ring
  rwa [harg]

/-- Global shift invariance on $\mathbb{R}$ (Lemma 2.6). -/
theorem IsFreezingEq.freezingShift {F : ℝ → ℝ} (hF : IsFreezingEq F) (a : ℝ) :
    IsFreezingEq (freezingShift a F) := by
  intro x
  exact (hF.solvesFreezingEqOn Set.univ).freezingShift a x (Set.mem_univ _)

/-- **Lemma 2.6 (reflection invariance, pointwise form)**: If $F$ solves
$F(x + F(x)) = -F(x)$ on $A$, then $F^-(x) = -F(-x)$ solves $F^-(x + F^-(x)) = -F^-(x)$ on
$-A = \{y \in \mathbb{R} \mid -y \in A\}$. -/
theorem SolvesFreezingEqOn.freezingReflect {F : ℝ → ℝ} {A : Set ℝ}
    (hF : SolvesFreezingEqOn F A) :
    SolvesFreezingEqOn (freezingReflect F) {y : ℝ | -y ∈ A} := by
  rw [freezingReflect_eq_freezingScale_neg_one]
  simpa using hF.freezingScale (by norm_num : (-1 : ℝ) ≠ 0)

/-- **Lemma 2.6 (reflection invariance, domain-invariant form)**: If $F$ is a
domain-invariant solution of $F(x + F(x)) = -F(x)$ on $A$, then $F^-(x) = -F(-x)$ is a
domain-invariant solution on $-A = \{y \in \mathbb{R} \mid -y \in A\}$. -/
theorem IsFreezingEqOn.freezingReflect {F : ℝ → ℝ} {A : Set ℝ}
    (hF : IsFreezingEqOn F A) :
    IsFreezingEqOn (freezingReflect F) {y : ℝ | -y ∈ A} := by
  rw [freezingReflect_eq_freezingScale_neg_one]
  simpa using hF.freezingScale (by norm_num : (-1 : ℝ) ≠ 0)

/-- Global reflection invariance on $\mathbb{R}$ (Lemma 2.6). -/
theorem IsFreezingEq.freezingReflect {F : ℝ → ℝ} (hF : IsFreezingEq F) :
    IsFreezingEq (freezingReflect F) := by
  rw [freezingReflect_eq_freezingScale_neg_one]
  exact hF.freezingScale (by norm_num : (-1 : ℝ) ≠ 0)

end Symmetries

end Papers.arxiv_2205_03141
