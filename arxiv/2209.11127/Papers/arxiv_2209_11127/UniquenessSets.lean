module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Phaseless
   sampling on square-root lattices", arXiv:2209.11127, https://arxiv.org/abs/2209.11127, DOI:
   https://doi.org/10.1007/s10208-024-09640-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.JensenFormula
public import Papers.arxiv_2209_11127.FunctionSpaces
public import Papers.arxiv_2209_11127.SquareRootLattice

import PaperLib.Analysis.SeveralComplexVariables.HolomorphicIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Uniqueness Sets for Quadratic-Growth Entire Functions

This module formalizes Section 2.2 ("Uniqueness sets for $\mathcal{O}^b(\mathbb{C}^d)$") of
Philipp Grohs and Lukas Liehr, *Phaseless sampling on square-root lattices*
(`arXiv:2209.11127`), establishing general uniqueness-set principles and coordinate-slice
product induction, uniqueness from nonempty open sets in $\mathbb{C}^d$ and positive-measure
subsets of $\mathbb{R}^d$, the closed-disk zero-counting function $n(r)$ and both discrete and
radial-integral forms of Jensen's formula, the sharp asymptotic $\liminf$ dichotomy for symmetric
sequence products $\Lambda_1 \times \dots \times \Lambda_d \subseteq \mathbb{R}^d$ in
$\mathcal{O}^b(\mathbb{C}^d)$, specializations to rectangular and phase-space square-root lattices,
and density-sharpness and ordinary-lattice non-uniqueness witnesses.

## Main declarations

* **Uniqueness sets, finite-product induction, and real embedding**:
  `Papers.«arxiv-2209.11127».IsUniquenessSet`,
  `Papers.«arxiv-2209.11127».isUniquenessSet_iff_eq_zero_of_eqOn_zero`,
  `Papers.«arxiv-2209.11127».IsUniquenessSet.pi`, `Papers.«arxiv-2209.11127».realToComplex`,
  `Papers.«arxiv-2209.11127».image_realToComplex_squareRootLattice_diagonal`.
* **Open-set and positive-measure real-subspace uniqueness**:
  `Papers.«arxiv-2209.11127».isUniquenessSet_differentiable_of_isOpen`,
  `Papers.«arxiv-2209.11127».isUniquenessSet_differentiable_image_realToComplex_of_volume_pos`,
  `Papers.«arxiv-2209.11127».volume_setOf_realRestriction_eq_zero_of_differentiable`,
  `Papers.«arxiv-2209.11127».countable_setOf_eq_zero_of_differentiable`.
* **Zero-counting function $n(r)$ and Jensen's formula**: `Papers.«arxiv-2209.11127».zeroCount`,
  `Papers.«arxiv-2209.11127».zeroCount_eq_finsum_analyticOrderNatAt`,
  `Papers.«arxiv-2209.11127».monotoneOn_zeroCount_of_differentiableOn`,
  `Papers.«arxiv-2209.11127».intervalIntegrable_zeroCount_div`,
  `Papers.«arxiv-2209.11127».integral_zeroCount_div_eq_finsum_log`,
  `Papers.«arxiv-2209.11127».circleAverage_log_norm_eq_log_add_finsum`,
  `Papers.«arxiv-2209.11127».circleAverage_log_norm_eq_log_add_integral_zeroCount`,
  `Papers.«arxiv-2209.11127».jensen_integral_formula`.
* **Symmetric sequence dichotomy in $\mathcal{O}^b(\mathbb{C}^d)$**:
  `Papers.«arxiv-2209.11127».symmetricSeqSet`,
  `Papers.«arxiv-2209.11127».MemUnivariateQuadraticEntire`,
  `Papers.«arxiv-2209.11127».univariateQuadraticEntireSubmodule`,
  `Papers.«arxiv-2209.11127».isUniquenessSet_univariateQuadraticEntire_symmetricSeqSet`,
  `Papers.«arxiv-2209.11127».isUniquenessSet_quadraticEntire_symmetricSeqSet`,
  `Papers.«arxiv-2209.11127».exists_memUnivariateQuadraticEntire_ne_zero_eqOn_insert_zero`,
  `Papers.«arxiv-2209.11127».not_isUniquenessSet_quadraticEntire_symmetricSeqSet`,
  `Papers.«arxiv-2209.11127».not_isUniquenessSet_quadraticEntire_insert_zero_symmetricSeqSet`.
* **Rectangular square-root lattices, phase-space bridges, and sharpness witnesses**:
  `Papers.«arxiv-2209.11127».isUniquenessSet_univariateQuadraticEntire_sqrtInt`,
  `Papers.«arxiv-2209.11127».isUniquenessSet_quadraticEntire_diagonal`,
  `Papers.«arxiv-2209.11127».isUniquenessSet_quadraticEntire_diagonal_of_abs_lt`,
  `Papers.«arxiv-2209.11127».eq_of_memQuadraticEntire_of_eqOn_squareRootLattice_diagonal`,
  `Papers.«arxiv-2209.11127».isUniquenessSet_anisotropicEntire_diagonal`,
  `Papers.«arxiv-2209.11127».eq_of_memQuadraticEntire_append_of_eqOn_phaseRectSquareRootLattice`,
`Papers.«arxiv-2209.11127».eq_of_memQuadraticEntire_phaseDiagVec_of_eqOn_phaseRectSquareRootLattice`
  and `Papers.«arxiv-2209.11127».not_isUniquenessSet_quadraticEntire_diagonal_of_sqrt_pi_div_le`,
  `Papers.«arxiv-2209.11127».not_isUniquenessSet_anisotropicEntire_diagonal_of_sqrt_two_pi_div_le`,
  `Papers.«arxiv-2209.11127».exists_monotone_liminf_zero_not_isUniquenessSet`,
  `Papers.«arxiv-2209.11127».not_isUniquenessSet_anisotropicEntire_pi_intCast`,
  `Papers.«arxiv-2209.11127».not_isUniquenessSet_quadraticEntire_pi_intCast`.

## Source correspondence

In `main.tex` (Section 2.2, lines 390–518, plus Sections 1 and 3):
* Section 2.2 (lines 392–400) & real zero-set nullity (lines 609–611): `IsUniquenessSet`,
  `isUniquenessSet_differentiable_of_isOpen`, `\label{lma:elementary_uniqueness}`
  (`isUniquenessSet_differentiable_image_realToComplex_of_volume_pos`),
  `volume_setOf_realRestriction_eq_zero_of_differentiable`.
* Theorem `[Jensen]` (lines 402–412): `zeroCount`, `monotoneOn_zeroCount_of_differentiableOn`,
  `circleAverage_log_norm_eq_log_add_integral_zeroCount`, `jensen_integral_formula`.
* `\label{lma:uniqueness_complex_variables}` (lines 416–517): `symmetricSeqSet`,
  `isUniquenessSet_quadraticEntire_symmetricSeqSet` (Step 1),
  `not_isUniquenessSet_quadraticEntire_symmetricSeqSet` and
  `not_isUniquenessSet_quadraticEntire_insert_zero_symmetricSeqSet` (Step 2).
* Rectangular/phase-space corollaries (`\label{thm:main_result}`, lines 677–690) and barriers
  (lines 184–190): `isUniquenessSet_quadraticEntire_diagonal`,
  `eq_of_memQuadraticEntire_append_of_eqOn_phaseRectSquareRootLattice`,
  `eq_of_memQuadraticEntire_phaseDiagVec_of_eqOn_phaseRectSquareRootLattice`,
  `not_isUniquenessSet_quadraticEntire_diagonal_of_sqrt_pi_div_le`,
  `not_isUniquenessSet_anisotropicEntire_pi_intCast`.

-/

@[expose] public section

namespace Papers.arxiv_2209_11127
open Filter MeasureTheory MeromorphicOn Metric Set
open scoped Topology Real

/-! ### 1. General Uniqueness Sets, Product Induction, and Real Embedding -/
section GeneralUniqueness

/-- A subset `Λ : Set X` is a *uniqueness set* for `𝒮 : Set (X → Y)` if any two functions
`F, H ∈ 𝒮` agreeing on `Λ` are equal everywhere on `X`. -/
def IsUniquenessSet {X Y : Type*} (𝒮 : Set (X → Y)) (Λ : Set X) : Prop :=
  ∀ ⦃F H : X → Y⦄, F ∈ 𝒮 → H ∈ 𝒮 → EqOn F H Λ → F = H

/-- Definitional characterization of `IsUniquenessSet`. -/
theorem isUniquenessSet_def {X Y : Type*} (𝒮 : Set (X → Y)) (Λ : Set X) :
    IsUniquenessSet 𝒮 Λ ↔ ∀ ⦃F H : X → Y⦄, F ∈ 𝒮 → H ∈ 𝒮 → EqOn F H Λ → F = H := Iff.rfl

/-- `simp` and `grind` characterization of `IsUniquenessSet`. -/
@[simp, grind =]
theorem isUniquenessSet_iff {X Y : Type*} {𝒮 : Set (X → Y)} {Λ : Set X} :
    IsUniquenessSet 𝒮 Λ ↔ ∀ ⦃F H : X → Y⦄, F ∈ 𝒮 → H ∈ 𝒮 → EqOn F H Λ → F = H := Iff.rfl

/-- Equality elimination from `IsUniquenessSet`. -/
theorem IsUniquenessSet.eq_of_eqOn {X Y : Type*} {𝒮 : Set (X → Y)} {Λ : Set X}
    (h : IsUniquenessSet 𝒮 Λ) {F H : X → Y} (hF : F ∈ 𝒮) (hH : H ∈ 𝒮) (heq : EqOn F H Λ) :
    F = H := h hF hH heq

/-- `Set.univ` is always a uniqueness set. -/
theorem isUniquenessSet_univ {X Y : Type*} (𝒮 : Set (X → Y)) :
    IsUniquenessSet 𝒮 Set.univ := fun _ _ _ _ heq ↦ funext fun x ↦ heq (mem_univ x)

/-- Enlarging the sampling set preserves `IsUniquenessSet`. -/
theorem IsUniquenessSet.mono_set {X Y : Type*} {𝒮 : Set (X → Y)} {Λ₁ Λ₂ : Set X}
    (hΛ : Λ₁ ⊆ Λ₂) (h : IsUniquenessSet 𝒮 Λ₁) : IsUniquenessSet 𝒮 Λ₂ :=
  fun _ _ hF hH heq ↦ h hF hH (heq.mono hΛ)

/-- Shrinking the function family preserves `IsUniquenessSet`. -/
theorem IsUniquenessSet.anti_family {X Y : Type*} {𝒮₁ 𝒮₂ : Set (X → Y)} {Λ : Set X}
    (h𝒮 : 𝒮₁ ⊆ 𝒮₂) (h : IsUniquenessSet 𝒮₂ Λ) : IsUniquenessSet 𝒮₁ Λ :=
  fun _ _ hF hH heq ↦ h (h𝒮 hF) (h𝒮 hH) heq

/-- For an additive subgroup (in particular, any `Submodule`) of `X → Y`, `Λ` is a uniqueness set
if and only if every member vanishing on `Λ` is identically zero. -/
theorem isUniquenessSet_iff_eq_zero_of_eqOn_zero {X Y S : Type*} [AddGroup Y]
    [SetLike S (X → Y)] [AddSubgroupClass S (X → Y)] (M : S) (Λ : Set X) :
    IsUniquenessSet (M : Set (X → Y)) Λ ↔
      ∀ ⦃F : X → Y⦄, F ∈ M → (∀ x ∈ Λ, F x = 0) → F = 0 := by
  refine ⟨fun h F hF hzero ↦ h hF (zero_mem M) (fun x hx ↦ hzero x hx),
    fun h F H hF hH heq ↦ ?_⟩
  rw [← sub_eq_zero]
  exact h (sub_mem hF hH) (fun x hx ↦ sub_eq_zero.mpr (heq hx))

/-- **Finite `Pi`-product uniqueness principle**: if `ι` is finite, each `Λ i` is a uniqueness set
for `𝒮ᵢ i`, and every single-coordinate slice `w ↦ F (Function.update z i w)` of `F ∈ 𝒮` lies in
`𝒮ᵢ i`, then `Set.univ.pi Λ` is a uniqueness set for `𝒮`. -/
theorem IsUniquenessSet.pi {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*} {Y : Type*}
    {𝒮ᵢ : ∀ i, Set (X i → Y)} {𝒮 : Set ((∀ i, X i) → Y)} {Λ : ∀ i, Set (X i)}
    (hslice : ∀ F ∈ 𝒮, ∀ (z : ∀ i, X i) (i : ι),
      (fun w ↦ F (Function.update z i w)) ∈ 𝒮ᵢ i)
    (hΛ : ∀ i, IsUniquenessSet (𝒮ᵢ i) (Λ i)) :
    IsUniquenessSet 𝒮 (Set.univ.pi Λ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro F H hF hH heq
  suffices key : ∀ (S : Finset ι) (z : ∀ i, X i),
      (∀ i, i ∉ S → z i ∈ Λ i) → F z = H z by
    ext z; exact key Finset.univ z (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun z hz ↦ heq (fun i _ ↦ hz i (Finset.notMem_empty i))
  | @insert i₀ S hi₀ ih =>
    intro z hz
    have hfg : (fun w ↦ F (Function.update z i₀ w)) = (fun w ↦ H (Function.update z i₀ w)) := by
      refine (hΛ i₀) (hslice F hF z i₀) (hslice H hH z i₀) fun w hw ↦
        ih (Function.update z i₀ w) fun i hi ↦ ?_
      by_cases hii₀ : i = i₀
      · subst hii₀; simpa only [Function.update_self] using hw
      · rw [Function.update_of_ne hii₀]
        exact hz i fun hmem ↦ (Finset.mem_insert.mp hmem).elim hii₀ hi
    simpa only [Function.update_eq_self] using congrFun hfg (z i₀)

/-- Non-vacuity positive witness: any nonempty set is a uniqueness set for constant functions. -/
theorem isUniquenessSet_range_const {X Y : Type*} {Λ : Set X} (hΛ : Λ.Nonempty) :
    IsUniquenessSet (Set.range fun c : Y ↦ fun _ : X ↦ c) Λ := by
  rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ heq; obtain ⟨x₀, hx₀⟩ := hΛ
  exact congrArg (fun c _ ↦ c) (heq hx₀)

/-- Non-vacuity negative witness: the empty set is not a uniqueness set for constant functions into
a nontrivial target over a nonempty domain. -/
theorem not_isUniquenessSet_range_const_empty {X Y : Type*} [Nonempty X] [Nontrivial Y] :
    ¬ IsUniquenessSet (Set.range fun c : Y ↦ fun _ : X ↦ c) (∅ : Set X) := by
  intro h
  obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne Y
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact hy (congrFun (h ⟨y₁, rfl⟩ ⟨y₂, rfl⟩ (eqOn_empty _ _)) x₀)

/-- Canonical coordinatewise embedding $\mathbb{R}^d \hookrightarrow \mathbb{C}^d$, sending
`x : Fin d → ℝ` to `fun j ↦ (x j : ℂ)`. -/
def realToComplex {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun j ↦ (x j : ℂ)

/-- Definitional expansion of `realToComplex`. -/
theorem realToComplex_def {d : ℕ} (x : Fin d → ℝ) :
    realToComplex x = fun j ↦ (x j : ℂ) := rfl

/-- Coordinatewise evaluation of `realToComplex`. -/
@[simp, grind =]
theorem realToComplex_apply {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    realToComplex x j = (x j : ℂ) := rfl

/-- Agreement on `realToComplex '' Λ` is equivalent to agreement of `realRestriction` on `Λ`. -/
theorem eqOn_image_realToComplex_iff_eqOn_realRestriction {d : ℕ}
    {F H : (Fin d → ℂ) → ℂ} {Λ : Set (Fin d → ℝ)} :
    EqOn F H (realToComplex '' Λ) ↔ EqOn (realRestriction F) (realRestriction H) Λ := by
  simp only [EqOn, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    realRestriction_apply, realToComplex_def]

/-- `realToComplex` maps a product `Set.univ.pi s` to `∏ j, Complex.ofReal '' s j`. -/
@[simp]
theorem image_realToComplex_pi {d : ℕ} (s : Fin d → Set ℝ) :
    realToComplex '' (Set.univ.pi s) = Set.univ.pi fun j ↦ Complex.ofReal '' s j := by
  ext z; simp only [mem_image, Set.mem_pi, mem_univ, forall_true_left]
  refine ⟨fun ⟨x, hx, hxz⟩ j ↦ ⟨x j, hx j, congrFun hxz j⟩, fun hz ↦ ?_⟩
  choose x hx hxz using hz; exact ⟨x, hx, funext hxz⟩

/-- Under `realToComplex`, `squareRootLattice (Matrix.diagonal τ)` maps to
`∏ j, Complex.ofReal '' ((τ j * ·) '' sqrtInt)`. -/
theorem image_realToComplex_squareRootLattice_diagonal {d : ℕ} (τ : Fin d → ℝ) :
    realToComplex '' squareRootLattice (Matrix.diagonal τ) =
      Set.univ.pi fun j ↦ Complex.ofReal '' ((τ j * ·) '' sqrtInt) := by
  rw [squareRootLattice_diagonal, image_realToComplex_pi]

end GeneralUniqueness

/-! ### 2. Open-Set and Positive-Measure Real-Subspace Uniqueness -/
section ElementaryUniqueness

/-- Every nonempty open subset `Λ ⊆ ℂ^d` is a uniqueness set for the space of entire functions on
`ℂ^d`. -/
theorem isUniquenessSet_differentiable_of_isOpen {d : ℕ} {Λ : Set (Fin d → ℂ)}
    (hopen : IsOpen Λ) (hne : Λ.Nonempty) :
    IsUniquenessSet {F : (Fin d → ℂ) → ℂ | Differentiable ℂ F} Λ := by
  intro F H hF hH heq
  obtain ⟨z₀, hz₀⟩ := hne
  have hana : AnalyticOnNhd ℂ (F - H) Set.univ :=
    (TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional isOpen_univ).mpr
      (hF.sub hH).differentiableOn
  have hloc : ∀ᶠ z in 𝓝 z₀, (F - H) z = 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hz₀) fun z hz ↦ sub_eq_zero.mpr (heq hz)
  rw [← sub_eq_zero]
  ext z
  exact hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z₀) hloc (mem_univ z)

/-- **Positive-measure real-subspace uniqueness**: if `Λ ⊆ ℝ^d` has positive $d$-dimensional
Lebesgue outer measure (`0 < volume Λ`), then `realToComplex '' Λ` is a uniqueness set for the
space of entire functions on `ℂ^d`. -/
theorem isUniquenessSet_differentiable_image_realToComplex_of_volume_pos {d : ℕ}
    {Λ : Set (Fin d → ℝ)} (hΛ : 0 < volume Λ) :
    IsUniquenessSet {F : (Fin d → ℂ) → ℂ | Differentiable ℂ F} (realToComplex '' Λ) := by
  intro F H hF hH heq
  rw [← sub_eq_zero]
  exact Complex.eq_zero_of_volume_real_zeroSet_pos (hF.sub hH) hΛ
    fun x hx ↦ sub_eq_zero.mpr (heq ⟨x, hx, rfl⟩)

/-- For every `d : ℕ` and every nonzero entire function `F : (Fin d → ℂ) → ℂ`, the real zero set
`{x : Fin d → ℝ | realRestriction F x = 0}` has $d$-dimensional Lebesgue measure zero. -/
theorem volume_setOf_realRestriction_eq_zero_of_differentiable {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hF0 : F ≠ 0) :
    (volume : Measure (Fin d → ℝ)) {x : Fin d → ℝ | realRestriction F x = 0} = 0 := by
  simpa only [realRestriction_apply] using Complex.volume_real_eq_zero_of_ne_zero hF hF0

/-- If `f : ℂ → ℂ` is entire and `f ≠ 0`, then `{z : ℂ | f z = 0}` is countable. -/
theorem countable_setOf_eq_zero_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    {z : ℂ | f z = 0}.Countable := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf0
  have hana : AnalyticOnNhd ℂ f Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hf.differentiableOn
  have hcover : {z : ℂ | f z = 0} = ⋃ n : ℕ, {z ∈ closedBall (0 : ℂ) n | f z = 0} := by
    ext z; simp only [mem_ofPred_eq, mem_iUnion, mem_closedBall, dist_zero_right]
    exact ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, Nat.le_ceil ‖z‖, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  rw [hcover]
  exact countable_iUnion fun n ↦
    (hana.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
      (mem_univ z₀) hz₀ (isCompact_closedBall 0 n) (subset_univ _)).countable

end ElementaryUniqueness

/-! ### 3. Zero-Counting Function `zeroCount` and Jensen's Formula -/
section JensenFormula

/-- The closed-disk zero-counting function $n(r)$ of `F : ℂ → ℂ`, counting zeros in
`Metric.closedBall 0 r` with multiplicity via `MeromorphicOn.divisor`. -/
noncomputable def zeroCount (F : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ u : ℂ, (divisor F (closedBall 0 r) u).toNat

/-- Definitional expansion of `zeroCount` as a `finsum` over `closedBall 0 r`. -/
theorem zeroCount_def (F : ℂ → ℂ) (r : ℝ) :
    zeroCount F r = ∑ᶠ u : ℂ, (divisor F (closedBall 0 r) u).toNat := rfl

/-- For negative radius `r < 0`, `zeroCount F r = 0`. -/
@[simp, grind =]
theorem zeroCount_of_neg (F : ℂ → ℂ) {r : ℝ} (hr : r < 0) :
    zeroCount F r = 0 := by rw [zeroCount_def, closedBall_eq_empty.mpr hr]; simp

/-- On `closedBall 0 r` where `F` is analytic, `zeroCount F r` casts to the divisor sum in `ℤ`. -/
theorem intCast_zeroCount_eq_finsum_divisor {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    (zeroCount F r : ℤ) = ∑ᶠ u : ℂ, divisor F (closedBall 0 r) u := by
  let D := divisor F (closedBall 0 r)
  have hfinN : (Function.support fun u ↦ (D u).toNat).Finite :=
    (D.finiteSupport (isCompact_closedBall 0 r)).subset fun u hu h0 ↦ hu (by simp [h0])
  rw [zeroCount_def]; change (Nat.castAddMonoidHom ℤ) (∑ᶠ u : ℂ, (D u).toNat) = ∑ᶠ u : ℂ, D u
  rw [map_finsum (Nat.castAddMonoidHom ℤ) hfinN]
  exact finsum_congr fun u ↦ by simpa using Int.toNat_of_nonneg (hF.divisor_nonneg u)

private theorem realCast_zeroCount_eq_finsum_divisor {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    (zeroCount F r : ℝ) = ∑ᶠ u : ℂ, (divisor F (closedBall 0 r) u : ℝ) := by
  let D := divisor F (closedBall 0 r)
  rw [← Int.cast_natCast, intCast_zeroCount_eq_finsum_divisor hF]
  simpa using map_finsum (Int.castRingHom ℝ) (f := D) (D.finiteSupport (isCompact_closedBall 0 r))

/-- On `closedBall 0 r` where `F` is analytic, `zeroCount F r` sums `analyticOrderNatAt F u` over
`u ∈ closedBall 0 r`. -/
theorem zeroCount_eq_finsum_analyticOrderNatAt {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    zeroCount F r = ∑ᶠ u ∈ closedBall (0 : ℂ) r, analyticOrderNatAt F u := by
  rw [zeroCount_def]; refine finsum_congr fun u ↦ ?_
  by_cases hu : u ∈ closedBall (0 : ℂ) r
  · simp [hu, divisor_eq_analyticOrderNatAt hF.meromorphicOn (hF u hu) hu]
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp [hu]

private theorem zeroCount_mono_of_analyticOnNhd {F : ℂ → ℂ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r₂)) :
    zeroCount F r₁ ≤ zeroCount F r₂ := by
  by_cases hr₁ : r₁ < 0
  · simp [zeroCount_of_neg F hr₁]
  have hsub : closedBall (0 : ℂ) r₁ ⊆ closedBall 0 r₂ := closedBall_subset_closedBall hr
  let D₁ := divisor F (closedBall 0 r₁); let D₂ := divisor F (closedBall 0 r₂)
  rw [zeroCount_def, zeroCount_def]
  refine finsum_le_finsum
    ((D₁.finiteSupport (isCompact_closedBall 0 r₁)).subset fun u hu h0 ↦
      hu (Int.toNat_eq_zero.mpr h0.le))
    ((D₂.finiteSupport (isCompact_closedBall 0 r₂)).subset fun u hu h0 ↦
      hu (Int.toNat_eq_zero.mpr h0.le))
    fun u ↦ ?_
  by_cases hu₁ : u ∈ closedBall (0 : ℂ) r₁
  · rw [AnalyticOnNhd.divisor_apply (hF.mono hsub) hu₁, AnalyticOnNhd.divisor_apply hF (hsub hu₁)]
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D₁ hu₁]; exact Nat.zero_le _

/-- If `F` is holomorphic on `ball 0 R`, then `zeroCount F` is monotone on `Set.Iio R`. -/
theorem monotoneOn_zeroCount_of_differentiableOn {F : ℂ → ℂ} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R)) :
    MonotoneOn (zeroCount F) (Iio R) := by
  have hana := (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hF
  intro r₁ _ r₂ hr₂ hr
  by_cases hr₂0 : r₂ < 0
  · rw [zeroCount_of_neg F (hr.trans_lt hr₂0), zeroCount_of_neg F hr₂0]
  exact zeroCount_mono_of_analyticOnNhd hr (hana.mono (closedBall_subset_ball hr₂))

/-- Lower bound on `zeroCount F r` by the cardinality of any finite set `Z` of isolated zeros in
`closedBall 0 r`. -/
theorem card_le_zeroCount_of_subset_closedBall {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) {Z : Finset ℂ}
    (hZ_sub : (Z : Set ℂ) ⊆ closedBall 0 r) (hZ_zero : ∀ z ∈ Z, F z = 0)
    (hZ_nontriv : ∀ z ∈ Z, ¬ ∀ᶠ w in 𝓝 z, F w = 0) :
    Z.card ≤ zeroCount F r := by
  classical
  let D := divisor F (closedBall 0 r)
  have hfin : (Function.support fun u ↦ (D u).toNat).Finite :=
    (D.finiteSupport (isCompact_closedBall 0 r)).subset fun u hu h0 ↦ hu (by simp [h0])
  let S := Z ∪ hfin.toFinset
  have hsupp : Function.support (fun u ↦ (D u).toNat) ⊆ (S : Set ℂ) :=
    fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_union_right Z (hfin.mem_toFinset.mpr hu))
  rw [zeroCount_def, finsum_eq_sum_of_support_subset _ hsupp]
  calc Z.card = ∑ _z ∈ Z, 1 := by simp
    _ ≤ ∑ z ∈ Z, (D z).toNat := Finset.sum_le_sum fun z hz ↦ by
        have hz_ball := hZ_sub hz; have hana_z := hF z hz_ball
        rw [show D z = (analyticOrderNatAt F z : ℤ) from
          divisor_eq_analyticOrderNatAt hF.meromorphicOn hana_z hz_ball, Int.toNat_natCast]
        have hne0 := fun h0 ↦ (hana_z.analyticOrderAt_eq_zero.mp h0) (hZ_zero z hz)
        have hnetop := fun htop ↦ hZ_nontriv z hz (analyticOrderAt_eq_top.mp htop)
        rcases ENat.ne_top_iff_exists.mp hnetop with ⟨_ | m, hm⟩
        · exact False.elim (hne0 (by simpa using hm.symm))
        · have hord : analyticOrderNatAt F z = m + 1 :=
            Nat.cast_injective (R := ℕ∞) (by rw [Nat.cast_analyticOrderNatAt hnetop, ← hm])
          omega
    _ ≤ ∑ z ∈ S, (D z).toNat := Finset.sum_le_sum_of_subset Finset.subset_union_left

private theorem zeroCount_div_eq_sum_ite {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) (hF0 : F 0 ≠ 0) (S : Finset ℂ)
    (hS : ∀ u, divisor F (closedBall 0 r) u ≠ 0 → u ∈ S)
    (hS_sub : (S : Set ℂ) ⊆ closedBall 0 r) :
    (∀ u ∈ S, divisor F (closedBall 0 r) u ≠ 0 → 0 < ‖u‖) ∧
    ∀ t ∈ Ioc 0 r, (zeroCount F t : ℝ) / t =
      ∑ u ∈ S, (if ‖u‖ ≤ t then (divisor F (closedBall 0 r) u : ℝ) / t else 0) := by
  refine ⟨fun u hu hDu ↦ ?_, fun t ⟨_, htr⟩ ↦ ?_⟩
  · rw [norm_pos_iff]; rintro rfl; refine hDu ?_
    have h0_eq : analyticOrderAt F 0 = 0 := (hF 0 (hS_sub hu)).analyticOrderAt_eq_zero.mpr hF0
    have h0_nat : analyticOrderNatAt F 0 = 0 := Nat.cast_injective (R := ℕ∞)
      (by rw [Nat.cast_analyticOrderNatAt (h0_eq ▸ ENat.zero_ne_top), h0_eq]; rfl)
    rw [divisor_eq_analyticOrderNatAt hF.meromorphicOn (hF 0 (hS_sub hu)) (hS_sub hu), h0_nat,
      Nat.cast_zero]
  · have hsub_t : closedBall (0 : ℂ) t ⊆ closedBall 0 r := closedBall_subset_closedBall htr
    have hFt : AnalyticOnNhd ℂ F (closedBall 0 t) := hF.mono hsub_t
    let Dt := divisor F (closedBall 0 t)
    have hsupp_t : Function.support (fun u ↦ (Dt u : ℝ)) ⊆ (S : Set ℂ) := fun u hu ↦ by
      rw [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu
      have hut : u ∈ closedBall (0 : ℂ) t := by
        by_contra hnot; exact hu (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem Dt hnot)
      exact hS u (by rwa [AnalyticOnNhd.divisor_apply hF (hsub_t hut),
        ← AnalyticOnNhd.divisor_apply hFt hut])
    rw [realCast_zeroCount_eq_finsum_divisor hFt, finsum_eq_sum_of_support_subset _ hsupp_t,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hut : ‖u‖ ≤ t
    · have hut' : u ∈ closedBall (0 : ℂ) t := by simpa using hut
      simp only [hut, ↓reduceIte, Dt, AnalyticOnNhd.divisor_apply hFt hut',
        AnalyticOnNhd.divisor_apply hF (hsub_t hut')]
    · have hut' : u ∉ closedBall (0 : ℂ) t := by simpa using hut
      simp only [hut, ↓reduceIte, Dt,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hut', Int.cast_zero, zero_div]

private theorem intervalIntegrable_and_integral_ite_div {a r : ℝ} (c : ℝ)
    (ha : 0 < a) (har : a ≤ r) :
    IntervalIntegrable (fun t ↦ if a ≤ t then c / t else 0) volume 0 r ∧
    (∫ t in 0..r, (if a ≤ t then c / t else 0)) = c * Real.log (r / a) := by
  have hr : 0 < r := ha.trans_le har
  have hne_ae : ∀ᵐ t : ℝ ∂volume, t ≠ a := by rw [ae_iff]; simp
  have hae1_imp : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 a → (if a ≤ t then c / t else 0) = (0 : ℝ) := by
    filter_upwards [hne_ae] with t ht hmem
    rw [uIoc_of_le ha.le] at hmem; simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have hint1 : IntervalIntegrable (fun t ↦ if a ≤ t then c / t else 0) volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae1_imp.mono fun _ h hm ↦ (h hm).symm))
  have hcont2 : ContinuousOn (fun t : ℝ ↦ c * t⁻¹) (uIcc a r) := by
    rw [uIcc_of_le har]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦ (lt_of_lt_of_le ha ht.1).ne')
  have heq2 : EqOn (fun t ↦ if a ≤ t then c / t else 0) (fun t ↦ c * t⁻¹) (uIoc a r) := by
    intro t ht; rw [uIoc_of_le har] at ht; simp only [ht.1.le, ↓reduceIte, div_eq_mul_inv]
  have hint2 : IntervalIntegrable (fun t ↦ if a ≤ t then c / t else 0) volume a r :=
    hcont2.intervalIntegrable.congr heq2.symm
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hae1_imp, intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ heq2 ht),
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha hr]

private theorem intervalIntegrable_and_integral_zeroCount_div {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hF0 : F 0 ≠ 0) :
    IntervalIntegrable (fun t ↦ (zeroCount F t : ℝ) / t) volume 0 r ∧
    (∫ t in 0..r, (zeroCount F t : ℝ) / t) =
      ∑ᶠ u : ℂ, (divisor F (closedBall 0 r) u : ℝ) * Real.log (r / ‖u‖) := by
  have hana : AnalyticOnNhd ℂ F (closedBall 0 r) :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hF).mono
      (closedBall_subset_ball hrR)
  let D := divisor F (closedBall 0 r)
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 r)
  let S : Finset ℂ := hfin.toFinset
  obtain ⟨hpos, heq⟩ := zeroCount_div_eq_sum_ite hana hF0 S
    (fun _ hu ↦ hfin.mem_toFinset.mpr hu)
    (fun _ hu ↦ D.supportWithinDomain (hfin.mem_toFinset.mp hu))
  have hterm : ∀ u ∈ S,
      IntervalIntegrable (fun t ↦ if ‖u‖ ≤ t then (D u : ℝ) / t else 0) volume 0 r ∧
      (∫ t in 0..r, (if ‖u‖ ≤ t then (D u : ℝ) / t else 0)) = (D u : ℝ) * Real.log (r / ‖u‖) :=
    fun u hu ↦ intervalIntegrable_and_integral_ite_div (D u : ℝ)
      (hpos u hu (hfin.mem_toFinset.mp hu))
      (by simpa using D.supportWithinDomain (hfin.mem_toFinset.mp hu))
  refine ⟨(IntervalIntegrable.sum S fun u hu ↦ (hterm u hu).1).congr fun t ht ↦ ?_, ?_⟩
  · rw [Finset.sum_apply]; rw [uIoc_of_le hr.le] at ht; exact (heq t ht).symm
  · have hcongr : (∫ t in 0..r, (zeroCount F t : ℝ) / t) =
        ∫ t in 0..r, ∑ u ∈ S, (if ‖u‖ ≤ t then (D u : ℝ) / t else 0) :=
      intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun t ht ↦ heq t (by rwa [uIoc_of_le hr.le] at ht))
    have hsupp : Function.support (fun u ↦ (D u : ℝ) * Real.log (r / ‖u‖)) ⊆ (S : Set ℂ) :=
      fun u hu ↦ hfin.mem_toFinset.mpr fun h0 ↦ hu (by simp [h0])
    rw [hcongr, intervalIntegral.integral_finsetSum fun u hu ↦ (hterm u hu).1,
      finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.sum_congr rfl fun u hu ↦ (hterm u hu).2

/-- Interval integrability of `t ↦ (zeroCount F t : ℝ) / t` on `0..r` when `F` is holomorphic on
`ball 0 R` (`0 < r < R`) and `F 0 ≠ 0`. -/
theorem intervalIntegrable_zeroCount_div {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hF0 : F 0 ≠ 0) :
    IntervalIntegrable (fun t ↦ (zeroCount F t : ℝ) / t) volume 0 r :=
  (intervalIntegrable_and_integral_zeroCount_div hr hrR hF hF0).1

/-- **Radial integral identity for the zero-counting function**: for `0 < r < R` and `F`
holomorphic on `ball 0 R` with `F 0 ≠ 0`,
$\int_0^r \frac{n(t)}{t}\,dt = \sum_{u \in \overline{B_r(0)}} \mathrm{ord}_u(F) \log(r / \|u\|)$. -/
theorem integral_zeroCount_div_eq_finsum_log {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hF0 : F 0 ≠ 0) :
    (∫ t in 0..r, (zeroCount F t : ℝ) / t) =
      ∑ᶠ u : ℂ, (divisor F (closedBall 0 r) u : ℝ) * Real.log (r / ‖u‖) :=
  (intervalIntegrable_and_integral_zeroCount_div hr hrR hF hF0).2

/-- **Jensen's formula (discrete sum form)** on `closedBall 0 r` (`0 < r < R`). -/
theorem circleAverage_log_norm_eq_log_add_finsum {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hF0 : F 0 ≠ 0) :
    Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 r =
      Real.log ‖F 0‖ +
        ∑ᶠ u : ℂ, (divisor F (closedBall 0 r) u : ℝ) * Real.log (r / ‖u‖) := by
  have hana : AnalyticOnNhd ℂ F (closedBall 0 |r|) := by
    rw [abs_of_pos hr]
    exact ((Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hF).mono
      (closedBall_subset_ball hrR)
  rw [hana.circleAverage_log_norm hF0, abs_of_pos hr, add_comm]
  exact congrArg (Real.log ‖F 0‖ + ·) (finsum_congr fun _ ↦ by simp [div_eq_mul_inv])

/-- **Jensen's formula (circle-average radial-integral form)**: for `0 < r < R` and `F` holomorphic
on `ball 0 R` with `F 0 ≠ 0`,
$\mathrm{circleAverage}(\log \|F\|, 0, r) = \log \|F(0)\| + \int_0^r \frac{n(t)}{t}\,dt$. -/
theorem circleAverage_log_norm_eq_log_add_integral_zeroCount {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hF0 : F 0 ≠ 0) :
    Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 r =
      Real.log ‖F 0‖ + ∫ t in 0..r, (zeroCount F t : ℝ) / t := by
  rw [circleAverage_log_norm_eq_log_add_finsum hr hrR hF hF0,
    integral_zeroCount_div_eq_finsum_log hr hrR hF hF0]

/-- **Jensen's formula (explicit angular and radial integral form)**: for `0 < r < R` and `F`
holomorphic on `ball 0 R` with `F 0 ≠ 0`,
$\frac{1}{2\pi} \int_0^{2\pi} \log\|F(r e^{i\theta})\|\,d\theta =
  \log\|F(0)\| + \int_0^r \frac{n(t)}{t}\,dt$. -/
theorem jensen_integral_formula {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hF0 : F 0 ≠ 0) :
    (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, Real.log ‖F (r * Complex.exp (θ * Complex.I))‖) =
      Real.log ‖F 0‖ + ∫ t in 0..r, (zeroCount F t : ℝ) / t := by
  have hj := circleAverage_log_norm_eq_log_add_integral_zeroCount hr hrR hF hF0
  rw [Real.circleAverage_def, smul_eq_mul] at hj
  simpa only [circleMap_zero] using hj

/-- Non-vacuity witness for `zeroCount`: `zeroCount (· - c) r = 1` when `‖c‖ ≤ r`. -/
theorem zeroCount_sub_const_of_norm_le {c : ℂ} {r : ℝ} (hc : ‖c‖ ≤ r) :
    zeroCount (fun z : ℂ ↦ z - c) r = 1 := by
  have hc_mem : c ∈ closedBall (0 : ℂ) r := by simpa using hc
  rw [zeroCount_def, finsum_eq_single _ c]
  · rw [divisor_sub_const_self hc_mem]; rfl
  · intro u huc; rw [divisor_sub_const_of_ne huc]; rfl

end JensenFormula

/-! ### 4. Symmetric Sequence Uniqueness Dichotomy in $\mathcal{O}^b(\mathbb{C}^d)$ -/
section SymmetricSequenceDichotomy

/-- The symmetric real point set $\{\pm u(k) : k \in \mathbb{N}_0\} \subseteq \mathbb{R}$
associated with a sequence `u : ℕ → ℝ`. -/
def symmetricSeqSet (u : ℕ → ℝ) : Set ℝ := {x : ℝ | ∃ k : ℕ, x = u k ∨ x = -u k}

/-- Definitional expansion of `symmetricSeqSet`. -/
theorem symmetricSeqSet_def (u : ℕ → ℝ) :
    symmetricSeqSet u = {x : ℝ | ∃ k : ℕ, x = u k ∨ x = -u k} := rfl

/-- Membership characterization for `symmetricSeqSet`. -/
@[simp, grind =]
theorem mem_symmetricSeqSet_iff {u : ℕ → ℝ} {x : ℝ} :
    x ∈ symmetricSeqSet u ↔ ∃ k : ℕ, x = u k ∨ x = -u k := Iff.rfl

/-- Every `u k` belongs to `symmetricSeqSet u`. -/
theorem apply_mem_symmetricSeqSet (u : ℕ → ℝ) (k : ℕ) : u k ∈ symmetricSeqSet u := ⟨k, Or.inl rfl⟩

/-- Every `-u k` belongs to `symmetricSeqSet u`. -/
theorem neg_apply_mem_symmetricSeqSet (u : ℕ → ℝ) (k : ℕ) :
    -u k ∈ symmetricSeqSet u := ⟨k, Or.inr rfl⟩

/-- Membership in the univariate quadratic-growth entire function space $\mathcal{O}^b(\mathbb{C})$:
`f : ℂ → ℂ` is entire and satisfies `‖f z‖ ≤ C * Real.exp (b * ‖z‖ ^ 2)` for some `C > 0`. -/
def MemUnivariateQuadraticEntire (b : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (b * ‖z‖ ^ 2)

/-- Definitional characterization of `MemUnivariateQuadraticEntire`. -/
theorem memUnivariateQuadraticEntire_def (b : ℝ) (f : ℂ → ℂ) :
    MemUnivariateQuadraticEntire b f ↔
      Differentiable ℂ f ∧ ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (b * ‖z‖ ^ 2) := Iff.rfl

/-- `simp` and `grind` characterization of `MemUnivariateQuadraticEntire`. -/
@[simp, grind =]
theorem memUnivariateQuadraticEntire_iff {b : ℝ} {f : ℂ → ℂ} :
    MemUnivariateQuadraticEntire b f ↔
      Differentiable ℂ f ∧ ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (b * ‖z‖ ^ 2) := Iff.rfl

/-- `ℂ`-submodule structure on $\mathcal{O}^b(\mathbb{C}) \subseteq (\mathbb{C} \to \mathbb{C})$. -/
def univariateQuadraticEntireSubmodule (b : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | MemUnivariateQuadraticEntire b f}
  zero_mem' := ⟨differentiable_zero, 1, one_pos, fun _ ↦ by
    rw [Pi.zero_apply, norm_zero, one_mul]; exact (Real.exp_pos _).le⟩
  add_mem' {f₁ f₂} := fun ⟨hd₁, C₁, hC₁, hb₁⟩ ⟨hd₂, C₂, hC₂, hb₂⟩ ↦
    ⟨hd₁.add hd₂, C₁ + C₂, add_pos hC₁ hC₂, fun z ↦
      (norm_add_le _ _).trans ((add_le_add (hb₁ z) (hb₂ z)).trans_eq (add_mul _ _ _).symm)⟩
  smul_mem' c {f} := fun ⟨hd, C, hC, hbf⟩ ↦
    ⟨hd.const_smul c, (‖c‖ + 1) * C, mul_pos (by positivity) hC, fun z ↦ by
      rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hbf z) (norm_nonneg c)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

/-- Membership in `univariateQuadraticEntireSubmodule b` is `MemUnivariateQuadraticEntire b`. -/
@[simp, grind =]
theorem mem_univariateQuadraticEntireSubmodule {b : ℝ} {f : ℂ → ℂ} :
    f ∈ univariateQuadraticEntireSubmodule b ↔ MemUnivariateQuadraticEntire b f := Iff.rfl

/-- Fixing all coordinates of `F ∈ MemQuadraticEntire b` except `j` yields a univariate entire
function in `MemUnivariateQuadraticEntire (b j)`. -/
theorem MemQuadraticEntire.update_slice {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemQuadraticEntire b F) (z : Fin d → ℂ) (j : Fin d) :
    MemUnivariateQuadraticEntire (b j) (fun w : ℂ ↦ F (Function.update z j w)) := by
  obtain ⟨hd, C, hC, hbound⟩ := memQuadraticEntire_iff.mp hF
  have hupd_diff : Differentiable ℂ (fun w : ℂ ↦ Function.update z j w) := by
    rw [differentiable_pi]; intro i
    by_cases hij : i = j
    · subst hij; simpa only [Function.update_self] using differentiable_fun_id
    · simpa only [Function.update_of_ne hij] using differentiable_const (z i)
  let K : ℝ := ∑ i ∈ Finset.univ.erase j, b i * ‖z i‖ ^ 2
  refine ⟨hd.comp hupd_diff, C * Real.exp K, mul_pos hC (Real.exp_pos K), fun w ↦ ?_⟩
  have hsum : ∑ i, b i * ‖Function.update z j w i‖ ^ 2 = b j * ‖w‖ ^ 2 + K := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  exact (hbound _).trans_eq (by rw [hsum, Real.exp_add]; ring)

private theorem differentiable_iterate_dslope_zero (n : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ ((Function.swap dslope (0 : ℂ))^[n] f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ, Function.comp_apply, Function.swap]
    refine ih ?_; rw [← differentiableOn_univ] at hf ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf

private lemma exists_entire_pow_mul_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_ne : F ≠ 0) :
    ∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧ G 0 ≠ 0 ∧ ∀ z : ℂ, F z = z ^ m * G z := by
  have hana := (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hF.differentiableOn
  have hnot_loc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), F z = 0 := fun hloc ↦ hF_ne (funext fun z ↦
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ 0) hloc (mem_univ z))
  obtain ⟨p, hp⟩ := hana 0 (mem_univ 0)
  refine ⟨p.order, (Function.swap dslope (0 : ℂ))^[p.order] F,
    differentiable_iterate_dslope_zero p.order hF,
    hp.iterate_dslope_fslope_ne_zero (fun hp0 ↦ hnot_loc (hp.locally_zero_iff.mpr hp0)), fun z ↦ ?_⟩
  simpa using hp.eq_pow_order_mul_iterate_dslope z

/-- **Jensen quadratic zero-count upper bound**: if `G : ℂ → ℂ` is entire with `G 0 ≠ 0` and
satisfies `‖G z‖ ≤ C * Real.exp (b * ‖z‖ ^ 2)` for `1 ≤ ‖z‖` (`0 ≤ b`), then for `r ≥ 1`,
$n_G(r) \le 2 (\log \max(C, 1) - \log \|G(0)\|) + 2 b e r^2$. -/
theorem zeroCount_le_quadratic_of_norm_le_exp_sq {G : ℂ → ℂ} {C b r : ℝ}
    (hG : Differentiable ℂ G) (hG0 : G 0 ≠ 0) (hb : 0 ≤ b)
    (hbound : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖G z‖ ≤ C * Real.exp (b * ‖z‖ ^ 2)) (hr : 1 ≤ r) :
    (zeroCount G r : ℝ) ≤
      2 * (Real.log (max C 1) - Real.log ‖G 0‖) + 2 * b * Real.exp 1 * r ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hsqrt_gt : 1 < Real.sqrt (Real.exp 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Real.exp 1) := Real.sqrt_lt_sqrt zero_le_one (Real.one_lt_exp_iff.mpr one_pos)
  let R : ℝ := Real.sqrt (Real.exp 1) * r
  have hR_gt_r : r < R := by simpa only [one_mul] using mul_lt_mul_of_pos_right hsqrt_gt hr_pos
  have hR_pos : 0 < R := hr_pos.trans hR_gt_r
  let C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le (le_max_right C 1)
  let M : ℝ := C₁ * Real.exp (b * Real.exp 1 * r ^ 2)
  have hM_ge : 1 ≤ M := by
    simpa only [mul_one] using
      mul_le_mul (le_max_right C 1) (Real.one_le_exp (by positivity)) zero_le_one hC₁_pos.le
  have hana_all := (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hG.differentiableOn
  have hsphere_bound : ∀ z ∈ sphere (0 : ℂ) |R|, ‖G z‖ ≤ M := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at hz
    have hz_sq : ‖z‖ ^ 2 = Real.exp 1 * r ^ 2 := by
      rw [hz, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le]
    exact (hbound z (by rw [hz]; nlinarith [hsqrt_gt])).trans
      ((mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le).trans_eq
        (by rw [hz_sq, ← mul_assoc]))
  have hj := (hana_all.mono (subset_univ _)).sum_divisor_le (c := 0) (r := r) (R := R)
    (by rwa [abs_of_pos hr_pos]) (by rwa [abs_of_pos hr_pos, abs_of_pos hR_pos])
    hM_ge hG0 hsphere_bound
  have hcast : (zeroCount G r : ℝ) = ((∑ᶠ u, divisor G (closedBall 0 |r|) u : ℤ) : ℝ) := by
    rw [abs_of_pos hr_pos,
      ← intCast_zeroCount_eq_finsum_divisor (hana_all.mono (subset_univ _)), Int.cast_natCast]
  have hlog_ratio : Real.log (R / r) = 1 / 2 := by
    rw [mul_div_cancel_right₀ _ hr_pos.ne', Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp]
  have hlog_num : Real.log (M / ‖G 0‖) =
      Real.log C₁ + b * Real.exp 1 * r ^ 2 - Real.log ‖G 0‖ := by
    rw [Real.log_div (zero_lt_one.trans_le hM_ge).ne' (norm_pos_iff.mpr hG0).ne',
      Real.log_mul hC₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hcast]; exact hj.trans_eq (by rw [hlog_num, hlog_ratio]; ring)

private lemma two_mul_succ_le_zeroCount_of_eqOn_symmetricSeqSet {G : ℂ → ℂ} {u : ℕ → ℝ}
    {k : ℕ} {r : ℝ} (hG : Differentiable ℂ G) (hG_ne : G ≠ 0)
    (hpos : ∀ n, 0 < u n) (hmono : StrictMono u)
    (hzero : ∀ z ∈ Complex.ofReal '' symmetricSeqSet u, G z = 0) (huk : u k ≤ r) :
    2 * (k + 1) ≤ zeroCount G r := by
  classical
  let posPt : ℕ → ℂ := fun i ↦ (u i : ℂ)
  let negPt : ℕ → ℂ := fun i ↦ ((-u i : ℝ) : ℂ)
  let Zpos : Finset ℂ := (Finset.range (k + 1)).image posPt
  let Zneg : Finset ℂ := (Finset.range (k + 1)).image negPt
  have hdisj : Disjoint Zpos Zneg := by
    rw [Finset.disjoint_left]; intro z hzp hzn
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hzp
    obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hzn
    linarith [hpos i₁, hpos i₂, Complex.ofReal_injective heq]
  let Z : Finset ℂ := Zpos ∪ Zneg
  have hcard : Z.card = 2 * (k + 1) := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ fun _ _ h ↦ hmono.injective (Complex.ofReal_injective h),
      Finset.card_image_of_injective _
        fun _ _ h ↦ hmono.injective (neg_injective (Complex.ofReal_injective h)),
      Finset.card_range, two_mul]
  have hana_all := (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hG.differentiableOn
  have hi_le : ∀ i ∈ Finset.range (k + 1), u i ≤ r := fun i hi ↦
    (hmono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans huk
  have hZ_sub : (Z : Set ℂ) ⊆ closedBall 0 r := fun z hz ↦ by
    rw [Finset.mem_coe, Finset.mem_union] at hz; rw [mem_closedBall_zero_iff]
    rcases hz with hz | hz <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    · simpa [posPt, abs_of_pos (hpos i)] using hi_le i hi
    · simpa [negPt, abs_of_pos (hpos i)] using hi_le i hi
  have hZ_zero : ∀ z ∈ Z, G z = 0 := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hz | hz <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    · exact hzero _ ⟨u i, apply_mem_symmetricSeqSet u i, rfl⟩
    · exact hzero _ ⟨-u i, neg_apply_mem_symmetricSeqSet u i, rfl⟩
  rw [← hcard]
  exact card_le_zeroCount_of_subset_closedBall (hana_all.mono (subset_univ _)) hZ_sub hZ_zero
    fun z _ hloc ↦ hG_ne (funext fun w ↦ hana_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) hloc (mem_univ w))

/-- **Univariate symmetric-sequence uniqueness theorem**: if `0 < b`, `u : ℕ → ℝ` is positive and
strictly increasing, and $\liminf_{k \to \infty} u(k) / \sqrt{k} < 1 / \sqrt{b e}$, then
`Complex.ofReal '' symmetricSeqSet u` is a uniqueness set for
`univariateQuadraticEntireSubmodule b`. -/
theorem isUniquenessSet_univariateQuadraticEntire_symmetricSeqSet {b : ℝ} {u : ℕ → ℝ}
    (hb : 0 < b) (hpos : ∀ k, 0 < u k) (hmono : StrictMono u)
    (hliminf : Filter.liminf (fun k : ℕ ↦ ((u k / Real.sqrt k : ℝ) : EReal)) atTop <
      ((1 / Real.sqrt (b * Real.exp 1) : ℝ) : EReal)) :
    IsUniquenessSet (univariateQuadraticEntireSubmodule b : Set (ℂ → ℂ))
      (Complex.ofReal '' symmetricSeqSet u) := by
  rw [isUniquenessSet_iff_eq_zero_of_eqOn_zero]
  intro F ⟨hF_diff, C, _, hF_bound⟩ hzero; by_contra hF_ne
  obtain ⟨m, G, hG_diff, hG0, hFG⟩ := exists_entire_pow_mul_ne_zero hF_diff hF_ne
  have hG_ne : G ≠ 0 := fun h0 ↦ hG0 (congrFun h0 0)
  have hG_zero : ∀ z ∈ Complex.ofReal '' symmetricSeqSet u, G z = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_ne0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
      rcases mem_symmetricSeqSet_iff.mp hx with ⟨k, rfl | rfl⟩
      · exact (hpos k).ne'
      · exact neg_ne_zero.mpr (hpos k).ne'
    exact (mul_eq_zero.mp (hFG (x : ℂ) ▸ hzero _ ⟨x, hx, rfl⟩)).resolve_left (pow_ne_zero m hx_ne0)
  have hG_bound : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖G z‖ ≤ C * Real.exp (b * ‖z‖ ^ 2) := fun z hz1 ↦
    (one_mul ‖G z‖).symm.trans_le ((mul_le_mul_of_nonneg_right (one_le_pow₀ (n := m) hz1)
      (norm_nonneg _)).trans (by rw [← norm_pow, ← norm_mul, ← hFG z]; exact hF_bound z))
  let L₀ : ℝ := 1 / Real.sqrt (b * Real.exp 1)
  have hbe_pos : 0 < b * Real.exp 1 := mul_pos hb (Real.exp_pos 1)
  let seqE : ℕ → EReal := fun k ↦ ((u k / Real.sqrt k : ℝ) : EReal)
  have hlim_nn : (0 : EReal) ≤ Filter.liminf seqE atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦
      EReal.coe_nonneg.mpr (div_nonneg (hpos k).le (Real.sqrt_nonneg _)))
  let r₀ : ℝ := (Filter.liminf seqE atTop).toReal
  have hr₀_coe : (r₀ : EReal) = Filter.liminf seqE atTop := EReal.coe_toReal
    (hliminf.trans_le le_top).ne (fun hbot ↦ absurd (hbot ▸ hlim_nn) (by simp))
  have hr₀_nn : 0 ≤ r₀ := EReal.coe_le_coe_iff.mp (hr₀_coe ▸ hlim_nn)
  have hr₀_lt : r₀ < L₀ := EReal.coe_lt_coe_iff.mp (hr₀_coe ▸ hliminf)
  let τ : ℝ := (r₀ + L₀) / 2
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < L₀ := by dsimp [τ]; linarith
  have hlim_lt_τ : Filter.liminf seqE atTop < (τ : EReal) :=
    hr₀_coe ▸ EReal.coe_lt_coe_iff.mpr (by dsimp [τ]; linarith)
  have hfreq : ∃ᶠ k : ℕ in atTop, u k / Real.sqrt k < τ :=
    (frequently_lt_of_liminf_lt (h := hlim_lt_τ)).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
  have hτ_sq : b * Real.exp 1 * τ ^ 2 < 1 := by
    have h1 : τ ^ 2 < L₀ ^ 2 := pow_lt_pow_left₀ hτ_lt hτ_pos.le (by decide)
    rw [show L₀ ^ 2 = 1 / (b * Real.exp 1) by
      dsimp [L₀]; rw [div_pow, one_pow, Real.sq_sqrt hbe_pos.le]] at h1
    exact (lt_div_iff₀' hbe_pos).mp h1
  let δ : ℝ := 2 - 2 * (b * Real.exp 1 * τ ^ 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let K : ℝ := 2 * (Real.log (max C 1) - Real.log ‖G 0‖)
  let N : ℕ := ⌈(max 0 (K + 2 * b * Real.exp 1) + 1) / δ⌉₊ + 1
  obtain ⟨k, hkN, hk_lt⟩ := (Filter.frequently_atTop.mp hfreq) N
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have huk_sq : (u k) ^ 2 < τ ^ 2 * (k : ℝ) :=
    (pow_lt_pow_left₀ ((div_lt_iff₀ hsqrt_pos).mp hk_lt) (hpos k).le (by decide)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)])
  let rk : ℝ := max 1 (u k)
  have hrk_sq : rk ^ 2 ≤ 1 + τ ^ 2 * (k : ℝ) := by
    rcases le_total (u k) 1 with hle1 | hge1
    · rw [show rk = 1 from max_eq_left hle1, one_pow]
      linarith [mul_nonneg (sq_nonneg τ) (Nat.cast_nonneg (α := ℝ) k)]
    · rw [show rk = u k from max_eq_right hge1]; linarith
  have hlow : (2 * (k + 1 : ℕ) : ℝ) ≤ (zeroCount G rk : ℝ) := by
    exact_mod_cast two_mul_succ_le_zeroCount_of_eqOn_symmetricSeqSet
      hG_diff hG_ne hpos hmono hG_zero (le_max_right 1 (u k))
  have hup : (zeroCount G rk : ℝ) ≤ K + 2 * b * Real.exp 1 * rk ^ 2 :=
    zeroCount_le_quadratic_of_norm_le_exp_sq hG_diff hG0 hb.le hG_bound (le_max_left 1 (u k))
  have hk_bound : δ * (k : ℝ) ≤ K + 2 * b * Real.exp 1 - 2 := by
    have hmul : 2 * b * Real.exp 1 * rk ^ 2 ≤
        2 * b * Real.exp 1 + 2 * (b * Real.exp 1 * τ ^ 2) * (k : ℝ) :=
      (mul_le_mul_of_nonneg_left hrk_sq (by positivity)).trans_eq (by ring)
    have hcast : (2 * (k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    have hsub : δ * (k : ℝ) = 2 * (k : ℝ) - 2 * (b * Real.exp 1 * τ ^ 2) * (k : ℝ) := by
      dsimp [δ]; ring
    linarith
  have hk_ge_ceil : (max 0 (K + 2 * b * Real.exp 1) + 1) / δ < (k : ℝ) := by
    have hceil := Nat.le_ceil ((max 0 (K + 2 * b * Real.exp 1) + 1) / δ)
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
    have hN_def : (N : ℝ) = (⌈(max 0 (K + 2 * b * Real.exp 1) + 1) / δ⌉₊ : ℝ) + 1 := by
      dsimp [N]; push_cast; rfl
    linarith
  linarith [(div_lt_iff₀' hδ_pos).mp hk_ge_ceil, le_max_right 0 (K + 2 * b * Real.exp 1)]

/-- **Multivariate symmetric-sequence uniqueness theorem**: let `b : Fin d → ℝ` have strictly
positive coordinates and let `u : Fin d → ℕ → ℝ` be coordinatewise positive and strictly
increasing. If $\liminf_{k \to \infty} u_j(k) / \sqrt{k} < 1 / \sqrt{b_j e}$ for every `j : Fin d`,
then `realToComplex '' (Set.univ.pi fun j ↦ symmetricSeqSet (u j))` is a uniqueness set for
`quadraticEntireSubmodule b` ($\mathcal{O}^b(\mathbb{C}^d)$). -/
theorem isUniquenessSet_quadraticEntire_symmetricSeqSet {d : ℕ} {b : Fin d → ℝ}
    {u : Fin d → ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hpos : ∀ j k, 0 < u j k) (hmono : ∀ j, StrictMono (u j))
    (hliminf : ∀ j,
      Filter.liminf (fun k : ℕ ↦ ((u j k / Real.sqrt k : ℝ) : EReal)) atTop <
        ((1 / Real.sqrt (b j * Real.exp 1) : ℝ) : EReal)) :
    IsUniquenessSet (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' (Set.univ.pi fun j ↦ symmetricSeqSet (u j))) := by
  rw [image_realToComplex_pi]
  exact IsUniquenessSet.pi
    (𝒮ᵢ := fun j ↦ (univariateQuadraticEntireSubmodule (b j) : Set (ℂ → ℂ)))
    (fun _ hF z j ↦ (mem_quadraticEntireSubmodule.mp hF).update_slice z j)
    (fun j ↦ isUniquenessSet_univariateQuadraticEntire_symmetricSeqSet
      (hb j) (hpos j) (hmono j) (hliminf j))

private lemma norm_sin_mul_I_div_le_exp {x : ℝ} (hx : 0 < x) :
    ‖Complex.sin ((x : ℂ) * Complex.I) / ((x : ℂ) * Complex.I)‖ ≤ Real.exp x := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_div, norm_mul, norm_mul, Complex.norm_I,
    mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Real.sinh_eq, Real.norm_of_nonneg (div_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) zero_le_two), div_le_iff₀ hx]
  have hmul : (-2 * x + 1) * Real.exp x ≤ Real.exp (-x) :=
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * x)) (Real.exp_pos x).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  linarith

private lemma one_add_mul_le_mul_exp {c₀ δ s : ℝ} (hc₀ : 0 ≤ c₀) (hδ : 0 < δ) (hs : 0 ≤ s) :
    1 + c₀ * s ≤ (1 + c₀ / δ) * Real.exp (δ * s) := by
  have hexp : 1 + δ * s ≤ Real.exp (δ * s) := by linarith [Real.add_one_le_exp (δ * s)]
  have h1 : (1 + c₀ / δ) * (1 + δ * s) = 1 + c₀ / δ + (c₀ + δ) * s := by
    field_simp [hδ.ne']; ring
  calc 1 + c₀ * s ≤ (1 + c₀ / δ) * (1 + δ * s) := by
        rw [h1]; linarith [div_nonneg hc₀ hδ.le, mul_nonneg hδ.le hs]
    _ ≤ (1 + c₀ / δ) * Real.exp (δ * s) := mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma exists_weierstrass_entire_of_sq_ge {γ : ℕ → ℝ} {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hγ : ∀ n : ℕ, (Real.pi / b₀) * (n + 1 : ℝ) ≤ γ n) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P 0 = 1 ∧
      (∀ n : ℕ, P (γ n : ℂ) = 0) ∧ (∀ w : ℂ, ‖P w‖ ≤ Real.exp (b₀ * ‖w‖)) := by
  let term : ℕ → ℂ → ℂ := fun n w ↦ -w ^ 2 / (γ n : ℂ) ^ 2
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦
    lt_of_lt_of_le (mul_pos (div_pos Real.pi_pos hb₀) (by positivity)) (hγ n)
  have hγ_inv_sq : ∀ n : ℕ, 1 / (γ n) ^ 2 ≤ b₀ ^ 2 / (Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) := fun n ↦ by
    have hpos_lhs : 0 < (Real.pi / b₀) * (n + 1 : ℝ) :=
      mul_pos (div_pos Real.pi_pos hb₀) (by positivity)
    refine (one_div_le_one_div_of_le (sq_pos_of_pos hpos_lhs)
      (pow_le_pow_left₀ hpos_lhs.le (hγ n) 2)).trans_eq ?_
    field_simp [hb₀.ne', Real.pi_ne_zero]
  have hterm_norm : ∀ (n : ℕ) (w : ℂ),
      ‖term n w‖ ≤ (b₀ ^ 2 * ‖w‖ ^ 2 / Real.pi ^ 2) * (1 / (n + 1 : ℝ) ^ 2) := fun n w ↦ by
    refine (by dsimp [term]; rw [norm_div, norm_neg, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hγ_pos n).le, div_eq_mul_one_div] :
      ‖term n w‖ = ‖w‖ ^ 2 * (1 / (γ n) ^ 2)).trans_le ?_
    exact (mul_le_mul_of_nonneg_left (hγ_inv_sq n) (sq_nonneg _)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  have hsum_base : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ 2) := by
    simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using
      ((Real.summable_nat_pow_inv (p := 2)).mpr Nat.one_lt_two).comp_injective
        (add_left_injective 1)
  have hmult_compact : ∀ Z : Set ℂ, IsCompact Z →
      MultipliableUniformlyOn (fun n w ↦ 1 + term n w) Z := fun Z hZC ↦ by
    obtain ⟨B, hB⟩ := bddAbove_def.mp (hZC.bddAbove_image (continuous_norm.pow 2).continuousOn)
    refine Summable.multipliableUniformlyOn_nat_one_add hZC
      (hsum_base.mul_left (b₀ ^ 2 * max B 0 / Real.pi ^ 2)) ?_ (by fun_prop)
    filter_upwards with n w hw
    exact (hterm_norm n w).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hB _ ⟨w, hw, rfl⟩).trans (le_max_left B 0)) (sq_nonneg b₀))
        (sq_nonneg Real.pi)) (by positivity))
  let P : ℂ → ℂ := fun w ↦ ∏' n : ℕ, (1 + term n w)
  have hloc : HasProdLocallyUniformlyOn (fun n w ↦ 1 + term n w) P Set.univ :=
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
      fun Z _ hZC ↦ (hmult_compact Z hZC).hasProdUniformlyOn
  have hP_diff : Differentiable ℂ P := by
    rw [← differentiableOn_univ]
    exact hloc.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
      (Eventually.of_forall fun _ ↦ by fun_prop) isOpen_univ
  have hP0 : P 0 = 1 := by simp [P, term]
  have hP_zero : ∀ n₀ : ℕ, P (γ n₀ : ℂ) = 0 := fun n₀ ↦ by
    refine tendsto_nhds_unique (hloc.hasProd (mem_univ (γ n₀ : ℂ))).tendsto_prod_nat
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop n₀] with N hN; symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hN) ?_
    dsimp [term]
    rw [neg_div, div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hγ_pos n₀).ne')),
      add_neg_cancel]
  have hP_bound : ∀ w : ℂ, ‖P w‖ ≤ Real.exp (b₀ * ‖w‖) := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0; simp [hP0]
    · let x : ℝ := b₀ * ‖w‖
      have hx_pos : 0 < x := mul_pos hb₀ (norm_pos_iff.mpr hw0)
      let zx : ℂ := ((x / Real.pi : ℝ) : ℂ) * Complex.I
      have hzx_ne : zx ≠ 0 := mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (div_pos hx_pos Real.pi_pos).ne') Complex.I_ne_zero
      have hpizx : (Real.pi : ℂ) * zx = (x : ℂ) * Complex.I := by
        dsimp [zx]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ Real.pi_ne_zero]
      have hsine_eq : ∀ n : ℕ,
          1 + sineTerm zx n = ((1 + x ^ 2 / (Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) : ℝ) : ℂ) := fun n ↦ by
        change 1 + -zx ^ 2 / ((n : ℂ) + 1) ^ 2 = _
        have hsq : zx ^ 2 = -((x ^ 2 / Real.pi ^ 2 : ℝ) : ℂ) := by
          dsimp [zx]; rw [mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow, div_pow]
        rw [hsq, neg_neg]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
          (by exact_mod_cast Nat.succ_ne_zero n : ((n : ℂ) + 1) ≠ 0)]
      have hprod_le : ∀ N : ℕ, ‖∏ n ∈ Finset.range N, (1 + term n w)‖ ≤
          ‖∏ n ∈ Finset.range N, (1 + sineTerm zx n)‖ := fun N ↦ by
        rw [norm_prod, norm_prod]; gcongr with n
        rw [hsine_eq n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc ‖1 + term n w‖ ≤ 1 + ‖term n w‖ := by simpa using norm_add_le (1 : ℂ) (term n w)
          _ ≤ 1 + (b₀ ^ 2 * ‖w‖ ^ 2 / Real.pi ^ 2) * (1 / (n + 1 : ℝ) ^ 2) :=
              add_le_add_right (hterm_norm n w) 1
          _ = 1 + x ^ 2 / (Real.pi ^ 2 * (n + 1 : ℝ) ^ 2) := by
              dsimp [x]; field_simp [Real.pi_ne_zero]
      have hle_sin : ‖P w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * zx) / ((Real.pi : ℂ) * zx)‖ :=
        le_of_tendsto_of_tendsto (hloc.hasProd (mem_univ w)).tendsto_prod_nat.norm
          (tendsto_euler_sin_prod' hzx_ne).norm (Eventually.of_forall hprod_le)
      rw [hpizx] at hle_sin
      exact hle_sin.trans (norm_sin_mul_I_div_le_exp hx_pos)
  exact ⟨P, hP_diff, hP0, hP_zero, hP_bound⟩

/-- **Weierstrass non-uniqueness witness construction**: if `0 < b`, `u : ℕ → ℝ` is positive, and
$\sqrt{\pi / b} < \liminf_{k \to \infty} u(k) / \sqrt{k}$, then there exists a nonzero entire
function `W ∈ MemUnivariateQuadraticEntire b` vanishing on
`Complex.ofReal '' insert 0 (symmetricSeqSet u)`. -/
theorem exists_memUnivariateQuadraticEntire_ne_zero_eqOn_insert_zero {b : ℝ} {u : ℕ → ℝ}
    (hb : 0 < b) (hpos : ∀ k, 0 < u k)
    (hliminf : ((Real.sqrt (Real.pi / b) : ℝ) : EReal) <
      Filter.liminf (fun k : ℕ ↦ ((u k / Real.sqrt k : ℝ) : EReal)) atTop) :
    ∃ W : ℂ → ℂ, MemUnivariateQuadraticEntire b W ∧ W ≠ 0 ∧
      ∀ z ∈ Complex.ofReal '' insert (0 : ℝ) (symmetricSeqSet u), W z = 0 := by
  let a₀ : ℝ := Real.sqrt (Real.pi / b)
  have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  let seqE : ℕ → EReal := fun k ↦ ((u k / Real.sqrt k : ℝ) : EReal)
  obtain ⟨c, hac, hc_lt⟩ : ∃ c : ℝ, a₀ < c ∧ (c : EReal) < Filter.liminf seqE atTop := by
    by_cases htop : Filter.liminf seqE atTop = ⊤
    · exact ⟨a₀ + 1, by linarith, htop ▸ EReal.coe_lt_top (a₀ + 1)⟩
    · have hbot : Filter.liminf seqE atTop ≠ ⊥ := fun hb' ↦ absurd (hb' ▸ hliminf) (by simp)
      let L : ℝ := (Filter.liminf seqE atTop).toReal
      have hL_coe : (L : EReal) = Filter.liminf seqE atTop := EReal.coe_toReal htop hbot
      have haL : a₀ < L := EReal.coe_lt_coe_iff.mp (hL_coe ▸ hliminf)
      exact ⟨(a₀ + L) / 2, by linarith, hL_coe ▸ EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hc_pos : 0 < c := ha₀_pos.trans hac
  have hpi_lt_bc2 : Real.pi / c ^ 2 < b := by
    have hsq : Real.pi / b < c ^ 2 := by
      rw [← Real.sq_sqrt (div_pos Real.pi_pos hb).le]
      exact pow_lt_pow_left₀ hac ha₀_pos.le (by decide)
    exact (div_lt_iff₀ (sq_pos_of_pos hc_pos)).mpr ((div_lt_iff₀' hb).mp hsq)
  let b₀ : ℝ := (Real.pi / c ^ 2 + b) / 2
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; positivity
  have hb₀_lt_b : b₀ < b := by dsimp [b₀]; linarith
  have hpi_b₀_lt_c2 : Real.pi / b₀ < c ^ 2 :=
    (div_lt_iff₀ hb₀_pos).mpr ((div_lt_iff₀' (sq_pos_of_pos hc_pos)).mp (by dsimp [b₀]; linarith))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((eventually_lt_of_lt_liminf hc_lt).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk)
  let K : ℕ := max K₀ 1
  let γ : ℕ → ℝ := fun n ↦ (u (K + n)) ^ 2
  have hγ_ge : ∀ n : ℕ, (Real.pi / b₀) * (n + 1 : ℝ) ≤ γ n := fun n ↦ by
    have hk_ge : K₀ ≤ K + n := (le_max_left K₀ 1).trans (Nat.le_add_right K n)
    have hk_pos : 1 ≤ K + n := (le_max_right K₀ 1).trans (Nat.le_add_right K n)
    have hcu : c * Real.sqrt (K + n : ℕ) < u (K + n) :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hk_pos))).mp (hK₀ (K + n) hk_ge)
    have hsq : c ^ 2 * ((K + n : ℕ) : ℝ) ≤ γ n := by
      calc c ^ 2 * ((K + n : ℕ) : ℝ)
          = (c * Real.sqrt (K + n : ℕ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        _ ≤ (u (K + n)) ^ 2 := pow_le_pow_left₀ (by positivity) hcu.le 2
    have hn_le : (n + 1 : ℝ) ≤ ((K + n : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ K + n)
    exact (mul_le_mul_of_nonneg_right hpi_b₀_lt_c2.le (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hn_le (sq_nonneg c)).trans hsq)
  obtain ⟨P, hP_diff, hP0, hP_zero, hP_bound⟩ := exists_weierstrass_entire_of_sq_ge hb₀_pos hγ_ge
  let F₀ : ℂ → ℂ := fun z ↦ (∏ k ∈ Finset.range K, (1 - z ^ 2 / (u k : ℂ) ^ 2)) * P (z ^ 2)
  have hprod_diff : ∀ s : Finset ℕ,
      Differentiable ℂ (fun z : ℂ ↦ ∏ k ∈ s, (1 - z ^ 2 / (u k : ℂ) ^ 2)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hks ih =>
      simp only [Finset.prod_cons]
      exact ((differentiable_const 1).sub ((differentiable_fun_id.pow 2).div_const _)).mul ih
  have hF₀_diff : Differentiable ℂ F₀ :=
    (hprod_diff (Finset.range K)).mul (hP_diff.comp (differentiable_fun_id.pow 2))
  let W : ℂ → ℂ := fun z ↦ z * F₀ z
  have hW_ne : W ≠ 0 := fun hW0 ↦ by
    have hd1 : HasDerivAt W (1 * F₀ 0 + (0 : ℂ) * deriv F₀ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hF₀_diff.differentiableAt.hasDerivAt
    have hF₀0 : F₀ 0 = 1 := by simp [F₀, hP0]
    rw [hF₀0, mul_one, zero_mul, add_zero] at hd1
    exact one_ne_zero (hd1.unique (hW0 ▸ hasDerivAt_const (0 : ℂ) (0 : ℂ)))
  have hW_vanish : ∀ z ∈ Complex.ofReal '' insert (0 : ℝ) (symmetricSeqSet u), W z = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_insert_iff.mp hx with rfl | hx_symm
    · simp [W]
    · rcases mem_symmetricSeqSet_iff.mp hx_symm with ⟨k, hxk⟩
      have hx_sq : ((x : ℂ)) ^ 2 = (u k : ℂ) ^ 2 := by rcases hxk with rfl | rfl <;> simp
      by_cases hkK : k < K
      · have hprod0 : (∏ i ∈ Finset.range K, (1 - (x : ℂ) ^ 2 / (u i : ℂ) ^ 2)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hkK) ?_
          rw [hx_sq, div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hpos k).ne')), sub_self]
        simp [W, F₀, hprod0]
      · push Not at hkK
        have hz4 : ((x : ℂ)) ^ 2 = (γ (k - K) : ℂ) := by
          rw [hx_sq]; dsimp [γ]; rw [Nat.add_sub_of_le hkK, Complex.ofReal_pow]
        simp [W, F₀, hz4, hP_zero (k - K)]
  let δ : ℝ := (b - b₀) / (K + 1 : ℝ)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hb₀_lt_b) (by positivity)
  let C : ℝ := (1 + 1 / δ) * ∏ k ∈ Finset.range K, (1 + (1 / (u k) ^ 2) / δ)
  refine ⟨W, ⟨differentiable_fun_id.mul hF₀_diff, C,
    mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by positivity), fun z ↦ ?_⟩,
    hW_ne, hW_vanish⟩
  have hz_le : ‖z‖ ≤ (1 + 1 / δ) * Real.exp (δ * ‖z‖ ^ 2) :=
    (by nlinarith [sq_nonneg (‖z‖ - 1)] : ‖z‖ ≤ 1 + 1 * ‖z‖ ^ 2).trans
      (one_add_mul_le_mul_exp zero_le_one hδ_pos (sq_nonneg _))
  have hpref_le : ‖∏ k ∈ Finset.range K, (1 - z ^ 2 / (u k : ℂ) ^ 2)‖ ≤
      (∏ k ∈ Finset.range K, (1 + (1 / (u k) ^ 2) / δ)) * Real.exp ((K : ℝ) * δ * ‖z‖ ^ 2) := by
    rw [norm_prod]
    have hstep : (∏ k ∈ Finset.range K, ‖1 - z ^ 2 / (u k : ℂ) ^ 2‖) ≤
        ∏ k ∈ Finset.range K, ((1 + (1 / (u k) ^ 2) / δ) * Real.exp (δ * ‖z‖ ^ 2)) := by
      gcongr with k
      refine ((norm_sub_le _ _).trans_eq ?_).trans
        (one_add_mul_le_mul_exp (by positivity) hδ_pos (sq_nonneg _))
      rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hpos k).le, div_eq_inv_mul, one_div]
    refine hstep.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    congr 2; ring
  have hP_z2 : ‖P (z ^ 2)‖ ≤ Real.exp (b₀ * ‖z‖ ^ 2) := by rw [← norm_pow]; exact hP_bound (z ^ 2)
  have hexp_sum : δ * ‖z‖ ^ 2 + ((K : ℝ) * δ * ‖z‖ ^ 2 + b₀ * ‖z‖ ^ 2) = b * ‖z‖ ^ 2 := by
    linear_combination ‖z‖ ^ 2 * (mul_div_cancel₀ (b - b₀) (by positivity : (K + 1 : ℝ) ≠ 0))
  calc ‖W z‖ = ‖z‖ * (‖∏ k ∈ Finset.range K, (1 - z ^ 2 / (u k : ℂ) ^ 2)‖ * ‖P (z ^ 2)‖) := by
        simp only [W, F₀, norm_mul]
    _ ≤ ((1 + 1 / δ) * Real.exp (δ * ‖z‖ ^ 2)) *
          (((∏ k ∈ Finset.range K, (1 + (1 / (u k) ^ 2) / δ)) *
            Real.exp ((K : ℝ) * δ * ‖z‖ ^ 2)) * Real.exp (b₀ * ‖z‖ ^ 2)) :=
        mul_le_mul hz_le (mul_le_mul hpref_le hP_z2 (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = C * Real.exp (b * ‖z‖ ^ 2) := by
        dsimp [C]; rw [← hexp_sum, Real.exp_add, Real.exp_add]; ring

/-- **Multivariate symmetric-sequence non-uniqueness (including zero)**: if `∀ j, 0 ≤ b j` and for
some `j₀ : Fin d` we have `0 < b j₀`, `∀ k, 0 < u j₀ k`, and
$\sqrt{\pi / b_{j_0}} < \liminf_{k \to \infty} u_{j_0}(k) / \sqrt{k}$, then
`realToComplex '' (Set.univ.pi fun j ↦ insert 0 (symmetricSeqSet (u j)))` is *not* a uniqueness set
for `quadraticEntireSubmodule b`. -/
theorem not_isUniquenessSet_quadraticEntire_insert_zero_symmetricSeqSet {d : ℕ}
    {b : Fin d → ℝ} {u : Fin d → ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j) {j₀ : Fin d}
    (hb₀ : 0 < b j₀) (hpos₀ : ∀ k, 0 < u j₀ k)
    (hliminf : ((Real.sqrt (Real.pi / b j₀) : ℝ) : EReal) <
      Filter.liminf (fun k : ℕ ↦ ((u j₀ k / Real.sqrt k : ℝ) : EReal)) atTop) :
    ¬ IsUniquenessSet (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' (Set.univ.pi fun j ↦ insert (0 : ℝ) (symmetricSeqSet (u j)))) := by
  intro huniq
  obtain ⟨W, ⟨hW_diff, C, hC, hW_bound⟩, hW_ne, hW_zero⟩ :=
    exists_memUnivariateQuadraticEntire_ne_zero_eqOn_insert_zero hb₀ hpos₀ hliminf
  have hH_mem : (fun z : Fin d → ℂ ↦ W (z j₀)) ∈ quadraticEntireSubmodule b :=
    mem_quadraticEntireSubmodule.mpr <| memQuadraticEntire_iff.mpr
      ⟨hW_diff.comp (differentiable_apply j₀), C, hC, fun z ↦ (hW_bound (z j₀)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (Finset.single_le_sum (f := fun j ↦ b j * ‖z j‖ ^ 2)
            (fun j _ ↦ mul_nonneg (hb_nn j) (sq_nonneg _)) (Finset.mem_univ j₀))) hC.le)⟩
  have hH0 := (isUniquenessSet_iff_eq_zero_of_eqOn_zero (quadraticEntireSubmodule b) _).mp
    huniq hH_mem fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := hz; exact hW_zero (x j₀ : ℂ) ⟨x j₀, hx j₀ (mem_univ j₀), rfl⟩
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hW_ne
  exact hw₀ (congrFun hH0 (fun _ ↦ w₀))

/-- **Multivariate symmetric-sequence non-uniqueness**: if `∀ j, 0 ≤ b j` and for some `j₀ : Fin d`
we have `0 < b j₀`, `∀ k, 0 < u j₀ k`, and
$\sqrt{\pi / b_{j_0}} < \liminf_{k \to \infty} u_{j_0}(k) / \sqrt{k}$, then
`realToComplex '' (Set.univ.pi fun j ↦ symmetricSeqSet (u j))` is *not* a uniqueness set for
`quadraticEntireSubmodule b`. -/
theorem not_isUniquenessSet_quadraticEntire_symmetricSeqSet {d : ℕ}
    {b : Fin d → ℝ} {u : Fin d → ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j) {j₀ : Fin d}
    (hb₀ : 0 < b j₀) (hpos₀ : ∀ k, 0 < u j₀ k)
    (hliminf : ((Real.sqrt (Real.pi / b j₀) : ℝ) : EReal) <
      Filter.liminf (fun k : ℕ ↦ ((u j₀ k / Real.sqrt k : ℝ) : EReal)) atTop) :
    ¬ IsUniquenessSet (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' (Set.univ.pi fun j ↦ symmetricSeqSet (u j))) :=
  fun huniq ↦ not_isUniquenessSet_quadraticEntire_insert_zero_symmetricSeqSet
    hb_nn hb₀ hpos₀ hliminf (huniq.mono_set (image_mono (pi_mono fun _ _ ↦ subset_insert 0 _)))

end SymmetricSequenceDichotomy

/-! ### 5. Rectangular Square-Root Lattices, Phase-Space Bridges, and Sharpness -/
section SquareRootLatticeUniqueness

private lemma tendsto_mul_sqrt_succ_div_sqrt (τ : ℝ) :
    Tendsto (fun k : ℕ ↦ τ * Real.sqrt (k + 1 : ℕ) / Real.sqrt k) atTop (𝓝 τ) := by
  have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) :
      Tendsto (fun k : ℕ ↦ 1 + 1 / (k : ℝ)) atTop (𝓝 1)).congr' <| by
        filter_upwards [eventually_gt_atTop 0] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        push_cast; field_simp [hk0]
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (((k + 1 : ℕ) : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hratio
  refine (by simpa using tendsto_const_nhds.mul hsqrt :
    Tendsto (fun k : ℕ ↦ τ * Real.sqrt (((k + 1 : ℕ) : ℝ) / (k : ℝ))) atTop (𝓝 τ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k _
  rw [Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc]

private lemma liminf_mul_sqrt_succ_div_sqrt (τ : ℝ) :
    Filter.liminf (fun k : ℕ ↦ ((τ * Real.sqrt (k + 1 : ℕ) / Real.sqrt k : ℝ) : EReal)) atTop =
      (τ : EReal) :=
  ((continuous_coe_real_ereal.tendsto τ).comp (tendsto_mul_sqrt_succ_div_sqrt τ)).liminf_eq

private lemma symmetricSeqSet_mul_sqrt_succ_subset (τ : ℝ) :
    symmetricSeqSet (fun k : ℕ ↦ τ * Real.sqrt (k + 1 : ℕ)) ⊆ (τ * ·) '' sqrtInt := by
  rintro x ⟨k, rfl | rfl⟩
  · exact ⟨Real.sqrt (k + 1 : ℕ), sqrt_nat_mem_sqrtInt (k + 1), rfl⟩
  · exact ⟨-Real.sqrt (k + 1 : ℕ), neg_sqrt_nat_mem_sqrtInt (k + 1), mul_neg τ _⟩

/-- **Univariate square-root uniqueness theorem**: if `0 < b`, `0 < τ`, and
`τ < Real.sqrt (1 / (b * Real.exp 1))`, then `Complex.ofReal '' ((τ * ·) '' sqrtInt)` is a
uniqueness set for `univariateQuadraticEntireSubmodule b`. -/
theorem isUniquenessSet_univariateQuadraticEntire_sqrtInt {b τ : ℝ}
    (hb : 0 < b) (hτ : 0 < τ) (hτ_lt : τ < Real.sqrt (1 / (b * Real.exp 1))) :
    IsUniquenessSet (univariateQuadraticEntireSubmodule b : Set (ℂ → ℂ))
      (Complex.ofReal '' ((τ * ·) '' sqrtInt)) := by
  have hmono : StrictMono (fun k : ℕ ↦ τ * Real.sqrt (k + 1 : ℕ)) := fun i j hij ↦
    mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_lt_succ hij)) hτ
  refine (isUniquenessSet_univariateQuadraticEntire_symmetricSeqSet hb
    (fun k ↦ mul_pos hτ (Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos k))) hmono ?_).mono_set
    (image_mono (symmetricSeqSet_mul_sqrt_succ_subset τ))
  rw [liminf_mul_sqrt_succ_div_sqrt τ]
  exact EReal.coe_lt_coe_iff.mpr (hτ_lt.trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]))

/-- **Rectangular square-root lattice uniqueness**: let `b τ : Fin d → ℝ` have strictly positive
coordinates satisfying `τ j < Real.sqrt (1 / (b j * Real.exp 1))` for every `j : Fin d`. Then
`realToComplex '' squareRootLattice (Matrix.diagonal τ)` is a uniqueness set for
`quadraticEntireSubmodule b` ($\mathcal{O}^b(\mathbb{C}^d)$). -/
theorem isUniquenessSet_quadraticEntire_diagonal {d : ℕ} {b τ : Fin d → ℝ}
    (hb : ∀ j, 0 < b j) (hτ : ∀ j, 0 < τ j)
    (hτ_lt : ∀ j, τ j < Real.sqrt (1 / (b j * Real.exp 1))) :
    IsUniquenessSet (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' squareRootLattice (Matrix.diagonal τ)) := by
  rw [image_realToComplex_squareRootLattice_diagonal]
  exact IsUniquenessSet.pi
    (𝒮ᵢ := fun j ↦ (univariateQuadraticEntireSubmodule (b j) : Set (ℂ → ℂ)))
    (fun _ hF z j ↦ (mem_quadraticEntireSubmodule.mp hF).update_slice z j)
    (fun j ↦ isUniquenessSet_univariateQuadraticEntire_sqrtInt (hb j) (hτ j) (hτ_lt j))

/-- Signed-diagonal rectangular square-root lattice uniqueness: since `sqrtInt` is symmetric under
negation, only `τ j ≠ 0` and `|τ j| < Real.sqrt (1 / (b j * Real.exp 1))` are required. -/
theorem isUniquenessSet_quadraticEntire_diagonal_of_abs_lt {d : ℕ} {b τ : Fin d → ℝ}
    (hb : ∀ j, 0 < b j) (hτ : ∀ j, τ j ≠ 0)
    (hτ_lt : ∀ j, |τ j| < Real.sqrt (1 / (b j * Real.exp 1))) :
    IsUniquenessSet (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' squareRootLattice (Matrix.diagonal τ)) := by
  have heq_lat : squareRootLattice (Matrix.diagonal τ) =
      squareRootLattice (Matrix.diagonal fun j ↦ |τ j|) := by
    rw [squareRootLattice_diagonal, squareRootLattice_diagonal]; congr 1; funext j
    rcases le_or_gt 0 (τ j) with hpos | hneg
    · rw [abs_of_nonneg hpos]
    · rw [abs_of_neg hneg]; ext x; simp only [mem_image]
      refine ⟨fun ⟨y, hy, _⟩ ↦ ⟨-y, ?_, by linarith⟩,
        fun ⟨y, hy, _⟩ ↦ ⟨-y, ?_, by linarith⟩⟩ <;>
      · rcases mem_sqrtInt_iff.mp hy with ⟨n, rfl | rfl⟩
        · exact neg_sqrt_nat_mem_sqrtInt n
        · rw [neg_neg]; exact sqrt_nat_mem_sqrtInt n
  rw [heq_lat]
  exact isUniquenessSet_quadraticEntire_diagonal hb (fun j ↦ abs_pos.mpr (hτ j)) hτ_lt

/-- Real-restriction equality form of rectangular square-root lattice uniqueness. -/
theorem eq_of_memQuadraticEntire_of_eqOn_squareRootLattice_diagonal {d : ℕ}
    {b τ : Fin d → ℝ} {F H : (Fin d → ℂ) → ℂ}
    (hb : ∀ j, 0 < b j) (hτ : ∀ j, 0 < τ j)
    (hτ_lt : ∀ j, τ j < Real.sqrt (1 / (b j * Real.exp 1)))
    (hF : MemQuadraticEntire b F) (hH : MemQuadraticEntire b H)
    (heq : EqOn (realRestriction F) (realRestriction H)
      (squareRootLattice (Matrix.diagonal τ))) :
    F = H :=
  (isUniquenessSet_quadraticEntire_diagonal hb hτ hτ_lt).eq_of_eqOn
    (mem_quadraticEntireSubmodule.mpr hF) (mem_quadraticEntireSubmodule.mpr hH)
    (eqOn_image_realToComplex_iff_eqOn_realRestriction.mpr heq)

/-- Rectangular square-root lattice uniqueness for the anisotropic window space
$\mathcal{O}_a^b(\mathbb{C}^d)$ under `0 < a j`, `0 < b j`, and
`0 < τ j < Real.sqrt (1 / (b j * Real.exp 1))`. -/
theorem isUniquenessSet_anisotropicEntire_diagonal {d : ℕ} {a b τ : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hτ : ∀ j, 0 < τ j)
    (hτ_lt : ∀ j, τ j < Real.sqrt (1 / (b j * Real.exp 1))) :
    IsUniquenessSet (anisotropicEntireSubmodule a b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' squareRootLattice (Matrix.diagonal τ)) :=
  (isUniquenessSet_quadraticEntire_diagonal hb hτ hτ_lt).anti_family fun _ hF ↦
    mem_quadraticEntireSubmodule.mpr
      ((mem_anisotropicEntireSubmodule.mp hF).memQuadraticEntire_of_pos ha hb)

private lemma append_pos {d : ℕ} {u v : Fin d → ℝ} (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (i : Fin (d + d)) : 0 < Fin.append u v i :=
  Fin.addCases (motive := fun k ↦ 0 < Fin.append u v k)
    (fun j ↦ by rw [Fin.append_left]; exact hu j)
    (fun j ↦ by rw [Fin.append_right]; exact hv j) i

private lemma append_lt_sqrt {d : ℕ} {c₁ c₂ τ ν : Fin d → ℝ}
    (hτ_lt : ∀ j, τ j < Real.sqrt (1 / (c₁ j * Real.exp 1)))
    (hν_lt : ∀ j, ν j < Real.sqrt (1 / (c₂ j * Real.exp 1))) (i : Fin (d + d)) :
    Fin.append τ ν i < Real.sqrt (1 / (Fin.append c₁ c₂ i * Real.exp 1)) :=
  Fin.addCases
    (motive := fun k ↦ Fin.append τ ν k < Real.sqrt (1 / (Fin.append c₁ c₂ k * Real.exp 1)))
    (fun j ↦ by rw [Fin.append_left, Fin.append_left]; exact hτ_lt j)
    (fun j ↦ by rw [Fin.append_right, Fin.append_right]; exact hν_lt j) i

/-- **Phase-space rectangular square-root uniqueness (`Fin (d + d)` model)**: two entire functions
in `MemQuadraticEntire (Fin.append c₁ c₂)` agreeing on `phaseRectSquareRootLattice τ ν` via
`phaseSpaceAddLinearEquiv d` are equal under componentwise sub-critical spacing bounds. -/
theorem eq_of_memQuadraticEntire_append_of_eqOn_phaseRectSquareRootLattice {d : ℕ}
    {c₁ c₂ τ ν : Fin d → ℝ} {F H : (Fin (d + d) → ℂ) → ℂ}
    (hc₁ : ∀ j, 0 < c₁ j) (hc₂ : ∀ j, 0 < c₂ j) (hτ : ∀ j, 0 < τ j) (hν : ∀ j, 0 < ν j)
    (hτ_lt : ∀ j, τ j < Real.sqrt (1 / (c₁ j * Real.exp 1)))
    (hν_lt : ∀ j, ν j < Real.sqrt (1 / (c₂ j * Real.exp 1)))
    (hF : MemQuadraticEntire (Fin.append c₁ c₂) F)
    (hH : MemQuadraticEntire (Fin.append c₁ c₂) H)
    (heq : ∀ p ∈ phaseRectSquareRootLattice τ ν,
      realRestriction F (phaseSpaceAddLinearEquiv d p) =
        realRestriction H (phaseSpaceAddLinearEquiv d p)) :
    F = H := by
  refine eq_of_memQuadraticEntire_of_eqOn_squareRootLattice_diagonal
    (append_pos hc₁ hc₂) (append_pos hτ hν) (append_lt_sqrt hτ_lt hν_lt) hF hH ?_
  rw [← image_phaseSpaceAddLinearEquiv_phaseRectSquareRootLattice]
  rintro _ ⟨p, hp, rfl⟩; exact heq p hp

/-- **Phase-space rectangular square-root uniqueness (`Fin (2 * d)` model)**: two entire functions
in `MemQuadraticEntire (phaseDiagVec c₁ c₂)` agreeing on `phaseRectSquareRootLattice τ ν` via
`phaseSpaceLinearEquiv d` are equal under componentwise sub-critical spacing bounds. -/
theorem eq_of_memQuadraticEntire_phaseDiagVec_of_eqOn_phaseRectSquareRootLattice {d : ℕ}
    {c₁ c₂ τ ν : Fin d → ℝ} {F H : (Fin (2 * d) → ℂ) → ℂ}
    (hc₁ : ∀ j, 0 < c₁ j) (hc₂ : ∀ j, 0 < c₂ j) (hτ : ∀ j, 0 < τ j) (hν : ∀ j, 0 < ν j)
    (hτ_lt : ∀ j, τ j < Real.sqrt (1 / (c₁ j * Real.exp 1)))
    (hν_lt : ∀ j, ν j < Real.sqrt (1 / (c₂ j * Real.exp 1)))
    (hF : MemQuadraticEntire (phaseDiagVec c₁ c₂) F)
    (hH : MemQuadraticEntire (phaseDiagVec c₁ c₂) H)
    (heq : ∀ p ∈ phaseRectSquareRootLattice τ ν,
      realRestriction F (phaseSpaceLinearEquiv d p) =
        realRestriction H (phaseSpaceLinearEquiv d p)) :
    F = H := by
  refine eq_of_memQuadraticEntire_of_eqOn_squareRootLattice_diagonal
    (b := phaseDiagVec c₁ c₂) (τ := phaseDiagVec τ ν)
    (fun i ↦ by rw [phaseDiagVec_apply]; exact append_pos hc₁ hc₂ _)
    (fun i ↦ by rw [phaseDiagVec_apply]; exact append_pos hτ hν _)
    (fun i ↦ by rw [phaseDiagVec_apply, phaseDiagVec_apply]; exact append_lt_sqrt hτ_lt hν_lt _)
    hF hH ?_
  rw [← image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice]
  rintro _ ⟨p, hp, rfl⟩; exact heq p hp

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : 2 * ‖Complex.sin w‖ = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ := by
    simpa [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] using congrArg norm (Complex.two_sin w)
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, show (-w * Complex.I).re = w.im by simp]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  have h3 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, show (w * Complex.I).re = -w.im by simp]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  linarith [(norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))).trans
    ((add_le_add h1 h3).trans_eq (two_mul _).symm)]

private lemma norm_sin_le_exp_norm (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ :=
  (norm_sin_le_exp_abs_im w).trans (Real.exp_le_exp.mpr (Complex.abs_im_le_norm w))

private noncomputable def quadSinWitness {d : ℕ} (τ : Fin d → ℝ) (j₀ : Fin d)
    (z : Fin d → ℂ) : ℂ :=
  Complex.sin (((Real.pi / (τ j₀) ^ 2 : ℝ) : ℂ) * (z j₀) ^ 2)

private theorem differentiable_quadSinWitness {d : ℕ} (τ : Fin d → ℝ) (j₀ : Fin d) :
    Differentiable ℂ (quadSinWitness τ j₀) :=
  Complex.differentiable_sin.comp
    ((differentiable_const _).mul ((differentiable_apply j₀).pow 2))

private theorem quadSinWitness_eq_zero_of_mem_diagonal {d : ℕ} {τ : Fin d → ℝ} {j₀ : Fin d}
    (hτ₀ : τ j₀ ≠ 0) {w : Fin d → ℂ}
    (hw : w ∈ realToComplex '' squareRootLattice (Matrix.diagonal τ)) :
    quadSinWitness τ j₀ w = 0 := by
  obtain ⟨x, hx, rfl⟩ := hw; rw [squareRootLattice_diagonal] at hx
  obtain ⟨y, hy, hxy⟩ := hx j₀ (mem_univ j₀)
  obtain ⟨n, hyn⟩ := mem_sqrtInt_iff_sq_eq_nat.mp hy
  have hreal : (Real.pi / (τ j₀) ^ 2) * (x j₀) ^ 2 = (n : ℝ) * Real.pi := by
    rw [← hxy, mul_pow, hyn]; field_simp [(sq_pos_of_ne_zero hτ₀).ne']
  have harg : ((Real.pi / (τ j₀) ^ 2 : ℝ) : ℂ) * (realToComplex x j₀) ^ 2 =
      ((n : ℤ) : ℂ) * Real.pi := by rw [realToComplex_apply]; exact_mod_cast hreal
  simp only [quadSinWitness, harg]; exact_mod_cast Real.sin_int_mul_pi (n : ℤ)

private theorem quadSinWitness_eval_test {d : ℕ} {τ : Fin d → ℝ} {j₀ : Fin d} (hτ₀ : τ j₀ ≠ 0) :
    quadSinWitness τ j₀ (Function.update 0 j₀ ((τ j₀ / Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
  simp only [quadSinWitness, Function.update_self]
  have hreal : (Real.pi / (τ j₀) ^ 2) * (τ j₀ / Real.sqrt 2) ^ 2 = Real.pi / 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    field_simp [(sq_pos_of_ne_zero hτ₀).ne']
  have harg : ((Real.pi / (τ j₀) ^ 2 : ℝ) : ℂ) * ((τ j₀ / Real.sqrt 2 : ℝ) : ℂ) ^ 2 =
      ((Real.pi / 2 : ℝ) : ℂ) := by exact_mod_cast hreal
  rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]

/-- **Density sharpness for rectangular square-root lattices in $\mathcal{O}^b(\mathbb{C}^d)$**:
if `∀ j, 0 ≤ b j` and there exists `j₀ : Fin d` with `0 < b j₀`, `τ j₀ ≠ 0`, and
`Real.sqrt (Real.pi / b j₀) ≤ |τ j₀|`, then
`realToComplex '' squareRootLattice (Matrix.diagonal τ)` is *not* a uniqueness set for
`quadraticEntireSubmodule b`, witnessed by $S(z) = \sin(\pi z_{j_0}^2 / \tau_{j_0}^2)$. -/
theorem not_isUniquenessSet_quadraticEntire_diagonal_of_sqrt_pi_div_le {d : ℕ}
    {b τ : Fin d → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) {j₀ : Fin d}
    (hb₀ : 0 < b j₀) (hτ₀ : τ j₀ ≠ 0) (hτ_ge : Real.sqrt (Real.pi / b j₀) ≤ |τ j₀|) :
    ¬ IsUniquenessSet (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' squareRootLattice (Matrix.diagonal τ)) := by
  intro huniq
  have hτ_sq_ge : Real.pi / b j₀ ≤ (τ j₀) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hτ_ge 2
    rwa [Real.sq_sqrt (div_pos Real.pi_pos hb₀).le, sq_abs] at hsq
  have hcoeff_le : Real.pi / (τ j₀) ^ 2 ≤ b j₀ :=
    (div_le_iff₀ (sq_pos_of_ne_zero hτ₀)).mpr ((div_le_iff₀' hb₀).mp hτ_sq_ge)
  have hmem : quadSinWitness τ j₀ ∈ quadraticEntireSubmodule b := by
    rw [mem_quadraticEntireSubmodule, memQuadraticEntire_iff]
    refine ⟨differentiable_quadSinWitness τ j₀, 1, one_pos, fun z ↦ ?_⟩
    rw [one_mul]
    have hc_nn : 0 ≤ Real.pi / (τ j₀) ^ 2 := div_nonneg Real.pi_pos.le (sq_nonneg _)
    calc ‖quadSinWitness τ j₀ z‖
        ≤ Real.exp ((Real.pi / (τ j₀) ^ 2) * ‖z j₀‖ ^ 2) :=
          (norm_sin_le_exp_norm _).trans_eq
            (by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc_nn])
      _ ≤ Real.exp (∑ j, b j * ‖z j‖ ^ 2) := Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)).trans
            (Finset.single_le_sum (f := fun j ↦ b j * ‖z j‖ ^ 2)
              (fun j _ ↦ mul_nonneg (hb_nonneg j) (sq_nonneg _)) (Finset.mem_univ j₀)))
  have heq0 : quadSinWitness τ j₀ = 0 :=
    (isUniquenessSet_iff_eq_zero_of_eqOn_zero (quadraticEntireSubmodule b) _).mp
      huniq hmem (fun _ hw ↦ quadSinWitness_eq_zero_of_mem_diagonal hτ₀ hw)
  exact one_ne_zero ((quadSinWitness_eval_test hτ₀).symm.trans (congrFun heq0 _))

/-- **Density sharpness for the anisotropic window space $\mathcal{O}_a^b(\mathbb{C}^d)$**: if
`∀ j, a j < b j` and there exists `j₀ : Fin d` with `τ j₀ ≠ 0` and
`Real.sqrt (2 * Real.pi / (b j₀ - a j₀)) ≤ |τ j₀|`, then
`realToComplex '' squareRootLattice (Matrix.diagonal τ)` is *not* a uniqueness set for
`anisotropicEntireSubmodule a b`. -/
theorem not_isUniquenessSet_anisotropicEntire_diagonal_of_sqrt_two_pi_div_le {d : ℕ}
    {a b τ : Fin d → ℝ} (hab : ∀ j, a j < b j) {j₀ : Fin d}
    (hτ₀ : τ j₀ ≠ 0) (hτ_ge : Real.sqrt (2 * Real.pi / (b j₀ - a j₀)) ≤ |τ j₀|) :
    ¬ IsUniquenessSet (anisotropicEntireSubmodule a b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' squareRootLattice (Matrix.diagonal τ)) := by
  intro huniq
  let γ : Fin d → ℝ := fun j ↦ (a j + b j) / 2
  let G : (Fin d → ℂ) → ℂ := fun z ↦ quadSinWitness τ j₀ z * anisotropicGaussian γ z
  have hsub_pos : 0 < b j₀ - a j₀ := sub_pos.mpr (hab j₀)
  have hτ_sq_ge : 2 * Real.pi / (b j₀ - a j₀) ≤ (τ j₀) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hτ_ge 2
    rwa [Real.sq_sqrt (div_pos (by positivity) hsub_pos).le, sq_abs] at hsq
  have hcoeff_le : Real.pi / (τ j₀) ^ 2 ≤ (b j₀ - a j₀) / 2 := by
    have hdiv : 2 * (Real.pi / (τ j₀) ^ 2) ≤ b j₀ - a j₀ := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (sq_pos_of_ne_zero hτ₀)).mpr ((div_le_iff₀' hsub_pos).mp hτ_sq_ge)
    linarith
  have hG_mem : G ∈ anisotropicEntireSubmodule a b := by
    rw [mem_anisotropicEntireSubmodule, memAnisotropicEntire_def]
    refine ⟨(differentiable_quadSinWitness τ j₀).mul (differentiable_anisotropicGaussian γ),
      1, one_pos, fun x y ↦ ?_⟩
    rw [one_mul]
    let zxy : Fin d → ℂ := fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I
    have him : |(((Real.pi / (τ j₀) ^ 2 : ℝ) : ℂ) * (zxy j₀) ^ 2).im| ≤
        ((b j₀ - a j₀) / 2) * (x j₀ ^ 2 + y j₀ ^ 2) := by
      have him_eq : (((Real.pi / (τ j₀) ^ 2 : ℝ) : ℂ) * (zxy j₀) ^ 2).im =
          (Real.pi / (τ j₀) ^ 2) * (2 * x j₀ * y j₀) := by
        simp only [zxy, sq, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hc_nn : 0 ≤ Real.pi / (τ j₀) ^ 2 := div_nonneg Real.pi_pos.le (sq_nonneg _)
      rw [him_eq, abs_mul, abs_of_nonneg hc_nn]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [sq_nonneg (x j₀ + y j₀)],
        by nlinarith [sq_nonneg (x j₀ - y j₀)]⟩) hc_nn).trans
          (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
    calc ‖G zxy‖ ≤ Real.exp (((b j₀ - a j₀) / 2) * (x j₀ ^ 2 + y j₀ ^ 2) +
            ∑ j, (-γ j * x j ^ 2 + γ j * y j ^ 2)) := by
          rw [norm_mul, Real.exp_add, norm_anisotropicGaussian]
          exact mul_le_mul_of_nonneg_right
            ((norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)) (Real.exp_pos _).le
      _ ≤ Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ (fun j ↦ -a j * x j ^ 2 + b j * y j ^ 2)
              (Finset.mem_univ j₀), ← add_assoc]
          refine add_le_add (by dsimp [γ]; linarith) (Finset.sum_le_sum fun j _ ↦ ?_)
          dsimp [γ]; nlinarith [hab j, sq_nonneg (x j), sq_nonneg (y j)]
  have hG_eq0 : G = 0 :=
    (isUniquenessSet_iff_eq_zero_of_eqOn_zero (anisotropicEntireSubmodule a b) _).mp
      huniq hG_mem (fun w hw ↦ by simp [G, quadSinWitness_eq_zero_of_mem_diagonal hτ₀ hw])
  let z_test : Fin d → ℂ := Function.update 0 j₀ ((τ j₀ / Real.sqrt 2 : ℝ) : ℂ)
  exact (by simp only [G, z_test, quadSinWitness_eval_test hτ₀, one_mul]; exact
    anisotropicGaussian_apply_ne_zero γ z_test : G z_test ≠ 0) (congrFun hG_eq0 z_test)

/-- **Sharpness of `StrictMono` in symmetric-sequence uniqueness**: for every `b > 0`, there exists
a positive `Monotone` sequence `u : ℕ → ℝ` whose scaled ratio `u k / √k` has `liminf = 0`, yet
`Complex.ofReal '' symmetricSeqSet u` is not a uniqueness set for
`univariateQuadraticEntireSubmodule b`. -/
theorem exists_monotone_liminf_zero_not_isUniquenessSet {b : ℝ} (hb : 0 < b) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Monotone u ∧
      Filter.liminf (fun k : ℕ ↦ ((u k / Real.sqrt k : ℝ) : EReal)) atTop = 0 ∧
      ¬ IsUniquenessSet (univariateQuadraticEntireSubmodule b : Set (ℂ → ℂ))
        (Complex.ofReal '' symmetricSeqSet u) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, monotone_const, ?_, fun huniq ↦ ?_⟩
  · have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / Real.sqrt k) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, EReal.coe_zero] using
      ((continuous_coe_real_ereal.tendsto 0).comp htend).liminf_eq
  · let P : ℂ → ℂ := fun z ↦ z ^ 2 - 1
    have hP_mem : P ∈ univariateQuadraticEntireSubmodule b :=
      ⟨(differentiable_fun_id.pow 2).sub (differentiable_const 1), 1 + 1 / b, by positivity,
        fun z ↦ (norm_sub_le _ _).trans ((by rw [norm_pow, norm_one]; ring :
          ‖z ^ 2‖ + ‖(1 : ℂ)‖ = 1 + 1 * ‖z‖ ^ 2).trans_le
            (one_add_mul_le_mul_exp zero_le_one hb (sq_nonneg _)))⟩
    have hP0 := (isUniquenessSet_iff_eq_zero_of_eqOn_zero (univariateQuadraticEntireSubmodule b)
      _).mp huniq hP_mem fun z hz ↦ by
        obtain ⟨x, hx, rfl⟩ := hz
        rcases mem_symmetricSeqSet_iff.mp hx with ⟨_, rfl | rfl⟩ <;> simp [P]
    exact absurd (congrFun hP0 0) (by simp [P])

/-- **Unconditional failure of ordinary rectangular lattices $\prod_j \tau_j \mathbb{Z}$**:
in every positive dimension `d` (`[NeZero d]`), for every `a < b` and nonzero `τ : Fin d → ℝ`,
`∏ j, τ j ℤ` fails to be a uniqueness set for `anisotropicEntireSubmodule a b`. -/
theorem not_isUniquenessSet_anisotropicEntire_pi_intCast {d : ℕ} [NeZero d]
    {a b τ : Fin d → ℝ} (hab : ∀ j, a j < b j) (hτ : ∀ j, τ j ≠ 0) :
    ¬ IsUniquenessSet (anisotropicEntireSubmodule a b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' (Set.univ.pi fun j ↦ (τ j * ·) '' Set.range Int.cast)) := by
  intro huniq
  let j₀ : Fin d := 0; let γ : Fin d → ℝ := fun j ↦ (a j + b j) / 2
  let ε : Fin d → ℝ := fun j ↦ (b j - a j) / 2; let c : ℂ := ((Real.pi / τ j₀ : ℝ) : ℂ)
  let S : (Fin d → ℂ) → ℂ := fun z ↦ Complex.sin (c * z j₀)
  have hS_exp : Complex.IsExponentialType S := by
    rw [Complex.isExponentialType_def]
    exact ⟨Complex.differentiable_sin.comp ((differentiable_const c).mul (differentiable_apply j₀)),
      1, one_pos, |Real.pi / τ j₀|, abs_pos.mpr (div_ne_zero Real.pi_ne_zero (hτ j₀)), fun z ↦ by
        rw [one_mul]; refine (norm_sin_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ ‖z j‖)
          (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ j₀)) (abs_nonneg _)⟩
  have hG_mem : S * anisotropicGaussian γ ∈ anisotropicEntireSubmodule a b := by
    rw [mem_anisotropicEntireSubmodule]
    have hmul := (memAnisotropicEntire_anisotropicGaussian γ).mul_of_isExponentialType
      (fun j ↦ half_pos (sub_pos.mpr (hab j))) hS_exp
    rwa [show γ - ε = a from funext fun j ↦ by dsimp [γ, ε]; ring,
      show γ + ε = b from funext fun j ↦ by dsimp [γ, ε]; ring] at hmul
  have hG_eq0 : S * anisotropicGaussian γ = 0 :=
    (isUniquenessSet_iff_eq_zero_of_eqOn_zero (anisotropicEntireSubmodule a b) _).mp huniq hG_mem
      fun w hw ↦ by
        obtain ⟨x, hx, rfl⟩ := hw; obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := hx j₀ (mem_univ j₀)
        have harg : c * realToComplex x j₀ = (k : ℂ) * Real.pi := by
          dsimp [c]; exact_mod_cast (show (Real.pi / τ j₀) * x j₀ = k * Real.pi by
            rw [← hxk]; field_simp [hτ j₀])
        have hS0 : S (realToComplex x) = 0 := by
          simp only [S, harg]; exact_mod_cast Real.sin_int_mul_pi k
        simp [Pi.mul_apply, hS0]
  let z_test : Fin d → ℂ := Function.update 0 j₀ ((τ j₀ / 2 : ℝ) : ℂ)
  have hS1 : S z_test = 1 := by
    simp only [S, z_test, Function.update_self]
    have harg : c * ((τ j₀ / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      dsimp [c]
      exact_mod_cast (by field_simp [hτ j₀] : (Real.pi / τ j₀) * (τ j₀ / 2) = Real.pi / 2)
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  exact (by rw [Pi.mul_apply, hS1, one_mul]; exact anisotropicGaussian_apply_ne_zero γ z_test :
    (S * anisotropicGaussian γ) z_test ≠ 0) (congrFun hG_eq0 z_test)

/-- **Unconditional failure of ordinary rectangular lattices for $\mathcal{O}^b(\mathbb{C}^d)$**:
in every positive dimension `d` (`[NeZero d]`), for every `b > 0` and nonzero `τ : Fin d → ℝ`,
`∏ j, τ j ℤ` is not a uniqueness set for `quadraticEntireSubmodule b`. -/
theorem not_isUniquenessSet_quadraticEntire_pi_intCast {d : ℕ} [NeZero d]
    {b τ : Fin d → ℝ} (hb : ∀ j, 0 < b j) (hτ : ∀ j, τ j ≠ 0) :
    ¬ IsUniquenessSet (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ))
      (realToComplex '' (Set.univ.pi fun j ↦ (τ j * ·) '' Set.range Int.cast)) := fun huniq ↦
  not_isUniquenessSet_anisotropicEntire_pi_intCast
    (a := fun j ↦ b j / 2) (b := b) (fun j ↦ half_lt_self (hb j)) hτ
    (huniq.anti_family fun _ hF ↦ mem_quadraticEntireSubmodule.mpr
      ((mem_anisotropicEntireSubmodule.mp hF).memQuadraticEntire_of_pos
        (fun j ↦ half_pos (hb j)) hb))

end SquareRootLatticeUniqueness

end Papers.arxiv_2209_11127
