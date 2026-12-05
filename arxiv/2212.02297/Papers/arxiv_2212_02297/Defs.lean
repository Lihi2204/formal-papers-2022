module

/- Source paper attribution (adapted work):
   Adapted from: Ekaterina Pervova, "Finite-dimensional diffeological vector spaces being and not
   being coproducts", arXiv:2212.02297v1 (2022-12-05), https://arxiv.org/abs/2212.02297v1.
   Copyright (c) 2022 Ekaterina Pervova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.Geometry.Diffeology.DirectSum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Instances.Irrational

/-!
# Shared Definitions, Concrete Diffeologies, and Section 1 Preliminaries (`arXiv:2212.02297`)

Shared definitions, concrete generated diffeological vector spaces, predicates, Baire hierarchy,
and Section 1 categorical and `Ker(f) ⊕ Im(f)` preliminaries for Ekaterina Pervova,
*Finite-dimensional diffeological vector spaces being and not being coproducts*,
`arXiv:2212.02297` (`2022-12-05`).

## Main declarations

* `Papers.«arxiv-2212.02297».deltaRat`, `Papers.«arxiv-2212.02297».deltaRat_not_continuous`,
  `Papers.«arxiv-2212.02297».deltaRat_not_contDiff`.
* `Papers.«arxiv-2212.02297».dvsGen1`, `Papers.«arxiv-2212.02297».dvsGen1Pair`,
  `Papers.«arxiv-2212.02297».isPlot_dvsGen1_normedSpace_iff`,
  `Papers.«arxiv-2212.02297».isPlot_dvsGen1Pair_normedSpace_iff`.
* `Papers.«arxiv-2212.02297».absDiffeologyReal`,
  `Papers.«arxiv-2212.02297».deltaRatDiffeologyReal`,
  `Papers.«arxiv-2212.02297».funDiffeologyReal`, `Papers.«arxiv-2212.02297».sec2Diffeology`,
  `Papers.«arxiv-2212.02297».nonsmooth3DDiffeology`,
  `Papers.«arxiv-2212.02297».nonCompExampleDiffeology`,
  `Papers.«arxiv-2212.02297».sqrtCandDiffeology`,
  `Papers.«arxiv-2212.02297».nonDecompExampleDiffeology`,
  `Papers.«arxiv-2212.02297».pairGenDiffeology`.
* `Papers.«arxiv-2212.02297».HasTrivialAbsIntersection`,
  `Papers.«arxiv-2212.02297».HasTrivialPairIntersection`,
  `Papers.«arxiv-2212.02297».ConjecturalSqrtImplication`,
  `Papers.«arxiv-2212.02297».IsBaireFunction`,
  `Papers.«arxiv-2212.02297».isBaireFunction_measurable`.
* `Papers.«arxiv-2212.02297».forgetToModuleCat_faithful`,
  `Papers.«arxiv-2212.02297».dSmooth_submodule_subtype`,
  `Papers.«arxiv-2212.02297».isSmoothDirectSum_iff_nonempty_isColimit_binaryCofan`,
  `Papers.«arxiv-2212.02297».isCompl_iff_nonempty_isColimit_forgetToModuleCat_binaryCofan`,
  `Papers.«arxiv-2212.02297».coinducedDiffeology_rangeRestrict_le_subtype`,
  `Papers.«arxiv-2212.02297».not_dSmooth_section_of_coinducedDiffeology_lt_subtype`,
  `Papers.«arxiv-2212.02297».not_exists_dDiffeomorph_range_subtype_real_fine_top`.

## Source correspondence

* `main.tex` (`arXiv:2212.02297`, `2022-12-05`),
  Section 1 (lines 66, 80–82), Section 2 (lines 94–100), Section 3 (lines 152, 174–202, 216).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02297

open CategoryTheory CategoryTheory.Limits Diffeology Filter Function Set TauCeti.Diffeology
open scoped ContDiff Topology

/-! ### 1. The rational indicator `deltaRat` -/

/-- The function `Δ_ℚ : ℝ → ℝ` equal to `0` on `ℚ` and `1` on `ℝ \ ℚ`. -/
def deltaRat (x : ℝ) : ℝ :=
  @ite _ (x ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) 0 1
/-- Definitional formula for `deltaRat`. -/
theorem deltaRat_def (x : ℝ) :
    deltaRat x = @ite _ (x ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) 0 1 := rfl
/-- On any rational `q : ℚ`, `deltaRat` vanishes. -/
@[simp, grind =] theorem deltaRat_ratCast (q : ℚ) : deltaRat (q : ℝ) = 0 := by
  classical
  simp [deltaRat_def]
/-- On any irrational `x : ℝ`, `deltaRat` evaluates to `1`. -/
@[simp] theorem deltaRat_of_irrational {x : ℝ} (hx : Irrational x) : deltaRat x = 1 := by
  classical
  have hmem : x ∉ Set.range ((↑) : ℚ → ℝ) := hx
  simp [deltaRat_def, hmem]
/-- `deltaRat x = 0` holds iff `x` is rational. -/
@[simp] theorem deltaRat_eq_zero_iff {x : ℝ} :
    deltaRat x = 0 ↔ x ∈ Set.range ((↑) : ℚ → ℝ) := by
  classical
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> simp [deltaRat_def, hx]
/-- `deltaRat x = 1` holds iff `x` is irrational. -/
@[simp] theorem deltaRat_eq_one_iff {x : ℝ} : deltaRat x = 1 ↔ Irrational x := by
  classical
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · have hnot : ¬ Irrational x := fun hi ↦ hi hx
    simp [deltaRat_def, hx, hnot]
  · exact iff_of_true (by simp [deltaRat_def, hx]) hx
/-- Every value of `deltaRat` is either `0` or `1`. -/
theorem deltaRat_eq_zero_or_one (x : ℝ) : deltaRat x = 0 ∨ deltaRat x = 1 := by
  by_cases hx : Irrational x
  · exact Or.inr (deltaRat_of_irrational hx)
  · exact Or.inl (deltaRat_eq_zero_iff.mpr (Classical.not_not.mp hx))
/-- `deltaRat` is nowhere continuous, hence not globally continuous on `ℝ`. -/
theorem deltaRat_not_continuous : ¬ Continuous deltaRat := by
  intro hc
  have hzero : deltaRat = fun _ ↦ (0 : ℝ) :=
    Rat.denseRange_cast.equalizer hc continuous_const (funext fun q ↦ deltaRat_ratCast q)
  have hval : deltaRat √2 = 0 := congrFun hzero √2
  rw [deltaRat_of_irrational irrational_sqrt_two] at hval
  exact one_ne_zero hval
/-- `deltaRat` is not smooth (`C^∞`) on `ℝ`. -/
theorem deltaRat_not_contDiff : ¬ ContDiff ℝ ∞ deltaRat :=
  fun h ↦ deltaRat_not_continuous h.continuous

/-! ### 2. One-dimensional generated DVS helpers -/


private def e₀Curve : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • EuclideanSpace.single (𝕜 :=
  ℝ) (0 : Fin 1) 1
private lemma contDiff_e₀Curve : ContDiff ℝ ∞ e₀Curve := contDiff_id.smul contDiff_const
private lemma e₀Curve_apply (t : ℝ) : e₀Curve t 0 = t := by simp [e₀Curve]

private lemma isPlot_real_comp_coord0_iff {φ : ℝ → ℝ} :
    IsPlot (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) ↔ ContDiff ℝ ∞ φ := by
  rw [isPlot_iff_contDiff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff⟩
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) ∘ e₀Curve = φ := funext
    fun t ↦ by simp [e₀Curve_apply]
  exact hcomp ▸ h.comp contDiff_e₀Curve

private lemma exists_coord_eq_of_eq {V : Type*} {q : ℝ → V} {m : ℕ}
    {q' : EuclideanSpace ℝ (Fin m) → V}
    (h : (⟨m, q'⟩ : (k : ℕ) × (EuclideanSpace ℝ (Fin k) →
      V)) = ⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦ q (x 0)⟩) :
    ∃ idx : Fin m, ∀ y, q' y = q (y idx) := by
  cases h; exact ⟨0, fun _ ↦ rfl⟩

section DVSGen1
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable (V) in
/-- Vector-space diffeology on `V` generated by a single `1`-plot `x ↦ q (x 0)`. -/
@[instance_reducible] def dvsGen1 (q : ℝ → V) : DiffeologicalSpace V :=
  dvsGenerateFrom V {⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦ q (x 0)⟩}
/-- Definitional unfolding of `dvsGen1 V q`. -/
theorem dvsGen1_def (q : ℝ → V) :
    dvsGen1 V q = dvsGenerateFrom V {⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦ q (x 0)⟩} := rfl

variable (V) in
/-- Vector-space diffeology on `V` generated by a pair of `1`-plots `q₁, q₂ : ℝ → V`. -/
@[instance_reducible] def dvsGen1Pair (q₁ q₂ : ℝ → V) : DiffeologicalSpace V :=
  dvsGenerateFrom V {⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦
    q₁ (x 0)⟩, ⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦ q₂ (x 0)⟩}
/-- Definitional unfolding of `dvsGen1Pair V q₁ q₂`. -/
theorem dvsGen1Pair_def (q₁ q₂ : ℝ → V) :
    dvsGen1Pair V q₁ q₂ =
      dvsGenerateFrom V {⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦
        q₁ (x 0)⟩, ⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦ q₂ (x 0)⟩} := rfl

/-- `dvsGen1 V q` makes `V` a diffeological real vector space. -/
theorem isDiffeologicalModule_dvsGen1 (q : ℝ → V) :
    @IsDiffeologicalModule ℝ V _ _ _ _ (dvsGen1 V q) := isDiffeologicalModule_dvsGenerateFrom _
/-- `dvsGen1Pair V q₁ q₂` makes `V` a diffeological real vector space. -/
theorem isDiffeologicalModule_dvsGen1Pair (q₁ q₂ : ℝ → V) :
    @IsDiffeologicalModule ℝ V _ _ _ _ (dvsGen1Pair V q₁ q₂) :=
  isDiffeologicalModule_dvsGenerateFrom _
/-- `fineDiffeology V` is finer than or equal to `dvsGen1 V q`. -/
theorem fineDiffeology_le_dvsGen1 (q : ℝ → V) : fineDiffeology V ≤ dvsGen1 V q :=
  fineDiffeology_le_dvsGenerateFrom _
/-- `fineDiffeology V` is finer than or equal to `dvsGen1Pair V q₁ q₂`. -/
theorem fineDiffeology_le_dvsGen1Pair (q₁ q₂ : ℝ → V) :
    fineDiffeology V ≤ dvsGen1Pair V q₁ q₂ := fineDiffeology_le_dvsGenerateFrom _
/-- Universal property of `dvsGen1 V q`: `dvsGen1 V q ≤ d` iff `x ↦ q (x 0)` is a `d`-plot. -/
theorem dvsGen1_le_iff {q : ℝ → V} [d : DiffeologicalSpace V] (hd : IsDiffeologicalModule ℝ V) :
    dvsGen1 V q ≤ d ↔ IsPlot (fun x : EuclideanSpace ℝ (Fin 1) ↦ q (x 0)) := by
  rw [dvsGen1_def, dvsGenerateFrom_le_iff hd]
  refine ⟨fun h ↦ h 1 _ (mem_singleton _), fun h k r hr ↦ ?_⟩
  rcases mem_singleton_iff.mp hr with h'; cases h'; exact h
/-- Universal property of `dvsGen1Pair V q₁ q₂`. -/
theorem dvsGen1Pair_le_iff {q₁ q₂ : ℝ → V} [d : DiffeologicalSpace V]
    (hd : IsDiffeologicalModule ℝ V) :
    dvsGen1Pair V q₁ q₂ ≤ d ↔
      IsPlot (fun x : EuclideanSpace ℝ (Fin 1) ↦ q₁ (x 0)) ∧
        IsPlot (fun x : EuclideanSpace ℝ (Fin 1) ↦ q₂ (x 0)) := by
  rw [dvsGen1Pair_def, dvsGenerateFrom_le_iff hd]
  refine ⟨fun h ↦ ⟨h 1 _ (Or.inl rfl), h 1 _ (Or.inr rfl)⟩, fun ⟨h₁, h₂⟩ k r hr ↦ ?_⟩
  rcases hr with h' | h' <;> cases h' <;> assumption

/-- The generating parametrization `x ↦ q (x 0)` is a plot of `dvsGen1 V q`. -/
theorem isPlot_dvsGen1_self {q : ℝ → V} :
    @IsPlot V (dvsGen1 V q) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ q (x 0)) :=
  isPlot_dvsGenerateFrom_of_mem (mem_singleton _)
/-- Precomposing `q` with a smooth map `g : EuclideanSpace ℝ (Fin n) →
  ℝ` yields a plot of `dvsGen1 V q`. -/
theorem isPlot_dvsGen1_comp_contDiff {q : ℝ → V} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  ℝ} (hg : ContDiff ℝ ∞ g) :
    @IsPlot V (dvsGen1 V q) n (fun x ↦ q (g x)) := by
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ g x • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ q (x 0)) ∘ L = fun x ↦ q (g x) := funext
    fun x ↦ by simp [L]
  exact hcomp ▸ @isPlot_reparam V (dvsGen1 V q) n 1 _ L isPlot_dvsGen1_self (hg.smul contDiff_const)
/-- The first generating parametrization `x ↦ q₁ (x 0)` is a plot of `dvsGen1Pair V q₁ q₂`. -/
theorem isPlot_dvsGen1Pair_left_self {q₁ q₂ : ℝ → V} :
    @IsPlot V (dvsGen1Pair V q₁ q₂) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ q₁ (x 0)) :=
  isPlot_dvsGenerateFrom_of_mem (Or.inl rfl)
/-- The second generating parametrization `x ↦ q₂ (x 0)` is a plot of `dvsGen1Pair V q₁ q₂`. -/
theorem isPlot_dvsGen1Pair_right_self {q₁ q₂ : ℝ → V} :
    @IsPlot V (dvsGen1Pair V q₁ q₂) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ q₂ (x 0)) :=
  isPlot_dvsGenerateFrom_of_mem (Or.inr rfl)
/-- Precomposing `q₁` with a smooth map `g : EuclideanSpace ℝ (Fin n) →
  ℝ` yields a plot of `dvsGen1Pair V q₁ q₂`. -/
theorem isPlot_dvsGen1Pair_left_comp_contDiff {q₁ q₂ : ℝ →
  V} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot V (dvsGen1Pair V q₁ q₂) n (fun x ↦ q₁ (g x)) := by
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ g x • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ q₁ (x 0)) ∘ L = fun x ↦ q₁ (g x) := funext
    fun x ↦ by simp [L]
  exact hcomp ▸ @isPlot_reparam V (dvsGen1Pair V q₁ q₂) n 1 _ L
    isPlot_dvsGen1Pair_left_self (hg.smul contDiff_const)
/-- Precomposing `q₂` with a smooth map `g : EuclideanSpace ℝ (Fin n) →
  ℝ` yields a plot of `dvsGen1Pair V q₁ q₂`. -/
theorem isPlot_dvsGen1Pair_right_comp_contDiff {q₁ q₂ : ℝ →
  V} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot V (dvsGen1Pair V q₁ q₂) n (fun x ↦ q₂ (g x)) := by
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ g x • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ q₂ (x 0)) ∘ L = fun x ↦ q₂ (g x) := funext
    fun x ↦ by simp [L]
  exact hcomp ▸ @isPlot_reparam V (dvsGen1Pair V q₁ q₂) n 1 _ L
    isPlot_dvsGen1Pair_right_self (hg.smul contDiff_const)

/-- Smoothness criterion for linear maps out of `dvsGen1 V q`. -/
theorem dSmooth_dvsGen1_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W]
    [IsDiffeologicalModule ℝ W] {q : ℝ → V} (f : V →ₗ[ℝ] W) :
    @DSmooth V W (dvsGen1 V q) _ f ↔
      @IsPlot W _ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (q (x 0))) := by
  rw [dvsGen1_def, dSmooth_dvsGenerateFrom_iff]
  refine ⟨fun h ↦ h 1 _ (mem_singleton _), fun h k r hr ↦ ?_⟩
  rcases mem_singleton_iff.mp hr with h'; cases h'; exact h
/-- Smoothness criterion for linear functionals `dvsGen1 V q → ℝ`. -/
theorem dSmooth_dvsGen1_real_iff {q : ℝ → V} (f : V →ₗ[ℝ] ℝ) :
    @DSmooth V ℝ (dvsGen1 V q) _ f ↔ ContDiff ℝ ∞ (f ∘ q) :=
  (dSmooth_dvsGen1_iff f).trans (isPlot_real_comp_coord0_iff (φ := f ∘ q))
/-- Smoothness criterion for linear maps out of `dvsGen1Pair V q₁ q₂`. -/
theorem dSmooth_dvsGen1Pair_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W]
    [IsDiffeologicalModule ℝ W] {q₁ q₂ : ℝ → V} (f : V →ₗ[ℝ] W) :
    @DSmooth V W (dvsGen1Pair V q₁ q₂) _ f ↔
      @IsPlot W _ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (q₁ (x 0))) ∧
        @IsPlot W _ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (q₂ (x 0))) := by
  rw [dvsGen1Pair_def, dSmooth_dvsGenerateFrom_iff]
  refine ⟨fun h ↦ ⟨h 1 _ (Or.inl rfl), h 1 _ (Or.inr rfl)⟩, fun ⟨h₁, h₂⟩ k r hr ↦ ?_⟩
  rcases hr with h' | h' <;> cases h' <;> assumption
/-- Smoothness criterion for linear functionals `dvsGen1Pair V q₁ q₂ → ℝ`. -/
theorem dSmooth_dvsGen1Pair_real_iff {q₁ q₂ : ℝ → V} (f : V →ₗ[ℝ] ℝ) :
    @DSmooth V ℝ (dvsGen1Pair V q₁ q₂) _ f ↔ ContDiff ℝ ∞ (f ∘ q₁) ∧ ContDiff ℝ ∞ (f ∘ q₂) :=
  (dSmooth_dvsGen1Pair_iff f).trans
    (and_congr (isPlot_real_comp_coord0_iff (φ := f ∘ q₁))
      (isPlot_real_comp_coord0_iff (φ := f ∘ q₂)))

/-- Pushforward of `dvsGen1 V q` under a surjective linear map `f : V →ₗ[ℝ] W`. -/
theorem coinducedDiffeology_surjective_dvsGen1 {W : Type*} [AddCommGroup W] [Module ℝ W]
    (q : ℝ → V) {f : V →ₗ[ℝ] W} (hf : Surjective f) :
    @coinducedDiffeology V W (dvsGen1 V q) f = dvsGen1 W (f ∘ q) := by
  rw [dvsGen1_def, coinducedDiffeology_surjective_dvsGenerateFrom _ hf, dvsGen1_def,
    image_singleton]
  rfl
/-- Pushforward of `dvsGen1Pair V q₁ q₂` under a surjective linear map `f : V →ₗ[ℝ] W`. -/
theorem coinducedDiffeology_surjective_dvsGen1Pair {W : Type*} [AddCommGroup W] [Module ℝ W]
    (q₁ q₂ : ℝ → V) {f : V →ₗ[ℝ] W} (hf : Surjective f) :
    @coinducedDiffeology V W (dvsGen1Pair V q₁ q₂) f = dvsGen1Pair W (f ∘ q₁) (f ∘ q₂) := by
  rw [dvsGen1Pair_def, coinducedDiffeology_surjective_dvsGenerateFrom _ hf, dvsGen1Pair_def,
    image_pair]
  rfl

end DVSGen1

section DVSGen1NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local finite-sum plot characterization for `dvsGen1 E q` on a finite-dimensional real normed
space `E`. -/
theorem isPlot_dvsGen1_normedSpace_iff {q : ℝ → E} {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → E} :
    @IsPlot E (dvsGen1 E q) n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) → E),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c i w • q (H i w)) + α w := by
  classical
  rw [dvsGen1_def, isPlot_dvsGenerateFrom_normedSpace_iff]
  refine ⟨fun hp z ↦ ?_, fun hp z ↦ ?_⟩
  · obtain ⟨U, hU, hzU, r, k, q', c, H', α, hq', hc, hH', hα, hpU⟩ := hp z
    choose idx hidx using fun i ↦ exists_coord_eq_of_eq (mem_singleton_iff.mp (hq' i))
    refine ⟨U, hU, hzU, r, c, fun i w ↦ H' i w (idx i), α, hc,
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx i)).contDiff.comp (hH' i), hα,
      fun w hw ↦ by simpa [hidx] using hpU w hw⟩
  · obtain ⟨U, hU, hzU, r, c, H, α, hc, hH, hα, hpU⟩ := hp z
    refine ⟨U, hU, hzU, r, fun _ ↦ 1, fun _ x ↦ q (x 0), c,
      fun i w ↦ H i w • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1, α,
      fun _ ↦ mem_singleton _, hc, fun i ↦ (hH i).smul contDiff_const, hα,
      fun w hw ↦ by simpa using hpU w hw⟩

/-- Local finite-sum plot characterization for `dvsGen1Pair E q₁ q₂` on a finite-dimensional real
normed space `E`. -/
theorem isPlot_dvsGen1Pair_normedSpace_iff {q₁ q₂ : ℝ → E} {n : ℕ} {p : EuclideanSpace ℝ (Fin n) →
  E} :
    @IsPlot E (dvsGen1Pair E q₁ q₂) n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r₁ r₂ : ℕ) (c₁ : Fin r₁ → EuclideanSpace ℝ (Fin n) → ℝ) (c₂ : Fin r₂ →
          EuclideanSpace ℝ (Fin n) → ℝ)
          (H₁ : Fin r₁ → EuclideanSpace ℝ (Fin n) → ℝ) (H₂ : Fin r₂ → EuclideanSpace ℝ (Fin n) →
            ℝ) (α : EuclideanSpace ℝ (Fin n) → E),
          (∀ i, ContDiff ℝ ∞ (c₁ i)) ∧ (∀ j, ContDiff ℝ ∞ (c₂ j)) ∧
          (∀ i, ContDiff ℝ ∞ (H₁ i)) ∧ (∀ j, ContDiff ℝ ∞ (H₂ j)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c₁ i w • q₁ (H₁ i w)) + (∑ j, c₂ j w • q₂ (H₂ j w)) + α w := by
  classical
  rw [dvsGen1Pair_def, isPlot_dvsGenerateFrom_normedSpace_iff]
  refine ⟨fun hp z ↦ ?_, fun hp z ↦ ?_⟩
  · obtain ⟨U, hU, hzU, r, k, q', c, H', α, hq', hc, hH', hα, hpU⟩ := hp z
    let P (i : Fin r) : Prop :=
      (⟨k i, q' i⟩ : (m : ℕ) × (EuclideanSpace ℝ (Fin m) →
        E)) = ⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦ q₁ (x 0)⟩
    let e₁ := Fintype.equivFin {i : Fin r // P i}
    let e₂ := Fintype.equivFin {i : Fin r // ¬ P i}
    let e := (Equiv.sumCompl P).symm.trans (Equiv.sumCongr e₁ e₂)
    choose idx₁ hidx₁ using fun a ↦ exists_coord_eq_of_eq (e₁.symm a).2
    have hq₂ : ∀ b, (⟨k (e₂.symm b).1, q' (e₂.symm b).1⟩ : (m : ℕ) × (EuclideanSpace ℝ (Fin m) →
      E)) =
        ⟨1, fun x : EuclideanSpace ℝ (Fin 1) ↦ q₂ (x 0)⟩ :=
          fun b ↦ (hq' _).resolve_left (e₂.symm b).2
    choose idx₂ hidx₂ using fun b ↦ exists_coord_eq_of_eq (hq₂ b)
    refine ⟨U, hU, hzU, _, _, fun a ↦ c (e₁.symm a).1, fun b ↦ c (e₂.symm b).1,
      fun a w ↦ H' (e₁.symm a).1 w (idx₁ a), fun b w ↦ H' (e₂.symm b).1 w (idx₂ b), α,
      fun _ ↦ hc _, fun _ ↦ hc _,
      fun a ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx₁ a)).contDiff.comp (hH' _),
      fun b ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx₂ b)).contDiff.comp (hH' _), hα,
      fun w hw ↦ ?_⟩
    rw [hpU w hw, Fintype.sum_equiv e _
      (Sum.elim (fun a ↦ c (e₁.symm a).1 w • q₁ (H' (e₁.symm a).1 w (idx₁ a)))
        (fun b ↦ c (e₂.symm b).1 w • q₂ (H' (e₂.symm b).1 w (idx₂ b)))) (fun i ↦ by
        by_cases hi : P i
        · have hei : e i = Sum.inl (e₁ ⟨i, hi⟩) := by simp [e, Equiv.sumCompl, hi]
          rw [hei, Sum.elim_inl, ← hidx₁ (e₁ ⟨i, hi⟩), e₁.symm_apply_apply]
        · have hei : e i = Sum.inr (e₂ ⟨i, hi⟩) := by simp [e, Equiv.sumCompl, hi]
          rw [hei, Sum.elim_inr, ← hidx₂ (e₂ ⟨i, hi⟩), e₂.symm_apply_apply]),
      Fintype.sum_sum_type]
    simp
  · obtain ⟨U, hU, hzU, r₁, r₂, c₁, c₂, H₁, H₂, α, hc₁, hc₂, hH₁, hH₂, hα, hpU⟩ := hp z
    let q_sum := Sum.elim (fun _ : Fin r₁ ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ q₁ (x 0))
      (fun _ : Fin r₂ ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ q₂ (x 0))
    let c_sum := Sum.elim c₁ c₂
    let H_sum : Fin r₁ ⊕ Fin r₂ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) :=
      Sum.elim (fun i w ↦ H₁ i w • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)
        (fun j w ↦ H₂ j w • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)
    refine ⟨U, hU, hzU, r₁ + r₂, fun _ ↦ 1, fun i ↦ q_sum (finSumFinEquiv.symm i),
      fun i ↦ c_sum (finSumFinEquiv.symm i), fun i ↦ H_sum (finSumFinEquiv.symm i), α,
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hα, fun w hw ↦ ?_⟩
    · rcases h : finSumFinEquiv.symm i with a | b <;> [left; right] <;> simp [q_sum, h]
    · rcases h : finSumFinEquiv.symm i with a | b
      · simpa [c_sum, h] using hc₁ a
      · simpa [c_sum, h] using hc₂ b
    · rcases h : finSumFinEquiv.symm i with a | b
      · convert (hH₁ a).smul (contDiff_const (c :=
          EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)) using 1
        ext w; simp [H_sum, h]
      · convert (hH₂ b).smul (contDiff_const (c :=
          EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)) using 1
        ext w; simp [H_sum, h]
    · rw [hpU w hw, Fintype.sum_equiv finSumFinEquiv.symm _
        (Sum.elim (fun i ↦ c₁ i w • q₁ (H₁ i w)) (fun j ↦ c₂ j w • q₂ (H₂ j w)))
        (fun i ↦ by rcases h : finSumFinEquiv.symm i with a | b <;>
          simp [q_sum, c_sum, H_sum, h]),
        Fintype.sum_sum_type]
      simp

end DVSGen1NormedSpace

/-! ### 3. Concrete diffeologies from the paper -/

section ConcreteDiffeologies

/-- Vector-space diffeology on `ℝ` generated by `x ↦ |x|`. -/
@[instance_reducible] def absDiffeologyReal : DiffeologicalSpace ℝ := dvsGen1 ℝ abs
/-- Definitional unfolding of `absDiffeologyReal`. -/
theorem absDiffeologyReal_def : absDiffeologyReal = dvsGen1 ℝ abs := rfl
/-- `absDiffeologyReal` makes `ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_absDiffeologyReal :
    @IsDiffeologicalModule ℝ ℝ _ _ _ _ absDiffeologyReal := isDiffeologicalModule_dvsGen1 abs
/-- `fineDiffeology ℝ ≤ absDiffeologyReal`. -/
theorem fineDiffeology_le_absDiffeologyReal : fineDiffeology ℝ ≤ absDiffeologyReal :=
  fineDiffeology_le_dvsGen1 abs
/-- Universal property of `absDiffeologyReal`. -/
theorem absDiffeologyReal_le_iff (d : DiffeologicalSpace ℝ)
    (hd : @IsDiffeologicalModule ℝ ℝ _ (NormedSpace.toDiffeology ℝ) _ _ d) :
    absDiffeologyReal ≤ d ↔ @IsPlot ℝ d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) :=
      @dvsGen1_le_iff ℝ _ _ _ d hd
/-- `x ↦ |x 0|` is a plot of `absDiffeologyReal`. -/
theorem isPlot_absDiffeologyReal_self :
    @IsPlot ℝ absDiffeologyReal 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) := isPlot_dvsGen1_self
/-- Precomposing `abs` with a smooth map gives a plot of `absDiffeologyReal`. -/
theorem isPlot_absDiffeologyReal_comp_contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  ℝ} (hg : ContDiff ℝ ∞ g) :
    @IsPlot ℝ absDiffeologyReal n (fun x ↦ |g x|) := isPlot_dvsGen1_comp_contDiff hg
/-- Smoothness of linear maps `(ℝ, absDiffeologyReal) → ℝ`. -/
theorem dSmooth_absDiffeologyReal_real_iff (f : ℝ →ₗ[ℝ] ℝ) :
    @DSmooth ℝ ℝ absDiffeologyReal _ f ↔ ContDiff ℝ ∞ (f ∘ abs) := dSmooth_dvsGen1_real_iff f
/-- Local finite-sum plot characterization of `absDiffeologyReal`. -/
theorem isPlot_absDiffeologyReal_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ} :
    @IsPlot ℝ absDiffeologyReal n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c i w * |H i w|) + α w := by
  simpa [absDiffeologyReal_def, smul_eq_mul] using isPlot_dvsGen1_normedSpace_iff (q := abs)

/-- Vector-space diffeology on `ℝ` generated by `deltaRat`. -/
@[instance_reducible] def deltaRatDiffeologyReal : DiffeologicalSpace ℝ := dvsGen1 ℝ deltaRat
/-- Definitional unfolding of `deltaRatDiffeologyReal`. -/
theorem deltaRatDiffeologyReal_def : deltaRatDiffeologyReal = dvsGen1 ℝ deltaRat := rfl
/-- `deltaRatDiffeologyReal` makes `ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_deltaRatDiffeologyReal :
    @IsDiffeologicalModule ℝ ℝ _ _ _ _ deltaRatDiffeologyReal :=
  isDiffeologicalModule_dvsGen1 deltaRat
/-- `fineDiffeology ℝ ≤ deltaRatDiffeologyReal`. -/
theorem fineDiffeology_le_deltaRatDiffeologyReal :
    fineDiffeology ℝ ≤ deltaRatDiffeologyReal := fineDiffeology_le_dvsGen1 deltaRat
/-- Universal property of `deltaRatDiffeologyReal`. -/
theorem deltaRatDiffeologyReal_le_iff (d : DiffeologicalSpace ℝ)
    (hd : @IsDiffeologicalModule ℝ ℝ _ (NormedSpace.toDiffeology ℝ) _ _ d) :
    deltaRatDiffeologyReal ≤ d ↔
      @IsPlot ℝ d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ deltaRat (x 0)) :=
  @dvsGen1_le_iff ℝ _ _ _ d hd
/-- `x ↦ deltaRat (x 0)` is a plot of `deltaRatDiffeologyReal`. -/
theorem isPlot_deltaRatDiffeologyReal_self :
    @IsPlot ℝ deltaRatDiffeologyReal 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ deltaRat (x 0)) :=
      isPlot_dvsGen1_self
/-- Precomposing `deltaRat` with a smooth map gives a plot of `deltaRatDiffeologyReal`. -/
theorem isPlot_deltaRatDiffeologyReal_comp_contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot ℝ deltaRatDiffeologyReal n (fun x ↦ deltaRat (g x)) :=
  isPlot_dvsGen1_comp_contDiff hg
/-- Smoothness of linear maps `(ℝ, deltaRatDiffeologyReal) → ℝ`. -/
theorem dSmooth_deltaRatDiffeologyReal_real_iff (f : ℝ →ₗ[ℝ] ℝ) :
    @DSmooth ℝ ℝ deltaRatDiffeologyReal _ f ↔ ContDiff ℝ ∞ (f ∘ deltaRat) :=
  dSmooth_dvsGen1_real_iff f
/-- Local finite-sum plot characterization of `deltaRatDiffeologyReal`. -/
theorem isPlot_deltaRatDiffeologyReal_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ} :
    @IsPlot ℝ deltaRatDiffeologyReal n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c i w * deltaRat (H i w)) + α w := by
  simpa [deltaRatDiffeologyReal_def, smul_eq_mul] using
    isPlot_dvsGen1_normedSpace_iff (q := deltaRat)

/-- Vector-space diffeology on `ℝ` generated by `γ : ℝ → ℝ`. -/
@[instance_reducible] def funDiffeologyReal (γ : ℝ → ℝ) : DiffeologicalSpace ℝ := dvsGen1 ℝ γ
/-- Definitional unfolding of `funDiffeologyReal`. -/
theorem funDiffeologyReal_def (γ : ℝ → ℝ) : funDiffeologyReal γ = dvsGen1 ℝ γ := rfl
/-- `funDiffeologyReal γ` makes `ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_funDiffeologyReal (γ : ℝ → ℝ) :
    @IsDiffeologicalModule ℝ ℝ _ _ _ _ (funDiffeologyReal γ) := isDiffeologicalModule_dvsGen1 γ
/-- `fineDiffeology ℝ ≤ funDiffeologyReal γ`. -/
theorem fineDiffeology_le_funDiffeologyReal (γ : ℝ → ℝ) :
    fineDiffeology ℝ ≤ funDiffeologyReal γ := fineDiffeology_le_dvsGen1 γ
/-- Universal property of `funDiffeologyReal γ`. -/
theorem funDiffeologyReal_le_iff {γ : ℝ → ℝ} (d : DiffeologicalSpace ℝ)
    (hd : @IsDiffeologicalModule ℝ ℝ _ (NormedSpace.toDiffeology ℝ) _ _ d) :
    funDiffeologyReal γ ≤ d ↔ @IsPlot ℝ d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ γ (x 0)) :=
      @dvsGen1_le_iff ℝ _ _ _ d hd
/-- `x ↦ γ (x 0)` is a plot of `funDiffeologyReal γ`. -/
theorem isPlot_funDiffeologyReal_self {γ : ℝ → ℝ} :
    @IsPlot ℝ (funDiffeologyReal γ) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ γ (x 0)) :=
      isPlot_dvsGen1_self
/-- Precomposing `γ` with a smooth map gives a plot of `funDiffeologyReal γ`. -/
theorem isPlot_funDiffeologyReal_comp_contDiff {γ : ℝ → ℝ} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot ℝ (funDiffeologyReal γ) n (fun x ↦ γ (g x)) := isPlot_dvsGen1_comp_contDiff hg
/-- Smoothness of linear maps `(ℝ, funDiffeologyReal γ) → ℝ`. -/
theorem dSmooth_funDiffeologyReal_real_iff {γ : ℝ → ℝ} (f : ℝ →ₗ[ℝ] ℝ) :
    @DSmooth ℝ ℝ (funDiffeologyReal γ) _ f ↔ ContDiff ℝ ∞ (f ∘ γ) := dSmooth_dvsGen1_real_iff f
/-- Local finite-sum plot characterization of `funDiffeologyReal γ`. -/
theorem isPlot_funDiffeologyReal_iff {γ : ℝ → ℝ} {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ} :
    @IsPlot ℝ (funDiffeologyReal γ) n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c i w * γ (H i w)) + α w := by
  simpa [funDiffeologyReal_def, smul_eq_mul] using isPlot_dvsGen1_normedSpace_iff (q := γ)

/-- Diffeology on `ℝ × ℝ` generated by `x ↦ (|x|, |x|)` and `x ↦ (0, deltaRat x)`. -/
@[instance_reducible] def sec2Diffeology : DiffeologicalSpace (ℝ × ℝ) :=
  dvsGen1Pair (ℝ × ℝ) (fun x ↦ (|x|, |x|)) (fun x ↦ (0, deltaRat x))
/-- Definitional unfolding of `sec2Diffeology`. -/
theorem sec2Diffeology_def :
    sec2Diffeology = dvsGen1Pair (ℝ × ℝ) (fun x ↦ (|x|, |x|)) (fun x ↦ (0, deltaRat x)) :=
  rfl
/-- `sec2Diffeology` makes `ℝ × ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_sec2Diffeology :
    @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ sec2Diffeology :=
  isDiffeologicalModule_dvsGen1Pair _ _
/-- `fineDiffeology (ℝ × ℝ) ≤ sec2Diffeology`. -/
theorem fineDiffeology_le_sec2Diffeology : fineDiffeology (ℝ × ℝ) ≤ sec2Diffeology :=
  fineDiffeology_le_dvsGen1Pair _ _
/-- Universal property of `sec2Diffeology`. -/
theorem sec2Diffeology_le_iff (d : DiffeologicalSpace (ℝ × ℝ))
    (hd : @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ d) :
    sec2Diffeology ≤ d ↔
      @IsPlot (ℝ × ℝ) d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, |x 0|)) ∧
        @IsPlot (ℝ × ℝ) d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (0, deltaRat (x 0))) :=
  @dvsGen1Pair_le_iff (ℝ × ℝ) _ _ _ _ d hd
/-- First generator `x ↦ (|x 0|, |x 0|)` is a plot of `sec2Diffeology`. -/
theorem isPlot_sec2Diffeology_left_self :
    @IsPlot (ℝ × ℝ) sec2Diffeology 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, |x 0|)) :=
      isPlot_dvsGen1Pair_left_self
/-- Second generator `x ↦ (0, deltaRat (x 0))` is a plot of `sec2Diffeology`. -/
theorem isPlot_sec2Diffeology_right_self :
    @IsPlot (ℝ × ℝ) sec2Diffeology 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (0, deltaRat (x 0))) :=
  isPlot_dvsGen1Pair_right_self
/-- Precomposing the first generator with a smooth map gives a plot of `sec2Diffeology`. -/
theorem isPlot_sec2Diffeology_left_comp_contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  ℝ} (hg : ContDiff ℝ ∞ g) :
    @IsPlot (ℝ × ℝ) sec2Diffeology n (fun x ↦ (|g x|, |g x|)) :=
  isPlot_dvsGen1Pair_left_comp_contDiff hg
/-- Precomposing the second generator with a smooth map gives a plot of `sec2Diffeology`. -/
theorem isPlot_sec2Diffeology_right_comp_contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  ℝ} (hg : ContDiff ℝ ∞ g) :
    @IsPlot (ℝ × ℝ) sec2Diffeology n (fun x ↦ (0, deltaRat (g x))) :=
  isPlot_dvsGen1Pair_right_comp_contDiff hg
/-- Smoothness of linear functionals `(ℝ × ℝ, sec2Diffeology) → ℝ`. -/
theorem dSmooth_sec2Diffeology_real_iff (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    @DSmooth (ℝ × ℝ) ℝ sec2Diffeology _ f ↔
      ContDiff ℝ ∞ (fun x ↦ f (|x|, |x|)) ∧ ContDiff ℝ ∞ (fun x ↦ f (0, deltaRat x)) :=
  dSmooth_dvsGen1Pair_real_iff f
/-- Local finite-sum plot characterization of `sec2Diffeology`. -/
theorem isPlot_sec2Diffeology_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ × ℝ} :
    @IsPlot (ℝ × ℝ) sec2Diffeology n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r₁ r₂ : ℕ) (c₁ : Fin r₁ → EuclideanSpace ℝ (Fin n) → ℝ) (c₂ : Fin r₂ →
          EuclideanSpace ℝ (Fin n) → ℝ)
          (H₁ : Fin r₁ → EuclideanSpace ℝ (Fin n) → ℝ) (H₂ : Fin r₂ → EuclideanSpace ℝ (Fin n) →
            ℝ) (α : EuclideanSpace ℝ (Fin n) → ℝ × ℝ),
          (∀ i, ContDiff ℝ ∞ (c₁ i)) ∧ (∀ j, ContDiff ℝ ∞ (c₂ j)) ∧
          (∀ i, ContDiff ℝ ∞ (H₁ i)) ∧ (∀ j, ContDiff ℝ ∞ (H₂ j)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c₁ i w • (|H₁ i w|, |H₁ i w|)) +
            (∑ j, c₂ j w • (0, deltaRat (H₂ j w))) + α w :=
  isPlot_dvsGen1Pair_normedSpace_iff

/-- Diffeology on `Fin 3 → ℝ` generated by `x ↦ |x| • (e₁ + e₂)`. -/
@[instance_reducible] def nonsmooth3DDiffeology : DiffeologicalSpace (Fin 3 → ℝ) :=
  dvsGen1 (Fin 3 → ℝ) (fun x ↦ |x| • (Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ)))
/-- Definitional unfolding of `nonsmooth3DDiffeology`. -/
theorem nonsmooth3DDiffeology_def :
    nonsmooth3DDiffeology =
      dvsGen1 (Fin 3 → ℝ) (fun x ↦ |x| • (Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ))) := rfl
/-- `nonsmooth3DDiffeology` makes `Fin 3 → ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_nonsmooth3DDiffeology :
    @IsDiffeologicalModule ℝ (Fin 3 → ℝ) _ _ _ _ nonsmooth3DDiffeology :=
  isDiffeologicalModule_dvsGen1 _
/-- `fineDiffeology (Fin 3 → ℝ) ≤ nonsmooth3DDiffeology`. -/
theorem fineDiffeology_le_nonsmooth3DDiffeology :
    fineDiffeology (Fin 3 → ℝ) ≤ nonsmooth3DDiffeology := fineDiffeology_le_dvsGen1 _
/-- Universal property of `nonsmooth3DDiffeology`. -/
theorem nonsmooth3DDiffeology_le_iff (d : DiffeologicalSpace (Fin 3 → ℝ))
    (hd : @IsDiffeologicalModule ℝ (Fin 3 → ℝ) _ _ _ _ d) :
    nonsmooth3DDiffeology ≤ d ↔
      @IsPlot (Fin 3 → ℝ) d 1
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          |x 0| • ((Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ)) : Fin 3 → ℝ)) :=
  @dvsGen1_le_iff (Fin 3 → ℝ) _ _ _ d hd
/-- The generating parametrization is a plot of `nonsmooth3DDiffeology`. -/
theorem isPlot_nonsmooth3DDiffeology_self :
    @IsPlot (Fin 3 → ℝ) nonsmooth3DDiffeology 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        |x 0| • ((Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ)) : Fin 3 → ℝ)) :=
  isPlot_dvsGen1_self
/-- Precomposing the generator with a smooth map gives a plot of `nonsmooth3DDiffeology`. -/
theorem isPlot_nonsmooth3DDiffeology_comp_contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  ℝ} (hg : ContDiff ℝ ∞ g) :
    @IsPlot (Fin 3 → ℝ) nonsmooth3DDiffeology n
      (fun x ↦ |g x| • ((Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ)) : Fin 3 → ℝ)) :=
  isPlot_dvsGen1_comp_contDiff hg
/-- Smoothness of linear functionals `(Fin 3 → ℝ, nonsmooth3DDiffeology) → ℝ`. -/
theorem dSmooth_nonsmooth3DDiffeology_real_iff (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    @DSmooth (Fin 3 → ℝ) ℝ nonsmooth3DDiffeology _ f ↔
      ContDiff ℝ ∞ (fun x : ℝ ↦
        f (|x| • ((Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ)) : Fin 3 → ℝ))) :=
  dSmooth_dvsGen1_real_iff f
/-- Local finite-sum plot characterization of `nonsmooth3DDiffeology`. -/
theorem isPlot_nonsmooth3DDiffeology_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → Fin 3 → ℝ} :
    @IsPlot (Fin 3 → ℝ) nonsmooth3DDiffeology n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) →
          Fin 3 → ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c i w •
            (|H i w| • ((Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ)) : Fin 3 → ℝ))) + α w :=
  isPlot_dvsGen1_normedSpace_iff

/-- Diffeology on `ℝ × ℝ` generated by `x ↦ (γ x, γ x)` and `x ↦ (0, |x|)`. -/
@[instance_reducible] def nonCompExampleDiffeology (γ : ℝ → ℝ) : DiffeologicalSpace (ℝ × ℝ) :=
  dvsGen1Pair (ℝ × ℝ) (fun x ↦ (γ x, γ x)) (fun x ↦ (0, |x|))
/-- Definitional unfolding of `nonCompExampleDiffeology`. -/
theorem nonCompExampleDiffeology_def (γ : ℝ → ℝ) :
    nonCompExampleDiffeology γ = dvsGen1Pair (ℝ × ℝ) (fun x ↦ (γ x, γ x)) (fun x ↦ (0, |x|)) := rfl
/-- `nonCompExampleDiffeology γ` makes `ℝ × ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_nonCompExampleDiffeology (γ : ℝ → ℝ) :
    @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ (nonCompExampleDiffeology γ) :=
  isDiffeologicalModule_dvsGen1Pair _ _
/-- `fineDiffeology (ℝ × ℝ) ≤ nonCompExampleDiffeology γ`. -/
theorem fineDiffeology_le_nonCompExampleDiffeology (γ : ℝ → ℝ) :
    fineDiffeology (ℝ × ℝ) ≤ nonCompExampleDiffeology γ := fineDiffeology_le_dvsGen1Pair _ _
/-- Universal property of `nonCompExampleDiffeology γ`. -/
theorem nonCompExampleDiffeology_le_iff {γ : ℝ → ℝ} (d : DiffeologicalSpace (ℝ × ℝ))
    (hd : @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ d) :
    nonCompExampleDiffeology γ ≤ d ↔
      @IsPlot (ℝ × ℝ) d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (γ (x 0), γ (x 0))) ∧
        @IsPlot (ℝ × ℝ) d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (0, |x 0|)) :=
  @dvsGen1Pair_le_iff (ℝ × ℝ) _ _ _ _ d hd
/-- First generator `x ↦ (γ (x 0), γ (x 0))` is a plot of `nonCompExampleDiffeology γ`. -/
theorem isPlot_nonCompExampleDiffeology_left_self {γ : ℝ → ℝ} :
    @IsPlot (ℝ × ℝ) (nonCompExampleDiffeology γ) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (γ (x 0), γ (x 0))) :=
  isPlot_dvsGen1Pair_left_self
/-- Second generator `x ↦ (0, |x 0|)` is a plot of `nonCompExampleDiffeology γ`. -/
theorem isPlot_nonCompExampleDiffeology_right_self {γ : ℝ → ℝ} :
    @IsPlot (ℝ × ℝ) (nonCompExampleDiffeology γ) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (0, |x 0|)) :=
  isPlot_dvsGen1Pair_right_self
/-- Precomposing the first generator with a smooth map gives a plot of
`nonCompExampleDiffeology γ`. -/
theorem isPlot_nonCompExampleDiffeology_left_comp_contDiff {γ : ℝ →
  ℝ} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot (ℝ × ℝ) (nonCompExampleDiffeology γ) n (fun x ↦ (γ (g x), γ (g x))) :=
  isPlot_dvsGen1Pair_left_comp_contDiff hg
/-- Precomposing the second generator with a smooth map gives a plot of
`nonCompExampleDiffeology γ`. -/
theorem isPlot_nonCompExampleDiffeology_right_comp_contDiff {γ : ℝ →
  ℝ} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot (ℝ × ℝ) (nonCompExampleDiffeology γ) n (fun x ↦ (0, |g x|)) :=
  isPlot_dvsGen1Pair_right_comp_contDiff hg
/-- Smoothness of linear functionals `(ℝ × ℝ, nonCompExampleDiffeology γ) → ℝ`. -/
theorem dSmooth_nonCompExampleDiffeology_real_iff {γ : ℝ → ℝ} (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    @DSmooth (ℝ × ℝ) ℝ (nonCompExampleDiffeology γ) _ f ↔
      ContDiff ℝ ∞ (fun x ↦ f (γ x, γ x)) ∧ ContDiff ℝ ∞ (fun x ↦ f (0, |x|)) :=
  dSmooth_dvsGen1Pair_real_iff f
/-- Local finite-sum plot characterization of `nonCompExampleDiffeology γ`. -/
theorem isPlot_nonCompExampleDiffeology_iff {γ : ℝ → ℝ} {n : ℕ} {p : EuclideanSpace ℝ (Fin n) →
  ℝ × ℝ} :
    @IsPlot (ℝ × ℝ) (nonCompExampleDiffeology γ) n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r₁ r₂ : ℕ) (c₁ : Fin r₁ → EuclideanSpace ℝ (Fin n) → ℝ) (c₂ : Fin r₂ →
          EuclideanSpace ℝ (Fin n) → ℝ)
          (H₁ : Fin r₁ → EuclideanSpace ℝ (Fin n) → ℝ) (H₂ : Fin r₂ → EuclideanSpace ℝ (Fin n) →
            ℝ) (α : EuclideanSpace ℝ (Fin n) → ℝ × ℝ),
          (∀ i, ContDiff ℝ ∞ (c₁ i)) ∧ (∀ j, ContDiff ℝ ∞ (c₂ j)) ∧
          (∀ i, ContDiff ℝ ∞ (H₁ i)) ∧ (∀ j, ContDiff ℝ ∞ (H₂ j)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c₁ i w • (γ (H₁ i w), γ (H₁ i w))) +
            (∑ j, c₂ j w • (0, |H₂ j w|)) + α w :=
  isPlot_dvsGen1Pair_normedSpace_iff

/-- Diffeology on `ℝ × ℝ` generated by `x ↦ (deltaRat x, deltaRat (Real.sqrt |x|))`. -/
@[instance_reducible] def sqrtCandDiffeology : DiffeologicalSpace (ℝ × ℝ) :=
  dvsGen1 (ℝ × ℝ) (fun x ↦ (deltaRat x, deltaRat (Real.sqrt |x|)))
/-- Definitional unfolding of `sqrtCandDiffeology`. -/
theorem sqrtCandDiffeology_def :
    sqrtCandDiffeology =
      dvsGen1 (ℝ × ℝ) (fun x ↦ (deltaRat x, deltaRat (Real.sqrt |x|))) := rfl
/-- `sqrtCandDiffeology` makes `ℝ × ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_sqrtCandDiffeology :
    @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ sqrtCandDiffeology := isDiffeologicalModule_dvsGen1 _
/-- `fineDiffeology (ℝ × ℝ) ≤ sqrtCandDiffeology`. -/
theorem fineDiffeology_le_sqrtCandDiffeology :
    fineDiffeology (ℝ × ℝ) ≤ sqrtCandDiffeology := fineDiffeology_le_dvsGen1 _
/-- Universal property of `sqrtCandDiffeology`. -/
theorem sqrtCandDiffeology_le_iff (d : DiffeologicalSpace (ℝ × ℝ))
    (hd : @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ d) :
    sqrtCandDiffeology ≤ d ↔
      @IsPlot (ℝ × ℝ) d 1
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (deltaRat (x 0), deltaRat (Real.sqrt |x 0|))) :=
  dvsGen1_le_iff hd
/-- The generating parametrization is a plot of `sqrtCandDiffeology`. -/
theorem isPlot_sqrtCandDiffeology_self :
    @IsPlot (ℝ × ℝ) sqrtCandDiffeology 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (deltaRat (x 0), deltaRat (Real.sqrt |x 0|))) :=
        isPlot_dvsGen1_self
/-- Precomposing the generator with a smooth map gives a plot of `sqrtCandDiffeology`. -/
theorem isPlot_sqrtCandDiffeology_comp_contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  ℝ} (hg : ContDiff ℝ ∞ g) :
    @IsPlot (ℝ × ℝ) sqrtCandDiffeology n
      (fun x ↦ (deltaRat (g x), deltaRat (Real.sqrt |g x|))) :=
  isPlot_dvsGen1_comp_contDiff hg
/-- Smoothness of linear functionals `(ℝ × ℝ, sqrtCandDiffeology) → ℝ`. -/
theorem dSmooth_sqrtCandDiffeology_real_iff (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    @DSmooth (ℝ × ℝ) ℝ sqrtCandDiffeology _ f ↔
      ContDiff ℝ ∞ (fun x ↦ f (deltaRat x, deltaRat (Real.sqrt |x|))) :=
  dSmooth_dvsGen1_real_iff f
/-- Local finite-sum plot characterization of `sqrtCandDiffeology`. -/
theorem isPlot_sqrtCandDiffeology_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ × ℝ} :
    @IsPlot (ℝ × ℝ) sqrtCandDiffeology n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) →
          ℝ × ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w =
            (∑ i, c i w • (deltaRat (H i w), deltaRat (Real.sqrt |H i w|))) + α w :=
  isPlot_dvsGen1_normedSpace_iff

/-- Diffeology on `ℝ × ℝ` generated by `x ↦ (|x|, γ x)`. -/
@[instance_reducible] def nonDecompExampleDiffeology (γ : ℝ → ℝ) : DiffeologicalSpace (ℝ × ℝ) :=
  dvsGen1 (ℝ × ℝ) (fun x ↦ (|x|, γ x))
/-- Definitional unfolding of `nonDecompExampleDiffeology`. -/
theorem nonDecompExampleDiffeology_def (γ : ℝ → ℝ) :
    nonDecompExampleDiffeology γ = dvsGen1 (ℝ × ℝ) (fun x ↦ (|x|, γ x)) := rfl
/-- `nonDecompExampleDiffeology γ` makes `ℝ × ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_nonDecompExampleDiffeology (γ : ℝ → ℝ) :
    @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ (nonDecompExampleDiffeology γ) :=
  isDiffeologicalModule_dvsGen1 _
/-- `fineDiffeology (ℝ × ℝ) ≤ nonDecompExampleDiffeology γ`. -/
theorem fineDiffeology_le_nonDecompExampleDiffeology (γ : ℝ → ℝ) :
    fineDiffeology (ℝ × ℝ) ≤ nonDecompExampleDiffeology γ := fineDiffeology_le_dvsGen1 _
/-- Universal property of `nonDecompExampleDiffeology γ`. -/
theorem nonDecompExampleDiffeology_le_iff {γ : ℝ → ℝ} (d : DiffeologicalSpace (ℝ × ℝ))
    (hd : @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ d) :
    nonDecompExampleDiffeology γ ≤ d ↔
      @IsPlot (ℝ × ℝ) d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, γ (x 0))) :=
  dvsGen1_le_iff hd
/-- The generating parametrization is a plot of `nonDecompExampleDiffeology γ`. -/
theorem isPlot_nonDecompExampleDiffeology_self {γ : ℝ → ℝ} :
    @IsPlot (ℝ × ℝ) (nonDecompExampleDiffeology γ) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (|x 0|, γ (x 0))) :=
  isPlot_dvsGen1_self
/-- Precomposing the generator with a smooth map gives a plot of
`nonDecompExampleDiffeology γ`. -/
theorem isPlot_nonDecompExampleDiffeology_comp_contDiff {γ : ℝ →
  ℝ} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot (ℝ × ℝ) (nonDecompExampleDiffeology γ) n (fun x ↦ (|g x|, γ (g x))) :=
  isPlot_dvsGen1_comp_contDiff hg
/-- Smoothness of linear functionals `(ℝ × ℝ, nonDecompExampleDiffeology γ) → ℝ`. -/
theorem dSmooth_nonDecompExampleDiffeology_real_iff {γ : ℝ → ℝ} (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    @DSmooth (ℝ × ℝ) ℝ (nonDecompExampleDiffeology γ) _ f ↔
      ContDiff ℝ ∞ (fun x ↦ f (|x|, γ x)) := dSmooth_dvsGen1_real_iff f
/-- Local finite-sum plot characterization of `nonDecompExampleDiffeology γ`. -/
theorem isPlot_nonDecompExampleDiffeology_iff {γ : ℝ → ℝ} {n : ℕ} {p : EuclideanSpace ℝ (Fin n) →
  ℝ × ℝ} :
    @IsPlot (ℝ × ℝ) (nonDecompExampleDiffeology γ) n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) →
          ℝ × ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c i w • (|H i w|, γ (H i w))) + α w :=
  isPlot_dvsGen1_normedSpace_iff

/-- Diffeology on `ℝ × ℝ` generated by `x ↦ (γ₁ x, γ₂ x)`. -/
@[instance_reducible] def pairGenDiffeology (γ₁ γ₂ : ℝ → ℝ) : DiffeologicalSpace (ℝ × ℝ) :=
  dvsGen1 (ℝ × ℝ) (fun x ↦ (γ₁ x, γ₂ x))
/-- Definitional unfolding of `pairGenDiffeology`. -/
theorem pairGenDiffeology_def (γ₁ γ₂ : ℝ → ℝ) :
    pairGenDiffeology γ₁ γ₂ = dvsGen1 (ℝ × ℝ) (fun x ↦ (γ₁ x, γ₂ x)) := rfl
/-- `pairGenDiffeology γ₁ γ₂` makes `ℝ × ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_pairGenDiffeology (γ₁ γ₂ : ℝ → ℝ) :
    @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ (pairGenDiffeology γ₁ γ₂) :=
  isDiffeologicalModule_dvsGen1 _
/-- `fineDiffeology (ℝ × ℝ) ≤ pairGenDiffeology γ₁ γ₂`. -/
theorem fineDiffeology_le_pairGenDiffeology (γ₁ γ₂ : ℝ → ℝ) :
    fineDiffeology (ℝ × ℝ) ≤ pairGenDiffeology γ₁ γ₂ := fineDiffeology_le_dvsGen1 _
/-- Universal property of `pairGenDiffeology γ₁ γ₂`. -/
theorem pairGenDiffeology_le_iff {γ₁ γ₂ : ℝ → ℝ} (d : DiffeologicalSpace (ℝ × ℝ))
    (hd : @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ d) :
    pairGenDiffeology γ₁ γ₂ ≤ d ↔
      @IsPlot (ℝ × ℝ) d 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (γ₁ (x 0), γ₂ (x 0))) :=
  dvsGen1_le_iff hd
/-- The generating parametrization is a plot of `pairGenDiffeology γ₁ γ₂`. -/
theorem isPlot_pairGenDiffeology_self {γ₁ γ₂ : ℝ → ℝ} :
    @IsPlot (ℝ × ℝ) (pairGenDiffeology γ₁ γ₂) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (γ₁ (x 0), γ₂ (x 0))) :=
  isPlot_dvsGen1_self
/-- Precomposing the generator with a smooth map gives a plot of `pairGenDiffeology γ₁ γ₂`. -/
theorem isPlot_pairGenDiffeology_comp_contDiff {γ₁ γ₂ : ℝ →
  ℝ} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    @IsPlot (ℝ × ℝ) (pairGenDiffeology γ₁ γ₂) n (fun x ↦ (γ₁ (g x), γ₂ (g x))) :=
  isPlot_dvsGen1_comp_contDiff hg
/-- Smoothness of linear functionals `(ℝ × ℝ, pairGenDiffeology γ₁ γ₂) → ℝ`. -/
theorem dSmooth_pairGenDiffeology_real_iff {γ₁ γ₂ : ℝ → ℝ} (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    @DSmooth (ℝ × ℝ) ℝ (pairGenDiffeology γ₁ γ₂) _ f ↔
      ContDiff ℝ ∞ (fun x ↦ f (γ₁ x, γ₂ x)) := dSmooth_dvsGen1_real_iff f
/-- Local finite-sum plot characterization of `pairGenDiffeology γ₁ γ₂`. -/
theorem isPlot_pairGenDiffeology_iff {γ₁ γ₂ : ℝ → ℝ} {n : ℕ} {p : EuclideanSpace ℝ (Fin n) →
  ℝ × ℝ} :
    @IsPlot (ℝ × ℝ) (pairGenDiffeology γ₁ γ₂) n p ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧
        ∃ (r : ℕ) (c H : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n) →
          ℝ × ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (H i)) ∧ ContDiff ℝ ∞ α ∧
          ∀ w ∈ U, p w = (∑ i, c i w • (γ₁ (H i w), γ₂ (H i w))) + α w :=
  isPlot_dvsGen1_normedSpace_iff

end ConcreteDiffeologies

/-! ### 4. Shared predicates and the Baire hierarchy -/

section SharedPredicates

/-- Predicate asserting that `γ : ℝ → ℝ` is not `C^∞` and that the infimum of
`funDiffeologyReal γ` and `absDiffeologyReal` is `fineDiffeology ℝ`. -/
def HasTrivialAbsIntersection (γ : ℝ → ℝ) : Prop :=
  ¬ ContDiff ℝ ∞ γ ∧ funDiffeologyReal γ ⊓ absDiffeologyReal = fineDiffeology ℝ
/-- Definitional unfolding of `HasTrivialAbsIntersection`. -/
theorem hasTrivialAbsIntersection_def (γ : ℝ → ℝ) :
    HasTrivialAbsIntersection γ =
      (¬ ContDiff ℝ ∞ γ ∧ funDiffeologyReal γ ⊓ absDiffeologyReal = fineDiffeology ℝ) := rfl
/-- Equivalence characterization of `HasTrivialAbsIntersection`. -/
@[simp, grind =] theorem hasTrivialAbsIntersection_iff (γ : ℝ → ℝ) :
    HasTrivialAbsIntersection γ ↔
      ¬ ContDiff ℝ ∞ γ ∧ funDiffeologyReal γ ⊓ absDiffeologyReal = fineDiffeology ℝ := Iff.rfl

/-- Predicate asserting that `γ₁, γ₂ : ℝ → ℝ` are both non-`C^∞` and that the infimum of
`funDiffeologyReal γ₁` and `funDiffeologyReal γ₂` is `fineDiffeology ℝ`. -/
def HasTrivialPairIntersection (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ¬ ContDiff ℝ ∞ γ₁ ∧ ¬ ContDiff ℝ ∞ γ₂ ∧
    funDiffeologyReal γ₁ ⊓ funDiffeologyReal γ₂ = fineDiffeology ℝ
/-- Definitional unfolding of `HasTrivialPairIntersection`. -/
theorem hasTrivialPairIntersection_def (γ₁ γ₂ : ℝ → ℝ) :
    HasTrivialPairIntersection γ₁ γ₂ =
      (¬ ContDiff ℝ ∞ γ₁ ∧ ¬ ContDiff ℝ ∞ γ₂ ∧
        funDiffeologyReal γ₁ ⊓ funDiffeologyReal γ₂ = fineDiffeology ℝ) := rfl
/-- Equivalence characterization of `HasTrivialPairIntersection`. -/
@[simp, grind =] theorem hasTrivialPairIntersection_iff (γ₁ γ₂ : ℝ → ℝ) :
    HasTrivialPairIntersection γ₁ γ₂ ↔
      ¬ ContDiff ℝ ∞ γ₁ ∧ ¬ ContDiff ℝ ∞ γ₂ ∧
        funDiffeologyReal γ₁ ⊓ funDiffeologyReal γ₂ = fineDiffeology ℝ := Iff.rfl

/-- Conjectural implication for `Δ_ℚ ∘ √|·|` versus `Δ_ℚ`: smoothness of any finite `C^∞`-linear
combination `∑ i, h i w * Δ_ℚ (√|H i w|)` implies smoothness of `∑ i, h i w * Δ_ℚ (H i w)`.
Note that `Real.sqrt |H i w|` is always applied to a nonnegative argument `0 ≤ |H i w|`. -/
def ConjecturalSqrtImplication : Prop :=
  ∀ (n k : ℕ) (h H : Fin k → EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ i, ContDiff ℝ ∞ (h i)) → (∀ i, ContDiff ℝ ∞ (H i)) →
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ i, h i w * deltaRat (Real.sqrt |H i w|)) →
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ i, h i w * deltaRat (H i w))
/-- Definitional unfolding of `ConjecturalSqrtImplication`. -/
theorem conjecturalSqrtImplication_def :
    ConjecturalSqrtImplication =
      (∀ (n k : ℕ) (h H : Fin k → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i, ContDiff ℝ ∞ (h i)) → (∀ i, ContDiff ℝ ∞ (H i)) →
        ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦
          ∑ i, h i w * deltaRat (Real.sqrt |H i w|)) →
        ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ i, h i w * deltaRat (H i w))) := rfl
/-- Equivalence characterization of `ConjecturalSqrtImplication`. -/
@[simp, grind =] theorem conjecturalSqrtImplication_iff :
    ConjecturalSqrtImplication ↔
      ∀ (n k : ℕ) (h H : Fin k → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i, ContDiff ℝ ∞ (h i)) → (∀ i, ContDiff ℝ ∞ (H i)) →
        ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦
          ∑ i, h i w * deltaRat (Real.sqrt |H i w|)) →
        ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ i, h i w * deltaRat (H i w)) := Iff.rfl

/-- The inductive class of Baire functions `X → ℝ`: the smallest class containing all continuous
functions `X → ℝ` and closed under pointwise sequential limits. -/
inductive IsBaireFunction {X : Type*} [TopologicalSpace X] : (X → ℝ) → Prop where
  | of_continuous {f : X → ℝ} (hf : Continuous f) : IsBaireFunction f
  | of_tendsto {fₙ : ℕ → X → ℝ} {f : X → ℝ}
      (hfn : ∀ n, IsBaireFunction (fₙ n))
      (hlim : ∀ x, Tendsto (fun n ↦ fₙ n x) atTop (𝓝 (f x))) :
      IsBaireFunction f

/-- Every Baire function `X → ℝ` on a space with `OpensMeasurableSpace X` is Borel
measurable. -/
theorem isBaireFunction_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : IsBaireFunction f) :
    Measurable f := by
  induction hf with
  | of_continuous hc => exact hc.measurable
  | of_tendsto _ hlim ih => exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr hlim)

end SharedPredicates

/-! ### 5. Section 1 categorical and `Ker(f) ⊕ Im(f)` preliminaries -/

section DVectPrelims

universe u

/-- The forgetful functor `DVect.forgetToModuleCat : DVect.{u} ⥤ ModuleCat.{u} ℝ` is
faithful. -/
scoped instance forgetToModuleCat_faithful : (DVect.forgetToModuleCat.{u}).Faithful where
  map_injective {V W f g} h := by ext x; exact ConcreteCategory.congr_hom h x

/-- Smoothness of the submodule inclusion `W.subtype : W →ₗ[ℝ] V` in the subspace diffeology. -/
theorem dSmooth_submodule_subtype {V : Type u} [AddCommGroup V] [Module ℝ V]
    [DiffeologicalSpace V] (W : Submodule ℝ V) : DSmooth W.subtype := dSmooth_subtype_val

private lemma isCompl_of_prod_retraction {V : Type u} [AddCommGroup V] [Module ℝ V]
    (V₁ V₂ : Submodule ℝ V) (invFun : V → V₁ × V₂)
    (hadd : ∀ x y : V, invFun (x + y) = invFun x + invFun y) (hzero : invFun 0 = 0)
    (h1 : ∀ x₁ : V₁, invFun x₁ = (x₁, 0)) (h2 : ∀ x₂ : V₂, invFun x₂ = (0, x₂))
    (hr : ∀ v : V, ((invFun v).1 : V) + (invFun v).2 = v) : IsCompl V₁ V₂ := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  · have hlin : invFun ((⟨x, hx₁⟩ : V₁).1 + (-⟨x, hx₂⟩ : V₂).1) = (⟨x, hx₁⟩, -⟨x, hx₂⟩) := by
      rw [hadd, h1, h2]; simp
    have h0 : invFun ((⟨x, hx₁⟩ : V₁).1 + (-⟨x, hx₂⟩ : V₂).1) = 0 := by simpa using hzero
    exact congrArg Subtype.val (Prod.ext_iff.mp (hlin.symm.trans h0)).1
  · exact hr v ▸ Submodule.add_mem_sup (invFun v).1.2 (invFun v).2.2

/-- Two subspaces `V₁, V₂` of a diffeological real vector space `V` form a smooth direct sum iff
their inclusion morphisms into `DVect.of V` form a colimit binary cofan in `DVect`. -/
theorem isSmoothDirectSum_iff_nonempty_isColimit_binaryCofan {V : Type u}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V] [IsDiffeologicalModule ℝ V]
    (V₁ V₂ : Submodule ℝ V) :
    IsSmoothDirectSum V V₁ V₂ ↔
      Nonempty (IsColimit (BinaryCofan.mk
        (DVect.mkHom V₁.subtype (dSmooth_submodule_subtype V₁) : DVect.of V₁ ⟶ DVect.of V)
        (DVect.mkHom V₂.subtype (dSmooth_submodule_subtype V₂) : DVect.of V₂ ⟶ DVect.of V))) := by
  let c : BinaryCofan (DVect.of V₁) (DVect.of V₂) := BinaryCofan.mk
    (DVect.mkHom V₁.subtype (dSmooth_submodule_subtype V₁) : DVect.of V₁ ⟶ DVect.of V)
    (DVect.mkHom V₂.subtype (dSmooth_submodule_subtype V₂) : DVect.of V₂ ⟶ DVect.of V)
  constructor
  · rintro ⟨hcompl, hp₁, hp₂⟩
    refine ⟨BinaryCofan.IsColimit.mk c (fun {T} f₁ f₂ ↦ DVect.mkHom
        (f₁.hom.toLinearMap.comp (V₁.projectionOnto V₂ hcompl) +
          f₂.hom.toLinearMap.comp (V₂.projectionOnto V₁ hcompl.symm))
        ((f₁.hom.dSmooth.comp hp₁).add_comp (f₂.hom.dSmooth.comp hp₂)))
      (fun f₁ f₂ ↦ by
        ext x₁
        change f₁ (V₁.projectionOnto V₂ hcompl (x₁ : V)) +
          f₂ (V₂.projectionOnto V₁ hcompl.symm (x₁ : V)) = f₁ x₁
        rw [Submodule.projectionOnto_apply_left hcompl,
          Submodule.projectionOnto_apply_right hcompl.symm, map_zero, add_zero])
      (fun f₁ f₂ ↦ by
        ext x₂
        change f₁ (V₁.projectionOnto V₂ hcompl (x₂ : V)) +
          f₂ (V₂.projectionOnto V₁ hcompl.symm (x₂ : V)) = f₂ x₂
        rw [Submodule.projectionOnto_apply_right hcompl,
          Submodule.projectionOnto_apply_left hcompl.symm, map_zero, zero_add])
      (fun f₁ f₂ m hm₁ hm₂ ↦ ?_)⟩
    ext v
    have hv := Submodule.projection_add_projection_eq_self hcompl v
    conv_lhs => rw [← hv, map_add m.hom]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom hm₁ _) (ConcreteCategory.congr_hom hm₂ _)
  · rintro ⟨hc⟩
    let inl : DVect.of V₁ ⟶ DVect.of (V₁ × V₂) :=
      DVect.mkHom (LinearMap.inl ℝ V₁ V₂) (dSmooth_id.prodMk dSmooth_const)
    let inr : DVect.of V₂ ⟶ DVect.of (V₁ × V₂) :=
      DVect.mkHom (LinearMap.inr ℝ V₁ V₂) (dSmooth_const.prodMk dSmooth_id)
    let addHom : DVect.of (V₁ × V₂) ⟶ DVect.of V :=
      DVect.mkHom (V₁.subtype.coprod V₂.subtype)
        ((dSmooth_subtype_val.comp dSmooth_fst).add_comp (dSmooth_subtype_val.comp dSmooth_snd))
    let invHom : DVect.of V ⟶ DVect.of (V₁ × V₂) := BinaryCofan.IsColimit.desc hc inl inr
    have h_comp_right : invHom ≫ addHom = 𝟙 (DVect.of V) := by
      refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
      · rw [← Category.assoc, BinaryCofan.IsColimit.inl_desc]; dsimp
        rw [Category.comp_id]; ext x₁; change (x₁ : V) + 0 = x₁; simp
      · rw [← Category.assoc, BinaryCofan.IsColimit.inr_desc]; dsimp
        rw [Category.comp_id]; ext x₂; change (0 : V) + x₂ = x₂; simp
    have h1 : ∀ x₁ : V₁, invHom (x₁ : V) = (x₁, 0) :=
      fun x₁ ↦ ConcreteCategory.congr_hom (BinaryCofan.IsColimit.inl_desc hc inl inr) x₁
    have h2 : ∀ x₂ : V₂, invHom (x₂ : V) = (0, x₂) :=
      fun x₂ ↦ ConcreteCategory.congr_hom (BinaryCofan.IsColimit.inr_desc hc inl inr) x₂
    have h_left_inv : ∀ x : V₁ × V₂, invHom (addHom x) = x := fun ⟨x₁, x₂⟩ ↦ by
      change invHom ((x₁ : V) + x₂) = (x₁, x₂); rw [map_add invHom.hom, h1, h2]; simp
    let e : DSmoothLinearEquiv (V₁ × V₂) V :=
      { toLinearEquiv := LinearEquiv.ofLinearMap addHom.hom.toLinearMap invHom.hom.toLinearMap
          (LinearMap.ext fun v ↦ ConcreteCategory.congr_hom h_comp_right v)
          (LinearMap.ext h_left_inv)
        dSmooth_toFun := addHom.hom.dSmooth, dSmooth_invFun := invHom.hom.dSmooth }
    exact (isSmoothDirectSum_iff_dSmoothLinearEquiv V₁ V₂).mpr ⟨e, fun _ ↦ rfl⟩

/-- Two subspaces `V₁, V₂` of a diffeological real vector space `V` form an algebraic direct sum
`IsCompl V₁ V₂` iff their images under `DVect.forgetToModuleCat` form a colimit binary cofan in
`ModuleCat ℝ`. -/
theorem isCompl_iff_nonempty_isColimit_forgetToModuleCat_binaryCofan {V : Type u}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V] [IsDiffeologicalModule ℝ V]
    (V₁ V₂ : Submodule ℝ V) :
    IsCompl V₁ V₂ ↔
      Nonempty (IsColimit (DVect.forgetToModuleCat.mapCocone (BinaryCofan.mk
        (DVect.mkHom V₁.subtype (dSmooth_submodule_subtype V₁) : DVect.of V₁ ⟶ DVect.of V)
        (DVect.mkHom V₂.subtype (dSmooth_submodule_subtype V₂) : DVect.of V₂ ⟶ DVect.of V)))) := by
  constructor
  · intro hcompl
    refine ⟨IsColimit.mk (fun s ↦
        let l₁ : (DVect.forgetToModuleCat.obj (DVect.of V₁)) →ₗ[ℝ] s.pt :=
          (s.ι.app ⟨WalkingPair.left⟩).hom
        let l₂ : (DVect.forgetToModuleCat.obj (DVect.of V₂)) →ₗ[ℝ] s.pt :=
          (s.ι.app ⟨WalkingPair.right⟩).hom
        ModuleCat.ofHom (l₁.comp (V₁.projectionOnto V₂ hcompl) +
          l₂.comp (V₂.projectionOnto V₁ hcompl.symm)))
      (fun s j ↦ ?_) (fun s m hm ↦ ?_)⟩
    · let l₁ : V₁ →ₗ[ℝ] s.pt := (s.ι.app ⟨WalkingPair.left⟩).hom
      let l₂ : V₂ →ₗ[ℝ] s.pt := (s.ι.app ⟨WalkingPair.right⟩).hom
      rcases j with ⟨⟨⟩⟩
      · refine ModuleCat.hom_ext <| LinearMap.ext fun (x₁ : V₁) ↦ ?_
        change l₁ (V₁.projectionOnto V₂ hcompl (x₁ : V)) +
          l₂ (V₂.projectionOnto V₁ hcompl.symm (x₁ : V)) = l₁ x₁
        rw [Submodule.projectionOnto_apply_left hcompl,
          Submodule.projectionOnto_apply_right hcompl.symm, map_zero, add_zero]
      · refine ModuleCat.hom_ext <| LinearMap.ext fun (x₂ : V₂) ↦ ?_
        change l₁ (V₁.projectionOnto V₂ hcompl (x₂ : V)) +
          l₂ (V₂.projectionOnto V₁ hcompl.symm (x₂ : V)) = l₂ x₂
        rw [Submodule.projectionOnto_apply_right hcompl,
          Submodule.projectionOnto_apply_left hcompl.symm, map_zero, zero_add]
    · ext (v : V)
      let l₁ : V₁ →ₗ[ℝ] s.pt := (s.ι.app ⟨WalkingPair.left⟩).hom
      let l₂ : V₂ →ₗ[ℝ] s.pt := (s.ι.app ⟨WalkingPair.right⟩).hom
      let mL : V →ₗ[ℝ] s.pt := m.hom
      have hv := Submodule.projection_add_projection_eq_self hcompl v
      have hL1 : mL (V₁.projectionOnto V₂ hcompl v : V) = l₁ (V₁.projectionOnto V₂ hcompl v) :=
        ConcreteCategory.congr_hom (hm ⟨WalkingPair.left⟩) (V₁.projectionOnto V₂ hcompl v)
      have hL2 : mL (V₂.projectionOnto V₁ hcompl.symm v : V) =
          l₂ (V₂.projectionOnto V₁ hcompl.symm v) :=
        ConcreteCategory.congr_hom (hm ⟨WalkingPair.right⟩) (V₂.projectionOnto V₁ hcompl.symm v)
      calc
        mL v = mL ((V₁.projectionOnto V₂ hcompl v : V) +
            (V₂.projectionOnto V₁ hcompl.symm v : V)) := congrArg mL hv.symm
        _ = mL (V₁.projectionOnto V₂ hcompl v : V) +
            mL (V₂.projectionOnto V₁ hcompl.symm v : V) := mL.map_add _ _
        _ = l₁ (V₁.projectionOnto V₂ hcompl v) + l₂ (V₂.projectionOnto V₁ hcompl.symm v) :=
            congrArg₂ (· + ·) hL1 hL2
  · rintro ⟨hc⟩
    let s : Cocone (pair (DVect.of V₁) (DVect.of V₂) ⋙ DVect.forgetToModuleCat) :=
      { pt := ModuleCat.of ℝ (V₁ × V₂)
        ι :=
          { app := fun ⟨j⟩ ↦ WalkingPair.casesOn j
              (ModuleCat.ofHom (LinearMap.inl ℝ V₁ V₂)) (ModuleCat.ofHom (LinearMap.inr ℝ V₁ V₂))
            naturality := fun ⟨i⟩ ⟨j⟩ f ↦ by
              obtain rfl : i = j := Discrete.eq_of_hom f
              obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp } }
    let invHom : ModuleCat.of ℝ V ⟶ ModuleCat.of ℝ (V₁ × V₂) := hc.desc s
    let addHom : ModuleCat.of ℝ (V₁ × V₂) ⟶ ModuleCat.of ℝ V :=
      ModuleCat.ofHom (V₁.subtype.coprod V₂.subtype)
    have hfac1 : ModuleCat.ofHom (V₁.subtype : V₁ →ₗ[ℝ] V) ≫ invHom =
        ModuleCat.ofHom (LinearMap.inl ℝ V₁ V₂) := by
      simpa using hc.fac s ⟨WalkingPair.left⟩
    have hfac2 : ModuleCat.ofHom (V₂.subtype : V₂ →ₗ[ℝ] V) ≫ invHom =
        ModuleCat.ofHom (LinearMap.inr ℝ V₁ V₂) := by
      simpa using hc.fac s ⟨WalkingPair.right⟩
    have h_comp_right : invHom ≫ addHom = 𝟙 (ModuleCat.of ℝ V) := by
      refine hc.hom_ext fun ⟨j⟩ ↦ ?_
      rcases j
      · dsimp; rw [← Category.assoc, hfac1, Category.comp_id]
        ext x₁; change (x₁ : V) + 0 = x₁; simp
      · dsimp; rw [← Category.assoc, hfac2, Category.comp_id]
        ext x₂; change (0 : V) + x₂ = x₂; simp
    exact isCompl_of_prod_retraction V₁ V₂ invHom invHom.hom.map_add invHom.hom.map_zero
      (ConcreteCategory.congr_hom (hc.fac s ⟨WalkingPair.left⟩))
      (ConcreteCategory.congr_hom (hc.fac s ⟨WalkingPair.right⟩))
      (ConcreteCategory.congr_hom h_comp_right)

end DVectPrelims

section KerIm

/-- For any smooth linear map `f : DSmoothLinearMap V W`, the pushforward diffeology
`coinducedDiffeology f.toLinearMap.rangeRestrict` on `LinearMap.range f.toLinearMap` is finer
than or equal to the subspace diffeology inherited from `W`. -/
theorem coinducedDiffeology_rangeRestrict_le_subtype {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W]
    (f : DSmoothLinearMap V W) :
    @coinducedDiffeology V (LinearMap.range f.toLinearMap) _ f.toLinearMap.rangeRestrict ≤
      @instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap) := by
  rw [coinducedDiffeology_le_iff]
  exact f.dSmooth.subtype_mk fun v ↦ LinearMap.mem_range_self f.toLinearMap v

/-- If the pushforward diffeology on `LinearMap.range f.toLinearMap` is strictly finer than the
subspace diffeology inherited from `W`, then `f` admits no smooth section
`LinearMap.range f.toLinearMap → V` and no diffeomorphism
`(LinearMap.ker f.toLinearMap × LinearMap.range f.toLinearMap) ≃ᵈ V` projecting to `f` when
`LinearMap.range f.toLinearMap` carries the subspace diffeology. -/
theorem not_dSmooth_section_of_coinducedDiffeology_lt_subtype {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W]
    {f : DSmoothLinearMap V W}
    (hlt : @coinducedDiffeology V (LinearMap.range f.toLinearMap) _ f.toLinearMap.rangeRestrict <
      @instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap)) :
    (¬ ∃ s : LinearMap.range f.toLinearMap → V,
      @DSmooth (LinearMap.range f.toLinearMap) V
        (@instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap)) _ s ∧
        ∀ y, f (s y) = y.1) ∧
    (¬ ∃ φ : @DDiffeomorph (LinearMap.ker f.toLinearMap × LinearMap.range f.toLinearMap) V
      (@instDiffeologicalSpaceProd (LinearMap.ker f.toLinearMap) (LinearMap.range f.toLinearMap)
        _ (@instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap))) _,
      ∀ p, f (φ p) = p.2.1) := by
  have hnot_sec : ¬ ∃ s : LinearMap.range f.toLinearMap → V,
      @DSmooth (LinearMap.range f.toLinearMap) V
        (@instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap)) _ s ∧
        ∀ y, f (s y) = y.1 := by
    rintro ⟨s, hs, hsec⟩
    have hid : @DSmooth (LinearMap.range f.toLinearMap) (LinearMap.range f.toLinearMap)
        (@instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap))
        (@coinducedDiffeology V (LinearMap.range f.toLinearMap) _ f.toLinearMap.rangeRestrict)
        (f.toLinearMap.rangeRestrict ∘ s) :=
      @DSmooth.comp (LinearMap.range f.toLinearMap) V (LinearMap.range f.toLinearMap)
        (@instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap)) _
        (@coinducedDiffeology V (LinearMap.range f.toLinearMap) _ f.toLinearMap.rangeRestrict)
        s f.toLinearMap.rangeRestrict
        (dSmooth_coinducedDiffeology_rng f.toLinearMap.rangeRestrict) hs
    have hcomp_id : f.toLinearMap.rangeRestrict ∘ s = _root_.id :=
      funext fun y ↦ Subtype.ext (hsec y)
    exact not_le_of_gt hlt (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ by
      simpa [hcomp_id] using hid n p hp)
  refine ⟨hnot_sec, fun ⟨φ, hφ⟩ ↦ ?_⟩
  let : DiffeologicalSpace (LinearMap.range f.toLinearMap) :=
    @instDiffeologicalSpaceSubtype W _ (· ∈ LinearMap.range f.toLinearMap)
  exact hnot_sec ⟨fun y ↦ φ (0, y), φ.dSmooth.comp (dSmooth_const.prodMk dSmooth_id),
    fun y ↦ hφ (0, y)⟩

/-- Concrete 1D witness for the `Ker(f) ⊕ Im(f)` subspace-vs-pushforward obstruction: taking
`V = ℝ` with its fine/standard diffeology, `W = (ℝ, ⊤)` with the coarse diffeology, and
`f = id : V → W`, the pushforward diffeology on `LinearMap.range f.toLinearMap` is strictly finer
than the subspace diffeology inherited from `W`, and `V` is not diffeomorphic to
`LinearMap.ker f.toLinearMap × LinearMap.range f.toLinearMap` equipped with the subspace
diffeology on `LinearMap.range f.toLinearMap`. -/
theorem not_exists_dDiffeomorph_range_subtype_real_fine_top :
    let f : @DSmoothLinearMap ℝ ℝ _ _ (NormedSpace.toDiffeology ℝ) _ _ ⊤ :=
      @DSmoothLinearMap.mk ℝ ℝ _ _ (NormedSpace.toDiffeology ℝ) _ _ ⊤
        LinearMap.id (@dSmooth_top ℝ ℝ (NormedSpace.toDiffeology ℝ) _root_.id)
    let fL := @DSmoothLinearMap.toLinearMap ℝ ℝ _ _ (NormedSpace.toDiffeology ℝ) _ _ ⊤ f
    @coinducedDiffeology ℝ (LinearMap.range fL) (NormedSpace.toDiffeology ℝ) fL.rangeRestrict <
      @instDiffeologicalSpaceSubtype ℝ ⊤ (· ∈ LinearMap.range fL) ∧
      IsEmpty (@DDiffeomorph ℝ (LinearMap.ker fL × LinearMap.range fL)
        (NormedSpace.toDiffeology ℝ)
        (@instDiffeologicalSpaceProd (LinearMap.ker fL) (LinearMap.range fL)
          (@instDiffeologicalSpaceSubtype ℝ (NormedSpace.toDiffeology ℝ) (· ∈ LinearMap.ker fL))
          (@instDiffeologicalSpaceSubtype ℝ ⊤ (· ∈ LinearMap.range fL)))) := by
  intro f fL
  have h1_mem : (1 : ℝ) ∈ LinearMap.range fL := ⟨1, by simp [fL, f]⟩
  have h0_mem : (0 : ℝ) ∈ LinearMap.range fL := ⟨0, by simp [fL, f]⟩
  let jumpRange : EuclideanSpace ℝ (Fin 1) → LinearMap.range fL := fun x ↦
    if x 0 = 0 then ⟨1, h1_mem⟩ else ⟨0, h0_mem⟩
  have hjump_plot : @IsPlot (LinearMap.range fL)
      (@instDiffeologicalSpaceSubtype ℝ ⊤ (· ∈ LinearMap.range fL)) 1 jumpRange := by
    rw [@isPlot_subtype_iff ℝ ⊤ (· ∈ LinearMap.range fL)]; exact @isPlot_top ℝ 1 _
  have hx0 : ∀ x : EuclideanSpace ℝ (Fin 1), x = 0 ↔ x 0 = 0 :=
    fun x ↦ ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i; exact h⟩
  have hnot_cont_jump : ¬ Continuous (Subtype.val ∘ jumpRange) := fun hcont ↦ by
    have hpre : (Subtype.val ∘ jumpRange) ⁻¹' ({0}ᶜ : Set ℝ) =
      ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
      ext x; by_cases h : x 0 = 0 <;> simp [jumpRange, h, hx0 x]
    exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 1)) (hpre ▸ hcont.isOpen_preimage _
      isOpen_compl_singleton)
  refine ⟨lt_of_le_of_ne
    (@coinducedDiffeology_rangeRestrict_le_subtype ℝ ℝ _ _ (NormedSpace.toDiffeology ℝ) _ _ ⊤ f)
    fun heq ↦ ?_, ⟨fun φ ↦ ?_⟩⟩
  · have hs_coind : @DSmooth (LinearMap.range fL) ℝ
        (@coinducedDiffeology ℝ (LinearMap.range fL) (NormedSpace.toDiffeology ℝ) fL.rangeRestrict)
        (NormedSpace.toDiffeology ℝ) Subtype.val := by
      rw [@dSmooth_coinducedDiffeology_dom ℝ (LinearMap.range fL) ℝ
        (NormedSpace.toDiffeology ℝ) (NormedSpace.toDiffeology ℝ) fL.rangeRestrict Subtype.val]
      exact @dSmooth_id ℝ (NormedSpace.toDiffeology ℝ)
    have hs_sub : @DSmooth (LinearMap.range fL) ℝ
        (@instDiffeologicalSpaceSubtype ℝ ⊤ (· ∈ LinearMap.range fL))
        (NormedSpace.toDiffeology ℝ) Subtype.val := heq ▸ hs_coind
    have hcd_r : ContDiff ℝ ∞ (Subtype.val ∘ jumpRange) := hs_sub 1 jumpRange hjump_plot
    exact hnot_cont_jump hcd_r.continuous
  · let p : EuclideanSpace ℝ (Fin 1) → LinearMap.ker fL × LinearMap.range fL :=
    fun x ↦ (0, jumpRange x)
    have hp_plot : @IsPlot (LinearMap.ker fL × LinearMap.range fL)
        (@instDiffeologicalSpaceProd (LinearMap.ker fL) (LinearMap.range fL)
          (@instDiffeologicalSpaceSubtype ℝ (NormedSpace.toDiffeology ℝ) (· ∈ LinearMap.ker fL))
          (@instDiffeologicalSpaceSubtype ℝ ⊤ (· ∈ LinearMap.range fL))) 1 p :=
      (@isPlot_prod_iff (LinearMap.ker fL) (LinearMap.range fL)
        (@instDiffeologicalSpaceSubtype ℝ (NormedSpace.toDiffeology ℝ) (· ∈ LinearMap.ker fL))
        (@instDiffeologicalSpaceSubtype ℝ ⊤ (· ∈ LinearMap.range fL)) 1 p).mpr
        ⟨@isPlot_const _ _ 1 0, hjump_plot⟩
    rcases φ with ⟨e, -, he2⟩
    have hcd_inv : ContDiff ℝ ∞ (e.symm ∘ p) := he2 1 p hp_plot
    let a : ℝ := e.symm (0, ⟨1, h1_mem⟩)
    let b : ℝ := e.symm (0, ⟨0, h0_mem⟩)
    have hab : a ≠ b := fun h ↦ one_ne_zero
      (congrArg Subtype.val (Prod.ext_iff.mp (e.symm.injective h)).2)
    have hpre : (e.symm ∘ p) ⁻¹' ({b}ᶜ : Set ℝ) = ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
      ext x; by_cases h : x 0 = 0 <;> simp [p, jumpRange, h, hx0 x, a, b, hab]
    exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 1))
      (hpre ▸ hcd_inv.continuous.isOpen_preimage _ isOpen_compl_singleton)

end KerIm

end Papers.arxiv_2212_02297
