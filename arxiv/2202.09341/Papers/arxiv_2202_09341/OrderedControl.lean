module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09341.ControlCFTP

/-!
# Ordered Control (`subsec:ordre`)

This module formalizes Section 3.3 of Masanet and Moyal (`arXiv:2202.09341v2`): domination of one
map by another relative to an auxiliary partially ordered space `(U, ≤)` (`IsDominatedBy`),
sufficient monotonicity conditions in the self-domination setting (`prop:equivord`), and ordered
perfect sampling via `1`-control (`prop:simuord`).

## Main declarations

* `Papers.arxiv_2202_09341.IsDominatedBy`: order domination `f ≺^{U, φ, ψ} g`.
* `Papers.arxiv_2202_09341.prop_equivord`: Proposition 1 (`prop:equivord`).
* `Papers.arxiv_2202_09341.isControlledBy_of_isDominatedBy`,
  `Papers.arxiv_2202_09341.prop_simuord`,
  `Papers.arxiv_2202_09341.prop_simuord_of_isTwoSidedIID`: Proposition 2 (`prop:simuord`).

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Definition (L447-455): `IsDominatedBy`.
  * Proposition  (L458-474): `prop_equivord`.
  * Proposition  / Eq.  (L475-510):
    `isControlledBy_of_isDominatedBy`, `prop_simuord`, `prop_simuord_of_isTwoSidedIID`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2202_09341

section Domination

variable {X Y U : Type*}

/-- Domination of `f : X → X` by `g : Y → Y` with respect to an auxiliary preordered space
`(U, ≤)` and projections `φ : X → U`, `ψ : Y → U`: `φ x ≤ ψ y → φ (f x) ≤ ψ (g y)`
(`subsec:ordre`, L447-455). -/
def IsDominatedBy [Preorder U] (φ : X → U) (ψ : Y → U) (f : X → X) (g : Y → Y) : Prop :=
  ∀ (x : X) (y : Y), φ x ≤ ψ y → φ (f x) ≤ ψ (g y)

/-- Definitional unfolding of `IsDominatedBy`. -/
theorem isDominatedBy_def [Preorder U] (φ : X → U) (ψ : Y → U) (f : X → X) (g : Y → Y) :
    IsDominatedBy φ ψ f g = ∀ (x : X) (y : Y), φ x ≤ ψ y → φ (f x) ≤ ψ (g y) := by
  rfl

/-- Equivalence characterization for `IsDominatedBy`. -/
@[simp]
theorem isDominatedBy_iff [Preorder U] (φ : X → U) (ψ : Y → U) (f : X → X) (g : Y → Y) :
    IsDominatedBy φ ψ f g ↔ ∀ (x : X) (y : Y), φ x ≤ ψ y → φ (f x) ≤ ψ (g y) := by
  rfl

/-- Part (i) of Proposition 1 (`prop:equivord`): if `g` is monotone and pointwise upper-bounds `f`
on a preordered space `X`, then `f` is dominated by `g` relative to `(X, id, id)`. -/
theorem isDominatedBy_self_of_monotone_right [Preorder X] {f g : X → X}
    (hg : Monotone g) (hfg : ∀ x : X, f x ≤ g x) :
    IsDominatedBy (id : X → X) id f g := by
  intro x y hxy
  exact (hfg x).trans (hg hxy)

/-- Part (ii) of Proposition 1 (`prop:equivord`): if `f` is monotone and pointwise lower-bounds `g`
on a preordered space `X`, then `f` is dominated by `g` relative to `(X, id, id)`. -/
theorem isDominatedBy_self_of_monotone_left [Preorder X] {f g : X → X}
    (hf : Monotone f) (hfg : ∀ x : X, f x ≤ g x) :
    IsDominatedBy (id : X → X) id f g := by
  intro x y hxy
  exact (hf hxy).trans (hfg y)

/-- **Proposition 1 (`prop:equivord` of `arXiv:2202.09341v2`)**: on a partially ordered space `X`,
if either `g` is monotone and `f ≤ g` pointwise, or `f` is monotone and `f ≤ g` pointwise, then
`IsDominatedBy id id f g`. -/
theorem prop_equivord [PartialOrder X] {f g : X → X}
    (h : (Monotone g ∧ ∀ x : X, f x ≤ g x) ∨ (Monotone f ∧ ∀ x : X, f x ≤ g x)) :
    IsDominatedBy (id : X → X) id f g := by
  rcases h with ⟨hg, hfg⟩ | ⟨hf, hfg⟩
  · exact isDominatedBy_self_of_monotone_right hg hfg
  · exact isDominatedBy_self_of_monotone_left hf hfg

end Domination

section OrderedControlTheorem

variable {X Y U V : Type*}

/-- Step-by-step order preservation along forward SRS trajectories under mapwise domination
(Eq.  in the proof of Proposition 2). -/
theorem srsStepN_le_of_isDominatedBy [Preorder U] {φ : X → U} {ψ : Y → U}
    {f : X → V → X} {g : Y → V → Y}
    (hdom : ∀ v : V, IsDominatedBy φ ψ (fun x ↦ f x v) (fun y ↦ g y v))
    (v : ℤ → V) (k : ℤ) (n : ℕ) {x : X} {y : Y} (hxy : φ x ≤ ψ y) :
    φ (srsStepN f v k n x) ≤ ψ (srsStepN g v k n y) := by
  induction n with
  | zero =>
    simpa only [srsStepN_zero] using hxy
  | succ n ih =>
    simp only [srsStepN_succ]
    exact hdom (v (k + n)) _ _ ih

/-- Order domination plus a minimal element `o` with `φ⁻¹({o}) = {a}`, `ψ b = o`, and
`∀ x, φ x ≤ ψ y` (`eq:condy`) yields `1`-control of `f` by `g` via `(a, b, y)`. -/
theorem isControlledBy_of_isDominatedBy [PartialOrder U] {φ : X → U} {ψ : Y → U}
    {f : X → V → X} {g : Y → V → Y} {o : U} {a : X} {b y : Y}
    (hdom : ∀ v : V, IsDominatedBy φ ψ (fun x ↦ f x v) (fun z ↦ g z v))
    (hmin : IsMin o) (hpre : φ ⁻¹' {o} = {a}) (hcond : ∀ x : X, φ x ≤ ψ y) (hb : ψ b = o) :
    IsControlledBy f g (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) y := by
  rw [isControlledBy_iff]
  intro v
  rw [isControlledByAt_iff]
  intro i k n hhit x
  have hle : φ (srsStepN f v k n x) ≤ o := by
    have hstep := srsStepN_le_of_isDominatedBy hdom v k n (hcond x)
    rwa [hhit, hb] at hstep
  have heq : φ (srsStepN f v k n x) = o := hmin.eq_of_le hle
  have hmem : srsStepN f v k n x ∈ φ ⁻¹' {o} := heq
  rw [hpre, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Variant of `isControlledBy_of_isDominatedBy` where `o` is a least element (`IsBot o`). -/
theorem isControlledBy_of_isDominatedBy_isBot [PartialOrder U] {φ : X → U} {ψ : Y → U}
    {f : X → V → X} {g : Y → V → Y} {o : U} {a : X} {b y : Y}
    (hdom : ∀ v : V, IsDominatedBy φ ψ (fun x ↦ f x v) (fun z ↦ g z v))
    (hbot : IsBot o) (hpre : φ ⁻¹' {o} = {a}) (hcond : ∀ x : X, φ x ≤ ψ y) (hb : ψ b = o) :
    IsControlledBy f g (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) y :=
  isControlledBy_of_isDominatedBy hdom hbot.isMin hpre hcond hb

/-- **Proposition 2 (`prop:simuord` of `arXiv:2202.09341v2`)**: under ordered domination with
minimal element `o`, `φ⁻¹({o}) = {a}`, `ψ b = o`, majorization `∀ x, φ x ≤ ψ y`, and a.s. finite
hitting time of `b` from `y`, Algorithm 1 (with `q = 1`, `a_1 = a`, `b_1 = b`) terminates
`twoSidedIID μ`-a.s. and outputs a sample from the unique invariant probability measure of
`srsKernel f hf μ`. -/
theorem prop_simuord [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [PartialOrder U] {φ : X → U} {ψ : Y → U}
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (μ : Measure V) [IsProbabilityMeasure μ]
    {o : U} {a : X} {b y : Y}
    (hdom : ∀ v : V, IsDominatedBy φ ψ (fun x ↦ f x v) (fun z ↦ g z v))
    (hmin : IsMin o) (hpre : φ ⁻¹' {o} = {a}) (hcond : ∀ x : X, φ x ≤ ψ y) (hb : ψ b = o)
    (hfin : twoSidedIID μ {v | srsHittingSteps g v b 0 y < ⊤} = 1) :
    twoSidedIID μ {v | Algo1Terminates g (fun _ : Fin 1 ↦ b) y v} = 1 ∧
      ∃ π : Measure X, IsProbabilityMeasure π ∧ (srsKernel f hf μ).Invariant π ∧
        (∀ π' : Measure X, IsProbabilityMeasure π' → (srsKernel f hf μ).Invariant π' → π' = π) ∧
        HasLaw (algo1Output f g (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) y a) π
          (twoSidedIID μ) := by
  have hctrl : IsControlledBy f g (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) y :=
    isControlledBy_of_isDominatedBy hdom hmin hpre hcond hb
  exact thm_main hf hg μ hctrl (fun _ ↦ hfin)

/-- **Proposition 2 (`prop:simuord`) on an arbitrary probability space `(Ω, P)`** with an
arbitrary coordinatewise-measurable two-sided IID sequence `v : ℤ → Ω → V` of law `μ`. -/
theorem prop_simuord_of_isTwoSidedIID {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace V]
    [PartialOrder U] {φ : X → U} {ψ : Y → U}
    {v : ℤ → Ω → V} {μ : Measure V} {P : Measure Ω} [IsProbabilityMeasure μ]
    (hv : IsTwoSidedIID v μ P) (hm : ∀ n : ℤ, Measurable (v n))
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {o : U} {a : X} {b y : Y}
    (hdom : ∀ w : V, IsDominatedBy φ ψ (fun x ↦ f x w) (fun z ↦ g z w))
    (hmin : IsMin o) (hpre : φ ⁻¹' {o} = {a}) (hcond : ∀ x : X, φ x ≤ ψ y) (hb : ψ b = o)
    (hfin : P {ω | srsHittingSteps g (fun n ↦ v n ω) b 0 y < ⊤} = 1) :
    P {ω | Algo1Terminates g (fun _ : Fin 1 ↦ b) y (fun n ↦ v n ω)} = 1 ∧
      ∃ π : Measure X, IsProbabilityMeasure π ∧ (srsKernel f hf μ).Invariant π ∧
        (∀ π' : Measure X, IsProbabilityMeasure π' → (srsKernel f hf μ).Invariant π' → π' = π) ∧
        HasLaw (fun ω ↦ algo1Output f g (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) y a
          (fun n ↦ v n ω)) π P := by
  have hctrl : IsControlledBy f g (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) y :=
    isControlledBy_of_isDominatedBy hdom hmin hpre hcond hb
  exact thm_main_of_isTwoSidedIID hv hm hf hg hctrl (fun _ ↦ hfin)

end OrderedControlTheorem

end Papers.arxiv_2202_09341
