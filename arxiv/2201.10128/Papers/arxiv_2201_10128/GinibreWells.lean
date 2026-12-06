module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Madrid, Barry Simon, Daniel R. Wells,
   "Comparison of Ising Models Under Change of Apriori Measure", arXiv:2201.10128 (v1),
   https://arxiv.org/abs/2201.10128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Ginibre Systems and Wells Domination

This module formalizes Section 2 of José Madrid, Barry Simon, and Daniel R. Wells,
*Comparison of Ising Models Under Change of Apriori Measure* (`arXiv:2201.10128v1`),
developing Ginibre systems, the Ginibre cone, Wells domination between probability measures,
preservation under cone generation, finite products, and Gibbs perturbations, the parity criterion
for even measures on $\mathbb{R}$, and expectation monotonicity on the Ginibre cone.

## Main declarations

- `HasFiniteMoments`: finiteness of all absolute polynomial moments $\int \lvert f \rvert^m \, d\mu$
  for a family of real-valued functions.
- `ginibreCone`: the smallest set containing a family $\mathcal{F}$ and the constant function $1$
  closed under pointwise addition, non-negative scalar multiplication, and pointwise multiplication.
- `IsGinibreSystem`, `ginibre_G1`, `ginibre_prod_identity`: Ginibre systems satisfying $(G2)$,
  deduction of $(G1)$, and Ginibre's four-variable product identity.
- `isGinibreSystem_ginibreCone`, `isGinibreSystem_pi`, `gibbsMeasure`,
  `isGinibreSystem_gibbsMeasure`, `IsEvenMeasure`, `isGinibreSystem_of_even`:
  closure of Ginibre systems under cone generation, finite products, Gibbs tilts, and even
  measures on $\mathbb{R}$.
- `WellsDominates`, `WellsDominatesReal`, `wellsDominatesReal_iff_integral_pow_nonneg`,
  `wellsDominatesReal_even_iff`: Wells domination order and its bivariate polynomial moment
  characterizations on $\mathbb{R}$.
- `wellsDominates_ginibreCone`, `wellsDominates_pi`, `wellsDominates_gibbsMeasure`,
  `wellsDominates_gibbsMeasure_ae`, `integral_le_of_wellsDominates`,
  `integral_le_of_wellsDominates_cone`: preservation of Wells domination under cone generation,
  finite products, and Gibbs tilts, together with monotonicity of expectations.

## Source correspondence

- `main.tex`, Section 2 (eqs. `(2.1)`–`(2.10)`):
  - `(2.1)`, `(2.2)`: `HasFiniteMoments`, `IsGinibreSystem`, `ginibre_G1`.
  - `(2.3)`: `ginibre_prod_identity`.
  - Theorem 2.1: `isGinibreSystem_ginibreCone`.
  - Theorem 2.2: `isGinibreSystem_pi`.
  - Theorem 2.3 (`(2.4)`): `gibbsMeasure`, `isGinibreSystem_gibbsMeasure`.
  - Theorem 2.4 (`(2.5)`): `IsEvenMeasure`, `isGinibreSystem_of_even`.
  - `(2.8)`, `(2.9)`: `WellsDominates`, `WellsDominatesReal`,
    `wellsDominatesReal_iff_integral_pow_nonneg`, `wellsDominatesReal_even_iff`.
  - Theorem 2.5 (`(2.10)`): `wellsDominates_ginibreCone`, `wellsDominates_pi`,
    `wellsDominates_gibbsMeasure`, `integral_le_of_wellsDominates`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_10128

open MeasureTheory Finset
open scoped BigOperators ENNReal

/-! ### Moment finiteness and the Ginibre cone -/

section GinibreCone

variable {X : Type*} [MeasurableSpace X]

/-- A family `ℱ` of real-valued functions on `X` has finite moments with respect to `μ` if every
`f ∈ ℱ` is `μ`-a.e. strongly measurable and `fun x ↦ |f x| ^ m` is `μ`-integrable for every
natural number `m`. -/
def HasFiniteMoments (μ : Measure X) (ℱ : Set (X → ℝ)) : Prop :=
  ∀ f ∈ ℱ, AEStronglyMeasurable f μ ∧ ∀ m : ℕ, Integrable (fun x ↦ |f x| ^ m) μ

/-- Definitional unfolding of `HasFiniteMoments`. -/
theorem hasFiniteMoments_def {μ : Measure X} {ℱ : Set (X → ℝ)} :
    HasFiniteMoments μ ℱ ↔
      ∀ f ∈ ℱ, AEStronglyMeasurable f μ ∧ ∀ m : ℕ, Integrable (fun x ↦ |f x| ^ m) μ := by
  rfl

theorem HasFiniteMoments.aestronglyMeasurable {μ : Measure X} {ℱ : Set (X → ℝ)}
    (h : HasFiniteMoments μ ℱ) {f : X → ℝ} (hf : f ∈ ℱ) : AEStronglyMeasurable f μ := (h f hf).1

theorem HasFiniteMoments.integrable_abs_pow {μ : Measure X} {ℱ : Set (X → ℝ)}
    (h : HasFiniteMoments μ ℱ) {f : X → ℝ} (hf : f ∈ ℱ) (m : ℕ) :
    Integrable (fun x ↦ |f x| ^ m) μ := (h f hf).2 m

theorem HasFiniteMoments.integrable_pow {μ : Measure X} {ℱ : Set (X → ℝ)}
    (h : HasFiniteMoments μ ℱ) {f : X → ℝ} (hf : f ∈ ℱ) (m : ℕ) :
    Integrable (fun x ↦ f x ^ m) μ :=
  ((h f hf).2 m).mono' ((h f hf).1.pow m)
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

theorem HasFiniteMoments.integrable {μ : Measure X} {ℱ : Set (X → ℝ)}
    (h : HasFiniteMoments μ ℱ) {f : X → ℝ} (hf : f ∈ ℱ) : Integrable f μ := by
  simpa only [pow_one] using h.integrable_pow hf 1

/-- Inductive membership relation generating the Ginibre cone of `ℱ`. -/
inductive GinibreConeMem {Y : Type*} (ℱ : Set (Y → ℝ)) : (Y → ℝ) → Prop
  | basic {f : Y → ℝ} (hf : f ∈ ℱ) : GinibreConeMem ℱ f
  | one : GinibreConeMem ℱ 1
  | add {f g : Y → ℝ} (hf : GinibreConeMem ℱ f) (hg : GinibreConeMem ℱ g) :
      GinibreConeMem ℱ (f + g)
  | smul {c : ℝ} (hc : 0 ≤ c) {f : Y → ℝ} (hf : GinibreConeMem ℱ f) :
      GinibreConeMem ℱ (c • f)
  | mul {f g : Y → ℝ} (hf : GinibreConeMem ℱ f) (hg : GinibreConeMem ℱ g) :
      GinibreConeMem ℱ (f * g)

/-- The Ginibre cone generated by `ℱ ⊆ X → ℝ`: the smallest set of functions containing `ℱ` and
the constant function `1` that is closed under pointwise addition, non-negative scalar
multiplication, and pointwise multiplication. -/
def ginibreCone {Y : Type*} (ℱ : Set (Y → ℝ)) : Set (Y → ℝ) := {f | GinibreConeMem ℱ f}

/-- Definitional unfolding of `ginibreCone`. -/
theorem ginibreCone_def {Y : Type*} (ℱ : Set (Y → ℝ)) :
    ginibreCone ℱ = {f | GinibreConeMem ℱ f} := by
  rfl

/-- Every generator in `ℱ` belongs to `ginibreCone ℱ`. -/
theorem subset_ginibreCone {Y : Type*} (ℱ : Set (Y → ℝ)) : ℱ ⊆ ginibreCone ℱ := fun _ hf ↦ .basic hf

/-- The constant function `1` belongs to `ginibreCone ℱ`. -/
theorem one_mem_ginibreCone {Y : Type*} (ℱ : Set (Y → ℝ)) : (1 : Y → ℝ) ∈ ginibreCone ℱ := .one

/-- `ginibreCone ℱ` is closed under pointwise addition. -/
theorem add_mem_ginibreCone {Y : Type*} {ℱ : Set (Y → ℝ)} {f g : Y → ℝ}
    (hf : f ∈ ginibreCone ℱ) (hg : g ∈ ginibreCone ℱ) : f + g ∈ ginibreCone ℱ := .add hf hg

/-- `ginibreCone ℱ` is closed under non-negative scalar multiplication. -/
theorem smul_mem_ginibreCone {Y : Type*} {ℱ : Set (Y → ℝ)} {c : ℝ} (hc : 0 ≤ c) {f : Y → ℝ}
    (hf : f ∈ ginibreCone ℱ) : c • f ∈ ginibreCone ℱ := .smul hc hf

/-- `ginibreCone ℱ` is closed under pointwise multiplication. -/
theorem mul_mem_ginibreCone {Y : Type*} {ℱ : Set (Y → ℝ)} {f g : Y → ℝ}
    (hf : f ∈ ginibreCone ℱ) (hg : g ∈ ginibreCone ℱ) : f * g ∈ ginibreCone ℱ := .mul hf hg

/-- The zero function belongs to `ginibreCone ℱ`. -/
theorem zero_mem_ginibreCone {Y : Type*} (ℱ : Set (Y → ℝ)) : (0 : Y → ℝ) ∈ ginibreCone ℱ := by
  simpa using smul_mem_ginibreCone le_rfl (one_mem_ginibreCone ℱ)

/-- Finite sums of elements of `ginibreCone ℱ` belong to `ginibreCone ℱ`. -/
theorem sum_mem_ginibreCone {Y : Type*} {ι : Type*} {ℱ : Set (Y → ℝ)} (s : Finset ι)
    {f : ι → Y → ℝ} (hf : ∀ i ∈ s, f i ∈ ginibreCone ℱ) : (∑ i ∈ s, f i) ∈ ginibreCone ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_ginibreCone ℱ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_ginibreCone (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products of elements of `ginibreCone ℱ` belong to `ginibreCone ℱ`. -/
theorem prod_mem_ginibreCone {Y : Type*} {ι : Type*} {ℱ : Set (Y → ℝ)} (s : Finset ι)
    {f : ι → Y → ℝ} (hf : ∀ i ∈ s, f i ∈ ginibreCone ℱ) : (∏ i ∈ s, f i) ∈ ginibreCone ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_ginibreCone ℱ
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_ginibreCone (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Induction principle for membership in `ginibreCone ℱ`. -/
@[elab_as_elim]
theorem ginibreCone_induction {Y : Type*} {ℱ : Set (Y → ℝ)} {P : (Y → ℝ) → Prop}
    (h_basic : ∀ f ∈ ℱ, P f) (h_one : P 1)
    (h_add : ∀ f g, f ∈ ginibreCone ℱ → g ∈ ginibreCone ℱ → P f → P g → P (f + g))
    (h_smul : ∀ c : ℝ, 0 ≤ c → ∀ f, f ∈ ginibreCone ℱ → P f → P (c • f))
    (h_mul : ∀ f g, f ∈ ginibreCone ℱ → g ∈ ginibreCone ℱ → P f → P g → P (f * g))
    {f : Y → ℝ} (hf : f ∈ ginibreCone ℱ) : P f := by
  change GinibreConeMem ℱ f at hf
  induction hf with
  | basic h => exact h_basic _ h
  | one => exact h_one
  | add hf hg ihf ihg => exact h_add _ _ hf hg ihf ihg
  | smul hc hf ihf => exact h_smul _ hc _ hf ihf
  | mul hf hg ihf ihg => exact h_mul _ _ hf hg ihf ihg

/-- Taking the Ginibre cone is idempotent: `ginibreCone (ginibreCone ℱ) = ginibreCone ℱ`. -/
theorem ginibreCone_idem {Y : Type*} (ℱ : Set (Y → ℝ)) :
    ginibreCone (ginibreCone ℱ) = ginibreCone ℱ := by
  ext f
  exact ⟨fun hf ↦ ginibreCone_induction (fun _ h ↦ h) (one_mem_ginibreCone ℱ)
    (fun _ _ _ _ ↦ add_mem_ginibreCone) (fun _ hc _ _ ↦ smul_mem_ginibreCone hc)
    (fun _ _ _ _ ↦ mul_mem_ginibreCone) hf, fun hf ↦ subset_ginibreCone _ hf⟩

private def signVal (b : Bool) : ℝ := if b then 1 else -1
private lemma signVal_true : signVal true = 1 := rfl
private lemma signVal_false : signVal false = -1 := rfl
private lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by cases b <;> simp [signVal]
private lemma signVal_cases (b : Bool) : signVal b = 1 ∨ signVal b = -1 := by
  cases b <;> simp [signVal]

private lemma abs_add_pow_le (a b : ℝ) (m : ℕ) :
    |a + b| ^ m ≤ (2 : ℝ) ^ m * (|a| ^ m + |b| ^ m) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| := by
    linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]
  have h3 : (max |a| |b|) ^ m ≤ |a| ^ m + |b| ^ m := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) m)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) m)
  calc |a + b| ^ m ≤ (2 * max |a| |b|) ^ m := pow_le_pow_left₀ (abs_nonneg _) h1 m
    _ = (2 : ℝ) ^ m * (max |a| |b|) ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (|a| ^ m + |b| ^ m) :=
      mul_le_mul_of_nonneg_left h3 (pow_nonneg (by positivity) m)

private lemma abs_mul_pow_le (a b : ℝ) (m : ℕ) :
    |a * b| ^ m ≤ (1 / 2 : ℝ) * (|a| ^ (2 * m) + |b| ^ (2 * m)) := by
  have huv : |a| ^ m * |b| ^ m ≤ (1 / 2 : ℝ) * ((|a| ^ m) ^ 2 + (|b| ^ m) ^ 2) := by
    nlinarith [sq_nonneg (|a| ^ m - |b| ^ m)]
  calc |a * b| ^ m = |a| ^ m * |b| ^ m := by rw [abs_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) * ((|a| ^ m) ^ 2 + (|b| ^ m) ^ 2) := huv
    _ = (1 / 2 : ℝ) * (|a| ^ (2 * m) + |b| ^ (2 * m)) := by simp [pow_mul']

private def HasProdMoments {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) (G : Y → ℝ) : Prop :=
  AEStronglyMeasurable G ρ ∧ ∀ m : ℕ, Integrable (fun y ↦ |G y| ^ m) ρ

private lemma hasProdMoments_add {Y : Type*} [MeasurableSpace Y]
    {ρ : Measure Y} {G₁ G₂ : Y → ℝ} (h₁ : HasProdMoments ρ G₁) (h₂ : HasProdMoments ρ G₂) :
    HasProdMoments ρ (fun y ↦ G₁ y + G₂ y) :=
  ⟨h₁.1.add h₂.1, fun m ↦ (((h₁.2 m).add (h₂.2 m)).const_mul ((2 : ℝ) ^ m)).mono'
    ((h₁.1.add h₂.1).norm.pow m) (Filter.Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_add_pow_le (G₁ y) (G₂ y) m)⟩

private lemma hasProdMoments_smul {Y : Type*} [MeasurableSpace Y]
    {ρ : Measure Y} (c : ℝ) {G : Y → ℝ} (h : HasProdMoments ρ G) :
    HasProdMoments ρ (fun y ↦ c * G y) :=
  ⟨h.1.const_mul c, fun m ↦ by
    have heq : (fun y ↦ |c * G y| ^ m) = fun y ↦ |c| ^ m * |G y| ^ m := by
      ext y; simp [abs_mul, mul_pow]
    rw [heq]; exact (h.2 m).const_mul _⟩

private lemma hasProdMoments_mul {Y : Type*} [MeasurableSpace Y]
    {ρ : Measure Y} {G₁ G₂ : Y → ℝ} (h₁ : HasProdMoments ρ G₁) (h₂ : HasProdMoments ρ G₂) :
    HasProdMoments ρ (fun y ↦ G₁ y * G₂ y) :=
  ⟨h₁.1.mul h₂.1, fun m ↦ (((h₁.2 (2 * m)).add (h₂.2 (2 * m))).const_mul (1 / 2 : ℝ)).mono'
    ((h₁.1.mul h₂.1).norm.pow m) (Filter.Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_mul_pow_le (G₁ y) (G₂ y) m)⟩

/-- If `μ` is a finite measure and `ℱ` has finite moments with respect to `μ`, then so does its
Ginibre cone `ginibreCone ℱ`. -/
theorem hasFiniteMoments_ginibreCone {μ : Measure X} [IsFiniteMeasure μ] {ℱ : Set (X → ℝ)}
    (h : HasFiniteMoments μ ℱ) : HasFiniteMoments μ (ginibreCone ℱ) := fun _ hf ↦
  ginibreCone_induction h ⟨aestronglyMeasurable_const, fun _ ↦ by simp⟩
    (fun _ _ _ _ ↦ hasProdMoments_add) (fun c _ _ _ ↦ hasProdMoments_smul c)
    (fun _ _ _ _ ↦ hasProdMoments_mul) hf

private lemma hasFiniteMoments_insert_of_mem_cone {μ : Measure X} [IsFiniteMeasure μ]
    {𝒢 : Set (X → ℝ)} (h𝒢 : HasFiniteMoments μ 𝒢) {g : X → ℝ} (hg : g ∈ ginibreCone 𝒢) :
    HasFiniteMoments μ (insert g 𝒢) := fun f hf ↦
  (Set.mem_insert_iff.mp hf).elim (fun h ↦ h ▸ hasFiniteMoments_ginibreCone h𝒢 g hg) (h𝒢 f)

private lemma hasProdMoments_wells_prod {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ℱ : Set (X → ℝ)}
    (hμ : HasFiniteMoments μ ℱ) (hν : HasFiniteMoments ν ℱ)
    {n : ℕ} {f : Fin n → X → ℝ} (hf : ∀ i, f i ∈ ℱ) (ε : Fin n → Bool) :
    HasProdMoments (μ.prod ν) (fun p : X × X ↦
      ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) := by
  suffices h : ∀ s : Finset (Fin n), HasProdMoments (μ.prod ν)
      (fun p : X × X ↦ ∏ i ∈ s, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨aestronglyMeasurable_const, fun _ ↦ by simp⟩
  | @insert a s ha ih =>
    have h1 : HasProdMoments (μ.prod ν) (fun p : X × X ↦ f a p.2) :=
      ⟨(hν (f a) (hf a)).1.comp_snd, fun m ↦ by
        simpa using (integrable_const (1 : ℝ) (μ := μ)).mul_prod ((hν (f a) (hf a)).2 m)⟩
    have h2 : HasProdMoments (μ.prod ν) (fun p : X × X ↦ f a p.1) :=
      ⟨(hμ (f a) (hf a)).1.comp_fst, fun m ↦ by
        simpa using ((hμ (f a) (hf a)).2 m).mul_prod (integrable_const (1 : ℝ) (μ := ν))⟩
    simpa [Finset.prod_insert ha] using
      hasProdMoments_mul (hasProdMoments_add h1 (hasProdMoments_smul (if ε a then 1 else -1) h2)) ih

private lemma integrable_wells_prod {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ℱ : Set (X → ℝ)}
    (hμ : HasFiniteMoments μ ℱ) (hν : HasFiniteMoments ν ℱ)
    {n : ℕ} {f : Fin n → X → ℝ} (hf : ∀ i, f i ∈ ℱ) (ε : Fin n → Bool) :
    Integrable (fun p : X × X ↦
      ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) (μ.prod ν) := by
  have hm := hasProdMoments_wells_prod hμ hν hf ε
  exact (hm.2 1).mono' hm.1 (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, pow_one])

end GinibreCone

/-! ### Ginibre systems, algebraic identity, and Wells domination -/

section Definitions

variable {X : Type*} [MeasurableSpace X]

/-- A pair `(μ, ℱ)` of a probability measure `μ` on `X` and a family `ℱ` of real-valued functions
forms a Ginibre system if `ℱ` has finite moments under `μ` and satisfies Ginibre's condition
`(G2)`: for every finite tuple `f : Fin n → X → ℝ` in `ℱ` and every sign vector `ε : Fin n → Bool`,
`∫ p : X × X, ∏ i, (f i p.1 + (if ε i then 1 else -1) * f i p.2) ∂(μ.prod μ) ≥ 0`. -/
def IsGinibreSystem (μ : Measure X) (ℱ : Set (X → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ HasFiniteMoments μ ℱ ∧
    ∀ (n : ℕ) (f : Fin n → X → ℝ), (∀ i, f i ∈ ℱ) → ∀ (ε : Fin n → Bool),
      0 ≤ ∫ p : X × X, ∏ i, (f i p.1 + (if ε i then (1 : ℝ) else -1) * f i p.2) ∂(μ.prod μ)

/-- Definitional unfolding of `IsGinibreSystem`. -/
theorem isGinibreSystem_def {μ : Measure X} {ℱ : Set (X → ℝ)} :
    IsGinibreSystem μ ℱ ↔
      IsProbabilityMeasure μ ∧ HasFiniteMoments μ ℱ ∧
        ∀ (n : ℕ) (f : Fin n → X → ℝ), (∀ i, f i ∈ ℱ) → ∀ (ε : Fin n → Bool),
          0 ≤ ∫ p : X × X,
            ∏ i, (f i p.1 + (if ε i then (1 : ℝ) else -1) * f i p.2) ∂(μ.prod μ) := by
  rfl

theorem IsGinibreSystem.isProbabilityMeasure {μ : Measure X} {ℱ : Set (X → ℝ)}
    (h : IsGinibreSystem μ ℱ) : IsProbabilityMeasure μ := h.1

theorem IsGinibreSystem.hasFiniteMoments {μ : Measure X} {ℱ : Set (X → ℝ)}
    (h : IsGinibreSystem μ ℱ) : HasFiniteMoments μ ℱ := h.2.1

theorem IsGinibreSystem.nonneg_prod_integral {μ : Measure X} {ℱ : Set (X → ℝ)}
    (h : IsGinibreSystem μ ℱ) (n : ℕ) (f : Fin n → X → ℝ) (hf : ∀ i, f i ∈ ℱ)
    (ε : Fin n → Bool) :
    0 ≤ ∫ p : X × X, ∏ i, (f i p.1 + (if ε i then (1 : ℝ) else -1) * f i p.2) ∂(μ.prod μ) :=
  h.2.2 n f hf ε

/-- Ginibre's algebraic product identity: for `s ∈ {1, -1}`,
`f * g + s * (f' * g') = (1 / 2) * ((f + f') * (g + s * g')) + (1 / 2) * ((f - f') * (g - s * g'))`.
-/
theorem ginibre_prod_identity (f f' g g' s : ℝ) (hs : s = 1 ∨ s = -1) :
    f * g + s * (f' * g') =
      (1 / 2 : ℝ) * ((f + f') * (g + s * g')) +
      (1 / 2 : ℝ) * ((f - f') * (g - s * g')) := by
  rcases hs with rfl | rfl <;> ring

/-- Measure `ν` Wells dominates `μ` with respect to a family `ℱ` of real-valued functions if both
`μ` and `ν` are probability measures with finite moments on `ℱ` and for every `n : ℕ`,
`f : Fin n → X → ℝ` in `ℱ`, and `ε : Fin n → Bool`,
`∫ p : X × X, ∏ i, (f i p.2 + (if ε i then 1 else -1) * f i p.1) ∂(μ.prod ν) ≥ 0`. -/
def WellsDominates (μ ν : Measure X) (ℱ : Set (X → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    HasFiniteMoments μ ℱ ∧ HasFiniteMoments ν ℱ ∧
    ∀ (n : ℕ) (f : Fin n → X → ℝ), (∀ i, f i ∈ ℱ) → ∀ (ε : Fin n → Bool),
      0 ≤ ∫ p : X × X, ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1) ∂(μ.prod ν)

/-- Definitional unfolding of `WellsDominates`. -/
theorem wellsDominates_def {μ ν : Measure X} {ℱ : Set (X → ℝ)} :
    WellsDominates μ ν ℱ ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        HasFiniteMoments μ ℱ ∧ HasFiniteMoments ν ℱ ∧
        ∀ (n : ℕ) (f : Fin n → X → ℝ), (∀ i, f i ∈ ℱ) → ∀ (ε : Fin n → Bool),
          0 ≤ ∫ p : X × X,
            ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1) ∂(μ.prod ν) := by
  rfl

theorem WellsDominates.isProbabilityMeasure_left {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (h : WellsDominates μ ν ℱ) : IsProbabilityMeasure μ := h.1

theorem WellsDominates.isProbabilityMeasure_right {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (h : WellsDominates μ ν ℱ) : IsProbabilityMeasure ν := h.2.1

theorem WellsDominates.hasFiniteMoments_left {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (h : WellsDominates μ ν ℱ) : HasFiniteMoments μ ℱ := h.2.2.1

theorem WellsDominates.hasFiniteMoments_right {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (h : WellsDominates μ ν ℱ) : HasFiniteMoments ν ℱ := h.2.2.2.1

theorem WellsDominates.nonneg_prod_integral {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (h : WellsDominates μ ν ℱ) (n : ℕ) (f : Fin n → X → ℝ) (hf : ∀ i, f i ∈ ℱ)
    (ε : Fin n → Bool) :
    0 ≤ ∫ p : X × X, ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1) ∂(μ.prod ν) :=
  h.2.2.2.2 n f hf ε

/-- `(μ, ℱ)` is a Ginibre system if and only if `μ` Wells dominates itself with respect to `ℱ`. -/
theorem isGinibreSystem_iff_wellsDominates_self {μ : Measure X} {ℱ : Set (X → ℝ)} :
    IsGinibreSystem μ ℱ ↔ WellsDominates μ μ ℱ := by
  refine ⟨fun ⟨hprob, hmom, hG⟩ ↦ ⟨hprob, hprob, hmom, hmom, fun n f hf ε ↦ ?_⟩,
    fun ⟨hprob, _, hmom, _, hW⟩ ↦ ⟨hprob, hmom, fun n f hf ε ↦ ?_⟩⟩
  · have hmp : MeasurePreserving (Prod.swap : X × X → X × X) (μ.prod μ) (μ.prod μ) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    rw [← hmp.integral_comp (MeasurableEquiv.prodComm).measurableEmbedding]
    simpa [Prod.swap] using hG n f hf ε
  · have hmp : MeasurePreserving (Prod.swap : X × X → X × X) (μ.prod μ) (μ.prod μ) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    rw [← hmp.integral_comp (MeasurableEquiv.prodComm).measurableEmbedding]
    simpa [Prod.swap] using hW n f hf ε

end Definitions

/-! ### Cone closure and product preservation (Theorems 2.1, 2.2, 2.5(a)–(b)) -/

section ConeAndProduct

variable {X : Type*} [MeasurableSpace X]

private lemma wellsDominates_insert_one {μ ν : Measure X} {𝒢 : Set (X → ℝ)}
    (hW : WellsDominates μ ν 𝒢) : WellsDominates μ ν (insert (1 : X → ℝ) 𝒢) := by
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  refine ⟨hW.1, hW.2.1,
    hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_left (one_mem_ginibreCone 𝒢),
    hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_right (one_mem_ginibreCone 𝒢),
    fun n f hf ε ↦ ?_⟩
  classical
  by_cases hex : ∃ i : Fin n, f i = 1 ∧ ε i = false
  · rcases hex with ⟨i₀, hfi₀, hεi₀⟩
    have hzero : (fun p : X × X ↦
        ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) = 0 := by
      ext p; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hfi₀, hεi₀])
    rw [hzero]; simp
  · push Not at hex
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i ≠ 1)
    have hprod : ∀ p : X × X,
        (∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) =
          (2 : ℝ) ^ (Finset.univ \ S).card *
            ∏ i ∈ S, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1) := fun p ↦ by
      rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      congr 1
      have hconst : ∀ i ∈ Finset.univ \ S,
          f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1 = 2 := fun i hi ↦ by
        have hfi : f i = 1 := by
          by_contra hne
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have hεi : ε i = true := by
          cases h : ε i
          · exact False.elim (hex i hfi h)
          · rfl
        simp [hfi, hεi]; norm_num
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    simp_rw [hprod, integral_const_mul]
    refine mul_nonneg (pow_nonneg (by positivity) _) ?_
    let e : Fin S.card ≃ S := S.equivFin.symm
    have hreindex : ∀ p : X × X,
        (∏ i ∈ S, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) =
          ∏ k : Fin S.card, (f (e k) p.2 + (if ε (e k) then (1 : ℝ) else -1) * f (e k) p.1) := by
      intro p
      rw [← Finset.prod_coe_sort S]
      exact (Equiv.prod_comp e fun s : S ↦
        f s p.2 + (if ε s then (1 : ℝ) else -1) * f s p.1).symm
    simp_rw [hreindex]
    refine hW.nonneg_prod_integral S.card (fun k ↦ f (e k)) (fun k ↦ ?_) (fun k ↦ ε (e k))
    rcases Set.mem_insert_iff.mp (hf (e k)) with h1 | hg
    · exact False.elim ((Finset.mem_filter.mp (e k).2).2 h1)
    · exact hg

private lemma wellsDominates_insert_smul {μ ν : Measure X} {𝒢 : Set (X → ℝ)}
    {c : ℝ} (hc : 0 ≤ c) {h : X → ℝ} (hW : WellsDominates μ ν (insert h 𝒢)) :
    WellsDominates μ ν (insert (c • h) 𝒢) := by
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  have hmem : c • h ∈ ginibreCone (insert h 𝒢) :=
    smul_mem_ginibreCone hc (subset_ginibreCone _ (Set.mem_insert h 𝒢))
  refine ⟨hW.1, hW.2.1,
    fun g hg ↦ hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_left hmem g
      (Set.insert_subset_insert (Set.subset_insert h 𝒢) hg),
    fun g hg ↦ hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_right hmem g
      (Set.insert_subset_insert (Set.subset_insert h 𝒢) hg),
    fun n f hf ε ↦ ?_⟩
  classical
  let f' : Fin n → X → ℝ := fun i ↦ if f i = c • h then h else f i
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i = c • h)
  have hf' : ∀ i, f' i ∈ insert h 𝒢 := fun i ↦ by
    dsimp [f']; split_ifs with hfi
    · exact Set.mem_insert h 𝒢
    · exact (Set.mem_insert_iff.mp (hf i)).elim (fun h1 ↦ False.elim (hfi h1))
        (Set.mem_insert_of_mem h)
  have hprod : ∀ p : X × X,
      (∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) =
        c ^ S.card * ∏ i, (f' i p.2 + (if ε i then (1 : ℝ) else -1) * f' i p.1) := by
    intro p
    have hfac : ∀ i : Fin n,
        f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1 =
          (if f i = c • h then c else 1) *
            (f' i p.2 + (if ε i then (1 : ℝ) else -1) * f' i p.1) := by
      intro i
      by_cases hfi : f i = c • h
      · simp only [f', hfi, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; cases ε i <;> simp <;> ring
      · simp [f', hfi]
    simp_rw [hfac, Finset.prod_mul_distrib]
    congr 1
    have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ f i = c • h),
        (if f i = c • h then c else 1) = c := fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ f i = c • h),
        (if f i = c • h then c else 1) = 1 := fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ f i = c • h),
      Finset.prod_congr rfl h1, Finset.prod_const, Finset.prod_congr rfl h2,
      Finset.prod_const_one, mul_one]
  simp_rw [hprod, integral_const_mul]
  exact mul_nonneg (pow_nonneg hc _) (hW.nonneg_prod_integral n f' hf' ε)

private lemma wellsDominates_insert_add {μ ν : Measure X} {𝒢 : Set (X → ℝ)}
    {h₁ h₂ : X → ℝ} (hW : WellsDominates μ ν (insert h₂ (insert h₁ 𝒢))) :
    WellsDominates μ ν (insert (h₁ + h₂) 𝒢) := by
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  set 𝒢' := insert h₂ (insert h₁ 𝒢)
  have h1_mem : h₁ ∈ 𝒢' := Set.mem_insert_of_mem h₂ (Set.mem_insert h₁ 𝒢)
  have h2_mem : h₂ ∈ 𝒢' := Set.mem_insert h₂ _
  have hG_sub : 𝒢 ⊆ 𝒢' := fun _ hg ↦ Set.mem_insert_of_mem h₂ (Set.mem_insert_of_mem h₁ hg)
  have hsum_cone : h₁ + h₂ ∈ ginibreCone 𝒢' :=
    add_mem_ginibreCone (subset_ginibreCone _ h1_mem) (subset_ginibreCone _ h2_mem)
  have haux : ∀ (k n : ℕ) (S : Finset (Fin n)) (f : Fin n → X → ℝ),
      S.card = k → (∀ i ∈ S, f i = h₁ + h₂) → (∀ i ∉ S, f i ∈ 𝒢') →
      ∀ (ε : Fin n → Bool),
      0 ≤ ∫ p : X × X, ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1) ∂(μ.prod ν) := by
    intro k
    induction k with
    | zero =>
      intro n S f hcard _ hnot ε
      exact hW.nonneg_prod_integral n f
        (fun i ↦ hnot i (by simp [Finset.card_eq_zero.mp hcard])) ε
    | succ k ih =>
      intro n S f hcard hS hnot ε
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i₀, hi₀⟩
      let S' : Finset (Fin n) := S.erase i₀
      have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hi₀, hcard]; simp
      have hupd_S : ∀ h, ∀ i ∈ S', Function.update f i₀ h i = h₁ + h₂ := fun h i hi ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hi), hS i (Finset.mem_of_mem_erase hi)]
      have hupd_not : ∀ {h}, h ∈ 𝒢' → ∀ i ∉ S', Function.update f i₀ h i ∈ 𝒢' := fun hh i hi ↦ by
        by_cases h_eq : i = i₀
        · subst h_eq; simp [hh]
        · simp [Function.update_of_ne h_eq, hnot i (fun hm ↦ hi (Finset.mem_erase.mpr ⟨h_eq, hm⟩))]
      have hsplit : ∀ p : X × X,
          (∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) =
            (∏ i, (Function.update f i₀ h₁ i p.2 +
              (if ε i then (1 : ℝ) else -1) * Function.update f i₀ h₁ i p.1)) +
            (∏ i, (Function.update f i₀ h₂ i p.2 +
              (if ε i then (1 : ℝ) else -1) * Function.update f i₀ h₂ i p.1)) := by
        intro p
        have herase : ∀ h, (∏ i ∈ Finset.univ.erase i₀,
            (Function.update f i₀ h i p.2 +
              (if ε i then (1 : ℝ) else -1) * Function.update f i₀ h i p.1)) =
            ∏ i ∈ Finset.univ.erase i₀,
              (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1) := fun h ↦
          Finset.prod_congr rfl fun i hi ↦ by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            herase h₁, herase h₂]
        simp only [Function.update_self, hS i₀ hi₀, Pi.add_apply]; ring
      have hint : ∀ {h}, h ∈ 𝒢' → Integrable (fun p : X × X ↦
          ∏ i, (Function.update f i₀ h i p.2 +
            (if ε i then (1 : ℝ) else -1) * Function.update f i₀ h i p.1)) (μ.prod ν) :=
        fun hh ↦ integrable_wells_prod (hasFiniteMoments_ginibreCone hW.hasFiniteMoments_left)
          (hasFiniteMoments_ginibreCone hW.hasFiniteMoments_right)
          (fun i ↦ if hi : i ∈ S' then hupd_S _ i hi ▸ hsum_cone
            else subset_ginibreCone _ (hupd_not hh i hi)) ε
      simp_rw [hsplit]
      rw [integral_add (hint h1_mem) (hint h2_mem)]
      exact add_nonneg (ih n S' _ hS'_card (hupd_S h₁) (hupd_not h1_mem) ε)
        (ih n S' _ hS'_card (hupd_S h₂) (hupd_not h2_mem) ε)
  refine ⟨hW.1, hW.2.1,
    fun g hg ↦ hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_left hsum_cone g
      (Set.insert_subset_insert hG_sub hg),
    fun g hg ↦ hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_right hsum_cone g
      (Set.insert_subset_insert hG_sub hg),
    fun n f hf ε ↦ ?_⟩
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i = h₁ + h₂)
  refine haux S.card n S f rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun i hi ↦ ?_) ε
  rcases Set.mem_insert_iff.mp (hf i) with hsum | hg
  · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsum⟩))
  · exact hG_sub hg

private lemma wellsDominates_insert_mul {μ ν : Measure X} {𝒢 : Set (X → ℝ)}
    {h₁ h₂ : X → ℝ} (hW : WellsDominates μ ν (insert h₂ (insert h₁ 𝒢))) :
    WellsDominates μ ν (insert (h₁ * h₂) 𝒢) := by
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  set 𝒢' := insert h₂ (insert h₁ 𝒢)
  have h1_mem : h₁ ∈ 𝒢' := Set.mem_insert_of_mem h₂ (Set.mem_insert h₁ 𝒢)
  have h2_mem : h₂ ∈ 𝒢' := Set.mem_insert h₂ _
  have hG_sub : 𝒢 ⊆ 𝒢' := fun _ hg ↦ Set.mem_insert_of_mem h₂ (Set.mem_insert_of_mem h₁ hg)
  have hprod_cone : h₁ * h₂ ∈ ginibreCone 𝒢' :=
    mul_mem_ginibreCone (subset_ginibreCone _ h1_mem) (subset_ginibreCone _ h2_mem)
  have haux : ∀ (k n : ℕ) (S : Finset (Fin n)) (f : Fin n → X → ℝ),
      S.card = k → (∀ i ∈ S, f i = h₁ * h₂) → (∀ i ∉ S, f i ∈ 𝒢') →
      ∀ (ε : Fin n → Bool),
      0 ≤ ∫ p : X × X, ∏ i, (f i p.2 + signVal (ε i) * f i p.1) ∂(μ.prod ν) := by
    intro k
    induction k with
    | zero =>
      intro n S f hcard _ hnot ε
      simpa only [signVal] using hW.nonneg_prod_integral n f
        (fun i ↦ hnot i (by simp [Finset.card_eq_zero.mp hcard])) ε
    | succ k ih =>
      intro n S f hcard hS hnot ε
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i₀, hi₀⟩
      let S' : Finset (Fin n) := S.erase i₀
      let S_new : Finset (Fin (n + 1)) := S'.map Fin.castSuccEmb
      have hS_new_card : S_new.card = k := by
        rw [Finset.card_map, Finset.card_erase_of_mem hi₀, hcard]; simp
      let f_base : Fin (n + 1) → X → ℝ := Fin.snoc (Function.update f i₀ h₁) h₂
      let ε_pos : Fin (n + 1) → Bool := Fin.snoc (Function.update ε i₀ true) (ε i₀)
      let ε_neg : Fin (n + 1) → Bool := Fin.snoc (Function.update ε i₀ false) (!(ε i₀))
      have hf_S : ∀ j ∈ S_new, f_base j = h₁ * h₂ := by
        intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [f_base, Fin.castSuccEmb_apply, Fin.snoc_castSucc,
          Function.update_of_ne (Finset.ne_of_mem_erase hi), hS i (Finset.mem_of_mem_erase hi)]
      have hf_not : ∀ j ∉ S_new, f_base j ∈ 𝒢' := by
        intro j
        refine Fin.lastCases (fun _ ↦ by simp only [f_base, Fin.snoc_last]; exact h2_mem)
          (fun i hj ↦ ?_) j
        by_cases h_eq : i = i₀
        · subst h_eq; simp only [f_base, Fin.snoc_castSucc, Function.update_self]; exact h1_mem
        · have hiS : i ∉ S := fun hm ↦ hj (Finset.mem_map.mpr
            ⟨i, Finset.mem_erase.mpr ⟨h_eq, hm⟩, rfl⟩)
          simp only [f_base, Fin.snoc_castSucc, Function.update_of_ne h_eq]; exact hnot i hiS
      have hsplit : ∀ p : X × X,
          (∏ i, (f i p.2 + signVal (ε i) * f i p.1)) =
            (1 / 2 : ℝ) * (∏ j, (f_base j p.2 + signVal (ε_pos j) * f_base j p.1)) +
            (1 / 2 : ℝ) * (∏ j, (f_base j p.2 + signVal (ε_neg j) * f_base j p.1)) := by
        intro p
        have herase : ∀ (b₁ b₂ : Bool),
            (∏ i ∈ Finset.univ.erase i₀,
              (f_base i.castSucc p.2 +
                signVal ((Fin.snoc (Function.update ε i₀ b₁) b₂ : Fin (n + 1) → Bool) i.castSucc) *
                  f_base i.castSucc p.1)) =
            ∏ i ∈ Finset.univ.erase i₀, (f i p.2 + signVal (ε i) * f i p.1) := fun b₁ b₂ ↦
          Finset.prod_congr rfl fun i hi ↦ by
            have hne := Finset.ne_of_mem_erase hi
            simp only [f_base, Fin.snoc_castSucc, Function.update_of_ne hne]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            herase true (ε i₀), herase false (!(ε i₀))]
        set R := ∏ i ∈ Finset.univ.erase i₀, (f i p.2 + signVal (ε i) * f i p.1)
        have hid := ginibre_prod_identity (h₁ p.2) (h₁ p.1) (h₂ p.2) (h₂ p.1)
          (signVal (ε i₀)) (signVal_cases (ε i₀))
        simp only [f_base, ε_pos, ε_neg, Fin.snoc_castSucc, Fin.snoc_last, Function.update_self,
          hS i₀ hi₀, signVal_true, signVal_false, signVal_not, Pi.mul_apply]
        calc (h₁ p.2 * h₂ p.2 + signVal (ε i₀) * (h₁ p.1 * h₂ p.1)) * R
            = ((1 / 2 : ℝ) * ((h₁ p.2 + h₁ p.1) * (h₂ p.2 + signVal (ε i₀) * h₂ p.1)) +
               (1 / 2 : ℝ) * ((h₁ p.2 - h₁ p.1) * (h₂ p.2 - signVal (ε i₀) * h₂ p.1))) * R := by
              rw [hid]
          _ = (1 / 2 : ℝ) * ((h₁ p.2 + 1 * h₁ p.1) * R * (h₂ p.2 + signVal (ε i₀) * h₂ p.1)) +
              (1 / 2 : ℝ) * ((h₁ p.2 + -1 * h₁ p.1) * R * (h₂ p.2 + -signVal (ε i₀) * h₂ p.1)) := by
              ring
      have hf_all : ∀ j, f_base j ∈ ginibreCone 𝒢' := fun j ↦
        if hj : j ∈ S_new then hf_S j hj ▸ hprod_cone else subset_ginibreCone _ (hf_not j hj)
      have hint_pos : Integrable (fun p : X × X ↦
          ∏ j, (f_base j p.2 + signVal (ε_pos j) * f_base j p.1)) (μ.prod ν) :=
        integrable_wells_prod (hasFiniteMoments_ginibreCone hW.hasFiniteMoments_left)
          (hasFiniteMoments_ginibreCone hW.hasFiniteMoments_right) hf_all ε_pos
      have hint_neg : Integrable (fun p : X × X ↦
          ∏ j, (f_base j p.2 + signVal (ε_neg j) * f_base j p.1)) (μ.prod ν) :=
        integrable_wells_prod (hasFiniteMoments_ginibreCone hW.hasFiniteMoments_left)
          (hasFiniteMoments_ginibreCone hW.hasFiniteMoments_right) hf_all ε_neg
      simp_rw [hsplit]
      rw [integral_add (hint_pos.const_mul _) (hint_neg.const_mul _),
          integral_const_mul, integral_const_mul]
      exact add_nonneg
        (mul_nonneg (by positivity) (ih (n + 1) S_new f_base hS_new_card hf_S hf_not ε_pos))
        (mul_nonneg (by positivity) (ih (n + 1) S_new f_base hS_new_card hf_S hf_not ε_neg))
  refine ⟨hW.1, hW.2.1,
    fun g hg ↦ hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_left hprod_cone g
      (Set.insert_subset_insert hG_sub hg),
    fun g hg ↦ hasFiniteMoments_insert_of_mem_cone hW.hasFiniteMoments_right hprod_cone g
      (Set.insert_subset_insert hG_sub hg),
    fun n f hf ε ↦ ?_⟩
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i = h₁ * h₂)
  simpa only [signVal] using haux S.card n S f rfl
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun i hi ↦ by
      rcases Set.mem_insert_iff.mp (hf i) with hprod | hg
      · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hprod⟩))
      · exact hG_sub hg) ε

/-- Theorem 2.5(a): If `ν` Wells dominates `μ` with respect to `ℱ`, then `ν` Wells dominates `μ`
with respect to the Ginibre cone `ginibreCone ℱ`. -/
theorem wellsDominates_ginibreCone {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (hW : WellsDominates μ ν ℱ) : WellsDominates μ ν (ginibreCone ℱ) := by
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  have h_admissible : ∀ g ∈ ginibreCone ℱ,
      ∀ 𝒢 : Set (X → ℝ), ℱ ⊆ 𝒢 → WellsDominates μ ν 𝒢 → WellsDominates μ ν (insert g 𝒢) := by
    intro g hg
    refine ginibreCone_induction
      (fun f hf 𝒢 hsub h𝒢 ↦ by rwa [Set.insert_eq_of_mem (hsub hf)])
      (fun _ _ h𝒢 ↦ wellsDominates_insert_one h𝒢)
      (fun f₁ _ _ _ ih₁ ih₂ 𝒢 hsub h𝒢 ↦
        wellsDominates_insert_add
          (ih₂ (insert f₁ 𝒢) (hsub.trans (Set.subset_insert _ _)) (ih₁ 𝒢 hsub h𝒢)))
      (fun c hc _ _ ih 𝒢 hsub h𝒢 ↦ wellsDominates_insert_smul hc (ih 𝒢 hsub h𝒢))
      (fun f₁ _ _ _ ih₁ ih₂ 𝒢 hsub h𝒢 ↦
        wellsDominates_insert_mul
          (ih₂ (insert f₁ 𝒢) (hsub.trans (Set.subset_insert _ _)) (ih₁ 𝒢 hsub h𝒢)))
      hg
  refine ⟨hW.1, hW.2.1, hasFiniteMoments_ginibreCone hW.hasFiniteMoments_left,
    hasFiniteMoments_ginibreCone hW.hasFiniteMoments_right, fun n f hf ε ↦ ?_⟩
  classical
  have h_fin : ∀ s : Finset (Fin n), WellsDominates μ ν (ℱ ∪ (s.image f : Set (X → ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hW
    | @insert a s ha ih =>
      have h_eq : ℱ ∪ ((insert a s).image f : Set (X → ℝ)) =
          insert (f a) (ℱ ∪ (s.image f : Set (X → ℝ))) := by
        rw [Finset.image_insert, Finset.coe_insert, Set.union_insert]
      rw [h_eq]
      exact h_admissible (f a) (hf a) _ Set.subset_union_left ih
  exact (h_fin Finset.univ).nonneg_prod_integral n f
    (fun i ↦ Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i)))) ε

/-- Theorem 2.1: If `(μ, ℱ)` is a Ginibre system, then `(μ, ginibreCone ℱ)` is also a Ginibre
system. -/
theorem isGinibreSystem_ginibreCone {μ : Measure X} {ℱ : Set (X → ℝ)}
    (hG : IsGinibreSystem μ ℱ) : IsGinibreSystem μ (ginibreCone ℱ) :=
  isGinibreSystem_iff_wellsDominates_self.mpr
    (wellsDominates_ginibreCone (isGinibreSystem_iff_wellsDominates_self.mp hG))

private lemma integral_fst_prod {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Y → ℝ) : ∫ p : Y × Z, f p.1 ∂(μ.prod ν) = ∫ y, f y ∂μ := by
  simpa using integral_prod_mul f (fun _ : Z ↦ (1 : ℝ)) (μ := μ) (ν := ν)

private lemma integral_snd_prod {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : Z → ℝ) : ∫ p : Y × Z, g p.2 ∂(μ.prod ν) = ∫ z, g z ∂ν := by
  simpa using integral_prod_mul (fun _ : Y ↦ (1 : ℝ)) g (μ := μ) (ν := ν)

/-- Single-function expectation non-negativity in a Ginibre system. -/
theorem integral_nonneg_of_isGinibreSystem {μ : Measure X} {ℱ : Set (X → ℝ)}
    (hG : IsGinibreSystem μ ℱ) {f : X → ℝ} (hf : f ∈ ℱ) :
    0 ≤ ∫ x, f x ∂μ := by
  have := hG.isProbabilityMeasure
  have h2 := hG.nonneg_prod_integral 1 (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ true)
  simp only [Fin.prod_univ_one, ↓reduceIte, one_mul] at h2
  have hf_int := hG.hasFiniteMoments.integrable hf
  have hint1 : Integrable (fun p : X × X ↦ f p.1) (μ.prod μ) := by
    simpa only [mul_one] using hf_int.mul_prod (integrable_const (1 : ℝ) (μ := μ))
  have hint2 : Integrable (fun p : X × X ↦ f p.2) (μ.prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hf_int
  rw [integral_add hint1 hint2, integral_fst_prod, integral_snd_prod] at h2; linarith

/-- Two-point positive correlation in a Ginibre system: `∫ f dμ * ∫ g dμ ≤ ∫ (f * g) dμ`. -/
theorem integral_mul_ge_mul_integral_of_isGinibreSystem {μ : Measure X} {ℱ : Set (X → ℝ)}
    (hG : IsGinibreSystem μ ℱ) {f g : X → ℝ} (hf : f ∈ ℱ) (hg : g ∈ ℱ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have := hG.isProbabilityMeasure
  let F : Fin 2 → X → ℝ := ![f, g]
  have h2 := hG.nonneg_prod_integral 2 F (fun i ↦ by fin_cases i <;> assumption) (fun _ ↦ false)
  simp only [F, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h2
  have hexp : ∀ p : X × X, (f p.1 + -f p.2) * (g p.1 + -g p.2) =
      (f p.1 * g p.1 + f p.2 * g p.2) - (f p.1 * g p.2 + f p.2 * g p.1) := fun _ ↦ by ring
  simp_rw [hexp] at h2
  have hfg_int : Integrable (fun x ↦ f x * g x) μ :=
    (hasFiniteMoments_ginibreCone hG.hasFiniteMoments).integrable
      (mul_mem_ginibreCone (subset_ginibreCone ℱ hf) (subset_ginibreCone ℱ hg))
  have hf_int := hG.hasFiniteMoments.integrable hf
  have hg_int := hG.hasFiniteMoments.integrable hg
  have hi1 : Integrable (fun p : X × X ↦ f p.1 * g p.1) (μ.prod μ) := by
    simpa only [mul_one] using hfg_int.mul_prod (integrable_const (1 : ℝ) (μ := μ))
  have hi2 : Integrable (fun p : X × X ↦ f p.2 * g p.2) (μ.prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hfg_int
  have hi3 : Integrable (fun p : X × X ↦ f p.1 * g p.2) (μ.prod μ) := hf_int.mul_prod hg_int
  have hi4 : Integrable (fun p : X × X ↦ f p.2 * g p.1) (μ.prod μ) := by
    simpa only [mul_comm] using hg_int.mul_prod hf_int
  have hsub_eq := integral_sub (hi1.add hi2) (hi3.add hi4)
  dsimp only [Pi.add_apply] at hsub_eq
  rw [hsub_eq, integral_add hi1 hi2, integral_add hi3 hi4,
    integral_fst_prod μ μ (fun x ↦ f x * g x), integral_snd_prod μ μ (fun x ↦ f x * g x),
    integral_prod_mul f g,
    show (fun a : X × X ↦ f a.2 * g a.1) = fun a ↦ g a.1 * f a.2 by ext a; ring,
    integral_prod_mul g f] at h2
  linarith

/-- Condition `(G1)` for a Ginibre system: every finite product of functions in `ℱ` has
non-negative expectation. -/
theorem ginibre_G1 {μ : Measure X} {ℱ : Set (X → ℝ)} (hG : IsGinibreSystem μ ℱ)
    (n : ℕ) (f : Fin n → X → ℝ) (hf : ∀ i, f i ∈ ℱ) :
    0 ≤ ∫ x, ∏ i, f i x ∂μ := by
  have hcone := isGinibreSystem_ginibreCone hG
  have hprod_mem : (∏ i, f i) ∈ ginibreCone ℱ :=
    prod_mem_ginibreCone Finset.univ fun i _ ↦ subset_ginibreCone ℱ (hf i)
  simpa using integral_nonneg_of_isGinibreSystem hcone hprod_mem

/-- Lifted cylinder family on a dependent product space `∀ i, X i` consisting of functions
`x ↦ f (x i)` for `i : ι` and `f ∈ ℱ i`. -/
def piLiftFamily {ι : Type*} {Y : ι → Type*} (ℱ : ∀ i, Set (Y i → ℝ)) :
    Set ((∀ i, Y i) → ℝ) :=
  {F | ∃ (i : ι) (f : Y i → ℝ), f ∈ ℱ i ∧ F = fun x ↦ f (x i)}

/-- Definitional unfolding of `piLiftFamily`. -/
theorem piLiftFamily_def {ι : Type*} {Y : ι → Type*} (ℱ : ∀ i, Set (Y i → ℝ)) :
    piLiftFamily ℱ = {F | ∃ (i : ι) (f : Y i → ℝ), f ∈ ℱ i ∧ F = fun x ↦ f (x i)} := by
  rfl

private lemma hasFiniteMoments_piLiftFamily {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {μ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ℱ : ∀ i, Set (Y i → ℝ)} (h : ∀ i, HasFiniteMoments (μ i) (ℱ i)) :
    HasFiniteMoments (Measure.pi μ) (piLiftFamily ℱ) := by
  rintro F ⟨i, f, hf, rfl⟩
  have heval := measurePreserving_eval μ i
  refine ⟨(h i f hf).1.comp_measurePreserving heval, fun m ↦ ?_⟩
  have hm : Integrable (fun y ↦ |f y| ^ m) (Measure.map (Function.eval i) (Measure.pi μ)) := by
    rw [heval.map_eq]; exact (h i f hf).2 m
  exact (integrable_map_measure hm.1 (measurable_pi_apply i).aemeasurable).mp hm

private def piProdMeasurableEquiv {ι : Type*} (Y Z : ι → Type*)
    [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (Z i)] :
    ((∀ i, Y i) × (∀ i, Z i)) ≃ᵐ (∀ i, Y i × Z i) where
  toFun p i := (p.1 i, p.2 i)
  invFun q := (fun i ↦ (q i).1, fun i ↦ (q i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private lemma measurePreserving_piProd {ι : Type*} [Fintype ι] {Y Z : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (Z i)]
    (μ : ∀ i, Measure (Y i)) (ν : ∀ i, Measure (Z i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (piProdMeasurableEquiv Y Z)
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i ↦ (μ i).prod (ν i)) := by
  let e := piProdMeasurableEquiv Y Z
  refine ⟨e.measurable, ?_⟩
  refine (Measure.pi_eq_generateFrom
    (C := fun i ↦ Set.image2 (fun s t ↦ s ×ˢ t)
      {s : Set (Y i) | MeasurableSet s} {t : Set (Z i) | MeasurableSet t})
    (fun _ ↦ generateFrom_prod)
    (fun _ ↦ isPiSystem_prod)
    (fun _ ↦ ⟨fun _ ↦ Set.univ ×ˢ Set.univ,
      fun _ ↦ ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, rfl⟩,
      fun _ ↦ by simp, (Set.iUnion_const _).trans Set.univ_prod_univ⟩)
    (fun r hr ↦ ?_)).symm
  choose a ha b hb hab using fun i ↦ hr i
  have hpre : e ⁻¹' (Set.univ.pi r) = (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    exact ⟨fun h ↦ ⟨fun i ↦ by have hi := h i; rw [← hab i] at hi; exact hi.1,
        fun i ↦ by have hi := h i; rw [← hab i] at hi; exact hi.2⟩,
      fun ⟨hx, hy⟩ i ↦ by rw [← hab i]; exact ⟨hx i, hy i⟩⟩
  have hmeas_r : MeasurableSet (Set.univ.pi r) :=
    MeasurableSet.univ_pi fun i ↦ hab i ▸ (ha i).prod (hb i)
  rw [Measure.map_apply e.measurable hmeas_r, hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hab i, Measure.prod_prod]

private lemma cast_mem_family {ι : Type*} {Y : ι → Type*} (ℱ : ∀ i, Set (Y i → ℝ))
    {i j : ι} (h : i = j) {f : Y i → ℝ} (hf : f ∈ ℱ i) :
    (fun y : Y j ↦ f (h ▸ y)) ∈ ℱ j := by
  subst h; exact hf

/-- Theorem 2.5(b): Wells domination is preserved under finite products of probability spaces. -/
theorem wellsDominates_pi {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {μ ν : ∀ i, Measure (Y i)}
    {ℱ : ∀ i, Set (Y i → ℝ)} (hW : ∀ i, WellsDominates (μ i) (ν i) (ℱ i)) :
    WellsDominates (Measure.pi μ) (Measure.pi ν) (piLiftFamily ℱ) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hW i).isProbabilityMeasure_left
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ (hW i).isProbabilityMeasure_right
  refine ⟨inferInstance, inferInstance,
    hasFiniteMoments_piLiftFamily fun i ↦ (hW i).hasFiniteMoments_left,
    hasFiniteMoments_piLiftFamily fun i ↦ (hW i).hasFiniteMoments_right,
    fun n F hF ε ↦ ?_⟩
  classical
  choose idx f hf hFeq using fun k : Fin n ↦ hF k
  have hmp := measurePreserving_piProd μ ν
  let G : (j : ι) → Y j × Y j → ℝ := fun j r ↦
    ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ idx k = j),
      if hkj : idx k = j then
        f k (hkj ▸ r.2) + (if ε k then (1 : ℝ) else -1) * f k (hkj ▸ r.1)
      else 1
  have hcomp : ∀ p : (∀ i, Y i) × (∀ i, Y i),
      (∏ k : Fin n, (F k p.2 + (if ε k then (1 : ℝ) else -1) * F k p.1)) =
        ∏ j : ι, G j (piProdMeasurableEquiv Y Y p j) := by
    intro p
    rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : idx k = j := (Finset.mem_filter.mp hk).2
    dsimp [G, piProdMeasurableEquiv]
    simp only [hkj, ↓reduceDIte, hFeq k]
    subst hkj; rfl
  simp_rw [hcomp]
  rw [hmp.integral_comp' (fun q : ∀ j, Y j × Y j ↦ ∏ j : ι, G j (q j)),
    MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  let S_j := Finset.univ.filter (fun k : Fin n ↦ idx k = j)
  let e : Fin S_j.card ≃ S_j := S_j.equivFin.symm
  let g_j : Fin S_j.card → Y j → ℝ := fun m y ↦
    if hkj : idx (e m).1 = j then f (e m).1 (hkj ▸ y) else 0
  have hg_mem : ∀ m : Fin S_j.card, g_j m ∈ ℱ j := fun m ↦ by
    have hkj : idx (e m).1 = j := (Finset.mem_filter.mp (e m).2).2
    dsimp [g_j]; simp only [hkj, ↓reduceDIte]
    exact cast_mem_family ℱ hkj (hf (e m).1)
  have hGj_eq : ∀ r : Y j × Y j,
      G j r = ∏ m : Fin S_j.card,
        (g_j m r.2 + (if ε (e m).1 then (1 : ℝ) else -1) * g_j m r.1) := fun r ↦ by
    dsimp [G, g_j]
    rw [← Finset.prod_coe_sort S_j, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hkj : idx (e m).1 = j := (Finset.mem_filter.mp (e m).2).2
    simp only [hkj, ↓reduceDIte]
  simp_rw [hGj_eq]
  exact (hW j).nonneg_prod_integral S_j.card g_j hg_mem (fun m ↦ ε (e m).1)

/-- Theorem 2.2: A finite product of Ginibre systems is a Ginibre system with respect to the
lifted cylinder family `piLiftFamily`. -/
theorem isGinibreSystem_pi {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {μ : ∀ i, Measure (Y i)}
    {ℱ : ∀ i, Set (Y i → ℝ)} (hG : ∀ i, IsGinibreSystem (μ i) (ℱ i)) :
    IsGinibreSystem (Measure.pi μ) (piLiftFamily ℱ) :=
  isGinibreSystem_iff_wellsDominates_self.mpr
    (wellsDominates_pi fun i ↦ isGinibreSystem_iff_wellsDominates_self.mp (hG i))

end ConeAndProduct

/-! ### Gibbs measures and interaction preservation (Theorems 2.3, 2.5(c)) -/

section GibbsMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The Gibbs measure associated to a reference measure `μ` and negative Hamiltonian `negH = -H`,
defined by `dμ_H = (∫ x, exp (negH x) ∂μ)⁻¹ • exp (negH) dμ`. -/
def gibbsMeasure (μ : Measure X) (negH : X → ℝ) : Measure X :=
  ENNReal.ofReal (∫ x, Real.exp (negH x) ∂μ)⁻¹ •
    μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (negH x)))

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def (μ : Measure X) (negH : X → ℝ) :
    gibbsMeasure μ negH =
      ENNReal.ofReal (∫ x, Real.exp (negH x) ∂μ)⁻¹ •
        μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (negH x))) := by
  rfl

private lemma integrable_exp_of_ae_le {μ : Measure X} [IsProbabilityMeasure μ]
    {negH : X → ℝ} (hmeas : AEStronglyMeasurable negH μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, negH x ≤ M) :
    Integrable (fun x ↦ Real.exp (negH x)) μ := by
  refine (integrable_const (Real.exp M)).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable hmeas) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr hx

private lemma integral_exp_pos_of_ae_le {μ : Measure X} [IsProbabilityMeasure μ]
    {negH : X → ℝ} (hmeas : AEStronglyMeasurable negH μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, negH x ≤ M) :
    0 < ∫ x, Real.exp (negH x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) (integrable_exp_of_ae_le hmeas hM)]
  have hsupp : Function.support (fun x ↦ Real.exp (negH x)) = Set.univ := by
    ext x; simp [ne_of_gt (Real.exp_pos _)]
  rw [hsupp]; simp

private lemma isProbabilityMeasure_gibbsMeasure_ae {μ : Measure X} [IsProbabilityMeasure μ]
    {negH : X → ℝ} (hmeas : AEStronglyMeasurable negH μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, negH x ≤ M) :
    IsProbabilityMeasure (gibbsMeasure μ negH) := by
  have hint := integrable_exp_of_ae_le hmeas hM
  have hpos := integral_exp_pos_of_ae_le hmeas hM
  refine ⟨?_⟩
  rw [gibbsMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos)),
    inv_mul_cancel₀ (ne_of_gt hpos), ENNReal.ofReal_one]

/-- If `negH` is measurable and bounded above with respect to a probability measure `μ`, then
`gibbsMeasure μ negH` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {μ : Measure X} [IsProbabilityMeasure μ]
    {negH : X → ℝ} (hmeas : AEStronglyMeasurable negH μ)
    {M : ℝ} (hM : ∀ x, negH x ≤ M) :
    IsProbabilityMeasure (gibbsMeasure μ negH) :=
  isProbabilityMeasure_gibbsMeasure_ae hmeas (Filter.Eventually.of_forall hM)

/-- Expectation formula for a Gibbs measure when `negH` is a.e. bounded above. -/
theorem integral_gibbsMeasure_ae {μ : Measure X} [IsProbabilityMeasure μ]
    {negH : X → ℝ} (hmeas : AEStronglyMeasurable negH μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, negH x ≤ M) (g : X → ℝ) :
    ∫ x, g x ∂(gibbsMeasure μ negH) =
      (∫ x, Real.exp (negH x) ∂μ)⁻¹ * ∫ x, Real.exp (negH x) * g x ∂μ := by
  have hpos := integral_exp_pos_of_ae_le hmeas hM
  have hw_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (negH x))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.continuous_exp.comp_aestronglyMeasurable hmeas).aemeasurable
  rw [gibbsMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul₀ hw_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hpos)), smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

private lemma hasFiniteMoments_gibbsMeasure_ae {μ : Measure X}
    {ℱ : Set (X → ℝ)} (hmom : HasFiniteMoments μ ℱ)
    {negH : X → ℝ} (hmeas : AEStronglyMeasurable negH μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, negH x ≤ M) :
    HasFiniteMoments (gibbsMeasure μ negH) ℱ := by
  have hac : gibbsMeasure μ negH ≪ μ := (withDensity_absolutelyContinuous _ _).smul_left _
  have hw_meas : AEMeasurable (fun x ↦ (ENNReal.ofReal (Real.exp (negH x))).toNNReal) μ :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.continuous_exp.comp_aestronglyMeasurable hmeas).aemeasurable).ennreal_toNNReal
  intro f hf
  refine ⟨(hmom f hf).1.mono_ac hac, fun m ↦ ?_⟩
  rw [gibbsMeasure_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  have hwd : μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (negH x))) =
      μ.withDensity (fun x ↦ ↑(ENNReal.ofReal (Real.exp (negH x))).toNNReal) :=
    withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦
      (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
  rw [hwd, integrable_withDensity_iff_integrable_smul₀ hw_meas]
  refine ((hmom f hf).2 m |>.const_mul (Real.exp M)).mono'
    ((hw_meas.coe_nnreal_real.aestronglyMeasurable).smul ((hmom f hf).1.norm.pow m)) ?_
  filter_upwards [hM] with x hx
  have hcoe : ((ENNReal.ofReal (Real.exp (negH x))).toNNReal : ℝ) = Real.exp (negH x) := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simp only [NNReal.smul_def, smul_eq_mul, hcoe, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
    abs_of_pos (Real.exp_pos _), mul_comm (Real.exp M), mul_comm (Real.exp (negH x))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (pow_nonneg (abs_nonneg _) m)

/-- Almost-everywhere bounded version of Theorem 2.5(c): Wells domination is preserved under
Gibbs tilts with `negH ∈ ginibreCone ℱ` when `|negH|` is bounded almost everywhere. -/
theorem wellsDominates_gibbsMeasure_ae {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (hW : WellsDominates μ ν ℱ) {negH : X → ℝ} (hH : negH ∈ ginibreCone ℱ)
    {M : ℝ} (hMμ : ∀ᵐ x ∂μ, |negH x| ≤ M) (hMν : ∀ᵐ y ∂ν, |negH y| ≤ M) :
    WellsDominates (gibbsMeasure μ negH) (gibbsMeasure ν negH) ℱ := by
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  have hHμ := hasFiniteMoments_ginibreCone hW.hasFiniteMoments_left negH hH
  have hHν := hasFiniteMoments_ginibreCone hW.hasFiniteMoments_right negH hH
  have hMμ_le : ∀ᵐ x ∂μ, negH x ≤ M := hMμ.mono fun _ hx ↦ le_trans (le_abs_self _) hx
  have hMν_le : ∀ᵐ y ∂ν, negH y ≤ M := hMν.mono fun _ hy ↦ le_trans (le_abs_self _) hy
  have := isProbabilityMeasure_gibbsMeasure_ae hHμ.1 hMμ_le
  have := isProbabilityMeasure_gibbsMeasure_ae hHν.1 hMν_le
  have hmomL := hasFiniteMoments_gibbsMeasure_ae hW.hasFiniteMoments_left hHμ.1 hMμ_le
  have hmomR := hasFiniteMoments_gibbsMeasure_ae hW.hasFiniteMoments_right hHν.1 hMν_le
  have hW_cone := wellsDominates_ginibreCone hW
  refine ⟨inferInstance, inferInstance, hmomL, hmomR, fun n f hf ε ↦ ?_⟩
  let G : X × X → ℝ := fun p ↦ ∏ i, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)
  have hG_prod := hasProdMoments_wells_prod hW.hasFiniteMoments_left hW.hasFiniteMoments_right hf ε
  have hG_int := integrable_wells_prod hW.hasFiniteMoments_left hW.hasFiniteMoments_right hf ε
  have hMμ_prod : ∀ᵐ p : X × X ∂(μ.prod ν), |negH p.1| ≤ M :=
    Measure.quasiMeasurePreserving_fst.ae hMμ
  have hMν_prod : ∀ᵐ p : X × X ∂(μ.prod ν), |negH p.2| ≤ M :=
    Measure.quasiMeasurePreserving_snd.ae hMν
  have hGE_int : Integrable (fun p : X × X ↦ G p * Real.exp (negH p.1 + negH p.2)) (μ.prod ν) := by
    refine (hG_int.norm.const_mul (Real.exp (2 * M))).mono'
      (hG_prod.1.mul (Real.continuous_exp.comp_aestronglyMeasurable
        (hHμ.1.comp_fst.add hHν.1.comp_snd))) ?_
    filter_upwards [hMμ_prod, hMν_prod] with p hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (2 * M))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [le_abs_self (negH p.1), le_abs_self (negH p.2)])) (abs_nonneg _)
  have h_rewrite :
      ∫ p : X × X, G p ∂((gibbsMeasure μ negH).prod (gibbsMeasure ν negH)) =
        (∫ x, Real.exp (negH x) ∂μ)⁻¹ * (∫ y, Real.exp (negH y) ∂ν)⁻¹ *
          ∫ p : X × X, G p * Real.exp (negH p.1 + negH p.2) ∂(μ.prod ν) := by
    rw [integral_prod G (integrable_wells_prod hmomL hmomR hf ε)]
    simp_rw [integral_gibbsMeasure_ae hHν.1 hMν_le (fun y ↦ G (_, y))]
    rw [integral_gibbsMeasure_ae hHμ.1 hMμ_le]
    have hpull : ∀ x : X,
        Real.exp (negH x) * ((∫ y, Real.exp (negH y) ∂ν)⁻¹ * ∫ y, Real.exp (negH y) * G (x, y) ∂ν) =
        (∫ y, Real.exp (negH y) ∂ν)⁻¹ * ∫ y, G (x, y) * Real.exp (negH x + negH y) ∂ν := by
      intro x
      rw [← mul_assoc, mul_comm (Real.exp (negH x)), mul_assoc, ← integral_const_mul]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [Real.exp_add]; ring
    simp_rw [hpull, integral_const_mul]
    rw [integral_prod _ hGE_int, ← mul_assoc]
  rw [h_rewrite]
  refine mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt (integral_exp_pos_of_ae_le hHμ.1 hMμ_le)))
    (inv_nonneg.mpr (le_of_lt (integral_exp_pos_of_ae_le hHν.1 hMν_le)))) ?_
  let F : ℕ → X × X → ℝ := fun k p ↦ G p * ((negH p.1 + negH p.2) ^ k / (k.factorial : ℝ))
  let bound : ℕ → X × X → ℝ := fun k p ↦ |G p| * ((2 * |M|) ^ k / (k.factorial : ℝ))
  have hae_bound : ∀ᵐ p ∂(μ.prod ν), |negH p.1 + negH p.2| ≤ 2 * |M| := by
    filter_upwards [hMμ_prod, hMν_prod] with p hx hy
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hx
    calc |negH p.1 + negH p.2| ≤ |negH p.1| + |negH p.2| := abs_add_le _ _
      _ ≤ M + M := add_le_add hx hy
      _ = 2 * |M| := by rw [abs_of_nonneg hM0]; ring
  have hsum_int := hasSum_integral_of_dominated_convergence (F := F) bound
    (fun k ↦ hG_prod.1.mul (((hHμ.1.comp_fst.add hHν.1.comp_snd).pow k).mul_const _))
    (fun k ↦ by
      filter_upwards [hae_bound] with p hp
      simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hp k) (Nat.cast_nonneg _))
        (abs_nonneg _))
    (Filter.Eventually.of_forall fun _ ↦ (Real.summable_pow_div_factorial (2 * |M|)).mul_left _)
    (by
      have htsum_eq : (fun p ↦ ∑' k, bound k p) = fun p ↦ |G p| * Real.exp (2 * |M|) := by
        ext p; dsimp [bound]; rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [htsum_eq]; exact hG_int.norm.mul_const _)
    (Filter.Eventually.of_forall fun p ↦ by
      have hs : HasSum (fun k : ℕ ↦ (negH p.1 + negH p.2) ^ k / (k.factorial : ℝ))
          (Real.exp (negH p.1 + negH p.2)) := by
        rw [Real.exp_eq_exp_ℝ, ← NormedSpace.expSeries_apply_eq_div' (𝕂 := ℝ)]
        exact NormedSpace.expSeries_hasSum_exp _
      exact hs.mul_left (G p))
  rw [← hsum_int.tsum_eq]
  refine tsum_nonneg fun k ↦ ?_
  have hterm_eq : (fun p : X × X ↦ F k p) = fun p ↦
      (k.factorial : ℝ)⁻¹ * (G p * (negH p.2 + signVal true * negH p.1) ^ k) := by
    ext p; dsimp [F]
    rw [div_eq_inv_mul, add_comm (negH p.1) (negH p.2), signVal_true, one_mul]; ring
  rw [hterm_eq, integral_const_mul]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  let f' : Fin (n + k) → X → ℝ := Fin.append f (fun _ ↦ negH)
  let ε' : Fin (n + k) → Bool := Fin.append ε (fun _ ↦ true)
  have hf' : ∀ idx, f' idx ∈ ginibreCone ℱ := fun idx ↦
    Fin.addCases (fun i ↦ by dsimp [f']; rw [Fin.append_left]; exact subset_ginibreCone ℱ (hf i))
      (fun _ ↦ by dsimp [f']; rw [Fin.append_right]; exact hH) idx
  have hprod_append : ∀ p : X × X,
      G p * (negH p.2 + signVal true * negH p.1) ^ k =
        ∏ idx : Fin (n + k), (f' idx p.2 + signVal (ε' idx) * f' idx p.1) := fun p ↦ by
    rw [Fin.prod_univ_add]
    congr 1
    · exact (Finset.prod_congr rfl fun i _ ↦ by
        dsimp [f', ε', G, signVal]; rw [Fin.append_left, Fin.append_left]).symm
    · have hfac : ∀ j : Fin k, f' (Fin.natAdd n j) p.2 +
          signVal (ε' (Fin.natAdd n j)) * f' (Fin.natAdd n j) p.1 =
          negH p.2 + signVal true * negH p.1 := fun j ↦ by
        dsimp [f', ε']; rw [Fin.append_right, Fin.append_right]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod_append]
  simpa only [signVal] using hW_cone.nonneg_prod_integral (n + k) f' hf' ε'

/-- Theorem 2.5(c): Wells domination is preserved under Gibbs tilts with negative Hamiltonian
`negH ∈ ginibreCone ℱ` bounded on `X`. -/
theorem wellsDominates_gibbsMeasure {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (hW : WellsDominates μ ν ℱ) {negH : X → ℝ} (hH : negH ∈ ginibreCone ℱ)
    {M : ℝ} (hM : ∀ x, |negH x| ≤ M) :
    WellsDominates (gibbsMeasure μ negH) (gibbsMeasure ν negH) ℱ :=
  wellsDominates_gibbsMeasure_ae hW hH
    (Filter.Eventually.of_forall hM) (Filter.Eventually.of_forall hM)

/-- Theorem 2.3: If `(μ, ℱ)` is a Ginibre system and `negH ∈ ginibreCone ℱ` is bounded, then
`(gibbsMeasure μ negH, ℱ)` is a Ginibre system. -/
theorem isGinibreSystem_gibbsMeasure {μ : Measure X} {ℱ : Set (X → ℝ)}
    (hG : IsGinibreSystem μ ℱ) {negH : X → ℝ} (hH : negH ∈ ginibreCone ℱ)
    {M : ℝ} (hM : ∀ x, |negH x| ≤ M) :
    IsGinibreSystem (gibbsMeasure μ negH) ℱ :=
  isGinibreSystem_iff_wellsDominates_self.mpr
    (wellsDominates_gibbsMeasure (isGinibreSystem_iff_wellsDominates_self.mp hG) hH hM)

end GibbsMeasure

/-! ### Even measures on `ℝ` and Wells domination characterizations (Theorem 2.4) -/

section EvenMeasures

/-- A measure `μ` on `ℝ` is even if it is invariant under negation `x ↦ -x`. -/
def IsEvenMeasure (μ : Measure ℝ) : Prop := Measure.map Neg.neg μ = μ

/-- Definitional unfolding of `IsEvenMeasure`. -/
theorem isEvenMeasure_def {μ : Measure ℝ} : IsEvenMeasure μ ↔ Measure.map Neg.neg μ = μ := by
  rfl

/-- Negating the integration variable leaves integrals against an even measure unchanged. -/
theorem IsEvenMeasure.integral_neg {μ : Measure ℝ} (hμ : IsEvenMeasure μ) (f : ℝ → ℝ) :
    ∫ x, f (-x) ∂μ = ∫ x, f x ∂μ :=
  (⟨measurable_neg, hμ⟩ : MeasurePreserving (Neg.neg : ℝ → ℝ) μ μ).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding f

/-- Wells domination between real probability measures with respect to the coordinate identity
`{id}`. -/
def WellsDominatesReal (μ ν : Measure ℝ) : Prop := WellsDominates μ ν {id}

/-- Definitional unfolding of `WellsDominatesReal`. -/
theorem wellsDominatesReal_def {μ ν : Measure ℝ} :
    WellsDominatesReal μ ν ↔ WellsDominates μ ν {id} := by
  rfl

/-- Characterization of `WellsDominatesReal μ ν` via non-negativity of all bivariate moments
`∫ (y + x)^n (y - x)^m dμ(x) dν(y)`. -/
theorem wellsDominatesReal_iff_integral_pow_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoments μ {id}) (hν : HasFiniteMoments ν {id}) :
    WellsDominatesReal μ ν ↔
      ∀ n m : ℕ, 0 ≤ ∫ p : ℝ × ℝ, (p.2 + p.1) ^ n * (p.2 - p.1) ^ m ∂(μ.prod ν) := by
  constructor
  · intro hW n m
    let f : Fin (n + m) → ℝ → ℝ := fun _ ↦ id
    let ε : Fin (n + m) → Bool := fun i ↦ decide ((i : ℕ) < n)
    have h0 := hW.nonneg_prod_integral (n + m) f (fun _ ↦ Set.mem_singleton id) ε
    have hprod : ∀ p : ℝ × ℝ,
        (∏ i : Fin (n + m), (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) =
          (p.2 + p.1) ^ n * (p.2 - p.1) ^ m := fun p ↦ by
      rw [Fin.prod_univ_add]
      congr 1
      · have hfac : ∀ i : Fin n, f (Fin.castAdd m i) p.2 +
            (if ε (Fin.castAdd m i) then (1 : ℝ) else -1) * f (Fin.castAdd m i) p.1 =
            p.2 + p.1 := fun i ↦ by simp [f, ε, i.2]
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · have hfac : ∀ j : Fin m, f (Fin.natAdd n j) p.2 +
            (if ε (Fin.natAdd n j) then (1 : ℝ) else -1) * f (Fin.natAdd n j) p.1 =
            p.2 - p.1 := fun j ↦ by simp [f, ε, sub_eq_add_neg]
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hprod] at h0; exact h0
  · intro hall
    refine ⟨inferInstance, inferInstance, hμ, hν, fun k f hf ε ↦ ?_⟩
    classical
    let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ ε i = true)
    have hprod : ∀ p : ℝ × ℝ,
        (∏ i : Fin k, (f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1)) =
          (p.2 + p.1) ^ S.card * (p.2 - p.1) ^ (Finset.univ \ S).card := fun p ↦ by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · have h1 : ∀ i ∈ S, f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1 = p.2 + p.1 :=
          fun i hi ↦ by simp [Set.mem_singleton_iff.mp (hf i), (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      · have h2 : ∀ i ∈ Finset.univ \ S,
            f i p.2 + (if ε i then (1 : ℝ) else -1) * f i p.1 = p.2 - p.1 := fun i hi ↦ by
          have hεi : ε i = false := by
            cases h : ε i
            · rfl
            · exact False.elim ((Finset.mem_sdiff.mp hi).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          simp [Set.mem_singleton_iff.mp (hf i), hεi, sub_eq_add_neg]
        rw [Finset.prod_congr rfl h2, Finset.prod_const]
    simp_rw [hprod]; exact hall S.card (Finset.univ \ S).card

private lemma integral_bivariate_neg_both {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsEvenMeasure μ) (hν : IsEvenMeasure ν) (n m : ℕ) :
    ∫ p : ℝ × ℝ, (p.2 + p.1) ^ n * (p.2 - p.1) ^ m ∂(μ.prod ν) =
      (-1 : ℝ) ^ (n + m) * ∫ p : ℝ × ℝ, (p.2 + p.1) ^ n * (p.2 - p.1) ^ m ∂(μ.prod ν) := by
  have hmp : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
      (μ.prod ν) (μ.prod ν) :=
    (⟨measurable_neg, hμ⟩ : MeasurePreserving Neg.neg μ μ).prod ⟨measurable_neg, hν⟩
  have hpt : ∀ p : ℝ × ℝ,
      ((-p.2 + -p.1) ^ n * (-p.2 - -p.1) ^ m) =
        (-1 : ℝ) ^ (n + m) * ((p.2 + p.1) ^ n * (p.2 - p.1) ^ m) := fun p ↦ by
    have h1 : -p.2 + -p.1 = (-1 : ℝ) * (p.2 + p.1) := by ring
    have h2 : -p.2 - -p.1 = (-1 : ℝ) * (p.2 - p.1) := by ring
    rw [h1, h2, mul_pow, mul_pow, pow_add]; ring
  conv_lhs =>
    rw [← hmp.integral_comp ((Homeomorph.neg ℝ).prodCongr (Homeomorph.neg ℝ)).measurableEmbedding
      (fun p : ℝ × ℝ ↦ (p.2 + p.1) ^ n * (p.2 - p.1) ^ m)]
    simp only [Prod.map]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]

private lemma integral_bivariate_neg_snd {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : IsEvenMeasure ν) (n m : ℕ) :
    ∫ p : ℝ × ℝ, (p.2 + p.1) ^ n * (p.2 - p.1) ^ m ∂(μ.prod ν) =
      (-1 : ℝ) ^ (n + m) * ∫ p : ℝ × ℝ, (p.2 + p.1) ^ m * (p.2 - p.1) ^ n ∂(μ.prod ν) := by
  have hmp : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
      (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod ⟨measurable_neg, hν⟩
  have hpt : ∀ p : ℝ × ℝ,
      (-p.2 + p.1) ^ n * (-p.2 - p.1) ^ m =
        (-1 : ℝ) ^ (n + m) * ((p.2 + p.1) ^ m * (p.2 - p.1) ^ n) := fun p ↦ by
    have h1 : -p.2 + p.1 = (-1 : ℝ) * (p.2 - p.1) := by ring
    have h2 : -p.2 - p.1 = (-1 : ℝ) * (p.2 + p.1) := by ring
    rw [h1, h2, mul_pow, mul_pow, pow_add]; ring
  conv_lhs =>
    rw [← hmp.integral_comp ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).measurableEmbedding
      (fun p : ℝ × ℝ ↦ (p.2 + p.1) ^ n * (p.2 - p.1) ^ m)]
    simp only [Prod.map, id_eq]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]

private lemma integral_bivariate_even_even (ρ : Measure (ℝ × ℝ)) (a b : ℕ) :
    0 ≤ ∫ p : ℝ × ℝ, (p.2 + p.1) ^ (a + a) * (p.2 - p.1) ^ (b + b) ∂ρ := by
  refine integral_nonneg fun p ↦ ?_
  have hsq : (p.2 + p.1) ^ (a + a) * (p.2 - p.1) ^ (b + b) =
      ((p.2 + p.1) ^ a * (p.2 - p.1) ^ b) ^ 2 := by
    rw [← two_mul, ← two_mul, pow_mul', pow_mul', mul_pow]
  rw [hsq]; exact sq_nonneg _

/-- Theorem 2.4: An even probability measure `μ` on `ℝ` with all moments finite forms a Ginibre
system with respect to `{id}`. -/
theorem isGinibreSystem_of_even {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_even : IsEvenMeasure μ) (h_mom : ∀ m : ℕ, Integrable (fun x : ℝ ↦ |x| ^ m) μ) :
    IsGinibreSystem μ {id} := by
  have hmom : HasFiniteMoments μ {id} := fun f hf ↦ by
    rw [Set.mem_singleton_iff.mp hf]; exact ⟨aestronglyMeasurable_id, h_mom⟩
  rw [isGinibreSystem_iff_wellsDominates_self, ← wellsDominatesReal_def,
    wellsDominatesReal_iff_integral_pow_nonneg hmom hmom]
  intro n m
  by_cases hm : Odd m
  · have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (μ.prod μ) (μ.prod μ) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    have hcomp := hswap.integral_comp (Homeomorph.prodComm ℝ ℝ).measurableEmbedding
      (fun p : ℝ × ℝ ↦ (p.2 + p.1) ^ n * (p.2 - p.1) ^ m)
    have hpt : ∀ p : ℝ × ℝ,
        (p.1 + p.2) ^ n * (p.1 - p.2) ^ m =
          (-1 : ℝ) ^ m * ((p.2 + p.1) ^ n * (p.2 - p.1) ^ m) := fun p ↦ by
      have h1 : p.1 + p.2 = p.2 + p.1 := add_comm _ _
      have h2 : p.1 - p.2 = (-1 : ℝ) * (p.2 - p.1) := by ring
      rw [h1, h2, mul_pow]; ring
    simp only [Prod.swap] at hcomp
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      hm.neg_one_pow, neg_one_mul] at hcomp
    linarith
  · rw [Nat.not_odd_iff_even] at hm
    by_cases hn : Odd n
    · have hneg := integral_bivariate_neg_both h_even h_even n m
      rw [(hn.add_even hm).neg_one_pow, neg_one_mul] at hneg; linarith
    · rcases Nat.not_odd_iff_even.mp hn with ⟨a, rfl⟩
      rcases hm with ⟨b, rfl⟩
      exact integral_bivariate_even_even (μ.prod μ) a b

/-- For two even probability measures `μ, ν` on `ℝ` with finite moments, `WellsDominatesReal μ ν`
is equivalent to non-negativity of `∫ (y + x)^n (y - x)^m dμ(x) dν(y)` for all odd `n ≤ m`. -/
theorem wellsDominatesReal_even_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_even : IsEvenMeasure μ) (hν_even : IsEvenMeasure ν)
    (hμ : HasFiniteMoments μ {id}) (hν : HasFiniteMoments ν {id}) :
    WellsDominatesReal μ ν ↔
      ∀ n m : ℕ, Odd n → Odd m → n ≤ m →
        0 ≤ ∫ p : ℝ × ℝ, (p.2 + p.1) ^ n * (p.2 - p.1) ^ m ∂(μ.prod ν) := by
  rw [wellsDominatesReal_iff_integral_pow_nonneg hμ hν]
  refine ⟨fun hall n m _ _ _ ↦ hall n m, fun hodd n m ↦ ?_⟩
  by_cases hnm : Odd (n + m)
  · have hneg := integral_bivariate_neg_both hμ_even hν_even n m
    rw [hnm.neg_one_pow, neg_one_mul] at hneg; linarith
  · rw [Nat.not_odd_iff_even] at hnm
    by_cases hn : Even n
    · rcases hn with ⟨a, rfl⟩
      rcases (Nat.even_add.mp hnm).mp ⟨a, rfl⟩ with ⟨b, rfl⟩
      exact integral_bivariate_even_even (μ.prod ν) a b
    · rw [Nat.not_even_iff_odd] at hn
      have hm : Odd m := by
        by_contra hnotm
        exact Nat.not_even_iff_odd.mpr (hn.add_even (Nat.not_odd_iff_even.mp hnotm)) hnm
      rcases le_total n m with hle | hle
      · exact hodd n m hn hm hle
      · rw [integral_bivariate_neg_snd hν_even n m, hnm.neg_one_pow, one_mul]
        exact hodd m n hm hn hle

end EvenMeasures

/-! ### Expectation monotonicity and Ising domination (Theorem 2.5(d), Corollary 2.6) -/

section IsingDomination

variable {X : Type*} [MeasurableSpace X]

/-- Theorem 2.5(d): If `ν` Wells dominates `μ` with respect to `ℱ`, then `∫ f dμ ≤ ∫ f dν` for
every `f ∈ ℱ`. -/
theorem integral_le_of_wellsDominates {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (hW : WellsDominates μ ν ℱ) {f : X → ℝ} (hf : f ∈ ℱ) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  have h0 := hW.nonneg_prod_integral 1 (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ false)
  simp only [Fin.prod_univ_one, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
    ← sub_eq_add_neg] at h0
  have hi2 : Integrable (fun p : X × X ↦ f p.2) (μ.prod ν) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) (μ := μ)).mul_prod (hW.hasFiniteMoments_right.integrable hf)
  have hi1 : Integrable (fun p : X × X ↦ f p.1) (μ.prod ν) := by
    simpa only [mul_one] using
      (hW.hasFiniteMoments_left.integrable hf).mul_prod (integrable_const (1 : ℝ) (μ := ν))
  rw [integral_sub hi2 hi1, integral_snd_prod, integral_fst_prod] at h0; linarith

/-- Expectation monotonicity extends from `ℱ` to the entire Ginibre cone `ginibreCone ℱ`. -/
theorem integral_le_of_wellsDominates_cone {μ ν : Measure X} {ℱ : Set (X → ℝ)}
    (hW : WellsDominates μ ν ℱ) {f : X → ℝ} (hf : f ∈ ginibreCone ℱ) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν :=
  integral_le_of_wellsDominates (wellsDominates_ginibreCone hW) hf

end IsingDomination

end Papers.arxiv_2201_10128
