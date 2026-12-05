module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2205_00708.Defs

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.Map

/-!
# Exchangeable Pair of Random Permutations and Order-One Identities

Formalizes the canonical transposition exchangeable pair `(\pi_1, \pi_2)` on the finite
product space `PermPairSpace n` (`Equiv.Perm (Fin n) × (Fin n × Fin n)`), establishes its
independence, uniformity, and exchangeability properties `(\mathcal{E}1)`–`(\mathcal{E}4)`,
provides finite-sum integration and conditional-expectation formulas, and proves the order-one
exchangeable-pair identities (`l7.1`).

## Main declarations

- Canonical space and projections: `PermPairSpace`, `permPairMeasure`, `permPairMeasure_def`,
  `instIsProbabilityMeasurePermPairMeasure`, `isProbabilityMeasure_permPairMeasure`,
  `permPairPi₁`, `permPairPi₁_def`, `permPairI₁`, `permPairI₁_def`, `permPairI₂`, `permPairI₂_def`,
  `permPairJ₁`, `permPairJ₁_def`, `permPairJ₂`, `permPairJ₂_def`, `permPairPi₂`, `permPairPi₂_def`.
- Properties `(\mathcal{E}1)`–`(\mathcal{E}4)` and expectation API:
  `indepFun_permPairPi₁_indices`, `indepFun_permPairPi₂_indices`, `map_permPairPi₁`,
  `map_permPairPi₂`, `isExchangeablePair_permPair`,
  `map_permPairPi₁_indices_eq_permPairPi₂_indices`, `isExchangeablePair_comp_permPair`,
  `isExchangeablePair_permWStatTerm`, `integrable_permPairMeasure`, `integral_permPairMeasure`,
  `condExp_permPairPi₁`.
- Order-one identities (`l7.1`): `permWStatTerm_one_eq_sum`, `integral_permWStatTerm_one_sq`,
  `avg_permWStatTerm_one_sub`, `condExp_permWStatTerm_one_sub`,
  `integral_permWStatTerm_one_sub_sq`, `integral_permWStatTerm_one_sub_abs_cube_le`.

## Source correspondence

- `Tensors-v3.tex`:
  `\label{sec6}` (`\label{e6.1}`, `(\mathcal{E}1)`–`(\mathcal{E}4)`, `\label{e6.2}`),
  `\label{sec7}` (`\label{e7.1}`, `\label{e7.2}`, `\label{l7.1}`, `\label{e7.3}`–`\label{e7.6}`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Canonical Transposition Exchangeable Pair Space -/

section CanonicalPair

variable {n : ℕ}

/-- Canonical probability carrier `Equiv.Perm (Fin n) × (Fin n × Fin n)` supporting a uniform
random permutation together with two independent uniform indices in `Fin n`. -/
abbrev PermPairSpace (n : ℕ) : Type := Equiv.Perm (Fin n) × (Fin n × Fin n)

/-- Product probability measure on `PermPairSpace n` coupling `Equiv.Perm.uniformMeasure (Fin n)`
with two independent uniform indices on `Fin n`. -/
noncomputable def permPairMeasure (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure (PermPairSpace n) :=
  (Equiv.Perm.uniformMeasure (Fin n)).prod
    ((uniformOn (Set.univ : Set (Fin n))).prod (uniformOn (Set.univ : Set (Fin n))))

/-- Explicit definitional unfolding of `permPairMeasure`. -/
theorem permPairMeasure_def (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    permPairMeasure n = (Equiv.Perm.uniformMeasure (Fin n)).prod
      ((uniformOn (Set.univ : Set (Fin n))).prod (uniformOn (Set.univ : Set (Fin n)))) := rfl

/-- When `n ≠ 0` (`[NeZero n]`), `permPairMeasure n` is a probability measure. -/
instance instIsProbabilityMeasurePermPairMeasure [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    IsProbabilityMeasure (permPairMeasure n) := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [permPairMeasure_def]; infer_instance

/-- For `1 ≤ n`, `permPairMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_permPairMeasure (hn : 1 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    IsProbabilityMeasure (permPairMeasure n) := by
  have _ : NeZero n := ⟨by omega⟩; exact instIsProbabilityMeasurePermPairMeasure

/-- First random permutation `π₁` on `PermPairSpace n`. -/
def permPairPi₁ (x : PermPairSpace n) : Equiv.Perm (Fin n) := x.1
theorem permPairPi₁_def : permPairPi₁ (n := n) = Prod.fst := rfl
@[simp, grind =] lemma permPairPi₁_apply (x : PermPairSpace n) : permPairPi₁ x = x.1 := rfl

/-- First random index `I₁` on `PermPairSpace n`. -/
def permPairI₁ (x : PermPairSpace n) : Fin n := x.2.1
theorem permPairI₁_def : permPairI₁ (n := n) = fun x ↦ x.2.1 := rfl
@[simp, grind =] lemma permPairI₁_apply (x : PermPairSpace n) : permPairI₁ x = x.2.1 := rfl

/-- Second random index `I₂` on `PermPairSpace n`. -/
def permPairI₂ (x : PermPairSpace n) : Fin n := x.2.2
theorem permPairI₂_def : permPairI₂ (n := n) = fun x ↦ x.2.2 := rfl
@[simp, grind =] lemma permPairI₂_apply (x : PermPairSpace n) : permPairI₂ x = x.2.2 := rfl

/-- First permuted value `J₁ := π₁(I₁)` on `PermPairSpace n`. -/
def permPairJ₁ (x : PermPairSpace n) : Fin n := x.1 x.2.1
theorem permPairJ₁_def : permPairJ₁ (n := n) = fun x ↦ x.1 x.2.1 := rfl
@[simp, grind =] lemma permPairJ₁_apply (x : PermPairSpace n) : permPairJ₁ x = x.1 x.2.1 := rfl

/-- Second permuted value `J₂ := π₁(I₂)` on `PermPairSpace n`. -/
def permPairJ₂ (x : PermPairSpace n) : Fin n := x.1 x.2.2
theorem permPairJ₂_def : permPairJ₂ (n := n) = fun x ↦ x.1 x.2.2 := rfl
@[simp, grind =] lemma permPairJ₂_apply (x : PermPairSpace n) : permPairJ₂ x = x.1 x.2.2 := rfl

/-- Coupled random permutation `π₂ := π₁ ∘ t(I₁, I₂)` on `PermPairSpace n`. -/
def permPairPi₂ (x : PermPairSpace n) : Equiv.Perm (Fin n) := x.1 * Equiv.swap x.2.1 x.2.2
theorem permPairPi₂_def :
    permPairPi₂ (n := n) = fun x ↦ x.1 * Equiv.swap x.2.1 x.2.2 := rfl
@[simp, grind =] lemma permPairPi₂_apply (x : PermPairSpace n) :
    permPairPi₂ x = x.1 * Equiv.swap x.2.1 x.2.2 := rfl

private def permPairSwapMap (x : PermPairSpace n) : PermPairSpace n :=
  (permPairPi₂ x, (permPairI₁ x, permPairI₂ x))

private lemma permPairSwapMap_involutive : Function.Involutive (permPairSwapMap (n := n)) := by
  intro ⟨π, i₁, i₂⟩; simp [permPairSwapMap, mul_assoc]

private lemma integral_uniformOn_prod_fin (hn : 1 ≤ n) (g : Fin n × Fin n → ℝ) :
    ∫ p, g p ∂((uniformOn (Set.univ : Set (Fin n))).prod (uniformOn (Set.univ : Set (Fin n)))) =
      (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, g (i₁, i₂) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hint : Integrable g
      ((uniformOn (Set.univ : Set (Fin n))).prod (uniformOn (Set.univ : Set (Fin n)))) :=
    Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun p ↦ ‖g p‖)
      (Filter.Eventually.of_forall fun p ↦
        Finset.le_sup' (fun p ↦ ‖g p‖) (Finset.mem_univ p))
  rw [integral_prod _ hint]
  simp_rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_fin,
    ← Finset.mul_sum]
  ring

section MeasurableProps

variable [MeasurableSpace (Equiv.Perm (Fin n))]

/-- `permPairPi₁` is measurable. -/
@[fun_prop] theorem measurable_permPairPi₁ : Measurable (permPairPi₁ (n := n)) := measurable_fst
/-- `permPairI₁` is measurable. -/
@[fun_prop] theorem measurable_permPairI₁ : Measurable (permPairI₁ (n := n)) :=
  measurable_fst.comp measurable_snd
/-- `permPairI₂` is measurable. -/
@[fun_prop] theorem measurable_permPairI₂ : Measurable (permPairI₂ (n := n)) :=
  measurable_snd.comp measurable_snd

/-- Property `(\mathcal{E}3)` for `π₁`: `(permPairMeasure n).map permPairPi₁ = uniformMeasure`. -/
theorem map_permPairPi₁ (hn : 1 ≤ n) :
    (permPairMeasure n).map (permPairPi₁ (n := n)) = Equiv.Perm.uniformMeasure (Fin n) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [permPairMeasure_def, permPairPi₁_def, Measure.map_fst_prod, measure_univ, one_smul]

variable [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- `permPairJ₁` is measurable. -/
@[fun_prop] theorem measurable_permPairJ₁ : Measurable (permPairJ₁ (n := n)) :=
  measurable_of_countable _
/-- `permPairJ₂` is measurable. -/
@[fun_prop] theorem measurable_permPairJ₂ : Measurable (permPairJ₂ (n := n)) :=
  measurable_of_countable _
/-- `permPairPi₂` is measurable. -/
@[fun_prop] theorem measurable_permPairPi₂ : Measurable (permPairPi₂ (n := n)) :=
  measurable_of_countable _

private lemma map_permPairSwapMap_permPairMeasure :
    (permPairMeasure n).map (permPairSwapMap (n := n)) = permPairMeasure n := by
  by_cases hn : n = 0
  · subst hn; simp [permPairMeasure_def, Set.eq_empty_of_isEmpty (Set.univ : Set (Fin 0))]
  · have _ : NeZero n := ⟨hn⟩
    have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hpre : permPairSwapMap ⁻¹' {y} = ({permPairSwapMap y} : Set (PermPairSpace n)) := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, permPairSwapMap_involutive z],
        fun h ↦ by rw [h, permPairSwapMap_involutive y]⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y), hpre,
      permPairMeasure_def]
    rcases y with ⟨π, i₁, i₂⟩
    simp only [permPairSwapMap, permPairPi₂_apply, permPairI₁_apply, permPairI₂_apply]
    simp_rw [← Set.singleton_prod_singleton, Measure.prod_prod, Equiv.Perm.uniformMeasure_singleton]

/-- Property `(\mathcal{E}1)`: `π₁` and `(I₁, I₂)` are independent under `permPairMeasure n`. -/
theorem indepFun_permPairPi₁_indices (hn : 1 ≤ n) :
    IndepFun (permPairPi₁ (n := n)) (fun x ↦ (permPairI₁ x, permPairI₂ x))
      (permPairMeasure n) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  simpa [permPairMeasure_def, permPairPi₁_def, permPairI₁_def, permPairI₂_def] using
    indepFun_prod (μ := Equiv.Perm.uniformMeasure (Fin n))
      (ν := (uniformOn (Set.univ : Set (Fin n))).prod (uniformOn (Set.univ : Set (Fin n))))
      measurable_id measurable_id

/-- Property `(\mathcal{E}2)`: `π₂` and `(I₁, I₂)` are independent under `permPairMeasure n`. -/
theorem indepFun_permPairPi₂_indices (hn : 1 ≤ n) :
    IndepFun (permPairPi₂ (n := n)) (fun x ↦ (permPairI₁ x, permPairI₂ x))
      (permPairMeasure n) := by
  have h1 := indepFun_permPairPi₁_indices hn
  rw [← map_permPairSwapMap_permPairMeasure, indepFun_map_iff_comp
    (measurable_of_countable _).aemeasurable measurable_permPairPi₁.aemeasurable
    (measurable_permPairI₁.prodMk measurable_permPairI₂).aemeasurable] at h1
  exact h1

/-- Property `(\mathcal{E}3)` for `π₂`: `(permPairMeasure n).map permPairPi₂ = uniformMeasure`. -/
theorem map_permPairPi₂ (hn : 1 ≤ n) :
    (permPairMeasure n).map (permPairPi₂ (n := n)) = Equiv.Perm.uniformMeasure (Fin n) := by
  have hcomp : (permPairPi₁ (n := n)) ∘ (permPairSwapMap (n := n)) = permPairPi₂ := rfl
  rw [← map_permPairPi₁ hn, ← map_permPairSwapMap_permPairMeasure,
    Measure.map_map measurable_permPairPi₁ (measurable_of_countable _), hcomp,
    map_permPairSwapMap_permPairMeasure]

/-- Joint distributional equality of `(π₁, (I₁, I₂))` and `(π₂, (I₁, I₂))`. -/
theorem map_permPairPi₁_indices_eq_permPairPi₂_indices :
    (permPairMeasure n).map (fun x ↦ (permPairPi₁ x, (permPairI₁ x, permPairI₂ x))) =
      (permPairMeasure n).map (fun x ↦ (permPairPi₂ x, (permPairI₁ x, permPairI₂ x))) := by
  have hid : (fun x : PermPairSpace n ↦ (permPairPi₁ x, (permPairI₁ x, permPairI₂ x))) = id := by
    ext x <;> rfl
  rw [hid, Measure.map_id]; exact map_permPairSwapMap_permPairMeasure.symm

/-- Property `(\mathcal{E}4)`: `(π₁, π₂)` is an exchangeable pair under `permPairMeasure n`. -/
theorem isExchangeablePair_permPair :
    IsExchangeablePair (permPairMeasure n) permPairPi₁ permPairPi₂ := by
  rw [isExchangeablePair_iff]
  refine ⟨measurable_permPairPi₁, measurable_permPairPi₂, ?_⟩
  have hswap : (fun x : PermPairSpace n ↦ (permPairPi₂ x, permPairPi₁ x)) =
      (fun x : PermPairSpace n ↦ (permPairPi₁ x, permPairPi₂ x)) ∘ permPairSwapMap := by
    ext ⟨π, i₁, i₂⟩ <;> simp [permPairSwapMap, mul_assoc]
  rw [hswap, ← Measure.map_map (measurable_permPairPi₁.prodMk measurable_permPairPi₂)
    (measurable_of_countable _), map_permPairSwapMap_permPairMeasure]

/-- Measurable functions of `(π₁, π₂)` under `permPairMeasure n` form an exchangeable pair. -/
theorem isExchangeablePair_comp_permPair {α : Type*} [MeasurableSpace α]
    (f : Equiv.Perm (Fin n) → α) (hf : Measurable f) :
    IsExchangeablePair (permPairMeasure n) (f ∘ permPairPi₁) (f ∘ permPairPi₂) := by
  rw [isExchangeablePair_iff]
  refine ⟨hf.comp measurable_permPairPi₁, hf.comp measurable_permPairPi₂, ?_⟩
  have h1 : (fun x : PermPairSpace n ↦ ((f ∘ permPairPi₁) x, (f ∘ permPairPi₂) x)) =
      Prod.map f f ∘ fun x ↦ (permPairPi₁ x, permPairPi₂ x) := rfl
  have h2 : (fun x : PermPairSpace n ↦ ((f ∘ permPairPi₂) x, (f ∘ permPairPi₁) x)) =
      Prod.map f f ∘ fun x ↦ (permPairPi₂ x, permPairPi₁ x) := rfl
  rw [h1, h2,
    ← Measure.map_map (hf.prodMap hf) (measurable_permPairPi₁.prodMk measurable_permPairPi₂),
    ← Measure.map_map (hf.prodMap hf) (measurable_permPairPi₂.prodMk measurable_permPairPi₁),
    (isExchangeablePair_iff.mp isExchangeablePair_permPair).2.2]

/-- For any order-`s` tensor `ξ`, `(Ξ_s, Ξ'_s)` is exchangeable under `permPairMeasure n`. -/
theorem isExchangeablePair_permWStatTerm {s : ℕ} (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    IsExchangeablePair (permPairMeasure n)
      (fun x ↦ permWStatTerm ξ (permPairPi₁ x)) (fun x ↦ permWStatTerm ξ (permPairPi₂ x)) :=
  isExchangeablePair_comp_permPair (permWStatTerm ξ) (measurable_of_countable _)

private lemma stronglyMeasurable_of_finite_singleton {α E : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E] (f : α → E) :
    StronglyMeasurable f := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have heq : f = fun z ↦ ∑ x : α, ({x} : Set α).indicator (fun _ ↦ f x) z := by
    ext z
    rw [Finset.sum_eq_single z (fun x _ hx ↦ Set.indicator_of_notMem (by simp [hx.symm]) _)
      (fun h ↦ absurd (Finset.mem_univ z) h)]
    simp
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun x _ ↦
    stronglyMeasurable_const.indicator (measurableSet_singleton x)

/-- Every function on `PermPairSpace n` is integrable against `permPairMeasure n`. -/
theorem integrable_permPairMeasure {E : Type*} [NormedAddCommGroup E]
    (f : PermPairSpace n → E) : Integrable f (permPairMeasure n) := by
  by_cases hn : n = 0
  · subst hn; simp [permPairMeasure_def, Set.eq_empty_of_isEmpty (Set.univ : Set (Fin 0))]
  · have _ : NeZero n := ⟨hn⟩
    have _ : IsProbabilityMeasure (permPairMeasure n) :=
      isProbabilityMeasure_permPairMeasure (Nat.one_le_iff_ne_zero.mpr hn)
    exact Integrable.of_bound (stronglyMeasurable_of_finite_singleton f).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun x ↦ ‖f x‖)
      (Filter.Eventually.of_forall fun x ↦
        Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_univ x))

/-- Exact finite-average formula for Bochner integrals on `permPairMeasure n` (`1 ≤ n`). -/
theorem integral_permPairMeasure (hn : 1 ≤ n) (f : PermPairSpace n → ℝ) :
    ∫ x, f x ∂(permPairMeasure n) =
      (1 / ((n : ℝ) ^ 2 * (n.factorial : ℝ))) *
        ∑ π : Equiv.Perm (Fin n), ∑ i₁ : Fin n, ∑ i₂ : Fin n, f (π, (i₁, i₂)) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [permPairMeasure_def, integral_prod f (integrable_permPairMeasure f)]
  simp_rw [integral_uniformOn_prod_fin hn]
  rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin, ← Finset.mul_sum]
  ring

/-- Conditional expectation given `permPairPi₁` averages over `(I₁, I₂)` (`1 ≤ n`). -/
theorem condExp_permPairPi₁ (hn : 1 ≤ n) (f : PermPairSpace n → ℝ) :
    (permPairMeasure n)[f | MeasurableSpace.comap permPairPi₁ inferInstance] =ᵐ[permPairMeasure n]
      fun x ↦ (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, f (x.1, (i₁, i₂)) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let m := MeasurableSpace.comap (permPairPi₁ (n := n)) inferInstance
  let g : PermPairSpace n → ℝ := fun x ↦
    (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, f (x.1, (i₁, i₂))
  have hm := (measurable_permPairPi₁ (n := n)).comap_le
  have hg_sm : StronglyMeasurable[m] g :=
    (Measurable.stronglyMeasurable (measurable_of_countable fun π ↦
      (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, f (π, (i₁, i₂)))).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_permPairMeasure f)
    (fun _ _ _ ↦ (integrable_permPairMeasure g).integrableOn) ?_
    hg_sm.aestronglyMeasurable).symm
  rintro _ ⟨s₀, hs₀, rfl⟩ _
  have hpre : permPairPi₁ ⁻¹' s₀ = s₀ ×ˢ Set.univ := by ext ⟨π, p⟩; simp
  rw [hpre, permPairMeasure_def,
    setIntegral_prod f ((integrable_permPairMeasure f).integrableOn),
    setIntegral_prod g ((integrable_permPairMeasure g).integrableOn)]
  refine setIntegral_congr_fun hs₀ fun π _ ↦ ?_
  rw [setIntegral_univ, setIntegral_univ, integral_uniformOn_prod_fin hn (fun p ↦ f (π, p)),
    show (fun p : Fin n × Fin n ↦ g (π, p)) = fun _ ↦
      (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, f (π, (i₁, i₂)) from rfl,
    integral_const, probReal_univ, one_smul]

end MeasurableProps

end CanonicalPair

/-! ## Order-One Exchangeable Pair Identities (`l7.1`) -/

section Lemma71Helpers

variable {n : ℕ}

/-- Explicit coordinate-sum representation of an order-one permutation `W`-statistic term. -/
theorem permWStatTerm_one_eq_sum (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) :
    permWStatTerm ξ₁ π = ∑ a : Fin n, ξ₁ (fun _ ↦ a) (fun _ ↦ π a) := by
  have huniv : injTupleSet n 1 = Finset.univ := by ext i; simp [mem_injTupleSet, Function.Injective]
  rw [permWStatTerm_apply, huniv]
  refine Finset.sum_bij (fun i _ ↦ i 0) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ funext fun r ↦ by fin_cases r; exact h)
    (fun a _ ↦ ⟨fun _ ↦ a, Finset.mem_univ _, rfl⟩) (fun i _ ↦ ?_)
  congr 1 <;> funext r <;> fin_cases r <;> rfl

private lemma sum_hoeffding_one_fst (hn : 1 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁) (p₀ : Fin 1 → Fin n) :
    ∑ a : Fin n, ξ₁ (fun _ ↦ a) p₀ = 0 := by
  have h := ((isHoeffdingTensor_iff_sum_update (by omega : 0 < n)).mp hξ 0 (fun _ ↦ ⟨0, hn⟩) p₀).1
  simpa [show ∀ a : Fin n, Function.update (fun _ : Fin 1 ↦ (⟨0, hn⟩ : Fin n)) 0 a =
    fun _ ↦ a from fun a ↦ funext fun r ↦ by fin_cases r; simp] using h

private lemma sum_hoeffding_one_snd (hn : 1 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁) (i₀ : Fin 1 → Fin n) :
    ∑ b : Fin n, ξ₁ i₀ (fun _ ↦ b) = 0 := by
  have h := ((isHoeffdingTensor_iff_sum_update (by omega : 0 < n)).mp hξ 0 i₀ (fun _ ↦ ⟨0, hn⟩)).2
  simpa [show ∀ b : Fin n, Function.update (fun _ : Fin 1 ↦ (⟨0, hn⟩ : Fin n)) 0 b =
    fun _ ↦ b from fun b ↦ funext fun r ↦ by fin_cases r; simp] using h

private lemma permWStatTerm_one_sub_swap (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) (i₁ i₂ : Fin n) :
    permWStatTerm ξ₁ π - permWStatTerm ξ₁ (π * Equiv.swap i₁ i₂) =
      ξ₁ (fun _ ↦ i₁) (fun _ ↦ π i₁) + ξ₁ (fun _ ↦ i₂) (fun _ ↦ π i₂) -
        ξ₁ (fun _ ↦ i₁) (fun _ ↦ π i₂) - ξ₁ (fun _ ↦ i₂) (fun _ ↦ π i₁) := by
  rw [permWStatTerm_one_eq_sum, permWStatTerm_one_eq_sum, ← Finset.sum_sub_distrib]
  by_cases h12 : i₁ = i₂
  · subst h12; simp
  · have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i₁, i₂} : Finset (Fin n)) →
        ξ₁ (fun _ ↦ k) (fun _ ↦ π k) -
          ξ₁ (fun _ ↦ k) (fun _ ↦ (π * Equiv.swap i₁ i₂) k) = 0 := by
      intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_pair h12]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

/-- Pointwise conditional average of `Ξ₁ - Ξ₁'` over `(I₁, I₂)` equals `(2 / n) * Ξ₁`. -/
theorem avg_permWStatTerm_one_sub (hn : 1 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁)
    (π : Equiv.Perm (Fin n)) :
    (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        (permWStatTerm ξ₁ (permPairPi₁ (π, (i₁, i₂))) -
          permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₂)))) =
      (2 / (n : ℝ)) * permWStatTerm ξ₁ π := by
  simp_rw [permPairPi₁_apply, permPairPi₂_apply, permWStatTerm_one_sub_swap]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs1 : ∑ i₁ : Fin n, ∑ i₂ : Fin n, ξ₁ (fun _ ↦ i₁) (fun _ ↦ π i₂) = 0 :=
    Finset.sum_eq_zero fun i₁ _ ↦ by
      rw [Equiv.sum_comp π (fun p ↦ ξ₁ (fun _ ↦ i₁) (fun _ ↦ p))]
      exact sum_hoeffding_one_snd hn hξ _
  have hs2 : ∑ i₁ : Fin n, ∑ i₂ : Fin n, ξ₁ (fun _ ↦ i₂) (fun _ ↦ π i₁) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i₂ _ ↦ by
      rw [Equiv.sum_comp π (fun p ↦ ξ₁ (fun _ ↦ i₂) (fun _ ↦ p))]
      exact sum_hoeffding_one_snd hn hξ _
  rw [hs1, hs2, ← permWStatTerm_one_eq_sum, ← Finset.mul_sum, ← permWStatTerm_one_eq_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]; ring

end Lemma71Helpers

section Lemma71

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- Lemma `l7.1` (`(e7.3)`): for a normalized order-one Hoeffding tensor (`β₁ = n - 1`, `2 ≤ n`),
the second moment `E[Ξ₁^2]` equals `1`. -/
theorem integral_permWStatTerm_one_sq (hn : 2 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁)
    (hβ : ∑ i : Fin 1 → Fin n, ∑ p : Fin 1 → Fin n, ξ₁ i p ^ 2 = (n : ℝ) - 1) :
    ∫ x, permWStatTerm ξ₁ (permPairPi₁ x) ^ 2 ∂(permPairMeasure n) = 1 := by
  have _ : NeZero n := ⟨by omega⟩
  have hmap : ∫ x, permWStatTerm ξ₁ (permPairPi₁ x) ^ 2 ∂(permPairMeasure n) =
      ∫ π, permWStatTerm ξ₁ π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← map_permPairPi₁ (by omega : 1 ≤ n), integral_map measurable_permPairPi₁.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [hmap]
  simp_rw [permWStatTerm_one_eq_sum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  have hinner : ∀ a : Fin n,
      (∫ π, ∑ b : Fin n, ξ₁ (fun _ ↦ a) (fun _ ↦ π a) * ξ₁ (fun _ ↦ b) (fun _ ↦ π b)
        ∂Equiv.Perm.uniformMeasure (Fin n)) =
        (1 / (n : ℝ)) * ∑ p : Fin n, ξ₁ (fun _ ↦ a) (fun _ ↦ p) ^ 2 +
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ∑ b ∈ Finset.univ.erase a, ∑ p : Fin n,
              ξ₁ (fun _ ↦ a) (fun _ ↦ p) *
                ∑ q ∈ Finset.univ.erase p, ξ₁ (fun _ ↦ b) (fun _ ↦ q) := by
    intro a
    rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    congr 1
    · have hsingle : (∫ π, ξ₁ (fun _ ↦ a) (fun _ ↦ π a) * ξ₁ (fun _ ↦ a) (fun _ ↦ π a)
          ∂Equiv.Perm.uniformMeasure (Fin n)) =
          ∫ p, ξ₁ (fun _ ↦ a) (fun _ ↦ p) ^ 2
            ∂((Equiv.Perm.uniformMeasure (Fin n)).map fun π ↦ π a) := by
        simp_rw [← sq]
        exact (integral_map (φ := fun π : Equiv.Perm (Fin n) ↦ π a)
          (f := fun p : Fin n ↦ ξ₁ (fun _ ↦ a) (fun _ ↦ p) ^ 2)
          (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable).symm
      rw [hsingle, Equiv.Perm.map_apply_uniformMeasure a,
        TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_fin, one_div]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hba : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hsplit : ∀ π : Equiv.Perm (Fin n),
          ξ₁ (fun _ ↦ a) (fun _ ↦ π a) * ξ₁ (fun _ ↦ b) (fun _ ↦ π b) =
            ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
              if π a = p ∧ π b = q then ξ₁ (fun _ ↦ a) (fun _ ↦ p) * ξ₁ (fun _ ↦ b) (fun _ ↦ q)
              else 0 := fun π ↦ by
        have hne : π b ∈ Finset.univ.erase (π a) :=
          Finset.mem_erase.mpr ⟨fun h ↦ hba (π.injective h.symm), Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (π a) (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (π b) (fun q _ hq ↦ by simp [hq.symm]) (fun h ↦ absurd hne h)]
        simp
      simp_rw [hsplit]
      rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum,
        integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      have hset : (fun π : Equiv.Perm (Fin n) ↦
          if π a = p ∧ π b = q then ξ₁ (fun _ ↦ a) (fun _ ↦ p) * ξ₁ (fun _ ↦ b) (fun _ ↦ q)
          else 0) = {π : Equiv.Perm (Fin n) | π a = p ∧ π b = q}.indicator
            (fun _ ↦ ξ₁ (fun _ ↦ a) (fun _ ↦ p) * ξ₁ (fun _ ↦ b) (fun _ ↦ q)) := by
        ext π; simp [Set.indicator]
      rw [hset, integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul,
        Measure.real_def,
        show (Equiv.Perm.uniformMeasure (Fin n) {π | π a = p ∧ π b = q}).toReal =
          (Equiv.Perm.uniformMeasure (Fin n)).real {π | π a = p ∧ π b = q} from rfl,
        Equiv.Perm.uniformMeasure_real_apply_pair_eq hba hpq, Fintype.card_fin]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_sq : ∑ a : Fin n, ∑ p : Fin n, ξ₁ (fun _ ↦ a) (fun _ ↦ p) ^ 2 = (n : ℝ) - 1 := by
    rw [← hβ, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hq_sum : ∀ b p : Fin n,
      ∑ q ∈ Finset.univ.erase p, ξ₁ (fun _ ↦ b) (fun _ ↦ q) = -ξ₁ (fun _ ↦ b) (fun _ ↦ p) := by
    intro b p
    have h0 := sum_hoeffding_one_snd (by omega : 1 ≤ n) hξ (fun _ ↦ b)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)] at h0; linarith
  have hb_sum : ∀ a p : Fin n,
      ∑ b ∈ Finset.univ.erase a, ξ₁ (fun _ ↦ a) (fun _ ↦ p) * (-ξ₁ (fun _ ↦ b) (fun _ ↦ p)) =
        ξ₁ (fun _ ↦ a) (fun _ ↦ p) ^ 2 := by
    intro a p; rw [← Finset.mul_sum, Finset.sum_neg_distrib]
    have h0 := sum_hoeffding_one_fst (by omega : 1 ≤ n) hξ (fun _ ↦ p)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at h0
    have hs : ∑ b ∈ Finset.univ.erase a, ξ₁ (fun _ ↦ b) (fun _ ↦ p) =
        -ξ₁ (fun _ ↦ a) (fun _ ↦ p) := by linarith
    rw [hs]; ring
  have hsum_off : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ p : Fin n,
      ξ₁ (fun _ ↦ a) (fun _ ↦ p) * ∑ q ∈ Finset.univ.erase p, ξ₁ (fun _ ↦ b) (fun _ ↦ q) =
      (n : ℝ) - 1 := by
    simp_rw [hq_sum]
    calc ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ p : Fin n,
            ξ₁ (fun _ ↦ a) (fun _ ↦ p) * (-ξ₁ (fun _ ↦ b) (fun _ ↦ p))
        = ∑ a : Fin n, ∑ p : Fin n, ∑ b ∈ Finset.univ.erase a,
            ξ₁ (fun _ ↦ a) (fun _ ↦ p) * (-ξ₁ (fun _ ↦ b) (fun _ ↦ p)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : Fin n, ∑ p : Fin n, ξ₁ (fun _ ↦ a) (fun _ ↦ p) ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ hb_sum a p
      _ = (n : ℝ) - 1 := hsum_sq
  rw [hsum_sq, hsum_off]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp [hn0, hn1]; ring

/-- Lemma `l7.1` (`(e7.4)`): conditional expectation `E[Ξ₁ - Ξ₁' | π₁] = (2 / n) * Ξ₁` a.e. -/
theorem condExp_permWStatTerm_one_sub (hn : 1 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁) :
    (permPairMeasure n)[fun x ↦ permWStatTerm ξ₁ (permPairPi₁ x) -
        permWStatTerm ξ₁ (permPairPi₂ x) | MeasurableSpace.comap permPairPi₁ inferInstance]
      =ᵐ[permPairMeasure n] fun x ↦ (2 / (n : ℝ)) * permWStatTerm ξ₁ (permPairPi₁ x) :=
  (condExp_permPairPi₁ hn _).trans (Filter.Eventually.of_forall fun x ↦
    avg_permWStatTerm_one_sub hn hξ x.1)

/-- Lemma `l7.1` (`(e7.5)`): for a normalized order-one Hoeffding tensor (`β₁ = n - 1`, `2 ≤ n`),
`E[(Ξ₁ - Ξ₁')^2] = 4 / n`. -/
theorem integral_permWStatTerm_one_sub_sq (hn : 2 ≤ n)
    {ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ₁)
    (hβ : ∑ i : Fin 1 → Fin n, ∑ p : Fin 1 → Fin n, ξ₁ i p ^ 2 = (n : ℝ) - 1) :
    ∫ x, (permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x)) ^ 2
      ∂(permPairMeasure n) = 4 / (n : ℝ) := by
  let f₁ : PermPairSpace n → ℝ := fun x ↦ permWStatTerm ξ₁ (permPairPi₁ x) ^ 2
  let f₂ : PermPairSpace n → ℝ := fun x ↦ permWStatTerm ξ₁ (permPairPi₂ x) ^ 2
  let f₁₂ : PermPairSpace n → ℝ := fun x ↦
    2 * (permWStatTerm ξ₁ (permPairPi₁ x) * permWStatTerm ξ₁ (permPairPi₂ x))
  have hpi2_sq : ∫ x, f₂ x ∂(permPairMeasure n) = ∫ x, f₁ x ∂(permPairMeasure n) := by
    calc ∫ x, f₂ x ∂(permPairMeasure n)
        = ∫ π, permWStatTerm ξ₁ π ^ 2 ∂((permPairMeasure n).map permPairPi₂) :=
          (integral_map (φ := permPairPi₂) (f := fun π ↦ permWStatTerm ξ₁ π ^ 2)
            measurable_permPairPi₂.aemeasurable
            (measurable_of_countable _).aestronglyMeasurable).symm
      _ = ∫ π, permWStatTerm ξ₁ π ^ 2 ∂((permPairMeasure n).map permPairPi₁) := by
          rw [map_permPairPi₂ (by omega : 1 ≤ n), map_permPairPi₁ (by omega : 1 ≤ n)]
      _ = ∫ x, f₁ x ∂(permPairMeasure n) :=
          integral_map (φ := permPairPi₁) (f := fun π ↦ permWStatTerm ξ₁ π ^ 2)
            measurable_permPairPi₁.aemeasurable
            (measurable_of_countable _).aestronglyMeasurable
  have hprod : ∫ x, permWStatTerm ξ₁ (permPairPi₁ x) *
      (permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x))
      ∂(permPairMeasure n) = 2 / (n : ℝ) := by
    rw [integral_permPairMeasure (by omega : 1 ≤ n)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_pi : ∀ π : Equiv.Perm (Fin n),
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, permWStatTerm ξ₁ (permPairPi₁ (π, (i₁, i₂))) *
          (permWStatTerm ξ₁ (permPairPi₁ (π, (i₁, i₂))) -
            permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₂)))) =
          2 * (n : ℝ) * permWStatTerm ξ₁ π ^ 2 := fun π ↦ by
      simp_rw [permPairPi₁_apply, ← Finset.mul_sum]
      have havg := avg_permWStatTerm_one_sub (by omega : 1 ≤ n) hξ π
      simp only [permPairPi₁_apply] at havg
      have hraw : ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          (permWStatTerm ξ₁ π - permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₂)))) =
          2 * (n : ℝ) * permWStatTerm ξ₁ π := by
        calc ∑ i₁ : Fin n, ∑ i₂ : Fin n,
              (permWStatTerm ξ₁ π - permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₂))))
            = (n : ℝ) ^ 2 * ((1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
                (permWStatTerm ξ₁ π - permWStatTerm ξ₁ (permPairPi₂ (π, (i₁, i₂))))) := by
              field_simp [hn0]
          _ = (n : ℝ) ^ 2 * ((2 / (n : ℝ)) * permWStatTerm ξ₁ π) := by rw [havg]
          _ = 2 * (n : ℝ) * permWStatTerm ξ₁ π := by field_simp [hn0]
      rw [hraw]; ring
    simp_rw [hsum_pi, ← Finset.mul_sum]
    have hsq1 : (1 / (n.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin n), permWStatTerm ξ₁ π ^ 2 = 1 := by
      have h := integral_permWStatTerm_one_sq hn hξ hβ
      rw [← integral_map (φ := permPairPi₁) (f := fun π ↦ permWStatTerm ξ₁ π ^ 2)
          measurable_permPairPi₁.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
        map_permPairPi₁ (by omega : 1 ≤ n),
        Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin] at h
      simpa [one_div] using h
    calc (1 / ((n : ℝ) ^ 2 * (n.factorial : ℝ))) *
          (2 * (n : ℝ) * ∑ π : Equiv.Perm (Fin n), permWStatTerm ξ₁ π ^ 2)
        = (2 / (n : ℝ)) * ((1 / (n.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            permWStatTerm ξ₁ π ^ 2) := by field_simp [hn0]
      _ = 2 / (n : ℝ) := by rw [hsq1, mul_one]
  have hcross : ∫ x, permWStatTerm ξ₁ (permPairPi₁ x) * permWStatTerm ξ₁ (permPairPi₂ x)
      ∂(permPairMeasure n) = 1 - 2 / (n : ℝ) := by
    have heq : ∀ x : PermPairSpace n, permWStatTerm ξ₁ (permPairPi₁ x) *
        permWStatTerm ξ₁ (permPairPi₂ x) =
        f₁ x - permWStatTerm ξ₁ (permPairPi₁ x) *
          (permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x)) := by
      intro x; simp only [f₁]; ring
    simp_rw [heq]
    rw [integral_sub (integrable_permPairMeasure f₁) (integrable_permPairMeasure _),
      show ∫ x, f₁ x ∂(permPairMeasure n) = 1 from integral_permWStatTerm_one_sq hn hξ hβ, hprod]
  have hexp : ∀ x : PermPairSpace n,
      (permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x)) ^ 2 =
      (f₁ x + f₂ x) - f₁₂ x := fun x ↦ by simp only [f₁, f₂, f₁₂]; ring
  simp_rw [hexp]
  rw [integral_sub (integrable_permPairMeasure (fun x ↦ f₁ x + f₂ x))
      (integrable_permPairMeasure f₁₂),
    integral_add (integrable_permPairMeasure f₁) (integrable_permPairMeasure f₂), hpi2_sq,
    show ∫ x, f₁ x ∂(permPairMeasure n) = 1 from integral_permWStatTerm_one_sq hn hξ hβ,
    show ∫ x, f₁₂ x ∂(permPairMeasure n) = 2 * ∫ x, permWStatTerm ξ₁ (permPairPi₁ x) *
      permWStatTerm ξ₁ (permPairPi₂ x) ∂(permPairMeasure n) from integral_const_mul _ _, hcross]
  ring

private lemma integral_permPairMeasure_apply_self (hn : 1 ≤ n) (g : Fin n → Fin n → ℝ) :
    ∫ x, g x.2.1 (x.1 x.2.1) ∂(permPairMeasure n) =
      (∑ a : Fin n, ∑ p : Fin n, g a p) / (n : ℝ) ^ 2 := by
  rw [integral_permPairMeasure hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hperm : ∀ i₁ : Fin n, ∑ π : Equiv.Perm (Fin n), g i₁ (π i₁) =
      ((n - 1).factorial : ℝ) * ∑ p : Fin n, g i₁ p := fun i₁ ↦ by
    have hmap : (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), g i₁ (π i₁) =
        (n : ℝ)⁻¹ * ∑ p : Fin n, g i₁ p := by
      calc (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), g i₁ (π i₁)
          = ∫ π, g i₁ (π i₁) ∂Equiv.Perm.uniformMeasure (Fin n) := by
            rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]
        _ = ∫ p, g i₁ p ∂((Equiv.Perm.uniformMeasure (Fin n)).map fun π ↦ π i₁) :=
            (integral_map (measurable_of_countable _).aemeasurable
              (measurable_of_countable _).aestronglyMeasurable).symm
        _ = (n : ℝ)⁻¹ * ∑ p : Fin n, g i₁ p := by
            rw [Equiv.Perm.map_apply_uniformMeasure i₁, TauCeti.Probability.integral_uniformOn_univ,
              smul_eq_mul, Fintype.card_fin]
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    have heq := congrArg ((n.factorial : ℝ) * ·) hmap
    rw [← mul_assoc, mul_inv_cancel₀ hnf0, one_mul, hfac] at heq
    rw [heq]; field_simp [hn0]
  have hsum : ∑ π : Equiv.Perm (Fin n), ∑ i₁ : Fin n, ∑ _i₂ : Fin n, g i₁ (π i₁) =
      (n.factorial : ℝ) * ∑ a : Fin n, ∑ p : Fin n, g a p := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hperm, ← mul_assoc]
    have hfac : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : n ≠ 0)
    simp_rw [hfac, ← Finset.mul_sum]
  rw [hsum]; field_simp [hn0, hnf0]

private lemma integral_permPairMeasure_apply_cross (hn : 1 ≤ n) (g : Fin n → Fin n → ℝ) :
    ∫ x, g x.2.1 (x.1 x.2.2) ∂(permPairMeasure n) =
      (∑ a : Fin n, ∑ p : Fin n, g a p) / (n : ℝ) ^ 2 := by
  rw [integral_permPairMeasure hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum_pi : ∀ π : Equiv.Perm (Fin n),
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, g i₁ (π i₂)) = ∑ a : Fin n, ∑ p : Fin n, g a p := fun π ↦
    Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp π (fun p ↦ g a p)
  simp_rw [hsum_pi, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn0, hnf0]

/-- Lemma `l7.1` (`(e7.6)`): absolute third-moment bound `E[|Ξ₁ - Ξ₁'|^3] ≤ 64 Λ / n^2`. -/
theorem integral_permWStatTerm_one_sub_abs_cube_le (hn : 1 ≤ n)
    (ξ₁ : (Fin 1 → Fin n) → (Fin 1 → Fin n) → ℝ) :
    ∫ x, |permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x)| ^ 3
      ∂(permPairMeasure n) ≤
      64 * (∑ i : Fin 1 → Fin n, ∑ p : Fin 1 → Fin n, |ξ₁ i p| ^ 3) / (n : ℝ) ^ 2 := by
  let g : Fin n → Fin n → ℝ := fun a p ↦ |ξ₁ (fun _ ↦ a) (fun _ ↦ p)| ^ 3
  have hΛ : ∑ a : Fin n, ∑ p : Fin n, g a p =
      ∑ i : Fin 1 → Fin n, ∑ p : Fin 1 → Fin n, |ξ₁ i p| ^ 3 := by
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm (fun i ↦ ∑ p, |ξ₁ i p| ^ 3)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm
      (fun p ↦ |ξ₁ ((Equiv.funUnique (Fin 1) (Fin n)).symm a) p| ^ 3)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hcube2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := fun u v hu hv ↦ by
    nlinarith [sq_nonneg (u - v), mul_nonneg (add_nonneg hu hv) (sq_nonneg (u - v))]
  have hpw : ∀ x : PermPairSpace n,
      |permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x)| ^ 3 ≤
        16 * (g x.2.1 (x.1 x.2.1) + g x.2.2 (x.1 x.2.2) +
          g x.2.1 (x.1 x.2.2) + g x.2.2 (x.1 x.2.1)) := by
    intro ⟨π, i₁, i₂⟩
    simp only [permPairPi₁_apply, permPairPi₂_apply, permWStatTerm_one_sub_swap]
    set a := ξ₁ (fun _ ↦ i₁) (fun _ ↦ π i₁); set b := ξ₁ (fun _ ↦ i₂) (fun _ ↦ π i₂)
    set c := ξ₁ (fun _ ↦ i₁) (fun _ ↦ π i₂); set d := ξ₁ (fun _ ↦ i₂) (fun _ ↦ π i₁)
    have htri : |a + b - c - d| ≤ |a| + |b| + (|c| + |d|) := by
      rw [show a + b - c - d = (a + b) + (-c + -d) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le a b)
        ((abs_add_le (-c) (-d)).trans_eq (by rw [abs_neg, abs_neg])))
    calc |a + b - c - d| ^ 3
        ≤ ((|a| + |b|) + (|c| + |d|)) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (by simpa [add_assoc] using htri) 3
      _ ≤ 4 * ((|a| + |b|) ^ 3 + (|c| + |d|) ^ 3) :=
          hcube2 _ _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ 4 * (4 * (|a| ^ 3 + |b| ^ 3) + 4 * (|c| ^ 3 + |d| ^ 3)) := by
          gcongr <;> exact hcube2 _ _ (abs_nonneg _) (abs_nonneg _)
      _ = 16 * (g i₁ (π i₁) + g i₂ (π i₂) + g i₁ (π i₂) + g i₂ (π i₁)) := by
          simp only [g, a, b, c, d]; ring
  have hmono := integral_mono (integrable_permPairMeasure _) (integrable_permPairMeasure _) hpw
  rw [integral_const_mul,
    integral_add (integrable_permPairMeasure _) (integrable_permPairMeasure _),
    integral_add (integrable_permPairMeasure _) (integrable_permPairMeasure _),
    integral_add (integrable_permPairMeasure _) (integrable_permPairMeasure _)] at hmono
  have ht2 : ∫ x : PermPairSpace n, g x.2.2 (x.1 x.2.2) ∂(permPairMeasure n) =
      (∑ a : Fin n, ∑ p : Fin n, g a p) / (n : ℝ) ^ 2 := by
    rw [integral_permPairMeasure hn]
    have hsw : ∑ π : Equiv.Perm (Fin n), ∑ i₁ : Fin n, ∑ i₂ : Fin n, g i₂ (π i₂) =
        ∑ π : Equiv.Perm (Fin n), ∑ i₁ : Fin n, ∑ i₂ : Fin n, g i₁ (π i₁) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsw, ← integral_permPairMeasure hn (fun x ↦ g x.2.1 (x.1 x.2.1))]
    exact integral_permPairMeasure_apply_self hn g
  have ht4 : ∫ x : PermPairSpace n, g x.2.2 (x.1 x.2.1) ∂(permPairMeasure n) =
      (∑ a : Fin n, ∑ p : Fin n, g a p) / (n : ℝ) ^ 2 := by
    rw [integral_permPairMeasure hn]
    have hsw : ∑ π : Equiv.Perm (Fin n), ∑ i₁ : Fin n, ∑ i₂ : Fin n, g i₂ (π i₁) =
        ∑ π : Equiv.Perm (Fin n), ∑ i₁ : Fin n, ∑ i₂ : Fin n, g i₁ (π i₂) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsw, ← integral_permPairMeasure hn (fun x ↦ g x.2.1 (x.1 x.2.2))]
    exact integral_permPairMeasure_apply_cross hn g
  rw [integral_permPairMeasure_apply_self hn g, ht2, integral_permPairMeasure_apply_cross hn g, ht4,
    hΛ] at hmono
  exact hmono.trans_eq (by ring)

end Lemma71

end Papers.arxiv_2205_00708
