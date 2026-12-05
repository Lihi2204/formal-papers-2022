module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.ModelIdentities
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Annealed Expectation Identities and Pareto Coordinate Reductions

This module establishes the measurability, integrability, and Fubini/conditioning identities
connecting expectations under the annealed random graph law `inhomogeneousGraphMeasure n α ε` to
integrals over the i.i.d. $\mathrm{Pareto}(1, \alpha)$ weight law `paretoWeightMeasure n α`, and
reduces single-coordinate, pair, triple, and leave-one/leave-two-out product expectations to
low-dimensional integrals over `paretoMeasure 1 α`.

## Source correspondence

- `RevisedversionOct2024.tex`: annealed expectations and
  conditional-independence Fubini steps used in Section 4 (`\label{ciao}`, `L649–809`), Section
  5 (wedges and triangles,
  `L911–915`, `L1055–1057`), and Section 6 (absence of dust, Proposition 4 / `\label{Th 3}`,
  `L1244–1250`).

## Formalization notes

None in these exact finite-$n$ annealed identities.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped Topology Finset ENNReal NNReal

/-! ### 1. Measurability and Annealed Disintegration -/

/-- Every subset of `SimpleGraph (Fin n)` is measurable. -/
lemma measurableSet_simpleGraph {n : ℕ} (s : Set (SimpleGraph (Fin n))) :
    MeasurableSet s :=
  (Set.toFinite s).measurableSet

/-- Every function out of `SimpleGraph (Fin n)` into a measurable space is measurable. -/
lemma measurable_simpleGraph_fun {n : ℕ} {α : Type*} [MeasurableSpace α]
    (f : SimpleGraph (Fin n) → α) : Measurable f :=
  fun s _ ↦ measurableSet_simpleGraph (f ⁻¹' s)

/-- Any real-valued function of the graph coordinate is integrable under the joint weight–graph
measure. -/
lemma integrable_simpleGraph_joint {n : ℕ} {α : ℝ} (hα : 0 < α) (ε : ℝ)
    (f : SimpleGraph (Fin n) → ℝ) :
    Integrable (fun p : (Fin n → ℝ) × SimpleGraph (Fin n) ↦ f p.2)
      (inhomogeneousGraphJointMeasure n α ε) := by
  have : IsProbabilityMeasure (inhomogeneousGraphJointMeasure n α ε) :=
    isProbabilityMeasure_inhomogeneousGraphJointMeasure n hα ε
  refine Integrable.of_bound
    ((measurable_simpleGraph_fun f).comp measurable_snd).aestronglyMeasurable
    (∑ G : SimpleGraph (Fin n), ‖f G‖) ?_
  refine ae_of_all _ fun p ↦ ?_
  exact Finset.single_le_sum (fun G _ ↦ norm_nonneg (f G)) (Finset.mem_univ p.2)

/-- Any real-valued function on `SimpleGraph (Fin n)` is integrable under the annealed graph
measure. -/
lemma integrable_inhomogeneousGraphMeasure {n : ℕ} {α : ℝ} (hα : 0 < α) (ε : ℝ)
    (f : SimpleGraph (Fin n) → ℝ) :
    Integrable f (inhomogeneousGraphMeasure n α ε) := by
  have : IsProbabilityMeasure (inhomogeneousGraphMeasure n α ε) :=
    isProbabilityMeasure_inhomogeneousGraphMeasure n hα ε
  refine Integrable.of_bound (measurable_simpleGraph_fun f).aestronglyMeasurable
    (∑ G : SimpleGraph (Fin n), ‖f G‖) ?_
  refine ae_of_all _ fun G ↦ ?_
  exact Finset.single_le_sum (fun H _ ↦ norm_nonneg (f H)) (Finset.mem_univ G)

/-- Tower-property disintegration of annealed graph expectations over the conditional graph measure
and the i.i.d. Pareto weight distribution. -/
theorem integral_inhomogeneousGraphMeasure_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (ε : ℝ)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(inhomogeneousGraphMeasure n α ε) =
      ∫ w, (∫ G, f G ∂(condGraphMeasure n ε w)) ∂(paretoWeightMeasure n α) := by
  have : IsProbabilityMeasure (paretoWeightMeasure n α) :=
    isProbabilityMeasure_paretoWeightMeasure n hα
  have hf := integrable_simpleGraph_joint hα ε f
  rw [inhomogeneousGraphJointMeasure_def] at hf
  rw [inhomogeneousGraphMeasure_def,
    integral_map measurable_snd.aemeasurable
      (measurable_simpleGraph_fun f).aestronglyMeasurable,
    inhomogeneousGraphJointMeasure_def, Measure.integral_compProd hf]
  simp_rw [inhomogeneousGraphKernel_apply]

/-- Disintegration of joint weight–graph expectations under `inhomogeneousGraphJointMeasure`. -/
theorem integral_inhomogeneousGraphJointMeasure_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (ε : ℝ)
    {f : (Fin n → ℝ) × SimpleGraph (Fin n) → ℝ}
    (hf : Integrable f (inhomogeneousGraphJointMeasure n α ε)) :
    ∫ p, f p ∂(inhomogeneousGraphJointMeasure n α ε) =
      ∫ w, (∫ G, f (w, G) ∂(condGraphMeasure n ε w)) ∂(paretoWeightMeasure n α) := by
  have : IsProbabilityMeasure (paretoWeightMeasure n α) :=
    isProbabilityMeasure_paretoWeightMeasure n hα
  rw [inhomogeneousGraphJointMeasure_def] at hf ⊢
  rw [Measure.integral_compProd hf]
  simp_rw [inhomogeneousGraphKernel_apply]

/-- Expresses the real-valued conditional probability of an event `s` as the conditional expectation
of its indicator. -/
theorem condGraphMeasure_real_eq_integral {n : ℕ} (ε : ℝ) (w : Fin n → ℝ)
    (s : Set (SimpleGraph (Fin n))) :
    (condGraphMeasure n ε w).real s =
      ∫ G, s.indicator (fun _ ↦ (1 : ℝ)) G ∂(condGraphMeasure n ε w) :=
  (integral_indicator_one (measurableSet_simpleGraph s)).symm

/-- Disintegrates the annealed real-valued probability of a graph event `s` over the Pareto weight
distribution. -/
theorem inhomogeneousGraphMeasure_real_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (ε : ℝ)
    (s : Set (SimpleGraph (Fin n))) :
    (inhomogeneousGraphMeasure n α ε).real s =
      ∫ w, (condGraphMeasure n ε w).real s ∂(paretoWeightMeasure n α) := by
  have hs := measurableSet_simpleGraph s
  rw [← integral_indicator_one hs, integral_inhomogeneousGraphMeasure_eq hα ε _]
  simp_rw [integral_indicator_one hs]

/-! ### 2. Almost-Everywhere Positivity and Coordinate Projections -/

private lemma integral_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hmap := hmp.map_eq
  rw [← integral_map hmp.measurable.aemeasurable (hmap ▸ hg), hmap]

/-- Almost surely under `paretoWeightMeasure n α`, every vertex fitness weight satisfies
`1 ≤ w i`. -/
lemma ae_paretoWeightMeasure_ge_one (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ w ∂(paretoWeightMeasure n α), ∀ i : Fin n, 1 ≤ w i := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hcoord : ∀ i : Fin n, ∀ᵐ w ∂(paretoWeightMeasure n α), 1 ≤ w i := by
    intro i
    have hmp : MeasurePreserving (fun w : Fin n → ℝ ↦ w i)
        (paretoWeightMeasure n α) (paretoMeasure 1 α) :=
      measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure 1 α) i
    exact hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  exact ae_all_iff.mpr hcoord

/-- Almost surely under `paretoWeightMeasure n α`, every vertex fitness weight is non-negative. -/
lemma ae_paretoWeightMeasure_nonneg (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ w ∂(paretoWeightMeasure n α), ∀ i : Fin n, 0 ≤ w i :=
  (ae_paretoWeightMeasure_ge_one n hα).mono fun _ hw i ↦ zero_le_one.trans (hw i)

/-- Single-coordinate evaluation is measure-preserving from `paretoWeightMeasure n α` to
`paretoMeasure 1 α`. -/
lemma measurePreserving_eval_paretoWeightMeasure (n : ℕ) {α : ℝ} (hα : 0 < α) (i : Fin n) :
    MeasurePreserving (fun w : Fin n → ℝ ↦ w i)
      (paretoWeightMeasure n α) (paretoMeasure 1 α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  exact measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure 1 α) i

/-- Distinct-pair evaluation is measure-preserving from `paretoWeightMeasure n α` to the product
of two `paretoMeasure 1 α` laws. -/
lemma measurePreserving_pair_paretoWeightMeasure (n : ℕ) {α : ℝ} (hα : 0 < α)
    {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun w : Fin n → ℝ ↦ (w i, w j))
      (paretoWeightMeasure n α) ((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  exact TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ paretoMeasure 1 α) hij

/-- Pairwise-distinct triple evaluation is measure-preserving from `paretoWeightMeasure n α` to
the three-fold product of `paretoMeasure 1 α`. -/
lemma measurePreserving_triple_paretoWeightMeasure (n : ℕ) {α : ℝ} (hα : 0 < α)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    MeasurePreserving (fun w : Fin n → ℝ ↦ (w i, w j, w k))
      (paretoWeightMeasure n α)
      ((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let idx : Fin 3 → Fin n := ![i, j, k]
  have hinj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [idx] at hab
    · rfl
    · exact absurd hab hij
    · exact absurd hab hik
    · exact absurd hab.symm hij
    · rfl
    · exact absurd hab hjk
    · exact absurd hab.symm hik
    · exact absurd hab.symm hjk
    · rfl
  let emb : Fin 3 ↪ Fin n := ⟨idx, hinj⟩
  have h1 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin n ↦ paretoMeasure 1 α) emb
  have h2 := TauCeti.measurePreserving_finThreeArrow (paretoMeasure 1 α)
  have heq : (⇑TauCeti.finThreeArrow ∘ fun x (a : Fin 3) ↦ x (emb a)) =
      fun w : Fin n → ℝ ↦ (w i, w j, w k) := by
    funext w
    simp [TauCeti.finThreeArrow_apply, emb, idx]
  rw [← heq]
  exact h2.comp h1

/-- Reduces a single-coordinate expectation under `paretoWeightMeasure n α` to an integral against
`paretoMeasure 1 α`. -/
theorem integral_paretoWeightMeasure_single {n : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin n)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (paretoMeasure 1 α)) :
    ∫ w, g (w i) ∂(paretoWeightMeasure n α) = ∫ x, g x ∂(paretoMeasure 1 α) :=
  integral_measurePreserving (measurePreserving_eval_paretoWeightMeasure n hα i) hg

/-- Reduces a two-coordinate expectation at distinct vertices `i ≠ j` under
`paretoWeightMeasure n α` to an integral against the product of two `paretoMeasure 1 α` laws. -/
theorem integral_paretoWeightMeasure_pair {n : ℕ} {α : ℝ} (hα : 0 < α)
    {i j : Fin n} (hij : i ≠ j) {g : ℝ → ℝ → ℝ}
    (hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) :
    ∫ w, g (w i) (w j) ∂(paretoWeightMeasure n α) =
      ∫ p : ℝ × ℝ, g p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) :=
  integral_measurePreserving (measurePreserving_pair_paretoWeightMeasure n hα hij) hg

/-- Reduces a three-coordinate expectation at pairwise distinct vertices `i, j, k` under
`paretoWeightMeasure n α` to an integral against the three-fold product of `paretoMeasure 1 α`. -/
theorem integral_paretoWeightMeasure_triple {n : ℕ} {α : ℝ} (hα : 0 < α)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {g : ℝ → ℝ → ℝ → ℝ}
    (hg : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      ((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α)))) :
    ∫ w, g (w i) (w j) (w k) ∂(paretoWeightMeasure n α) =
      ∫ p : ℝ × ℝ × ℝ, g p.1 p.2.1 p.2.2
        ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) :=
  integral_measurePreserving (measurePreserving_triple_paretoWeightMeasure n hα hij hik hjk) hg

/-! ### 3. Leave-One-Out and Leave-Two-Out Product Expectations -/

private lemma card_subtype_ne {n : ℕ} (i : Fin n) :
    Fintype.card {k : Fin n // k ≠ i} = n - 1 := by
  have hc := Fintype.card_subtype_compl (fun k : Fin n ↦ k = i)
  have h1 : Fintype.card {k : Fin n // k = i} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨i, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  rw [h1, Fintype.card_fin] at hc
  exact hc

private lemma card_subtype_ne_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card {m : {k : Fin n // k ≠ i} // m ≠ ⟨j, hij.symm⟩} = n - 2 := by
  let j₀ : {k : Fin n // k ≠ i} := ⟨j, hij.symm⟩
  have hc := Fintype.card_subtype_compl (fun m : {k : Fin n // k ≠ i} ↦ m = j₀)
  have h1 : Fintype.card {m : {k : Fin n // k ≠ i} // m = j₀} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨j₀, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  rw [h1, card_subtype_ne i] at hc
  omega

/-- Evaluates the Pareto weight expectation of a leave-one-out product `∏ j ≠ i, g (w i) (w j)`
as an outer integral over `x = w i` of the `(n - 1)`-st power of the inner expectation. -/
theorem integral_paretoWeightMeasure_erase_prod {n : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_bound : ∃ C : ℝ, ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ‖g x y‖ ≤ C) :
    ∫ w, (∏ j ∈ Finset.univ.erase i, g (w i) (w j)) ∂(paretoWeightMeasure n α) =
      ∫ x, (∫ y, g x y ∂(paretoMeasure 1 α)) ^ (n - 1) ∂(paretoMeasure 1 α) := by
  rcases hg_bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ‖g x y‖ ≤ C' := fun x y hx hy ↦
    (hC x y hx hy).trans (le_max_left C 0)
  let g' : ℝ → ℝ → ℝ := fun x y ↦ if 1 ≤ x ∧ 1 ≤ y then g x y else 0
  have hg'_meas : Measurable (fun p : ℝ × ℝ ↦ g' p.1 p.2) := by
    refine Measurable.ite ?_ hg_meas measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have hg'_bound : ∀ x y : ℝ, ‖g' x y‖ ≤ C' := by
    intro x y
    dsimp only [g']
    split_ifs with h
    · exact hC' x y h.1 h.2
    · rw [norm_zero]; exact le_max_right C 0
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let μ₀ := paretoMeasure 1 α
  let μ_rest : Measure ({k : Fin n // k ≠ i} → ℝ) := Measure.pi fun _ ↦ μ₀
  have : IsProbabilityMeasure μ_rest := by unfold μ_rest; infer_instance
  have hae_w : ∀ᵐ w ∂(paretoWeightMeasure n α),
      (∏ j ∈ Finset.univ.erase i, g (w i) (w j)) =
        ∏ j ∈ Finset.univ.erase i, g' (w i) (w j) := by
    refine (ae_paretoWeightMeasure_ge_one n hα).mono fun w hw ↦ ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [g', hw i, hw j]
  rw [integral_congr_ae hae_w]
  have hprod_sub : ∀ w : Fin n → ℝ,
      (∏ j ∈ Finset.univ.erase i, g' (w i) (w j)) =
        ∏ k : {k : Fin n // k ≠ i}, g' (w i) (w k.1) := fun w ↦
    Finset.prod_subtype (Finset.univ.erase i) (p := fun k ↦ k ≠ i) (by simp)
      (fun j ↦ g' (w i) (w j))
  simp_rw [hprod_sub]
  let F : ℝ × ({k : Fin n // k ≠ i} → ℝ) → ℝ :=
    fun p ↦ ∏ k : {k : Fin n // k ≠ i}, g' p.1 (p.2 k)
  have hF_meas : Measurable F := by
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    exact hg'_meas.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hF_bound : ∀ p, ‖F p‖ ≤ C' ^ (n - 1) := by
    intro p
    calc ‖F p‖ = ∏ k : {k : Fin n // k ≠ i}, ‖g' p.1 (p.2 k)‖ := norm_prod _ _
      _ ≤ ∏ _k : {k : Fin n // k ≠ i}, C' :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hg'_bound p.1 (p.2 k))
      _ = C' ^ Fintype.card {k : Fin n // k ≠ i} := by simp
      _ = C' ^ (n - 1) := by rw [card_subtype_ne i]
  have hF_int : Integrable F (μ₀.prod μ_rest) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (C' ^ (n - 1)) (ae_of_all _ hF_bound)
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ μ₀) i
  have hF_eq : ∀ w : Fin n → ℝ,
      (∏ k : {k : Fin n // k ≠ i}, g' (w i) (w k.1)) =
        F (Equiv.piSplitAt i (fun _ ↦ ℝ) w) := fun _ ↦ rfl
  simp_rw [hF_eq]
  rw [show paretoWeightMeasure n α = Measure.pi fun _ : Fin n ↦ μ₀ from rfl,
    integral_measurePreserving hsplit hF_int.aestronglyMeasurable, integral_prod F hF_int]
  have hinner : ∀ x : ℝ,
      (∫ v, F (x, v) ∂μ_rest) = (∫ y, g' x y ∂μ₀) ^ (n - 1) := by
    intro x
    change ∫ v : {k : Fin n // k ≠ i} → ℝ,
        (∏ k : {k : Fin n // k ≠ i}, g' x (v k)) ∂μ_rest = _
    rw [integral_fintype_prod_eq_prod (f := fun _ y ↦ g' x y), Finset.prod_const,
      Finset.card_univ, card_subtype_ne i]
  simp_rw [hinner]
  refine integral_congr_ae ?_
  refine (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun x hx ↦ ?_
  refine congrArg (· ^ (n - 1)) (integral_congr_ae ?_)
  exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun y hy ↦ by
    simp [g', hx, hy]

/-- Evaluates the Pareto weight expectation of a leave-two-out product at distinct vertices `i ≠ j`
as a two-dimensional integral over `(w i, w j)` with an `(n - 2)`-nd power of the remaining single-
coordinate integral. -/
theorem integral_paretoWeightMeasure_erase_two_prod {n : ℕ} {α : ℝ} (hα : 0 < α)
    {i j : Fin n} (hij : i ≠ j)
    {h : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hg_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2))
    (h_bound : ∃ C : ℝ, ∀ x y z : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ z → ‖h x y‖ ≤ C ∧ ‖g x y z‖ ≤ C) :
    ∫ w, h (w i) (w j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, g (w i) (w j) (w k) ∂(paretoWeightMeasure n α) =
      ∫ p : ℝ × ℝ, h p.1 p.2 *
          (∫ z, g p.1 p.2 z ∂(paretoMeasure 1 α)) ^ (n - 2)
        ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  rcases h_bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC'_h : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ‖h x y‖ ≤ C' := fun x y hx hy ↦
    (hC x y 1 hx hy le_rfl).1.trans (le_max_left C 0)
  have hC'_g : ∀ x y z : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ z → ‖g x y z‖ ≤ C' := fun x y z hx hy hz ↦
    (hC x y z hx hy hz).2.trans (le_max_left C 0)
  let h' : ℝ → ℝ → ℝ := fun x y ↦ if 1 ≤ x ∧ 1 ≤ y then h x y else 0
  let g' : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ if 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z then g x y z else 0
  have hh'_meas : Measurable (fun p : ℝ × ℝ ↦ h' p.1 p.2) := by
    refine Measurable.ite ?_ hh_meas measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have hg'_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ g' p.1 p.2.1 p.2.2) := by
    refine Measurable.ite ?_ hg_meas measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le measurable_const (measurable_snd.comp measurable_snd)))
  have hh'_bound : ∀ x y : ℝ, ‖h' x y‖ ≤ C' := by
    intro x y; dsimp only [h']; split_ifs with hxy
    · exact hC'_h x y hxy.1 hxy.2
    · rw [norm_zero]; exact le_max_right C 0
  have hg'_bound : ∀ x y z : ℝ, ‖g' x y z‖ ≤ C' := by
    intro x y z; dsimp only [g']; split_ifs with hxyz
    · exact hC'_g x y z hxyz.1 hxyz.2.1 hxyz.2.2
    · rw [norm_zero]; exact le_max_right C 0
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let μ₀ := paretoMeasure 1 α
  let j₀ : {k : Fin n // k ≠ i} := ⟨j, hij.symm⟩
  let μ_rest₁ : Measure ({k : Fin n // k ≠ i} → ℝ) := Measure.pi fun _ ↦ μ₀
  let μ_rest₂ : Measure ({m : {k : Fin n // k ≠ i} // m ≠ j₀} → ℝ) := Measure.pi fun _ ↦ μ₀
  have : IsProbabilityMeasure μ_rest₁ := by unfold μ_rest₁; infer_instance
  have : IsProbabilityMeasure μ_rest₂ := by unfold μ_rest₂; infer_instance
  have hae_w : ∀ᵐ w ∂(paretoWeightMeasure n α),
      h (w i) (w j) * ∏ k ∈ (Finset.univ.erase i).erase j, g (w i) (w j) (w k) =
        h' (w i) (w j) * ∏ k ∈ (Finset.univ.erase i).erase j, g' (w i) (w j) (w k) := by
    refine (ae_paretoWeightMeasure_ge_one n hα).mono fun w hw ↦ ?_
    have hheq : h (w i) (w j) = h' (w i) (w j) := by simp [h', hw i, hw j]
    rw [hheq]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [g', hw i, hw j, hw k]
  rw [integral_congr_ae hae_w]
  have hprod_sub : ∀ w : Fin n → ℝ,
      (∏ k ∈ (Finset.univ.erase i).erase j, g' (w i) (w j) (w k)) =
        ∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, g' (w i) (w j) (w m.1.1) := by
    intro w
    let S₁ : Finset {k : Fin n // k ≠ i} := Finset.univ.erase j₀
    have h1 : (∏ k ∈ (Finset.univ.erase i).erase j, g' (w i) (w j) (w k)) =
        ∏ k ∈ S₁, g' (w i) (w j) (w k.1) := by
      refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1⟩)
        (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun k hk ↦ ?_)
        (fun _ _ ↦ rfl)
      · exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩
      · exact ⟨k.1, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h),
          Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, Subtype.ext rfl⟩
    rw [h1, Finset.prod_subtype S₁ (p := fun m ↦ m ≠ j₀) (by simp [S₁])
      (fun k ↦ g' (w i) (w j) (w k.1))]
  simp_rw [hprod_sub]
  let F₁ : ℝ × ({k : Fin n // k ≠ i} → ℝ) → ℝ := fun p ↦
    h' p.1 (p.2 j₀) *
      ∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, g' p.1 (p.2 j₀) (p.2 m.1)
  have hF₁_meas : Measurable F₁ := by
    refine (hh'_meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply j₀).comp measurable_snd))).mul
      (Finset.measurable_prod _ fun m _ ↦ ?_)
    let φ : ℝ × ({k : Fin n // k ≠ i} → ℝ) → ℝ × ℝ × ℝ :=
      fun p ↦ (p.1, (p.2 j₀, p.2 m.1))
    have hφ : Measurable φ := measurable_fst.prodMk
      (((measurable_pi_apply j₀).comp measurable_snd).prodMk
        ((measurable_pi_apply m.1).comp measurable_snd))
    exact hg'_meas.comp hφ
  have hF₁_bound : ∀ p, ‖F₁ p‖ ≤ C' * C' ^ (n - 2) := by
    intro p
    rw [norm_mul]
    refine mul_le_mul (hh'_bound _ _) ?_ (norm_nonneg _)
      ((norm_nonneg (h' p.1 (p.2 j₀))).trans (hh'_bound _ _))
    calc ‖∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, g' p.1 (p.2 j₀) (p.2 m.1)‖
        = ∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, ‖g' p.1 (p.2 j₀) (p.2 m.1)‖ :=
          norm_prod _ _
      _ ≤ ∏ _m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, C' :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hg'_bound _ _ _)
      _ = C' ^ (n - 2) := by
          rw [Finset.prod_const, Finset.card_univ, card_subtype_ne_two hij]
  have hF₁_int : Integrable F₁ (μ₀.prod μ_rest₁) :=
    Integrable.of_bound hF₁_meas.aestronglyMeasurable (C' * C' ^ (n - 2))
      (ae_of_all _ hF₁_bound)
  have hsplit₁ := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ μ₀) i
  have hF₁_eq : ∀ w : Fin n → ℝ,
      h' (w i) (w j) *
          (∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, g' (w i) (w j) (w m.1.1)) =
        F₁ (Equiv.piSplitAt i (fun _ ↦ ℝ) w) := fun _ ↦ rfl
  simp_rw [hF₁_eq]
  rw [show paretoWeightMeasure n α = Measure.pi fun _ : Fin n ↦ μ₀ from rfl,
    integral_measurePreserving hsplit₁ hF₁_int.aestronglyMeasurable, integral_prod F₁ hF₁_int]
  have hsplit₂ := TauCeti.measurePreserving_piSplitAt
    (fun _ : {k : Fin n // k ≠ i} ↦ μ₀) j₀
  have hinner₁ : ∀ x : ℝ, (∫ v, F₁ (x, v) ∂μ_rest₁) =
      ∫ y, h' x y * (∫ z, g' x y z ∂μ₀) ^ (n - 2) ∂μ₀ := by
    intro x
    let F₂ : ℝ × ({m : {k : Fin n // k ≠ i} // m ≠ j₀} → ℝ) → ℝ := fun q ↦
      h' x q.1 * ∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, g' x q.1 (q.2 m)
    have hF₂_meas : Measurable F₂ := by
      refine (hh'_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (Finset.measurable_prod _ fun m _ ↦ ?_)
      let ψ : ℝ × ({m : {k : Fin n // k ≠ i} // m ≠ j₀} → ℝ) → ℝ × ℝ × ℝ :=
        fun q ↦ (x, (q.1, q.2 m))
      have hψ : Measurable ψ := measurable_const.prodMk
        (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd))
      exact hg'_meas.comp hψ
    have hF₂_bound : ∀ q, ‖F₂ q‖ ≤ C' * C' ^ (n - 2) := by
      intro q
      rw [norm_mul]
      refine mul_le_mul (hh'_bound _ _) ?_ (norm_nonneg _)
        ((norm_nonneg (h' x q.1)).trans (hh'_bound _ _))
      calc ‖∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, g' x q.1 (q.2 m)‖
          = ∏ m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, ‖g' x q.1 (q.2 m)‖ := norm_prod _ _
        _ ≤ ∏ _m : {m : {k : Fin n // k ≠ i} // m ≠ j₀}, C' :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hg'_bound _ _ _)
        _ = C' ^ (n - 2) := by
            rw [Finset.prod_const, Finset.card_univ, card_subtype_ne_two hij]
    have hF₂_int : Integrable F₂ (μ₀.prod μ_rest₂) :=
      Integrable.of_bound hF₂_meas.aestronglyMeasurable (C' * C' ^ (n - 2))
        (ae_of_all _ hF₂_bound)
    have hF₂_eq : ∀ v : {k : Fin n // k ≠ i} → ℝ,
        F₁ (x, v) = F₂ (Equiv.piSplitAt j₀ (fun _ ↦ ℝ) v) := fun _ ↦ rfl
    simp_rw [hF₂_eq]
    rw [show μ_rest₁ = Measure.pi fun _ : {k : Fin n // k ≠ i} ↦ μ₀ from rfl,
      integral_measurePreserving hsplit₂ hF₂_int.aestronglyMeasurable, integral_prod F₂ hF₂_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F₂]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (f := fun _ z ↦ g' x y z),
      Finset.prod_const, Finset.card_univ, card_subtype_ne_two hij]
  simp_rw [hinner₁]
  let G_out : ℝ × ℝ → ℝ := fun p ↦ h' p.1 p.2 * (∫ z, g' p.1 p.2 z ∂μ₀) ^ (n - 2)
  have hG_meas : StronglyMeasurable G_out := by
    have hI_meas : Measurable (fun p : ℝ × ℝ ↦ ∫ z, g' p.1 p.2 z ∂μ₀) := by
      refine MeasureTheory.StronglyMeasurable.measurable ?_
      exact StronglyMeasurable.integral_prod_right
        (hg'_meas.stronglyMeasurable.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact (hh'_meas.mul (hI_meas.pow_const (n - 2))).stronglyMeasurable
  have hG_bound : ∀ p : ℝ × ℝ, ‖G_out p‖ ≤ C' * C' ^ (n - 2) := by
    intro p
    rw [norm_mul, norm_pow]
    refine mul_le_mul (hh'_bound _ _) (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg (h' p.1 p.2)).trans (hh'_bound _ _))
    calc ‖∫ z, g' p.1 p.2 z ∂μ₀‖ ≤ ∫ z, ‖g' p.1 p.2 z‖ ∂μ₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, C' ∂μ₀ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const C') (ae_of_all _ fun z ↦ hg'_bound _ _ z)
      _ = C' := by simp
  have hG_int : Integrable G_out (μ₀.prod μ₀) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable (C' * C' ^ (n - 2)) (ae_of_all _ hG_bound)
  rw [← integral_prod G_out hG_int]
  refine integral_congr_ae ?_
  have hae₁ := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  have hae_pair : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 1 ≤ p.1 ∧ 1 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae hae₁ |>.and
      ((Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae hae₁)
  refine hae_pair.mono fun p hp ↦ ?_
  dsimp only [G_out]
  have hheq : h' p.1 p.2 = h p.1 p.2 := by simp [h', hp.1, hp.2]
  rw [hheq]
  exact congrArg (h p.1 p.2 * · ^ (n - 2)) (integral_congr_ae
    ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun z hz ↦ by
      simp [g', hp.1, hp.2, hz]))

/-! ### 4. Annealed Observable Expectations -/

/-- Annealed expectation of the single edge indicator $a_{ij}$ for distinct vertices $i \ne j$. -/
theorem integral_inhomogeneousGraphMeasure_edgeInd {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) {i j : Fin n} (hij : i ≠ j) :
    ∫ G, edgeInd G i j ∂(inhomogeneousGraphMeasure n α ε) =
      ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ edgeInd G i j)]
  have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
      (∫ G, edgeInd G i j ∂(condGraphMeasure n ε w)) = edgeConnProb ε (w i) (w j) :=
    (ae_paretoWeightMeasure_nonneg n hα).mono fun w hw ↦
      integral_condGraphMeasure_edgeInd hε hw hij
  rw [integral_congr_ae hae]
  refine integral_paretoWeightMeasure_pair hα hij ?_
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ edgeConnProb ε p.1 p.2) := by
    simp only [edgeConnProb_apply]; fun_prop
  exact hmeas.aestronglyMeasurable

/-- Annealed expected degree $\mathbf{E}[D_n(i)]$ expressed as $(n - 1)$ times the two-vertex
annealed connection probability. -/
theorem integral_inhomogeneousGraphMeasure_vertexDegree {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin n) :
    ∫ G, (vertexDegree G i : ℝ) ∂(inhomogeneousGraphMeasure n α ε) =
      ((n - 1 : ℕ) : ℝ) *
        ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  simp_rw [vertexDegree_cast_eq_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
  have hsum : ∑ j ∈ Finset.univ.erase i,
        ∫ G, edgeInd G i j ∂(inhomogeneousGraphMeasure n α ε) =
      ∑ _j ∈ Finset.univ.erase i,
        ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact integral_inhomogeneousGraphMeasure_edgeInd hα hε (Finset.ne_of_mem_erase hj).symm
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin, nsmul_eq_mul]

/-- Annealed probability generating function $\mathbf{E}[t^{D_n(i)}]$ of the degree of vertex
$i$. -/
theorem integral_inhomogeneousGraphMeasure_degree_pgf {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin n) (t : ℝ) :
    ∫ G, t ^ vertexDegree G i ∂(inhomogeneousGraphMeasure n α ε) =
      ∫ x, (∫ y, ((1 - t) * Real.exp (-ε * x * y) + t) ∂(paretoMeasure 1 α)) ^ (n - 1)
        ∂(paretoMeasure 1 α) := by
  rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ t ^ vertexDegree G i)]
  have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
      (∫ G, t ^ vertexDegree G i ∂(condGraphMeasure n ε w)) =
        ∏ j ∈ Finset.univ.erase i, ((1 - t) * Real.exp (-ε * w i * w j) + t) :=
    (ae_paretoWeightMeasure_nonneg n hα).mono fun w hw ↦
      integral_condGraphMeasure_degree_pgf hε hw i t
  rw [integral_congr_ae hae]
  refine integral_paretoWeightMeasure_erase_prod hα i
    (g := fun x y ↦ (1 - t) * Real.exp (-ε * x * y) + t) (by fun_prop) ⟨|1 - t| + |t|, ?_⟩
  intro x y hx hy
  have hxy : 0 ≤ ε * x * y :=
    mul_nonneg (mul_nonneg hε (zero_le_one.trans hx)) (zero_le_one.trans hy)
  have hexp : ‖Real.exp (-ε * x * y)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    linarith
  calc ‖(1 - t) * Real.exp (-ε * x * y) + t‖
      ≤ ‖(1 - t) * Real.exp (-ε * x * y)‖ + ‖t‖ := norm_add_le _ _
    _ = |1 - t| * ‖Real.exp (-ε * x * y)‖ + |t| := by simp [Real.norm_eq_abs]
    _ ≤ |1 - t| * 1 + |t| := by gcongr
    _ = |1 - t| + |t| := by ring

/-- Annealed joint probability generating function $\mathbf{E}[t^{D_n(i)} s^{D_n(j)}]$ of the
degrees of two distinct vertices $i \ne j$. -/
theorem integral_inhomogeneousGraphMeasure_joint_degree_pgf {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) {i j : Fin n} (hij : i ≠ j) (t s : ℝ) :
    ∫ G, t ^ vertexDegree G i * s ^ vertexDegree G j ∂(inhomogeneousGraphMeasure n α ε) =
      ∫ p : ℝ × ℝ,
        ((1 - t * s) * Real.exp (-ε * p.1 * p.2) + t * s) *
          (∫ z, ((1 - t) * Real.exp (-ε * p.1 * z) + t) *
              ((1 - s) * Real.exp (-ε * p.2 * z) + s) ∂(paretoMeasure 1 α)) ^ (n - 2)
        ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  rw [integral_inhomogeneousGraphMeasure_eq hα ε
    (fun G ↦ t ^ vertexDegree G i * s ^ vertexDegree G j)]
  have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
      (∫ G, t ^ vertexDegree G i * s ^ vertexDegree G j ∂(condGraphMeasure n ε w)) =
        ((1 - t * s) * Real.exp (-ε * w i * w j) + t * s) *
          ∏ k ∈ (Finset.univ.erase i).erase j,
            (((1 - t) * Real.exp (-ε * w i * w k) + t) *
              ((1 - s) * Real.exp (-ε * w j * w k) + s)) :=
    (ae_paretoWeightMeasure_nonneg n hα).mono fun w hw ↦
      integral_condGraphMeasure_joint_degree_pgf hε hw hij t s
  rw [integral_congr_ae hae]
  let B : ℝ := max (|1 - t * s| + |t * s|) ((|1 - t| + |t|) * (|1 - s| + |s|))
  refine integral_paretoWeightMeasure_erase_two_prod hα hij
    (h := fun x y ↦ (1 - t * s) * Real.exp (-ε * x * y) + t * s)
    (g := fun x y z ↦ ((1 - t) * Real.exp (-ε * x * z) + t) *
      ((1 - s) * Real.exp (-ε * y * z) + s))
    (by fun_prop) (by fun_prop) ⟨B, ?_⟩
  intro x y z hx hy hz
  have h1 : ∀ u v a : ℝ, 1 ≤ u → 1 ≤ v →
      ‖(1 - a) * Real.exp (-ε * u * v) + a‖ ≤ |1 - a| + |a| := by
    intro u v a hu hv
    have huv : 0 ≤ ε * u * v :=
      mul_nonneg (mul_nonneg hε (zero_le_one.trans hu)) (zero_le_one.trans hv)
    have hexp : ‖Real.exp (-ε * u * v)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith
    calc ‖(1 - a) * Real.exp (-ε * u * v) + a‖
        ≤ |1 - a| * ‖Real.exp (-ε * u * v)‖ + |a| :=
          (norm_add_le _ _).trans (by simp [Real.norm_eq_abs])
      _ ≤ |1 - a| + |a| := by nlinarith [abs_nonneg (1 - a)]
  refine ⟨(h1 x y (t * s) hx hy).trans (le_max_left _ _), ?_⟩
  rw [norm_mul]
  exact (mul_le_mul (h1 x z t hx hz) (h1 y z s hy hz) (norm_nonneg _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (le_max_right _ _)

/-- Annealed expected number of wedges $\mathbf{E}[\mathbb{W}_n(i)]$ centered at vertex $i$. -/
theorem integral_inhomogeneousGraphMeasure_vertexWedges {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin n) :
    ∫ G, vertexWedges G i ∂(inhomogeneousGraphMeasure n α ε) =
      ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / 2 *
        ∫ p : ℝ × ℝ × ℝ, edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2
          ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) := by
  simp_rw [vertexWedges_apply, integral_const_mul]
  rw [integral_finsetSum _ fun j _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
  have hsum1 : ∑ j ∈ Finset.univ.erase i,
        ∫ G, (∑ k ∈ (Finset.univ.erase i).erase j, edgeInd G i j * edgeInd G i k)
          ∂(inhomogeneousGraphMeasure n α ε) =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∫ G, edgeInd G i j * edgeInd G i k ∂(inhomogeneousGraphMeasure n α ε) :=
    Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum _ fun k _ ↦ integrable_inhomogeneousGraphMeasure hα ε _
  rw [hsum1]
  let I : ℝ := ∫ p : ℝ × ℝ × ℝ, edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2
    ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α)))
  have hterm : ∀ j ∈ Finset.univ.erase i, ∀ k ∈ (Finset.univ.erase i).erase j,
      ∫ G, edgeInd G i j * edgeInd G i k ∂(inhomogeneousGraphMeasure n α ε) = I := by
    intro j hj k hk
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ edgeInd G i j * edgeInd G i k)]
    have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
        (∫ G, edgeInd G i j * edgeInd G i k ∂(condGraphMeasure n ε w)) =
          edgeConnProb ε (w i) (w j) * edgeConnProb ε (w i) (w k) :=
      (ae_paretoWeightMeasure_nonneg n hα).mono fun w hw ↦
        integral_condGraphMeasure_wedge_prod hε hw hij hik hjk
    rw [integral_congr_ae hae]
    refine integral_paretoWeightMeasure_triple hα hij hik hjk
      (g := fun x y z ↦ edgeConnProb ε x y * edgeConnProb ε x z) ?_
    have hmeas : Measurable (fun p : ℝ × ℝ × ℝ ↦
        edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2) := by
      simp only [edgeConnProb_apply]; fun_prop
    exact hmeas.aestronglyMeasurable
  have hsum2 : (∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∫ G, edgeInd G i j * edgeInd G i k ∂(inhomogeneousGraphMeasure n α ε)) =
      ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) * I := by
    calc ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∫ G, edgeInd G i j * edgeInd G i k ∂(inhomogeneousGraphMeasure n α ε)
        = ∑ j ∈ Finset.univ.erase i, ∑ _k ∈ (Finset.univ.erase i).erase j, I := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ hterm j hj k hk
      _ = ∑ j ∈ Finset.univ.erase i, ((n - 2 : ℕ) : ℝ) * I := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem hj,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.sub_sub,
            nsmul_eq_mul]
      _ = ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) * I := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
            nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  rw [hsum2]
  ring

/-- Annealed expected number of triangles $\mathbf{E}[\Delta_n(i)]$ containing vertex $i$. -/
theorem integral_inhomogeneousGraphMeasure_vertexTriangles {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin n) :
    ∫ G, vertexTriangles G i ∂(inhomogeneousGraphMeasure n α ε) =
      ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / 6 *
        ∫ p : ℝ × ℝ × ℝ,
          edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2
          ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) := by
  simp_rw [vertexTriangles_apply, integral_const_mul]
  rw [integral_finsetSum _ fun j _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
  have hsum1 : ∑ j ∈ Finset.univ.erase i,
        ∫ G, (∑ k ∈ (Finset.univ.erase i).erase j,
            edgeInd G i j * edgeInd G i k * edgeInd G j k)
          ∂(inhomogeneousGraphMeasure n α ε) =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∫ G, edgeInd G i j * edgeInd G i k * edgeInd G j k
          ∂(inhomogeneousGraphMeasure n α ε) :=
    Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum _ fun k _ ↦ integrable_inhomogeneousGraphMeasure hα ε _
  rw [hsum1]
  let I : ℝ := ∫ p : ℝ × ℝ × ℝ,
    edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2
    ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α)))
  have hterm : ∀ j ∈ Finset.univ.erase i, ∀ k ∈ (Finset.univ.erase i).erase j,
      ∫ G, edgeInd G i j * edgeInd G i k * edgeInd G j k
        ∂(inhomogeneousGraphMeasure n α ε) = I := by
    intro j hj k hk
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [integral_inhomogeneousGraphMeasure_eq hα ε
      (fun G ↦ edgeInd G i j * edgeInd G i k * edgeInd G j k)]
    have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
        (∫ G, edgeInd G i j * edgeInd G i k * edgeInd G j k ∂(condGraphMeasure n ε w)) =
          edgeConnProb ε (w i) (w j) * edgeConnProb ε (w i) (w k) *
            edgeConnProb ε (w j) (w k) :=
      (ae_paretoWeightMeasure_nonneg n hα).mono fun w hw ↦
        integral_condGraphMeasure_triangle_prod hε hw hij hik hjk
    rw [integral_congr_ae hae]
    refine integral_paretoWeightMeasure_triple hα hij hik hjk
      (g := fun x y z ↦ edgeConnProb ε x y * edgeConnProb ε x z * edgeConnProb ε y z) ?_
    have hmeas : Measurable (fun p : ℝ × ℝ × ℝ ↦
        edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2) := by
      simp only [edgeConnProb_apply]; fun_prop
    exact hmeas.aestronglyMeasurable
  have hsum2 : (∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∫ G, edgeInd G i j * edgeInd G i k * edgeInd G j k
          ∂(inhomogeneousGraphMeasure n α ε)) =
      ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) * I := by
    calc ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∫ G, edgeInd G i j * edgeInd G i k * edgeInd G j k
            ∂(inhomogeneousGraphMeasure n α ε)
        = ∑ j ∈ Finset.univ.erase i, ∑ _k ∈ (Finset.univ.erase i).erase j, I := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ hterm j hj k hk
      _ = ∑ j ∈ Finset.univ.erase i, ((n - 2 : ℕ) : ℝ) * I := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem hj,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.sub_sub,
            nsmul_eq_mul]
      _ = ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) * I := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
            nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  rw [hsum2]
  ring

/-- Annealed expected total number of triangles
$\mathbf{E}[\Delta_n] = \sum_{i} \mathbf{E}[\Delta_n(i)]$. -/
theorem integral_inhomogeneousGraphMeasure_totalTriangles {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ε) =
      ((n : ℝ) * ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ)) / 6 *
        ∫ p : ℝ × ℝ × ℝ,
          edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2
          ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) := by
  simp_rw [totalTriangles_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
  simp_rw [integral_inhomogeneousGraphMeasure_vertexTriangles hα hε]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Annealed expected number of isolated vertices $\mathbf{E}[N_0]$ expressed via the inner
exponential moment under `paretoMeasure 1 α`. -/
theorem integral_inhomogeneousGraphMeasure_isolatedVertexCount {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α ε) =
      (n : ℝ) * ∫ x, (∫ y, Real.exp (-ε * x * y) ∂(paretoMeasure 1 α)) ^ (n - 1)
        ∂(paretoMeasure 1 α) := by
  have hrew : ∀ G : SimpleGraph (Fin n),
      (isolatedVertexCount G : ℝ) =
        ∑ i : Fin n, if vertexDegree G i = 0 then (1 : ℝ) else 0 := by
    intro G
    classical
    simp only [isolatedVertexCount_apply, vertexDegree_apply, Finset.sum_boole]
  simp_rw [hrew]
  rw [integral_finsetSum _ fun i _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
  have hterm : ∀ i : Fin n,
      ∫ G, (if vertexDegree G i = 0 then (1 : ℝ) else 0) ∂(inhomogeneousGraphMeasure n α ε) =
        ∫ x, (∫ y, Real.exp (-ε * x * y) ∂(paretoMeasure 1 α)) ^ (n - 1)
          ∂(paretoMeasure 1 α) := by
    intro i
    rw [integral_inhomogeneousGraphMeasure_eq hα ε _]
    have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
        (∫ G, (if vertexDegree G i = 0 then (1 : ℝ) else 0) ∂(condGraphMeasure n ε w)) =
          ∏ j ∈ Finset.univ.erase i, Real.exp (-ε * w i * w j) :=
      (ae_paretoWeightMeasure_nonneg n hα).mono fun w hw ↦
        integral_condGraphMeasure_isolated hε hw i
    rw [integral_congr_ae hae]
    refine integral_paretoWeightMeasure_erase_prod hα i
      (g := fun x y ↦ Real.exp (-ε * x * y)) (by fun_prop) ⟨1, fun x y hx hy ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hxy : 0 ≤ ε * x * y :=
      mul_nonneg (mul_nonneg hε (zero_le_one.trans hx)) (zero_le_one.trans hy)
    linarith
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-! ### 5. Pareto Lebesgue Integral Reduction -/

/-- Rewrites an expectation against `paretoMeasure 1 α` as a Lebesgue integral over
`Set.Ioi 1` with density $\alpha x^{-(\alpha + 1)}$. -/
theorem integral_paretoMeasure_one_alpha_eq {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ x, f x ∂(paretoMeasure 1 α) =
      ∫ x in Set.Ioi (1 : ℝ), f x * (α * x ^ (-(α + 1))) := by
  rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα.le f]
  have hsplit : (∫ x, paretoPDFReal 1 α x • f x) =
      ∫ x in Set.Ici (1 : ℝ), paretoPDFReal 1 α x • f x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    have hxlt : x < 1 := lt_of_not_ge hx
    have hpdf : paretoPDFReal 1 α x = 0 := by
      simp only [paretoPDFReal, hxlt.not_ge, ↓reduceIte]
    simp [hpdf]
  rw [hsplit, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
  simp only [paretoPDFReal, hx1, ↓reduceIte, one_rpow, mul_one, smul_eq_mul, mul_comm]

end Papers.arxiv_2212_08462
