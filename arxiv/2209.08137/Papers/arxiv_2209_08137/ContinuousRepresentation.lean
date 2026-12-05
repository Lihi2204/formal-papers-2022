module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Monetary Utility Functions
   on $C_b(X)$ Spaces", arXiv:2209.08137, https://arxiv.org/abs/2209.08137. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2209_08137.Basic
public import Papers.arxiv_2209_08137.Coherent
public import Papers.arxiv_2209_08137.UnboundedContinuous

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences

/-!
# Representation of Coherent Monetary Utility Functions on $C(X)$

This module formalizes Theorem 2 (Section 1, lines 200–207) and Theorem 5 (Section 7,
lines 390–411) of Freddy Delbaen's *"Monetary Utility Functions on $C_b(X)$ Spaces"*
(`arXiv:2209.08137`), proving that every coherent monetary utility function $u : C(X, \mathbb{R})
\to \mathbb{R}$ on a Polish space $X$ admits a compactly supported dual representation: there exist
a compact subset $L \subseteq X$ and a nonempty set $\mathcal{S}$ of Borel probability measures on
$X$ whose weak$^*$ image in `WeakDual ℝ (X →ᵇ ℝ)` is convex, such that every $\mu \in \mathcal{S}$
is supported in $L$ (`(μ : Measure X) L = 1`), every $f \in C(X, \mathbb{R})$ is $\mu$-integrable
for all $\mu \in \mathcal{S}$, and
$$
u(f) = \inf_{\mu \in \mathcal{S}} \int_X f\,d\mu \qquad \text{for all } f \in C(X, \mathbb{R}).
$$

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_08137.coherent_continuous_representation_compact_support`: Theorem 2
  (Section 1) and Theorem 5 (Section 7), establishing the compactly supported probability-measure
  representation for every coherent monetary utility function on `C(X, ℝ)` over a Polish space `X`.

## Source correspondence

- Section 1, Theorem 2 (`main.tex`, lines 200–207) and Section 7,
  Theorem 5 (`main.tex`, lines 390–411):
  `coherent_continuous_representation_compact_support`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_08137

section Helpers

/-- Truncation of a continuous function `f : C(X, ℝ)` below at `-(n : ℝ)`, producing an element
of `X →ᵇ ℝ` when `f` is bounded above. -/
private def truncBelowBcf {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) {M : ℝ}
    (hfM : ∀ x, f x ≤ M) (n : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max (f x) (-(n : ℝ)))
    (f.continuous.max continuous_const)
    (max |M| (n : ℝ))
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hlow : -max |M| (n : ℝ) ≤ max (f x) (-(n : ℝ)) :=
        le_trans (neg_le_neg (le_max_right |M| (n : ℝ))) (le_max_right (f x) (-(n : ℝ)))
      have hhigh : max (f x) (-(n : ℝ)) ≤ max |M| (n : ℝ) := by
        refine max_le ?_ ?_
        · exact (hfM x).trans ((le_abs_self M).trans (le_max_left |M| (n : ℝ)))
        · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have h1 : -(n : ℝ) ≤ (n : ℝ) := by linarith
          exact h1.trans (le_max_right |M| (n : ℝ))
      exact ⟨hlow, hhigh⟩)

private theorem truncBelowBcf_apply {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) {M : ℝ}
    (hfM : ∀ x, f x ≤ M) (n : ℕ) (x : X) :
    truncBelowBcf f hfM n x = max (f x) (-(n : ℝ)) :=
  rfl

private theorem truncBelowBcf_antitone {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) {M : ℝ}
    (hfM : ∀ x, f x ≤ M) :
    Antitone (truncBelowBcf f hfM) := by
  intro m n hmn x
  exact max_le_max_left (f x) (neg_le_neg (Nat.cast_le.mpr hmn))

private theorem truncBelowBcf_tendsto {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) {M : ℝ}
    (hfM : ∀ x, f x ≤ M) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ truncBelowBcf f hfM n x) Filter.atTop (nhds (f x)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-f x)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  simp only [truncBelowBcf_apply]
  have hle : -(n : ℝ) ≤ f x := by
    have h1 : -f x < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    linarith
  exact max_eq_left hle

/-- If `u : C(X, ℝ) → ℝ` satisfies `IsConcaveMonetaryContinuous u` and `S₀` represents its
restriction `restrictToBoundedContinuous u` on `X →ᵇ ℝ`, then every `f : C(X, ℝ)` bounded above
is `μ`-integrable for all `μ ∈ S₀` and satisfies `u f = sInf ((fun μ ↦ ∫ x, f x ∂μ) '' S₀)`. -/
private theorem integrable_and_eq_sInf_of_bddAbove
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {u : C(X, ℝ) → ℝ} (hu : IsConcaveMonetaryContinuous u)
    {S₀ : Set (ProbabilityMeasure X)} (hS₀_ne : S₀.Nonempty)
    (hrep_bcf : ∀ g : X →ᵇ ℝ,
      restrictToBoundedContinuous u g =
        sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, g x ∂μ) '' S₀))
    {f : C(X, ℝ)} {M : ℝ} (hfM : ∀ x, f x ≤ M) :
    (∀ μ ∈ S₀, Integrable f (μ : Measure X)) ∧
      u f = sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S₀) := by
  have hfatou : HasFatouPropertyContinuous u :=
    hasFatouPropertyContinuous_of_isConcaveMonetaryContinuous hu
  let fn : ℕ → X →ᵇ ℝ := truncBelowBcf f hfM
  have hfn_anti : Antitone fn := truncBelowBcf_antitone f hfM
  have hfn_tend : ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ fn n x) Filter.atTop (nhds (f x)) :=
    truncBelowBcf_tendsto f hfM
  have hu_fn_tend : Filter.Tendsto (fun n : ℕ ↦ u (fn n).toContinuousMap) Filter.atTop
      (nhds (u f)) :=
    hfatou (fun n ↦ (fn n).toContinuousMap) f
      (fun m n hmn x ↦ hfn_anti hmn x) hfn_tend
  have hfn_ge_f : ∀ (n : ℕ) (x : X), f x ≤ fn n x := fun _ _ ↦ le_max_left _ _
  have hu_le_fn : ∀ n : ℕ, u f ≤ restrictToBoundedContinuous u (fn n) := fun n ↦
    hu.monotone f (fn n).toContinuousMap (hfn_ge_f n)
  have hu_le_int_fn : ∀ (μ : ProbabilityMeasure X) (hμ : μ ∈ S₀) (n : ℕ),
      u f ≤ ∫ x, fn n x ∂μ := by
    intro μ hμ n
    have hbdd : BddBelow ((fun ν : ProbabilityMeasure X ↦ ∫ x, fn n x ∂ν) '' S₀) := by
      refine ⟨-‖fn n‖, ?_⟩
      rintro _ ⟨ν, -, rfl⟩
      have habs : |∫ x, fn n x ∂ν| ≤ ‖fn n‖ := by
        calc |∫ x, fn n x ∂ν|
          _ ≤ ∫ x, |fn n x| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _ : X, ‖fn n‖ ∂ν :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const ‖fn n‖) (ae_of_all _ fun x ↦ (fn n).norm_coe_le_norm x)
          _ = ‖fn n‖ := by simp
      exact (abs_le.mp habs).1
    have hle_sInf : restrictToBoundedContinuous u (fn n) ≤ ∫ x, fn n x ∂μ := by
      rw [hrep_bcf (fn n)]
      exact csInf_le hbdd ⟨μ, hμ, rfl⟩
    exact (hu_le_fn n).trans hle_sInf
  let M' : ℝ := max M 0
  have hint_and_tend : ∀ μ ∈ S₀,
      Integrable f (μ : Measure X) ∧
        Filter.Tendsto (fun n : ℕ ↦ ∫ x, fn n x ∂μ) Filter.atTop (nhds (∫ x, f x ∂μ)) := by
    intro μ hμ
    let gn : ℕ → X → ℝ := fun n x ↦ M' - fn n x
    let g : X → ℝ := fun x ↦ M' - f x
    have hgn_meas : ∀ n : ℕ, Measurable (gn n) := fun n ↦
      measurable_const.sub (fn n).continuous.measurable
    have hg_meas : Measurable g := measurable_const.sub f.continuous.measurable
    have hgn_mono : Monotone gn := fun m n hmn x ↦
      sub_le_sub_left (hfn_anti hmn x) M'
    have hgn_nonneg : ∀ (n : ℕ) (x : X), 0 ≤ gn n x := fun n x ↦ by
      dsimp only [gn, fn, truncBelowBcf_apply, M']
      have h1 : f x ≤ max M 0 := (hfM x).trans (le_max_left M 0)
      have h2 : -(n : ℝ) ≤ max M 0 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hneg : -(n : ℝ) ≤ 0 := by linarith
        exact hneg.trans (le_max_right M 0)
      have hmax : max (f x) (-(n : ℝ)) ≤ max M 0 := max_le h1 h2
      linarith
    have hg_nonneg : ∀ x : X, 0 ≤ g x := fun x ↦ by
      dsimp only [g, M']
      have h1 : f x ≤ max M 0 := (hfM x).trans (le_max_left M 0)
      linarith
    have hgn_tend : ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ gn n x) Filter.atTop (nhds (g x)) :=
      fun x ↦ tendsto_const_nhds.sub (hfn_tend x)
    have hgn_int : ∀ n : ℕ, Integrable (gn n) (μ : Measure X) := fun n ↦
      (integrable_const M').sub (BoundedContinuousFunction.integrable (μ : Measure X) (fn n))
    have hgn_bound : ∀ n : ℕ, ∫ x, gn n x ∂μ ≤ M' - u f := by
      intro n
      have heq : ∫ x, gn n x ∂μ = M' - ∫ x, fn n x ∂μ := by
        dsimp only [gn]
        rw [integral_sub (integrable_const M')
          (BoundedContinuousFunction.integrable (μ : Measure X) (fn n))]
        simp
      rw [heq]
      linarith [hu_le_int_fn μ hμ n]
    have hlint_sup : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal (M' - u f) := by
      have htend_lint : Filter.Tendsto (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (gn n x) ∂μ)
          Filter.atTop (nhds (∫⁻ x, ENNReal.ofReal (g x) ∂μ)) :=
        MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
          (fun n ↦ (hgn_meas n).ennreal_ofReal.aemeasurable)
          (ae_of_all _ fun x m n hmn ↦ ENNReal.ofReal_le_ofReal (hgn_mono hmn x))
          (ae_of_all _ fun x ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hgn_tend x))
      refine le_of_tendsto' htend_lint fun n ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hgn_int n) (ae_of_all _ (hgn_nonneg n))]
      exact ENNReal.ofReal_le_ofReal (hgn_bound n)
    have hg_int : Integrable g (μ : Measure X) := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      have hconv : (∫⁻ x, ‖g x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg x)]
      rw [HasFiniteIntegral, hconv]
      exact lt_of_le_of_lt hlint_sup ENNReal.ofReal_lt_top
    have hf_int : Integrable f (μ : Measure X) := by
      have heq : f = fun x ↦ M' - g x := by
        ext x
        simp [g]
      rw [heq]
      exact (integrable_const M').sub hg_int
    have hgn_tend_int : Filter.Tendsto (fun n : ℕ ↦ ∫ x, gn n x ∂μ) Filter.atTop
        (nhds (∫ x, g x ∂μ)) :=
      integral_tendsto_of_tendsto_of_monotone hgn_int hg_int
        (ae_of_all _ fun x m n hmn ↦ hgn_mono hmn x) (ae_of_all _ hgn_tend)
    have hfn_tend_int : Filter.Tendsto (fun n : ℕ ↦ ∫ x, fn n x ∂μ) Filter.atTop
        (nhds (∫ x, f x ∂μ)) := by
      have h1 : ∀ n : ℕ, ∫ x, fn n x ∂μ = M' - ∫ x, gn n x ∂μ := by
        intro n
        dsimp only [gn]
        rw [integral_sub (integrable_const M')
          (BoundedContinuousFunction.integrable (μ : Measure X) (fn n))]
        simp
      have h2 : ∫ x, f x ∂μ = M' - ∫ x, g x ∂μ := by
        dsimp only [g]
        rw [integral_sub (integrable_const M') hf_int]
        simp
      simp_rw [h1]
      rw [h2]
      exact tendsto_const_nhds.sub hgn_tend_int
    exact ⟨hf_int, hfn_tend_int⟩
  refine ⟨fun μ hμ ↦ (hint_and_tend μ hμ).1, ?_⟩
  let E : Set ℝ := (fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S₀
  have hE_ne : E.Nonempty := hS₀_ne.image _
  have hu_le_all : ∀ μ ∈ S₀, u f ≤ ∫ x, f x ∂μ := fun μ hμ ↦
    ge_of_tendsto' (hint_and_tend μ hμ).2 (hu_le_int_fn μ hμ)
  have hE_bdd : BddBelow E := ⟨u f, by rintro _ ⟨μ, hμ, rfl⟩; exact hu_le_all μ hμ⟩
  refine le_antisymm (le_csInf hE_ne (by rintro _ ⟨μ, hμ, rfl⟩; exact hu_le_all μ hμ)) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (hu_fn_tend.eventually (gt_mem_nhds (by linarith : u f < u f + ε / 2))).exists
  have hbdd_N : BddBelow ((fun μ : ProbabilityMeasure X ↦ ∫ x, fn N x ∂μ) '' S₀) := by
    refine ⟨-‖fn N‖, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    have habs : |∫ x, fn N x ∂μ| ≤ ‖fn N‖ := by
      calc |∫ x, fn N x ∂μ|
        _ ≤ ∫ x, |fn N x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, ‖fn N‖ ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const ‖fn N‖) (ae_of_all _ fun x ↦ (fn N).norm_coe_le_norm x)
        _ = ‖fn N‖ := by simp
    exact (abs_le.mp habs).1
  have hlt_sInf :
      sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, fn N x ∂μ) '' S₀) < u f + ε := by
    have hN' : restrictToBoundedContinuous u (fn N) < u f + ε := by
      change u (fn N).toContinuousMap < u f + ε
      linarith
    rw [hrep_bcf (fn N)] at hN'
    exact hN'
  obtain ⟨_, ⟨μ, hμS, rfl⟩, hμ_lt⟩ := (csInf_lt_iff hbdd_N (hS₀_ne.image _)).1 hlt_sInf
  have hmono_int : ∫ x, f x ∂μ ≤ ∫ x, fn N x ∂μ :=
    integral_mono ((hint_and_tend μ hμS).1)
      (BoundedContinuousFunction.integrable (μ : Measure X) (fn N)) (hfn_ge_f N)
  exact (csInf_le hE_bdd ⟨μ, hμS, rfl⟩).trans (by linarith)

end Helpers

section MainTheorem

/-- **Theorem 2 (Section 1) and Theorem 5 (Section 7)** (Delbaen, `arXiv:2209.08137`):
let $X$ be a Polish space and let $u : C(X, \mathbb{R}) \to \mathbb{R}$ be a concave,
positively homogeneous, monetary (`u (f + const X a) = u f + a`), monotone functional on the
space of all continuous real-valued functions on $X$. Then there exist a compact subset
$L \subseteq X$ and a nonempty weak$^*$ closed subset $\mathcal{S}$ of Borel probability measures
on $X$ whose weak$^*$ image in `WeakDual ℝ (X →ᵇ ℝ)` is convex, such that:
1. every $\mu \in \mathcal{S}$ is concentrated on $L$ (`(μ : Measure X) L = 1`),
2. every $f \in C(X, \mathbb{R})$ is $\mu$-integrable for all $\mu \in \mathcal{S}$, and
3. $u(f) = \inf_{\mu \in \mathcal{S}} \int_X f\,d\mu$ for every $f \in C(X, \mathbb{R})$. -/
theorem coherent_continuous_representation_compact_support
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : C(X, ℝ) → ℝ} (hu : IsConcaveMonetaryContinuous u) :
    ∃ (L : Set X) (S : Set (ProbabilityMeasure X)),
      IsCompact L ∧
      S.Nonempty ∧
      IsClosed S ∧
      Convex ℝ (probToWeakDualBcf '' S) ∧
      (∀ μ ∈ S, (μ : Measure X) L = 1) ∧
      (∀ μ ∈ S, ∀ f : C(X, ℝ), Integrable f (μ : Measure X)) ∧
      (∀ f : C(X, ℝ), u f = sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S)) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hu_bcf : IsCoherentMonetaryUtility (restrictToBoundedContinuous u) :=
    hu.isCoherentMonetaryUtility_restrictToBoundedContinuous
  have hfatou_cont : HasFatouPropertyContinuous u :=
    hasFatouPropertyContinuous_of_isConcaveMonetaryContinuous hu
  have hfatou_bcf : HasFatouProperty (restrictToBoundedContinuous u) :=
    hfatou_cont.hasFatouProperty_restrictToBoundedContinuous
  obtain ⟨S, hS_ne, hS_closed, hS_conv, _, hS_rep, _⟩ :=
    coherent_representation_theorem hu_bcf hfatou_bcf
  let K_union : Set X := ⋃ μ ∈ S, (μ : Measure X).support
  let L : Set X := closure K_union
  have hL_comp : IsCompact L := by
    rw [isCompact_iff_isSeqCompact]
    by_contra hnot_seq
    rw [IsSeqCompact] at hnot_seq
    push Not at hnot_seq
    obtain ⟨y, hyL, hy_no_sub⟩ := hnot_seq
    have hex_x : ∀ n : ℕ, ∃ x ∈ K_union, dist x (y n) < 1 / ((n : ℝ) + 1) := by
      intro n
      have hy_cl : y n ∈ closure K_union := hyL n
      rw [Metric.mem_closure_iff] at hy_cl
      obtain ⟨x, hxK, hdist⟩ := hy_cl (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨x, hxK, by rwa [dist_comm]⟩
    choose x hxK hx_dist using hex_x
    have hx_no_sub : ∀ (z : X) (φ : ℕ → ℕ), StrictMono φ →
        ¬ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z) := by
      intro z φ hφ hx_tend
      have hy_tend : Filter.Tendsto (y ∘ φ) Filter.atTop (nhds z) := by
        rw [tendsto_iff_dist_tendsto_zero] at hx_tend ⊢
        have hbound : ∀ k : ℕ, dist ((y ∘ φ) k) z ≤
            1 / ((φ k : ℝ) + 1) + dist ((x ∘ φ) k) z := fun k ↦ by
          calc dist (y (φ k)) z
            _ ≤ dist (y (φ k)) (x (φ k)) + dist (x (φ k)) z := dist_triangle _ _ _
            _ = dist (x (φ k)) (y (φ k)) + dist (x (φ k)) z := by rw [dist_comm]
            _ ≤ 1 / ((φ k : ℝ) + 1) + dist (x (φ k)) z := add_le_add_left (hx_dist (φ k)).le _
        have h1_tend : Filter.Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        have hsum_tend : Filter.Tendsto
            (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1) + dist ((x ∘ φ) k) z) Filter.atTop (nhds 0) := by
          simpa using h1_tend.add hx_tend
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
          (fun _ ↦ dist_nonneg) hbound
      have hzL : z ∈ L :=
        isClosed_closure.mem_of_tendsto hy_tend (Filter.Eventually.of_forall fun k ↦ hyL (φ k))
      exact hy_no_sub z hzL φ hφ hy_tend
    obtain ⟨ψ, hψ_01, hψ_peak, hψ_sum⟩ := exists_locallyFinite_peak_sequence x hx_no_sub
    have hex_μ : ∀ n : ℕ, ∃ μ ∈ S, x n ∈ (μ : Measure X).support := by
      intro n
      simpa [K_union] using hxK n
    choose μ_seq hμ_mem hμ_supp using hex_μ
    have hu_neg_ψ : ∀ n : ℕ, u (-ψ n) < 0 := by
      intro n
      let U : Set X := {z : X | 1 / 2 < ψ n z}
      have hUo : IsOpen U := isOpen_lt continuous_const (ψ n).continuous
      have hxU : x n ∈ U := by
        change (1 / 2 : ℝ) < ψ n (x n)
        rw [hψ_peak n]
        norm_num
      have hμU_pos : 0 < (μ_seq n : Measure X) U :=
        (MeasureTheory.Measure.mem_support_iff_forall
          (μ := (μ_seq n : Measure X)) (x n)).1 (hμ_supp n) U (hUo.mem_nhds hxU)
      have hμU_real_pos : 0 < (μ_seq n : Measure X).real U :=
        ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top _ _)
      have hint_ψ_pos : 0 < ∫ z, ψ n z ∂(μ_seq n) := by
        have hstep_le : U.indicator (fun _ ↦ (1 / 2 : ℝ)) ≤ fun z ↦ ψ n z := by
          intro z
          by_cases hz : z ∈ U
          · rw [Set.indicator_of_mem hz]
            exact le_of_lt hz
          · rw [Set.indicator_of_notMem hz]
            exact (hψ_01 n z).1
        have hint_ind : ∫ z, U.indicator (fun _ ↦ (1 / 2 : ℝ)) z ∂(μ_seq n) =
            (1 / 2 : ℝ) * (μ_seq n : Measure X).real U := by
          rw [integral_indicator_const (1 / 2 : ℝ) hUo.measurableSet]
          simp [Measure.real, mul_comm]
        have hψ_int : Integrable (ψ n) (μ_seq n : Measure X) :=
          Integrable.of_bound (ψ n).continuous.aestronglyMeasurable 1
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨by linarith [(hψ_01 n z).1], (hψ_01 n z).2⟩)
        have hle := integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hUo.measurableSet)
          hψ_int hstep_le
        rw [hint_ind] at hle
        linarith
      let ψ_bcf : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z ↦ -ψ n z) (ψ n).continuous.neg 1
        (fun z ↦ by
          rw [Real.norm_eq_abs, abs_neg, abs_le]
          exact ⟨by linarith [(hψ_01 n z).1], (hψ_01 n z).2⟩)
      have hbdd_ψ : BddBelow ((fun ν : ProbabilityMeasure X ↦ ∫ z, ψ_bcf z ∂ν) '' S) := by
        refine ⟨-‖ψ_bcf‖, ?_⟩
        rintro _ ⟨ν, -, rfl⟩
        have habs : |∫ z, ψ_bcf z ∂ν| ≤ ‖ψ_bcf‖ := by
          calc |∫ z, ψ_bcf z ∂ν|
            _ ≤ ∫ z, |ψ_bcf z| ∂ν := abs_integral_le_integral_abs
            _ ≤ ∫ _ : X, ‖ψ_bcf‖ ∂ν :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                  (integrable_const ‖ψ_bcf‖) (ae_of_all _ fun z ↦ ψ_bcf.norm_coe_le_norm z)
            _ = ‖ψ_bcf‖ := by simp
        exact (abs_le.mp habs).1
      have hu_eq : u (-ψ n) = restrictToBoundedContinuous u ψ_bcf := rfl
      rw [hu_eq, hS_rep ψ_bcf]
      have hle_μ : sInf ((fun ν : ProbabilityMeasure X ↦ ∫ z, ψ_bcf z ∂ν) '' S) ≤
          ∫ z, ψ_bcf z ∂(μ_seq n) :=
        csInf_le hbdd_ψ ⟨μ_seq n, hμ_mem n, rfl⟩
      have hint_neg : ∫ z, ψ_bcf z ∂(μ_seq n) = -∫ z, ψ n z ∂(μ_seq n) :=
        integral_neg (fun z ↦ ψ n z)
      linarith
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) / u (-ψ n)
    have ha_nonpos : ∀ n : ℕ, a n ≤ 0 := fun n ↦
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (hu_neg_ψ n).le
    let g : C(X, ℝ) := ⟨fun z ↦ ∑' n : ℕ, a n * ψ n z, (hψ_sum a).2⟩
    have hug_le : ∀ n : ℕ, u g ≤ -(n : ℝ) := by
      intro n
      have hg_le_term : g ≤ (-a n) • (-ψ n) := by
        intro z
        change (∑' m : ℕ, a m * ψ m z) ≤ (-a n) * (-ψ n z)
        have hterm_eq : (-a n) * (-ψ n z) = a n * ψ n z := by ring
        rw [hterm_eq]
        have hsumm_le : Summable (fun m : ℕ ↦ if m = n then a n * ψ n z else 0) :=
          summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
            rw [Finset.mem_singleton] at hm
            simp [hm]
        have htsum_eq : (∑' m : ℕ, if m = n then a n * ψ n z else 0) = a n * ψ n z := by
          rw [tsum_eq_single n (fun m hmn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hmn),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [← htsum_eq]
        refine ((hψ_sum a).1 z).tsum_le_tsum (fun m ↦ ?_) hsumm_le
        split_ifs with hmn
        · subst hmn
          exact le_rfl
        · exact mul_nonpos_of_nonpos_of_nonneg (ha_nonpos m) (hψ_01 m z).1
      have hmono := hu.monotone g ((-a n) • (-ψ n)) hg_le_term
      rw [hu.posHom (-ψ n) (-a n) (neg_nonneg.2 (ha_nonpos n))] at hmono
      have hprod : (-a n) * u (-ψ n) = -(n : ℝ) := by
        dsimp only [a]
        have hne : u (-ψ n) ≠ 0 := (hu_neg_ψ n).ne
        field_simp
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (-u g)
    have hcontra := hug_le N
    linarith
  have hμ_L_one : ∀ μ ∈ S, (μ : Measure X) L = 1 := by
    intro μ hμ
    have hsupp_sub : (μ : Measure X).support ⊆ L :=
      (Set.subset_iUnion₂ (s := fun ν (_ : ν ∈ S) ↦ (ν : Measure X).support)
        μ hμ).trans subset_closure
    have hcompl_zero : (μ : Measure X) Lᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 hsupp_sub)
        (μ : Measure X).measure_compl_support
    have hsum := measure_add_measure_compl (μ := (μ : Measure X)) hL_comp.measurableSet
    rwa [hcompl_zero, add_zero, measure_univ] at hsum
  have hL_ne : L.Nonempty := by
    obtain ⟨μ₀, hμ₀⟩ := hS_ne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 := hμ_L_one μ₀ hμ₀
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  have h_all : ∀ f : C(X, ℝ),
      (∀ μ ∈ S, Integrable f (μ : Measure X)) ∧
        u f = sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S) := by
    intro f
    obtain ⟨x₀, hx₀L⟩ := hL_ne
    obtain ⟨M₀, hM₀⟩ := hL_comp.bddAbove_image f.continuous.continuousOn
    let M : ℝ := max M₀ (f x₀)
    have hf_le_M : ∀ x ∈ L, f x ≤ M := fun x hx ↦
      (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    let fM : C(X, ℝ) := f ⊓ ContinuousMap.const X M
    have hfM_bdd : ∀ x : X, fM x ≤ M := fun _ ↦ min_le_right _ _
    obtain ⟨hfM_int, hu_fM⟩ := integrable_and_eq_sInf_of_bddAbove hu hS_ne hS_rep hfM_bdd
    have hf_eq_ae : ∀ μ ∈ S, f =ᵐ[(μ : Measure X)] fM := by
      intro μ hμ
      have hnull : (μ : Measure X) Lᶜ = 0 := by
        have hsum := measure_add_measure_compl (μ := (μ : Measure X)) hL_comp.measurableSet
        have h1 : (1 : ℝ≥0∞) + (μ : Measure X) Lᶜ = 1 + 0 := by
          simpa [hμ_L_one μ hμ] using hsum
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h1
      filter_upwards [compl_mem_ae_iff.2 hnull] with x hxL
      rw [compl_compl] at hxL
      change f x = min (f x) M
      exact (min_eq_left (hf_le_M x hxL)).symm
    have hf_int : ∀ μ ∈ S, Integrable f (μ : Measure X) := fun μ hμ ↦
      (hfM_int μ hμ).congr (hf_eq_ae μ hμ).symm
    have hint_eq : ∀ μ ∈ S, ∫ x, f x ∂μ = ∫ x, fM x ∂μ := fun μ hμ ↦
      integral_congr_ae (hf_eq_ae μ hμ)
    have hset_eq : (fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S =
        (fun μ : ProbabilityMeasure X ↦ ∫ x, fM x ∂μ) '' S := by
      ext r
      simp only [Set.mem_image]
      exact exists_congr fun μ ↦ and_congr_right fun hμ ↦ by rw [hint_eq μ hμ]
    let α : ℝ := sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S)
    have hu_fM_eq : u fM = α := by
      rw [hu_fM, ← hset_eq]
    have hα_le_uf : α ≤ u f := by
      rw [← hu_fM_eq]
      exact hu.monotone fM f (fun _ ↦ min_le_left _ _)
    have huf_le_α : u f ≤ α := by
      by_contra hnot
      push Not at hnot
      let δ : ℝ := u f - α
      have hδ : 0 < δ := sub_pos.2 hnot
      let h : C(X, ℝ) := (2 : ℝ) • fM - f
      have hh_bdd : ∀ x : X, h x ≤ M := by
        intro x
        change 2 * min (f x) M - f x ≤ M
        rcases le_total (f x) M with hle | hge
        · rw [min_eq_left hle]
          linarith
        · rw [min_eq_right hge]
          linarith
      obtain ⟨_, hu_h⟩ := integrable_and_eq_sInf_of_bddAbove hu hS_ne hS_rep hh_bdd
      have hh_eq_ae : ∀ μ ∈ S, h =ᵐ[(μ : Measure X)] fM := by
        intro μ hμ
        filter_upwards [hf_eq_ae μ hμ] with x hx
        change 2 * fM x - f x = fM x
        rw [hx]
        ring
      have hset_h_eq : (fun μ : ProbabilityMeasure X ↦ ∫ x, h x ∂μ) '' S =
          (fun μ : ProbabilityMeasure X ↦ ∫ x, fM x ∂μ) '' S := by
        ext r
        simp only [Set.mem_image]
        exact exists_congr fun μ ↦ and_congr_right fun hμ ↦ by
          rw [integral_congr_ae (hh_eq_ae μ hμ)]
      have hu_h_eq : u h = α := by
        rw [hu_h, hset_h_eq, ← hset_eq]
      have hcomb : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • h = fM := by
        ext x
        change (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * (2 * fM x - f x) = fM x
        ring
      have hconc := hu.concave.2 (Set.mem_univ f) (Set.mem_univ h)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hcomb, smul_eq_mul, smul_eq_mul, hu_fM_eq, hu_h_eq] at hconc
      dsimp only [δ] at hδ
      linarith
    exact ⟨hf_int, le_antisymm huf_le_α hα_le_uf⟩
  exact ⟨L, S, hL_comp, hS_ne, hS_closed, hS_conv, hμ_L_one,
    fun μ hμ f ↦ (h_all f).1 μ hμ, fun f ↦ (h_all f).2⟩

end MainTheorem

end Papers.arxiv_2209_08137
