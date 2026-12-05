module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumaila Dembele, Gane Samb Lo, "The exact
   probability law for the approximated similarity from the Minhashing method",
   arXiv:2209.10031v2, https://arxiv.org/abs/2209.10031v2, DOI:
   https://doi.org/10.16929/as/2017.1199.100. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10031.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Counterexamples and Illustrative Witnesses for Dembele and Lo

This module constructs and verifies compiling Lean 4 counterexamples on genuine mathematical
objects for verified mathematical discrepancies in `main.tex`
(`arXiv:2209.10031`), alongside finite witnesses supporting the Section 3.I conditional-probability
remark. Every construction satisfies the standing assumptions of the corresponding section
(nonempty subsets, valid positive sample sizes, and canonical discrete uniform, product,
permutation, hypergeometric, or binomial probability measures).

## Main declarations

- `Papers.«arxiv-2209.10031».sec3I_jaccardDist_triangle_example` and
  `Papers.«arxiv-2209.10031».sec3I_condProb_varying_conditioning_counterexample`: finite witnesses
  illustrating the Section 3.I remark (Jaccard distance satisfies the triangle inequality whereas
  raw similarity and conditional probabilities with varying conditioning sets do not).
- `Papers.«arxiv-2209.10031».sim02StatedRHS` and
  `Papers.«arxiv-2209.10031».sec3II_moment_p_zero_counterexample`: Section 3.II Eq.
  (`\label{sim02}`) missing the moment exponent `p` (verified at `p = 0`, together with positive
  probability of `jaccardSim = 0` showing negative moments diverge).
- `Papers.«arxiv-2209.10031».sec3III_fixed_sample_m1_counterexample` and
  `Papers.«arxiv-2209.10031».sec3III_proportional_subsampling_counterexample`: Section 3.III
  Theorem `gclaw` failure under independent fixed-size or proportional subsampling.
- `Papers.«arxiv-2209.10031».sec3IVB_eq2_parameter_swap_counterexample`: Section 3.IV.B Theorem
  `theo1` Eq. (`\label{eq2}`) parameter-order discrepancy between `Z_α` and `BSet`.
- `Papers.«arxiv-2209.10031».sec3IVB_eq3_shared_perm_counterexample`: Section 3.IV.B Theorem
  `theo1` Eq. (`\label{eq3}`) failure of unconditional coordinatewise factorization due to the
  shared permutation `σ`.
- `Papers.«arxiv-2209.10031».sec3IVC_probaEstimRum_counterexample`,
  `Papers.«arxiv-2209.10031».sec3IVC_conditionEstimRum_counterexample`,
  `Papers.«arxiv-2209.10031».sec3IVC_L897_div_n_counterexample`,
  `Papers.«arxiv-2209.10031».sec3IVC_L921_sim_one_degenerate`, and
  `Papers.«arxiv-2209.10031».sec3IVC_L929_ci_width_counterexample`: Section 3.IV.C discrepancies
  on the omitted complement product in `probaEstimRum`, `P(D_n)` vs. the difference formula,
  `#(S₁ ∩ S₂) / n` vs. `jaccardSim`, degeneracy of `sim = 1` in the normal standardization,
  and the `1 / k` vs. `1 / √k` confidence-interval half-width.
- `Papers.«arxiv-2209.10031».sec3IVD_L940_global_min_counterexample` and
  `Papers.«arxiv-2209.10031».sec3IVD_L956_dropped_compl_counterexample`: Section 3.IV.D
  discrepancies on the global minimum `z₀ ∈ Z_α(I₂)` characterization and the dropped `D_nᶜ` term
  in the total-probability decomposition.

## Source correspondence

- `main.tex` L396–398 (`sec3I_*`, corroborating witnesses)
- `main.tex` Eq. (`\label{sim02}`), L420–425 (`sec3II_*`)
- `main.tex` Theorem `gclaw`, L468–475 (`sec3III_*`)
- `main.tex` Eq. (`\label{eq2}`), L542 & L594–597 (`sec3IVB_eq2_*`)
- `main.tex` Eq. (`\label{eq3}`), L600–605 (`sec3IVB_eq3_*`)
- `main.tex` Eq. (`\label{probaEstimRum}`), L824–826
  (`sec3IVC_probaEstimRum_*`)
- `main.tex` Eq. (`\label{conditionEstimRum}`), L861/867
  (`sec3IVC_conditionEstimRum_*`)
- `main.tex` L897, L921–923, L929 (`sec3IVC_L897_*`,
  `sec3IVC_L921_*`, `sec3IVC_L929_*`)
- `main.tex` L940, L956–957 (`sec3IVD_*`)

## Formalization notes

All items from Section 3.II onward (`sec3II_*` through `sec3IVD_*`) formalize verified mathematical
discrepancies in `arXiv:2209.10031`; `sec3I_*` provide concrete finite witnesses supporting the
Section 3.I remark.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2209_10031

/-- File-local discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- File-local discrete measurable-space instance on `Equiv.Perm (Fin n)`. -/
local instance instDiscreteMeasurableSpacePermFin (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

section Helpers

private lemma cond_uniformOn_univ_real {n : ℕ} (hn : 0 < n) (C E : Finset (Fin n)) :
    ((uniformOn (Set.univ : Set (Fin n)))[| (C : Set (Fin n))]).real (E : Set (Fin n)) =
      (#(C ∩ E) : ℝ) / #C := by
  let μ : Measure (Fin n) := uniformOn Set.univ
  have : NeZero n := ⟨hn.ne'⟩
  rw [measureReal_def, cond_apply C.measurableSet, ← Finset.coe_inter, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change (μ.real (C : Set (Fin n)))⁻¹ * μ.real ((C ∩ E : Finset (Fin n)) : Set (Fin n)) =
    (#(C ∩ E) : ℝ) / #C
  rw [Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset, Fintype.card_fin]
  by_cases hC : (#C : ℝ) = 0
  · have hC0 : C = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hC)
    simp [hC0]
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hC, hn0]

private lemma integral_prod_uniformOn_finset {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (U : Finset α) (hU : U.Nonempty) (f : α × α → ℝ) :
    ∫ xy, f xy ∂((uniformOn (U : Set α)).prod (uniformOn (U : Set α))) =
      ((#U : ℝ) ^ 2)⁻¹ * ∑ x ∈ U, ∑ y ∈ U, f (x, y) := by
  let _ : IsProbabilityMeasure (uniformOn (U : Set α)) :=
    isProbabilityMeasure_uniformOn U.finite_toSet hU
  have hint : Integrable f ((uniformOn (U : Set α)).prod (uniformOn (U : Set α))) :=
    Integrable.of_finite
  rw [integral_prod f hint]
  simp_rw [Finset.integral_uniformOn_finset U, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

end Helpers

section Section3I

/-- On `Fin 3` with `S₁ = {0}`, `S₂ = {1}`, and `S₃ = {0, 1}`, the Jaccard distance
`1 - jaccardSim` satisfies the metric triangle inequality, whereas raw `jaccardSim` violates
both additive and reverse-triangle inequalities. -/
theorem sec3I_jaccardDist_triangle_example :
    let S₁ : Finset (Fin 3) := {0}
    let S₂ : Finset (Fin 3) := {1}
    let S₃ : Finset (Fin 3) := {0, 1}
    jaccardSim S₁ S₂ = 0 ∧
      jaccardSim S₁ S₃ = 1 / 2 ∧
      jaccardSim S₂ S₃ = 1 / 2 ∧
      (1 - jaccardSim S₁ S₂) ≤ (1 - jaccardSim S₁ S₃) + (1 - jaccardSim S₃ S₂) ∧
      jaccardSim S₁ S₂ + jaccardSim S₁ S₂ < jaccardSim S₁ S₃ ∧
      jaccardSim S₁ S₁ > jaccardSim S₁ S₂ + jaccardSim S₂ S₁ := by
  intro S₁ S₂ S₃
  have h12 : jaccardSim S₁ S₂ = 0 := by
    rw [jaccardSim_def]
    have hi : #(S₁ ∩ S₂) = 0 := by decide
    have hu : #(S₁ ∪ S₂) = 2 := by decide
    rw [hi, hu]; norm_num
  have h13 : jaccardSim S₁ S₃ = 1 / 2 := by
    rw [jaccardSim_def]
    have hi : #(S₁ ∩ S₃) = 1 := by decide
    have hu : #(S₁ ∪ S₃) = 2 := by decide
    rw [hi, hu]; norm_num
  have h23 : jaccardSim S₂ S₃ = 1 / 2 := by
    rw [jaccardSim_def]
    have hi : #(S₂ ∩ S₃) = 1 := by decide
    have hu : #(S₂ ∪ S₃) = 2 := by decide
    rw [hi, hu]; norm_num
  have h32 : jaccardSim S₃ S₂ = 1 / 2 := by rw [jaccardSim_comm, h23]
  have h11 : jaccardSim S₁ S₁ = 1 := jaccardSim_self_of_nonempty (by simp [S₁])
  have h21 : jaccardSim S₂ S₁ = 0 := by rw [jaccardSim_comm, h12]
  refine ⟨h12, h13, h23, ?_, ?_, ?_⟩ <;> linarith

/-- Conditional probabilities with different conditioning events need not satisfy union
subadditivity even when the target event is covered by the union of the two events: on `Fin 3`
under the uniform measure, `(S₁ ∪ S₂) ⊆ (S₁ ∩ U) ∪ (S₂ ∩ U)` while
`P(S₁ ∪ S₂ | S₁ ∪ S₂) = 1 > 2 / 3 = P(S₁ ∩ U | S₁ ∪ U) + P(S₂ ∩ U | S₂ ∪ U)`. -/
theorem sec3I_condProb_varying_conditioning_counterexample :
    let μ : Measure (Fin 3) := uniformOn Set.univ
    let S₁ : Finset (Fin 3) := {0}
    let S₂ : Finset (Fin 3) := {1}
    let S₃ : Finset (Fin 3) := {0, 1}
    let U : Finset (Fin 3) := Finset.univ
    μ[| (S₁ ∪ S₂ : Set (Fin 3))].real (S₁ ∩ S₂ : Set (Fin 3)) = 0 ∧
      μ[| (S₁ ∪ S₃ : Set (Fin 3))].real (S₁ ∩ S₃ : Set (Fin 3)) = 1 / 2 ∧
      μ[| (S₂ ∪ S₃ : Set (Fin 3))].real (S₂ ∩ S₃ : Set (Fin 3)) = 1 / 2 ∧
      (S₁ ∪ S₂ : Set (Fin 3)) ⊆ (S₁ ∩ U : Set (Fin 3)) ∪ (S₂ ∩ U : Set (Fin 3)) ∧
      μ[| (S₁ ∪ S₂ : Set (Fin 3))].real (S₁ ∪ S₂ : Set (Fin 3)) = 1 ∧
      μ[| (S₁ ∪ U : Set (Fin 3))].real (S₁ ∩ U : Set (Fin 3)) +
          μ[| (S₂ ∪ U : Set (Fin 3))].real (S₂ ∩ U : Set (Fin 3)) = 2 / 3 := by
  intro μ S₁ S₂ S₃ U
  have h0 : (0 : ℕ) < 3 := by decide
  have hc12 : μ[| ((S₁ ∪ S₂ : Finset (Fin 3)) : Set (Fin 3))].real
      ((S₁ ∩ S₂ : Finset (Fin 3)) : Set (Fin 3)) = 0 := by
    rw [cond_uniformOn_univ_real h0]
    have ha : #((S₁ ∪ S₂) ∩ (S₁ ∩ S₂)) = 0 := by decide
    have hb : #(S₁ ∪ S₂) = 2 := by decide
    rw [ha, hb]; norm_num
  have hc13 : μ[| ((S₁ ∪ S₃ : Finset (Fin 3)) : Set (Fin 3))].real
      ((S₁ ∩ S₃ : Finset (Fin 3)) : Set (Fin 3)) = 1 / 2 := by
    rw [cond_uniformOn_univ_real h0]
    have ha : #((S₁ ∪ S₃) ∩ (S₁ ∩ S₃)) = 1 := by decide
    have hb : #(S₁ ∪ S₃) = 2 := by decide
    rw [ha, hb]; norm_num
  have hc23 : μ[| ((S₂ ∪ S₃ : Finset (Fin 3)) : Set (Fin 3))].real
      ((S₂ ∩ S₃ : Finset (Fin 3)) : Set (Fin 3)) = 1 / 2 := by
    rw [cond_uniformOn_univ_real h0]
    have ha : #((S₂ ∪ S₃) ∩ (S₂ ∩ S₃)) = 1 := by decide
    have hb : #(S₂ ∪ S₃) = 2 := by decide
    rw [ha, hb]; norm_num
  have hsub : (S₁ ∪ S₂ : Set (Fin 3)) ⊆ (S₁ ∩ U : Set (Fin 3)) ∪ (S₂ ∩ U : Set (Fin 3)) := by
    intro x hx
    simpa [S₁, S₂, U] using hx
  have hu12 : μ[| ((S₁ ∪ S₂ : Finset (Fin 3)) : Set (Fin 3))].real
      ((S₁ ∪ S₂ : Finset (Fin 3)) : Set (Fin 3)) = 1 := by
    rw [cond_uniformOn_univ_real h0]
    have ha : #((S₁ ∪ S₂) ∩ (S₁ ∪ S₂)) = 2 := by decide
    have hb : #(S₁ ∪ S₂) = 2 := by decide
    rw [ha, hb]; norm_num
  have hu1u : μ[| ((S₁ ∪ U : Finset (Fin 3)) : Set (Fin 3))].real
      ((S₁ ∩ U : Finset (Fin 3)) : Set (Fin 3)) = 1 / 3 := by
    rw [cond_uniformOn_univ_real h0]
    have ha : #((S₁ ∪ U) ∩ (S₁ ∩ U)) = 1 := by decide
    have hb : #(S₁ ∪ U) = 3 := by decide
    rw [ha, hb]; norm_num
  have hu2u : μ[| ((S₂ ∪ U : Finset (Fin 3)) : Set (Fin 3))].real
      ((S₂ ∩ U : Finset (Fin 3)) : Set (Fin 3)) = 1 / 3 := by
    rw [cond_uniformOn_univ_real h0]
    have ha : #((S₂ ∪ U) ∩ (S₂ ∩ U)) = 1 := by decide
    have hb : #(S₂ ∪ U) = 3 := by decide
    rw [ha, hb]; norm_num
  refine ⟨?_, ?_, ?_, hsub, ?_, ?_⟩
  · simpa only [Finset.coe_union, Finset.coe_inter] using hc12
  · simpa only [Finset.coe_union, Finset.coe_inter] using hc13
  · simpa only [Finset.coe_union, Finset.coe_inter] using hc23
  · simpa only [Finset.coe_union] using hu12
  · have hsum : μ[| ↑S₁ ∪ ↑U].real (↑S₁ ∩ ↑U) + μ[| ↑S₂ ∪ ↑U].real (↑S₂ ∩ ↑U) = 2 / 3 := by
      have h1 : μ[| ↑S₁ ∪ ↑U].real (↑S₁ ∩ ↑U) = 1 / 3 := by
        simpa only [Finset.coe_union, Finset.coe_inter] using hu1u
      have h2 : μ[| ↑S₂ ∪ ↑U].real (↑S₂ ∩ ↑U) = 1 / 3 := by
        simpa only [Finset.coe_union, Finset.coe_inter] using hu2u
      linarith
    exact hsum

end Section3I

section Section3II

/-- Right-hand side of the moment formula omitting the exponent `p`. -/
@[expose] noncomputable def sim02StatedRHS (n k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min k m + 1),
    ((j : ℝ) / (2 * ((m : ℝ) + k - j))) *
      (((k.choose j : ℝ) * ((n - k).choose (m - j) : ℝ) / (n.choose m : ℝ)) +
        ((m.choose j : ℝ) * ((n - m).choose (k - j) : ℝ) / (n.choose k : ℝ)))

/-- Definitional unfolding lemma for `sim02StatedRHS`. -/
theorem sim02StatedRHS_def (n k m : ℕ) :
    sim02StatedRHS n k m =
      ∑ j ∈ Finset.range (min k m + 1),
        ((j : ℝ) / (2 * ((m : ℝ) + k - j))) *
          (((k.choose j : ℝ) * ((n - k).choose (m - j) : ℝ) / (n.choose m : ℝ)) +
            ((m.choose j : ℝ) * ((n - m).choose (k - j) : ℝ) / (n.choose k : ℝ))) := rfl

/-- For `n = 4`, `k = 2`, and `m = 2`, the stated formula `sim02StatedRHS 4 2 2 = 7 / 18` matches
the first moment `p = 1` rather than the `0`-th moment `1`, and `jaccardSim = 0` occurs with
positive probability `1 / 6` (so negative-order moments `p < 0` diverge). -/
theorem sec3II_moment_p_zero_counterexample :
    let U₂ : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2
    let P : Measure (Finset (Fin 4) × Finset (Fin 4)) :=
      (uniformOn (U₂ : Set (Finset (Fin 4)))).prod (uniformOn (U₂ : Set (Finset (Fin 4))))
    sim02StatedRHS 4 2 2 = 7 / 18 ∧
      (∫ xy, (jaccardSim xy.1 xy.2) ^ (0 : ℕ) ∂P) = 1 ∧
      (∫ xy, jaccardSim xy.1 xy.2 ∂P) = 7 / 18 ∧
      (∫ xy, (jaccardSim xy.1 xy.2) ^ (0 : ℕ) ∂P) ≠ sim02StatedRHS 4 2 2 ∧
      P.real {xy | jaccardSim xy.1 xy.2 = 0} = 1 / 6 := by
  intro U₂ P
  have hrhs : sim02StatedRHS 4 2 2 = 7 / 18 := by
    rw [sim02StatedRHS_def]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hU₂_ne : U₂.Nonempty := ⟨{0, 1}, by decide⟩
  let _ : IsProbabilityMeasure (uniformOn (U₂ : Set (Finset (Fin 4)))) :=
    isProbabilityMeasure_uniformOn U₂.finite_toSet hU₂_ne
  let _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure ((uniformOn _).prod (uniformOn _))
    infer_instance
  have h0 : (∫ xy, (jaccardSim xy.1 xy.2) ^ (0 : ℕ) ∂P) = 1 := by
    simp
  have hU₂_card : #U₂ = 6 := by decide
  have hc0 : #((U₂ ×ˢ U₂).filter fun p ↦ #(p.1 ∩ p.2) = 0) = 6 := by decide
  have hc1 : #((U₂ ×ˢ U₂).filter fun p ↦ #(p.1 ∩ p.2) = 1) = 24 := by decide
  have hc2 : #((U₂ ×ˢ U₂).filter fun p ↦ #(p.1 ∩ p.2) = 2) = 6 := by decide
  have hjac_fn : ∀ x ∈ U₂, ∀ y ∈ U₂,
      jaccardSim x y = (#(x ∩ y) : ℝ) / (4 - (#(x ∩ y) : ℝ)) := by
    intro x hx y hy
    have hxc : #x = 2 := (Finset.mem_powersetCard.mp hx).2
    have hyc : #y = 2 := (Finset.mem_powersetCard.mp hy).2
    rw [jaccardSim_eq_card_inter_div_add_sub, hxc, hyc]
    ring_nf
  have hfiber : ∀ g : ℕ → ℝ,
      (∑ x ∈ U₂, ∑ y ∈ U₂, g #(x ∩ y)) = 6 * g 0 + 24 * g 1 + 6 * g 2 := by
    intro g
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ U₂ ×ˢ U₂, #(p.1 ∩ p.2) ∈ Finset.range 3 := by
      intro p hp
      rw [Finset.mem_product] at hp
      have hxc : #p.1 = 2 := (Finset.mem_powersetCard.mp hp.1).2
      have hle : #(p.1 ∩ p.2) ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hxc
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ g #(p.1 ∩ p.2))]
    have hcongr : ∀ j ∈ Finset.range 3,
        ∑ p ∈ (U₂ ×ˢ U₂).filter (fun p ↦ #(p.1 ∩ p.2) = j), g #(p.1 ∩ p.2) =
          ∑ _p ∈ (U₂ ×ˢ U₂).filter (fun p ↦ #(p.1 ∩ p.2) = j), g j := by
      intro j _
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Finset.sum_const, nsmul_eq_mul, hc0, hc1, hc2]
    norm_num
  have h1 : (∫ xy, jaccardSim xy.1 xy.2 ∂P) = 7 / 18 := by
    change ∫ xy, jaccardSim xy.1 xy.2 ∂
      ((uniformOn (U₂ : Set (Finset (Fin 4)))).prod (uniformOn (U₂ : Set (Finset (Fin 4))))) =
      7 / 18
    rw [integral_prod_uniformOn_finset U₂ hU₂_ne, hU₂_card]
    have hsum : (∑ x ∈ U₂, ∑ y ∈ U₂, jaccardSim x y) =
        ∑ x ∈ U₂, ∑ y ∈ U₂, ((#(x ∩ y) : ℝ) / (4 - (#(x ∩ y) : ℝ))) := by
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hjac_fn x hx y hy
    rw [hsum, hfiber (fun j ↦ (j : ℝ) / (4 - (j : ℝ)))]
    norm_num
  have hzero : P.real {xy | jaccardSim xy.1 xy.2 = 0} = 1 / 6 := by
    let S0 : Set (Finset (Fin 4) × Finset (Fin 4)) := {xy | jaccardSim xy.1 xy.2 = 0}
    rw [show {xy : Finset (Fin 4) × Finset (Fin 4) | jaccardSim xy.1 xy.2 = 0} = S0 from rfl,
      ← integral_indicator_one (MeasurableSet.of_discrete)]
    change ∫ xy, S0.indicator (fun _ ↦ (1 : ℝ)) xy ∂
      ((uniformOn (U₂ : Set (Finset (Fin 4)))).prod (uniformOn (U₂ : Set (Finset (Fin 4))))) =
      1 / 6
    rw [integral_prod_uniformOn_finset U₂ hU₂_ne, hU₂_card]
    have hsum :
        (∑ x ∈ U₂, ∑ y ∈ U₂, S0.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
          ∑ x ∈ U₂, ∑ y ∈ U₂, (if #(x ∩ y) = 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp [S0, Set.indicator_apply, jaccardSim_eq_zero_iff, Finset.disjoint_iff_inter_eq_empty,
        Finset.card_eq_zero]
    rw [hsum, hfiber (fun j ↦ if j = 0 then (1 : ℝ) else 0)]
    norm_num
  refine ⟨hrhs, h0, h1, ?_, hzero⟩
  linarith

end Section3II

section Section3III

/-- On `Fin 2` with `S₁ = S₂ = univ`, independent size-1 uniform subsets have expected Jaccard
similarity `1 / 2 ≠ 1 = jaccardSim S₁ S₂`. -/
theorem sec3III_fixed_sample_m1_counterexample :
    let S₁ : Finset (Fin 2) := Finset.univ
    let S₂ : Finset (Fin 2) := Finset.univ
    let U₁ : Finset (Finset (Fin 2)) := S₁.powersetCard 1
    let P : Measure (Finset (Fin 2) × Finset (Fin 2)) :=
      (uniformOn (U₁ : Set (Finset (Fin 2)))).prod (uniformOn (U₁ : Set (Finset (Fin 2))))
    jaccardSim S₁ S₂ = 1 ∧
      (∫ xy, jaccardSim xy.1 xy.2 ∂P) = 1 / 2 ∧
      (∫ xy, jaccardSim xy.1 xy.2 ∂P) ≠ jaccardSim S₁ S₂ := by
  intro S₁ S₂ U₁ P
  have hsim : jaccardSim S₁ S₂ = 1 := jaccardSim_self_of_nonempty ⟨0, Finset.mem_univ 0⟩
  have hU₁_ne : U₁.Nonempty := ⟨{0}, by decide⟩
  have hU₁_card : #U₁ = 2 := by decide
  have hU₁_eq : U₁ = ({ {0}, {1} } : Finset (Finset (Fin 2))) := by decide
  have hexp : (∫ xy, jaccardSim xy.1 xy.2 ∂P) = 1 / 2 := by
    change ∫ xy, jaccardSim xy.1 xy.2 ∂
      ((uniformOn (U₁ : Set (Finset (Fin 2)))).prod (uniformOn (U₁ : Set (Finset (Fin 2))))) =
      1 / 2
    rw [integral_prod_uniformOn_finset U₁ hU₁_ne, hU₁_card]
    have hsum : (∑ x ∈ U₁, ∑ y ∈ U₁, jaccardSim x y) = 2 := by
      rw [hU₁_eq]
      simp only [Finset.sum_insert (by decide : ({0} : Finset (Fin 2)) ∉ ({ {1} } : Finset _)),
        Finset.sum_singleton, jaccardSim_def]
      have h00 : #((({0} : Finset (Fin 2)) ∩ {0})) = 1 := by decide
      have h00u : #((({0} : Finset (Fin 2)) ∪ {0})) = 1 := by decide
      have h01 : #((({0} : Finset (Fin 2)) ∩ {1})) = 0 := by decide
      have h10 : #((({1} : Finset (Fin 2)) ∩ {0})) = 0 := by decide
      have h11 : #((({1} : Finset (Fin 2)) ∩ {1})) = 1 := by decide
      have h11u : #((({1} : Finset (Fin 2)) ∪ {1})) = 1 := by decide
      rw [h00, h00u, h01, h10, h11, h11u]
      norm_num
    rw [hsum]
    norm_num
  exact ⟨hsim, hexp, by linarith⟩

/-- For every `m ≥ 1`, taking `S₁ = S₂ = Finset.univ : Finset (Fin (2 * m))` (so
`jaccardSim S₁ S₂ = 1`) and drawing independent uniform subsets `X ⊆ S₁`, `Y ⊆ S₂` of size `m`,
the deviation event `|jaccardSim X Y - jaccardSim S₁ S₂| ≥ 2 / 5` has probability at least
`1 - 4 / (2 * m - 1)` (at least `1 / 5` for all `m ≥ 3` and tending to `1`), refuting almost-sure
or in-probability convergence to `jaccardSim S₁ S₂`. -/
theorem sec3III_proportional_subsampling_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let S₁ : Finset (Fin (2 * m)) := Finset.univ
    let S₂ : Finset (Fin (2 * m)) := Finset.univ
    let μ : Measure (Finset (Fin (2 * m))) := uniformOn (S₁.powersetCard m : Set _)
    let P : Measure (Finset (Fin (2 * m)) × Finset (Fin (2 * m))) := μ.prod μ
    jaccardSim S₁ S₂ = 1 ∧
      1 - 4 / (2 * (m : ℝ) - 1) ≤
        P.real {xy | (2 : ℝ) / 5 ≤ |jaccardSim xy.1 xy.2 - jaccardSim S₁ S₂|} := by
  intro S₁ S₂ μ P
  have hne : S₁.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsim : jaccardSim S₁ S₂ = 1 := jaccardSim_self_of_nonempty hne
  have hm_le : m ≤ #S₁ := by
    simp only [S₁, Finset.card_univ, Fintype.card_fin]
    omega
  have hU_ne : (S₁.powersetCard m).Nonempty := by
    obtain ⟨t, ht⟩ := Finset.exists_subset_card_eq hm_le
    exact ⟨t, Finset.mem_powersetCard.mpr ht⟩
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn (S₁.powersetCard m).finite_toSet hU_ne
  let _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (μ.prod μ)
    infer_instance
  let E : Set (Finset (Fin (2 * m)) × Finset (Fin (2 * m))) :=
    {xy | (2 : ℝ) / 5 ≤ |jaccardSim xy.1 xy.2 - 1|}
  have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
  have hae_mem : ∀ᵐ X ∂μ, X ∈ S₁.powersetCard m := by
    rw [ae_iff_of_countable]
    intro X hX
    by_contra hnot
    have h0 : μ {X} = 0 := by
      change uniformOn (S₁.powersetCard m : Set _) {X} = 0
      rw [Finset.uniformOn_coe_finset_apply_singleton]
      simp [hnot]
    exact hX h0
  have hslice_bound : ∀ X ∈ S₁.powersetCard m,
      μ (Prod.mk X ⁻¹' Eᶜ) ≤ ENNReal.ofReal (4 / (2 * (m : ℝ) - 1)) := by
    intro X hX
    have hXc : #X = m := (Finset.mem_powersetCard.mp hX).2
    let B : Set (Finset (Fin (2 * m))) := {Y | (m : ℝ) / 4 ≤ |(#(Y ∩ X) : ℝ) - (m : ℝ) / 2|}
    have hae_sub : ∀ᵐ Y ∂μ, Y ∈ Prod.mk X ⁻¹' Eᶜ → Y ∈ B := by
      filter_upwards [hae_mem] with Y hY hnotE
      have hYc : #Y = m := (Finset.mem_powersetCard.mp hY).2
      have hnot : ¬ ((2 : ℝ) / 5 ≤ |jaccardSim X Y - 1|) := by simpa [E] using hnotE
      have hgt35 : (3 : ℝ) / 5 < jaccardSim X Y := by
        have hle1 : jaccardSim X Y ≤ 1 := jaccardSim_le_one X Y
        rw [abs_of_nonpos (sub_nonpos.mpr hle1)] at hnot
        linarith
      rw [jaccardSim_eq_card_inter_div_add_sub, hXc, hYc] at hgt35
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hinter_le : #(X ∩ Y) ≤ m :=
        Finset.card_le_card Finset.inter_subset_left |>.trans_eq hXc
      have hinter_leR : (#(X ∩ Y) : ℝ) ≤ m := by exact_mod_cast hinter_le
      have hden_pos : (0 : ℝ) < (m : ℝ) + m - #(X ∩ Y) := by linarith
      rw [lt_div_iff₀ hden_pos] at hgt35
      have hinter_gt : (3 : ℝ) / 4 * m < #(X ∩ Y) := by linarith
      rw [Finset.inter_comm] at hinter_gt
      have hdiff : (m : ℝ) / 4 < (#(Y ∩ X) : ℝ) - (m : ℝ) / 2 := by linarith
      simp only [B, Set.mem_ofPred_eq]
      exact (le_abs_self _).trans' hdiff.le
    have hμ_le : μ (Prod.mk X ⁻¹' Eᶜ) ≤ μ B := by
      exact measure_mono_ae hae_sub
    have hmap : μ.map (fun Y ↦ #(Y ∩ X)) =
        TauCeti.Probability.hypergeometricMeasure (2 * m) m m := by
      have h := Finset.map_card_inter_uniformOn_powersetCard S₁ X m
      have hS₁c : #S₁ = 2 * m := by simp [S₁]
      have hS₁X : #(S₁ ∩ X) = m := by simpa [S₁] using hXc
      simpa [μ, hS₁c, hS₁X] using h
    have hB_eq : μ B =
        ((TauCeti.Probability.hypergeometricMeasure (2 * m) m m).map (Nat.cast : ℕ → ℝ))
          {x : ℝ | (m : ℝ) / 4 ≤ |x - (m : ℝ) / 2|} := by
      have hB_pre : B = (fun k : ℕ ↦ (k : ℝ)) ∘ (fun Y ↦ #(Y ∩ X)) ⁻¹'
          {x : ℝ | (m : ℝ) / 4 ≤ |x - (m : ℝ) / 2|} := rfl
      have hB_meas : MeasurableSet {x : ℝ | (m : ℝ) / 4 ≤ |x - (m : ℝ) / 2|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp (measurable_id.sub_const _))
      rw [hB_pre, Set.preimage_comp, ← Measure.map_apply (Measurable.of_discrete)
        MeasurableSet.of_discrete, hmap, ← Measure.map_apply Measurable.of_discrete hB_meas]
    let ν := (TauCeti.Probability.hypergeometricMeasure (2 * m) m m).map (Nat.cast : ℕ → ℝ)
    have hK : m ≤ 2 * m := by omega
    let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure (2 * m) m m) :=
      TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hK
    let _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete (α := ℕ)).aemeasurable).2
        inferInstance
    have hmem : MemLp id 2 ν :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
        (TauCeti.Probability.integrable_map_cast_hypergeometricMeasure (fun x : ℝ ↦ x ^ 2)
          (2 * m) m m)
    have hmean : ν[id] = (m : ℝ) / 2 := by
      change ∫ x : ℝ, x ∂
        ((TauCeti.Probability.hypergeometricMeasure (2 * m) m m).map (Nat.cast : ℕ → ℝ)) =
        (m : ℝ) / 2
      rw [TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hK hK]
      push_cast
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm0]
    have hvar : Var[id; ν] = (m : ℝ) ^ 2 / (4 * (2 * (m : ℝ) - 1)) := by
      rw [TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hK hK]
      push_cast
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      field_simp [hm0, h2m1]
      norm_num
    have hcheb :=
      ProbabilityTheory.meas_ge_le_variance_div_sq hmem (c := (m : ℝ) / 4) (by positivity)
    rw [hmean, hvar] at hcheb
    have hsimp_var :
        ((m : ℝ) ^ 2 / (4 * (2 * (m : ℝ) - 1))) / ((m : ℝ) / 4) ^ 2 =
          4 / (2 * (m : ℝ) - 1) := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      field_simp [hm0, h2m1]
    rw [hsimp_var] at hcheb
    refine hμ_le.trans ?_
    rw [hB_eq]
    simpa [ν] using hcheb
  have hP_compl : P Eᶜ ≤ ENNReal.ofReal (4 / (2 * (m : ℝ) - 1)) := by
    change (μ.prod μ) Eᶜ ≤ ENNReal.ofReal (4 / (2 * (m : ℝ) - 1))
    rw [Measure.prod_apply hE_meas.compl]
    calc ∫⁻ X, μ (Prod.mk X ⁻¹' Eᶜ) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal (4 / (2 * (m : ℝ) - 1)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_mem] with X hX
          exact hslice_bound X hX
      _ = ENNReal.ofReal (4 / (2 * (m : ℝ) - 1)) := by simp
  have hP_compl_real : P.real Eᶜ ≤ 4 / (2 * (m : ℝ) - 1) := by
    rw [measureReal_def]
    have hnonneg : 0 ≤ 4 / (2 * (m : ℝ) - 1) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hden : 0 < 2 * (m : ℝ) - 1 := by linarith
      exact div_nonneg (by norm_num) hden.le
    calc (P Eᶜ).toReal ≤ (ENNReal.ofReal (4 / (2 * (m : ℝ) - 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_compl
      _ = 4 / (2 * (m : ℝ) - 1) := ENNReal.toReal_ofReal hnonneg
  have hprob_eq : P.real E = 1 - P.real Eᶜ := by
    have hu := measureReal_compl (μ := P) hE_meas
    have h1 : P.real Set.univ = 1 := probReal_univ
    linarith
  refine ⟨hsim, ?_⟩
  rw [hsim]
  change 1 - 4 / (2 * (m : ℝ) - 1) ≤ P.real E
  linarith

end Section3III

section Section3IVB

/-- Evaluating `BSet n S₁ S₂ σ` at `(X_α, Y_α)` instead of `(Y_α, X_α)` swaps the additive and
multiplicative affine hash parameters (`overlineM n p q σ S` uses `p + i * q mod n` whereas
`affineHash1 n x y i` uses `x * i + y mod n`). For `n = 3`, `k = 1`, `S₁ = {0}`, `S₂ = {1}`, and
`(X₀, Y₀) = (1, 3)` deterministically, the true probability `P(U₁(0) = U₂(0))` is `0` whereas the
parameter-swapped sum yields `1`. -/
theorem sec3IVB_eq2_parameter_swap_counterexample :
    let S₁ : Finset (Fin 3) := {0}
    let S₂ : Finset (Fin 3) := {1}
    let Pσ : Measure (Equiv.Perm (Fin 3)) := uniformOn Set.univ
    let Pxy : Measure (ℕ × ℕ) := Measure.dirac (1, 3)
    let P : Measure (Equiv.Perm (Fin 3) × (ℕ × ℕ)) := Pσ.prod Pxy
    P.real {ω | minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₁ ω.1 0 =
        minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₂ ω.1 0} = 0 ∧
      (1 / (Nat.factorial 3 : ℝ)) *
        ∑ σ : Equiv.Perm (Fin 3), ∑ pq ∈ BSet 3 S₁ S₂ σ, Pxy.real {pq} = 1 := by
  intro S₁ S₂ Pσ Pxy P
  have hae_xy : ∀ᵐ ω ∂P, ω.2 = (1, 3) := by
    have h13 : (Pxy {((1, 3) : ℕ × ℕ)}ᶜ) = 0 := by
      rw [show Pxy = Measure.dirac (1, 3) from rfl,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    have hprod : P {ω | ω.2 ≠ (1, 3)} = 0 := by
      have hmeas : MeasurableSet ({ω : Equiv.Perm (Fin 3) × (ℕ × ℕ) | ω.2 ≠ (1, 3)}) :=
        (measurableSet_singleton (1, 3)).compl.preimage measurable_snd
      change (Pσ.prod Pxy) _ = 0
      rw [Measure.prod_apply hmeas]
      have hslice : ∀ σ : Equiv.Perm (Fin 3), Pxy (Prod.mk σ ⁻¹' {ω | ω.2 ≠ (1, 3)}) = 0 := by
        intro σ
        rw [show Prod.mk σ ⁻¹' {ω : Equiv.Perm (Fin 3) × (ℕ × ℕ) | ω.2 ≠ (1, 3)} =
          {((1, 3) : ℕ × ℕ)}ᶜ from rfl]
        exact h13
      simp_rw [hslice]
      simp
    simpa [ae_iff] using hprod
  have hinj13 : Function.Injective (affineHash1 3 1 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [affineHash1_def, posModNat_def] at hij; norm_num at hij
    · simp only [affineHash1_def, posModNat_def] at hij; norm_num at hij
    · simp only [affineHash1_def, posModNat_def] at hij; norm_num at hij
    · rfl
    · simp only [affineHash1_def, posModNat_def] at hij; norm_num at hij
    · simp only [affineHash1_def, posModNat_def] at hij; norm_num at hij
    · simp only [affineHash1_def, posModNat_def] at hij; norm_num at hij
    · rfl
  have hlhs_null :
      P {ω | minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₁ ω.1 0 =
        minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₂ ω.1 0} = 0 := by
    have hae_ne : ∀ᵐ ω ∂P,
        minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₁ ω.1 0 ≠
          minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₂ ω.1 0 := by
      filter_upwards [hae_xy] with ω hω
      rw [hω]
      simp only [minHashSignature_apply]
      have hg1 : gammaSet S₁ ω.1 = {ω.1.symm 0} := by
        rw [gammaSet_eq_map_symm]; simp [S₁]
      have hg2 : gammaSet S₂ ω.1 = {ω.1.symm 1} := by
        rw [gammaSet_eq_map_symm]; simp [S₂]
      rw [hg1, hg2, minHashVal_singleton, minHashVal_singleton]
      intro heq
      have h01 : (0 : Fin 3) = 1 := ω.1.symm.injective (hinj13 heq)
      exact absurd h01 (by decide)
    simpa only [not_not] using ae_iff.mp hae_ne
  have hlhs :
      P.real {ω | minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₁ ω.1 0 =
        minHashSignature (fun (_ : Fin 1) i ↦ affineHash1 3 ω.2.1 ω.2.2 i) 4 S₂ ω.1 0} = 0 := by
    rw [measureReal_def, hlhs_null, ENNReal.toReal_zero]
  have hconst13 : ∀ i : Fin 3, posModNat 3 (1 + (i.1 + 1) * 3) = 1 := by
    intro i
    fin_cases i <;> simp [posModNat_def]
  have hmemB : ∀ σ : Equiv.Perm (Fin 3), ((1, 3) : ℕ × ℕ) ∈ BSet 3 S₁ S₂ σ := by
    intro σ
    rw [mem_BSet]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [overlineM_def, overlineM_def]
    have hg1 : gammaSet S₁ σ = {σ.symm 0} := by rw [gammaSet_eq_map_symm]; simp [S₁]
    have hg2 : gammaSet S₂ σ = {σ.symm 1} := by rw [gammaSet_eq_map_symm]; simp [S₂]
    rw [hg1, hg2, minHashVal_singleton, minHashVal_singleton, hconst13, hconst13]
  have hrhs_inner : ∀ σ : Equiv.Perm (Fin 3),
      ∑ pq ∈ BSet 3 S₁ S₂ σ, Pxy.real {pq} = 1 := by
    intro σ
    rw [Finset.sum_eq_single (1, 3)]
    · simp [Pxy, measureReal_def]
    · intro pq _ hpq
      simp [Pxy, measureReal_def, hpq]
    · intro hnot
      exact absurd (hmemB σ) hnot
  have hrhs :
      (1 / (Nat.factorial 3 : ℝ)) *
        ∑ σ : Equiv.Perm (Fin 3), ∑ pq ∈ BSet 3 S₁ S₂ σ, Pxy.real {pq} = 1 := by
    simp_rw [hrhs_inner]
    simp [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  exact ⟨hlhs, hrhs⟩

private def matchCount4 (i₀ i₁ : Fin 4) : ℕ :=
  ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter fun pq : ℕ × ℕ ↦
    affineHash1 4 pq.1 pq.2 i₀ = affineHash1 4 pq.1 pq.2 i₁).card

private lemma matchCount4_eq (i₀ i₁ : Fin 4) (h : i₀ ≠ i₁) :
    matchCount4 i₀ i₁ = if i₀.1 % 2 = i₁.1 % 2 then 8 else 4 := by
  fin_cases i₀ <;> fin_cases i₁ <;>
    first
    | exact absurd rfl h
    | decide

private lemma perm4_sum_symm_pair (g : Fin 4 → Fin 4 → ℝ) :
    3 * ∑ σ : Equiv.Perm (Fin 4), g (σ.symm 0) (σ.symm 1) =
      ∑ σ : Equiv.Perm (Fin 4), (g (σ.symm 0) (σ.symm 1) + g (σ.symm 0) (σ.symm 2) +
        g (σ.symm 0) (σ.symm 3)) := by
  have h12 : ∑ σ : Equiv.Perm (Fin 4), g (σ.symm 0) (σ.symm 1) =
      ∑ σ : Equiv.Perm (Fin 4), g (σ.symm 0) (σ.symm 2) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap (1 : Fin 4) 2)) _ _ fun σ ↦ ?_
    change g (σ.symm 0) (σ.symm 1) =
      g ((Equiv.swap (1 : Fin 4) 2 * σ).symm 0) ((Equiv.swap (1 : Fin 4) 2 * σ).symm 2)
    rw [Equiv.Perm.mul_def]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have h13 : ∑ σ : Equiv.Perm (Fin 4), g (σ.symm 0) (σ.symm 1) =
      ∑ σ : Equiv.Perm (Fin 4), g (σ.symm 0) (σ.symm 3) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap (1 : Fin 4) 3)) _ _ fun σ ↦ ?_
    change g (σ.symm 0) (σ.symm 1) =
      g ((Equiv.swap (1 : Fin 4) 3 * σ).symm 0) ((Equiv.swap (1 : Fin 4) 3 * σ).symm 3)
    rw [Equiv.Perm.mul_def]
    simp [Equiv.swap_apply_of_ne_of_ne]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h12, ← h13]
  ring

private lemma fin4_distinct_parity_sum {i₀ i₁ i₂ i₃ : Fin 4}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    (matchCount4 i₀ i₁ : ℝ) / 16 + (matchCount4 i₀ i₂ : ℝ) / 16 +
      (matchCount4 i₀ i₃ : ℝ) / 16 = 1 ∧
    ((matchCount4 i₀ i₁ : ℝ) / 16) ^ 2 + ((matchCount4 i₀ i₂ : ℝ) / 16) ^ 2 +
      ((matchCount4 i₀ i₃ : ℝ) / 16) ^ 2 = 3 / 8 := by
  rw [matchCount4_eq i₀ i₁ h01, matchCount4_eq i₀ i₂ h02, matchCount4_eq i₀ i₃ h03]
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    simp_all <;> norm_num

/-- Factoring the agreement probability of a two-coordinate MinHash signature as the product of
its marginal coordinatewise match probabilities fails because both coordinates share the same
row permutation `σ`. For `n = 4`, `k = 2`, `S₁ = {0}`, `S₂ = {1}`, uniform `σ` on `Equiv.Perm
(Fin 4)`, and i.i.d. uniform `(X_α, Y_α)` on `{1..4} × {1..4}`, each marginal match probability
is `1 / 3` whereas `P(simRU = 1) = 1 / 8 ≠ (1 / 3) * (1 / 3) = 1 / 9`. -/
theorem sec3IVB_eq3_shared_perm_counterexample :
    let S₁ : Finset (Fin 4) := {0}
    let S₂ : Finset (Fin 4) := {1}
    let Pσ : Measure (Equiv.Perm (Fin 4)) := uniformOn Set.univ
    let Qbox : Finset (ℕ × ℕ) := Finset.Icc 1 4 ×ˢ Finset.Icc 1 4
    let Q : Measure (ℕ × ℕ) := uniformOn (Qbox : Set (ℕ × ℕ))
    let Pxy : Measure (Fin 2 → ℕ × ℕ) := Measure.pi (fun _ : Fin 2 ↦ Q)
    let P : Measure (Equiv.Perm (Fin 4) × (Fin 2 → ℕ × ℕ)) := Pσ.prod Pxy
    let U₁ := fun (ω : Equiv.Perm (Fin 4) × (Fin 2 → ℕ × ℕ)) ↦
      minHashSignature (fun α i ↦ affineHash1 4 (ω.2 α).1 (ω.2 α).2 i) 5 S₁ ω.1
    let U₂ := fun (ω : Equiv.Perm (Fin 4) × (Fin 2 → ℕ × ℕ)) ↦
      minHashSignature (fun α i ↦ affineHash1 4 (ω.2 α).1 (ω.2 α).2 i) 5 S₂ ω.1
    (∀ α : Fin 2, P.real {ω | U₁ ω α = U₂ ω α} = 1 / 3) ∧
      P.real {ω | simRU (U₁ ω) (U₂ ω) = 1} = 1 / 8 ∧
      P.real {ω | simRU (U₁ ω) (U₂ ω) = 1} ≠
        ∏ α : Fin 2, P.real {ω | U₁ ω α = U₂ ω α} := by
  intro S₁ S₂ Pσ Qbox Q Pxy P U₁ U₂
  have hQ_ne : Qbox.Nonempty := ⟨(1, 1), by decide⟩
  have hQ_card : #Qbox = 16 := by decide
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_uniformOn Qbox.finite_toSet hQ_ne
  let _ : IsProbabilityMeasure Pxy := by
    change IsProbabilityMeasure (Measure.pi _)
    infer_instance
  have hU_eq : ∀ (σ : Equiv.Perm (Fin 4)) (f : Fin 2 → ℕ × ℕ) (α : Fin 2),
      (U₁ (σ, f) α = U₂ (σ, f) α) ↔
        affineHash1 4 (f α).1 (f α).2 (σ.symm 0) =
          affineHash1 4 (f α).1 (f α).2 (σ.symm 1) := by
    intro σ f α
    have hg1 : gammaSet S₁ σ = {σ.symm 0} := by rw [gammaSet_eq_map_symm]; simp [S₁]
    have hg2 : gammaSet S₂ σ = {σ.symm 1} := by rw [gammaSet_eq_map_symm]; simp [S₂]
    simp only [U₁, U₂, minHashSignature_apply, hg1, hg2, minHashVal_singleton]
  let Epair (i₀ i₁ : Fin 4) : Set (ℕ × ℕ) :=
    {pq | affineHash1 4 pq.1 pq.2 i₀ = affineHash1 4 pq.1 pq.2 i₁}
  have hQ_pair :
      ∀ i₀ i₁ : Fin 4, Q (Epair i₀ i₁) = ENNReal.ofReal ((matchCount4 i₀ i₁ : ℝ) / 16) := by
    intro i₀ i₁
    rw [← ENNReal.ofReal_toReal (a := Q (Epair i₀ i₁)) (measure_ne_top Q _)]
    congr 1
    change Q.real (Epair i₀ i₁) = (matchCount4 i₀ i₁ : ℝ) / 16
    have hE_fin : (Qbox : Set (ℕ × ℕ)) ∩ Epair i₀ i₁ =
        ((Qbox.filter fun pq : ℕ × ℕ ↦
          affineHash1 4 pq.1 pq.2 i₀ = affineHash1 4 pq.1 pq.2 i₁) : Finset (ℕ × ℕ)) := by
      ext pq; simp [Epair]
    rw [measureReal_def, show Q = uniformOn (Qbox : Set (ℕ × ℕ)) from rfl,
      ← uniformOn_inter_self Qbox.finite_toSet, hE_fin, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hQ_card]
    rfl
  have hslice_marg : ∀ (α : Fin 2) (σ : Equiv.Perm (Fin 4)),
      Pxy {f : Fin 2 → ℕ × ℕ | U₁ (σ, f) α = U₂ (σ, f) α} =
        ENNReal.ofReal ((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) := by
    intro α σ
    have hset : {f : Fin 2 → ℕ × ℕ | U₁ (σ, f) α = U₂ (σ, f) α} =
        (fun f : Fin 2 → ℕ × ℕ ↦ f α) ⁻¹' Epair (σ.symm 0) (σ.symm 1) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Epair, hU_eq]
    rw [hset, (measurePreserving_eval (fun _ : Fin 2 ↦ Q) α).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet, hQ_pair]
  have hmarg : ∀ α : Fin 2, P.real {ω | U₁ ω α = U₂ ω α} = 1 / 3 := by
    intro α
    rw [measureReal_def]
    have hmeas : MeasurableSet {ω : Equiv.Perm (Fin 4) × (Fin 2 → ℕ × ℕ) | U₁ ω α = U₂ ω α} :=
      MeasurableSet.of_discrete
    have hprod_eq : P {ω | U₁ ω α = U₂ ω α} =
        ∫⁻ σ : Equiv.Perm (Fin 4),
          ENNReal.ofReal ((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ∂Pσ := by
      change (Pσ.prod Pxy) _ = _
      rw [Measure.prod_apply hmeas]
      refine lintegral_congr fun σ ↦ hslice_marg α σ
    rw [hprod_eq]
    have hint_eq : (∫⁻ σ : Equiv.Perm (Fin 4),
        ENNReal.ofReal ((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ∂Pσ).toReal =
        ∫ σ : Equiv.Perm (Fin 4), (matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16 ∂Pσ := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun σ ↦ by positivity) Measurable.of_discrete.aestronglyMeasurable]
    rw [hint_eq]
    rw [show Pσ = uniformOn ((Finset.univ : Finset (Equiv.Perm (Fin 4))) : Set _) by
      rw [Finset.coe_univ]]
    rw [Finset.integral_uniformOn_finset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hsum3 : ∑ σ : Equiv.Perm (Fin 4), (matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16 =
        (Nat.factorial 4 : ℝ) / 3 := by
      have hp := perm4_sum_symm_pair (fun i₀ i₁ ↦ (matchCount4 i₀ i₁ : ℝ) / 16)
      have hconst : ∑ σ : Equiv.Perm (Fin 4),
          ((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16 +
            (matchCount4 (σ.symm 0) (σ.symm 2) : ℝ) / 16 +
            (matchCount4 (σ.symm 0) (σ.symm 3) : ℝ) / 16) =
          (Nat.factorial 4 : ℝ) := by
        have heach : ∀ σ : Equiv.Perm (Fin 4),
            (matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16 +
              (matchCount4 (σ.symm 0) (σ.symm 2) : ℝ) / 16 +
              (matchCount4 (σ.symm 0) (σ.symm 3) : ℝ) / 16 = 1 := fun σ ↦
          (fin4_distinct_parity_sum
            (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
            (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
            (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))).1
        simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      linarith
    rw [hsum3, show Nat.factorial 4 = 24 by decide]
    norm_num
  have hsim_iff : ∀ ω : Equiv.Perm (Fin 4) × (Fin 2 → ℕ × ℕ),
      simRU (U₁ ω) (U₂ ω) = 1 ↔ (U₁ ω 0 = U₂ ω 0 ∧ U₁ ω 1 = U₂ ω 1) := by
    intro ω
    rw [simRU_def]
    push_cast
    have h2pos : (2 : ℝ) ≠ 0 := by norm_num
    rw [div_eq_one_iff_eq h2pos]
    constructor
    · intro hcard
      have hcard' : #(Finset.univ.filter fun α : Fin 2 ↦ U₁ ω α = U₂ ω α) = 2 := by
        exact_mod_cast hcard
      have hall : Finset.univ.filter (fun α : Fin 2 ↦ U₁ ω α = U₂ ω α) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard')
      have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun α : Fin 2 ↦ U₁ ω α = U₂ ω α) :=
        hall.symm ▸ Finset.mem_univ (0 : Fin 2)
      have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun α : Fin 2 ↦ U₁ ω α = U₂ ω α) :=
        hall.symm ▸ Finset.mem_univ (1 : Fin 2)
      exact ⟨(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp h1).2⟩
    · rintro ⟨h0, h1⟩
      have hall : Finset.univ.filter (fun α : Fin 2 ↦ U₁ ω α = U₂ ω α) = Finset.univ := by
        ext α
        fin_cases α <;> simp [h0, h1]
      rw [hall]
      norm_num
  have hjoint : P.real {ω | simRU (U₁ ω) (U₂ ω) = 1} = 1 / 8 := by
    rw [measureReal_def]
    have hmeas : MeasurableSet {ω : Equiv.Perm (Fin 4) × (Fin 2 → ℕ × ℕ) |
        simRU (U₁ ω) (U₂ ω) = 1} := MeasurableSet.of_discrete
    have hslice_joint : ∀ σ : Equiv.Perm (Fin 4),
        Pxy (Prod.mk σ ⁻¹' {ω | simRU (U₁ ω) (U₂ ω) = 1}) =
          ENNReal.ofReal (((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ^ 2) := by
      intro σ
      have hset : Prod.mk σ ⁻¹' {ω | simRU (U₁ ω) (U₂ ω) = 1} =
          Set.univ.pi (fun _ : Fin 2 ↦ Epair (σ.symm 0) (σ.symm 1)) := by
        ext f
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsim_iff, Set.mem_univ_pi, Epair, hU_eq]
        exact ⟨fun ⟨h0, h1⟩ α ↦ by fin_cases α <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
      rw [hset, Measure.pi_pi, Fin.prod_univ_two, hQ_pair, ← ENNReal.ofReal_mul (by positivity),
        sq]
    have hprod_eq : P {ω | simRU (U₁ ω) (U₂ ω) = 1} =
        ∫⁻ σ : Equiv.Perm (Fin 4),
          ENNReal.ofReal (((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ^ 2) ∂Pσ := by
      change (Pσ.prod Pxy) _ = _
      rw [Measure.prod_apply hmeas]
      exact lintegral_congr hslice_joint
    rw [hprod_eq]
    have hint_eq : (∫⁻ σ : Equiv.Perm (Fin 4),
        ENNReal.ofReal (((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ^ 2) ∂Pσ).toReal =
        ∫ σ : Equiv.Perm (Fin 4), ((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ^ 2 ∂Pσ := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun σ ↦ by positivity) Measurable.of_discrete.aestronglyMeasurable]
    rw [hint_eq]
    rw [show Pσ = uniformOn ((Finset.univ : Finset (Equiv.Perm (Fin 4))) : Set _) by
      rw [Finset.coe_univ]]
    rw [Finset.integral_uniformOn_finset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hsum3 : ∑ σ : Equiv.Perm (Fin 4),
        ((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ^ 2 =
        (3 / 8 : ℝ) * (Nat.factorial 4 : ℝ) / 3 := by
      have hp := perm4_sum_symm_pair (fun i₀ i₁ ↦ ((matchCount4 i₀ i₁ : ℝ) / 16) ^ 2)
      have hconst : ∑ σ : Equiv.Perm (Fin 4),
          (((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ^ 2 +
            ((matchCount4 (σ.symm 0) (σ.symm 2) : ℝ) / 16) ^ 2 +
            ((matchCount4 (σ.symm 0) (σ.symm 3) : ℝ) / 16) ^ 2) =
          (3 / 8 : ℝ) * (Nat.factorial 4 : ℝ) := by
        have heach : ∀ σ : Equiv.Perm (Fin 4),
            ((matchCount4 (σ.symm 0) (σ.symm 1) : ℝ) / 16) ^ 2 +
              ((matchCount4 (σ.symm 0) (σ.symm 2) : ℝ) / 16) ^ 2 +
              ((matchCount4 (σ.symm 0) (σ.symm 3) : ℝ) / 16) ^ 2 = 3 / 8 := fun σ ↦
          (fin4_distinct_parity_sum
            (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
            (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
            (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))).2
        simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      linarith
    rw [hsum3, show Nat.factorial 4 = 24 by decide]
    norm_num
  refine ⟨hmarg, hjoint, ?_⟩
  rw [hjoint, Fin.prod_univ_two, hmarg 0, hmarg 1]
  norm_num

end Section3IVB

section Section3IVC

private def perm2EquivFin2 : Equiv.Perm (Fin 2) ≃ Fin 2 where
  toFun σ := σ 0
  invFun b := if b = 0 then 1 else Equiv.swap (0 : Fin 2) 1
  left_inv σ := by
    ext i
    have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
    fin_cases i <;> by_cases h : σ 0 = 0
    · simp [h]
    · have h0 : σ 0 = 1 := Fin.ext (by
        have := (σ 0).isLt; have : (σ 0).1 ≠ 0 := fun hz ↦ h (Fin.ext hz); omega)
      simp [h0]
    · have h1 : σ 1 = 1 := Fin.ext (by
        have := (σ 1).isLt; have : (σ 1).1 ≠ (σ 0).1 := fun he ↦ hne (Fin.ext he)
        have : (σ 0).1 = 0 := congrArg Fin.val h; omega)
      simp [h, h1]
    · have h0 : σ 0 = 1 := Fin.ext (by
        have := (σ 0).isLt; have : (σ 0).1 ≠ 0 := fun hz ↦ h (Fin.ext hz); omega)
      have h1 : σ 1 = 0 := Fin.ext (by
        have := (σ 1).isLt; have : (σ 1).1 ≠ (σ 0).1 := fun he ↦ hne (Fin.ext he)
        have : (σ 0).1 = 1 := congrArg Fin.val h0; omega)
      simp [h, h1]
  right_inv b := by fin_cases b <;> simp

private lemma perm2_uniformOn_apply_zero :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin 2)))) {σ | σ 0 = 0} = (2 : ℝ≥0∞)⁻¹ := by
  have hpre : {σ : Equiv.Perm (Fin 2) | σ 0 = 0} =
      perm2EquivFin2 ⁻¹' (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
    ext σ; simp [perm2EquivFin2]
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    perm2EquivFin2.map_uniformOn_univ, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter]
  norm_num [one_div]

private lemma perm2_minHashVal_match_iff (σ : Equiv.Perm (Fin 2)) :
    (minHashVal 3 (fun i ↦ (σ i).1 + 1) ({0} : Finset (Fin 2)) =
      minHashVal 3 (fun i ↦ (σ i).1 + 1) ({0, 1} : Finset (Fin 2))) ↔ σ 0 = 0 := by
  have h01 : ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} := rfl
  have hS₂ : minHashVal 3 (fun i ↦ (σ i).1 + 1) ({0, 1} : Finset (Fin 2)) =
      min ((σ 0).1 + 1) ((σ 1).1 + 1) := by
    rw [h01, minHashVal_union 3 _ (fun i _ ↦ (Nat.succ_le_of_lt (σ i).isLt).trans (by decide)),
      minHashVal_singleton, minHashVal_singleton]
  rw [minHashVal_singleton, hS₂, Fin.ext_iff]
  have hne : (σ 0).1 ≠ (σ 1).1 := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
  omega

private lemma perm2_matchCount_hasLaw_binomial (k : ℕ) :
    let Pk : Measure (Fin k → Equiv.Perm (Fin 2)) := Measure.pi fun _ : Fin k ↦ uniformOn Set.univ
    HasLaw
      (fun ω : Fin k → Equiv.Perm (Fin 2) ↦
        ∑ α : Fin k,
          if minHashVal 3 (fun i ↦ (ω α i).1 + 1) ({0} : Finset (Fin 2)) =
              minHashVal 3 (fun i ↦ (ω α i).1 + 1) ({0, 1} : Finset (Fin 2)) then 1 else 0)
      (ProbabilityTheory.binomial k ⟨1 / 2, by norm_num⟩) Pk := by
  intro Pk
  let μ₂ : Measure (Equiv.Perm (Fin 2)) := uniformOn Set.univ
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let f2 : Equiv.Perm (Fin 2) → ℕ := fun σ ↦ if σ 0 = 0 then 1 else 0
  let X : Fin k → (Fin k → Equiv.Perm (Fin 2)) → ℕ := fun α ω ↦ f2 (ω α)
  have hX_law : ∀ α : Fin k, HasLaw (X α) (bernoulliMeasure (1 : ℕ) 0 pHalf) Pk := fun α ↦ by
    have hprob : Pk.real {ω : Fin k → Equiv.Perm (Fin 2) | ω α 0 = 0} = 1 / 2 := by
      have hmap : Pk.map (fun ω ↦ ω α) = μ₂ :=
        (measurePreserving_eval (fun _ : Fin k ↦ μ₂) α).map_eq
      rw [measureReal_def, show {ω : Fin k → Equiv.Perm (Fin 2) | ω α 0 = 0} =
          (fun ω ↦ ω α) ⁻¹' {σ : Equiv.Perm (Fin 2) | σ 0 = 0} from rfl,
        ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap,
        perm2_uniformOn_apply_zero]
      norm_num
    have hind := hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := Pk)
      (MeasurableSet.of_discrete :
        MeasurableSet {ω : Fin k → Equiv.Perm (Fin 2) | ω α 0 = 0}).nullMeasurableSet
    have hp : (⟨Pk.real {ω : Fin k → Equiv.Perm (Fin 2) | ω α 0 = 0},
        measureReal_nonneg, measureReal_le_one⟩ : unitInterval) = pHalf := Subtype.ext hprob
    rw [hp] at hind
    have hfun : ({ω : Fin k → Equiv.Perm (Fin 2) | ω α 0 = 0}).indicator
        (1 : (Fin k → Equiv.Perm (Fin 2)) → ℕ) = X α :=
      funext fun ω ↦ by simp [X, f2, Set.indicator_apply]
    exact hfun ▸ hind
  have hindep : iIndepFun X Pk :=
    (iIndepFun_pi (μ := fun _ : Fin k ↦ μ₂) fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ f2) (fun _ ↦ Measurable.of_discrete)
  have hsum : (fun ω : Fin k → Equiv.Perm (Fin 2) ↦ ∑ α : Fin k,
        if minHashVal 3 (fun i ↦ (ω α i).1 + 1) ({0} : Finset (Fin 2)) =
            minHashVal 3 (fun i ↦ (ω α i).1 + 1) ({0, 1} : Finset (Fin 2)) then 1 else 0) =
      fun ω ↦ ∑ α : Fin k, X α ω := funext fun ω ↦ Finset.sum_congr rfl fun α _ ↦ by
    simp only [X, f2, perm2_minHashVal_match_iff]
  rw [hsum]
  simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    hindep hX_law

/-- Omitting the complement product `∏ α ∉ C, (1 - P_{Z_α}(t(B)(S₁, S₂)))` from the
independent-permutation probability mass formula invalidates the identity: for `n = 2`, `k = 2`,
`t = 1` (`s = 1 / 2`), `S₁ = {0}`, `S₂ = {0, 1}`, and i.i.d. uniform permutations `Z₀, Z₁` of
`Fin 2`, each marginal `P_{Z_α}(t(B)(S₁, S₂))` equals `1 / 2` and `P(simRU = 1 / 2) = 1 / 2`,
whereas the sum without the complement factor evaluates to `1`. -/
theorem sec3IVC_probaEstimRum_counterexample :
    let S₁ : Finset (Fin 2) := {0}
    let S₂ : Finset (Fin 2) := {0, 1}
    let P : Measure (Fin 2 → Equiv.Perm (Fin 2)) := Measure.pi fun _ : Fin 2 ↦ uniformOn Set.univ
    let U₁ := fun (Z : Fin 2 → Equiv.Perm (Fin 2)) (α : Fin 2) ↦
      minHashVal 3 (fun i ↦ (Z α i).1 + 1) S₁
    let U₂ := fun (Z : Fin 2 → Equiv.Perm (Fin 2)) (α : Fin 2) ↦
      minHashVal 3 (fun i ↦ (Z α i).1 + 1) S₂
    let tB : Set (Equiv.Perm (Fin 2)) :=
      {τ | minHashVal 3 (fun i ↦ (τ i).1 + 1) (S₁ ∩ S₂) <
        minHashVal 3 (fun i ↦ (τ i).1 + 1) ((S₁ \ S₂) ∪ (S₂ \ S₁))}
    (∀ α : Fin 2, (P.map (fun Z ↦ Z α)).real tB = 1 / 2) ∧
      P.real {Z | simRU (U₁ Z) (U₂ Z) = (1 : ℝ) / 2} = 1 / 2 ∧
      (∑ C ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        ∏ α ∈ C, (P.map (fun Z ↦ Z α)).real tB) = 1 ∧
      P.real {Z | simRU (U₁ Z) (U₂ Z) = (1 : ℝ) / 2} ≠
        ∑ C ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
          ∏ α ∈ C, (P.map (fun Z ↦ Z α)).real tB := by
  intro S₁ S₂ P U₁ U₂ tB
  let μ₂ : Measure (Equiv.Perm (Fin 2)) := uniformOn Set.univ
  have htB_eq : tB = {τ : Equiv.Perm (Fin 2) | τ 0 = 0} := by
    have hi : S₁ ∩ S₂ = {0} := by decide
    have hd : (S₁ \ S₂) ∪ (S₂ \ S₁) = {1} := by decide
    ext τ
    simp only [tB, hi, hd, Set.mem_ofPred_eq, minHashVal_singleton, Fin.ext_iff]
    have hne : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
    have hne' : (τ 0).1 ≠ (τ 1).1 := fun h ↦ hne (Fin.ext h)
    omega
  have hmarg : ∀ α : Fin 2, (P.map (fun Z ↦ Z α)).real tB = 1 / 2 := fun α ↦ by
    have hmap : P.map (fun Z ↦ Z α) = μ₂ :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ₂) α).map_eq
    rw [hmap, htB_eq, measureReal_def, perm2_uniformOn_apply_zero]
    norm_num
  have hsum : (∑ C ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
      ∏ α ∈ C, (P.map (fun Z ↦ Z α)).real tB) = 1 := by
    have hprod : ∀ C ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        (∏ α ∈ C, (P.map (fun Z ↦ Z α)).real tB) = 1 / 2 := fun C hC ↦ by
      rw [Finset.prod_congr rfl fun α _ ↦ hmarg α, Finset.prod_const,
        (Finset.mem_powersetCard.mp hC).2, pow_one]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hsim_eval : P.real {Z | simRU (U₁ Z) (U₂ Z) = (1 : ℝ) / 2} = 1 / 2 := by
    let cnt : (Fin 2 → Equiv.Perm (Fin 2)) → ℕ := fun Z ↦
      ∑ α : Fin 2, if U₁ Z α = U₂ Z α then 1 else 0
    have hev : {Z | simRU (U₁ Z) (U₂ Z) = (1 : ℝ) / 2} = cnt ⁻¹' {1} := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, simRU_def,
        Finset.card_filter, cnt]
      have hc2 : (2 : ℝ) ≠ 0 := by norm_num
      rw [Nat.cast_ofNat, div_eq_iff hc2, one_div_mul_cancel hc2]
      exact Nat.cast_eq_one
    rw [hev, ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton 1),
      (perm2_matchCount_hasLaw_binomial 2).map_eq]
    change Bin(2, ⟨1 / 2, by norm_num⟩).real {1} = 1 / 2
    rw [binomial_real_singleton]
    norm_num
  exact ⟨hmarg, hsim_eval, hsum, by linarith⟩

/-- For `n = 3`, `k = 1`, and a uniformly chosen map `Fin 3 → Fin 3`, the event `D₃` of all
rows being pairwise distinct has probability `2 / 9`, whereas `p_{i,j} = 1 / 3` for all `i ≠ j`
gives `1 - 3 * (1 / 3) = 0` (unordered pairs) and `1 - 6 * (1 / 3) = -1` (ordered distinct
pairs), neither equal to `2 / 9`. -/
theorem sec3IVC_conditionEstimRum_counterexample :
    let P : Measure (Fin 3 → Fin 3) := uniformOn Set.univ
    let D₃ : Set (Fin 3 → Fin 3) := {f | Function.Injective f}
    let p01 : ℝ := P.real {f : Fin 3 → Fin 3 | f 0 = f 1}
    P.real D₃ = 2 / 9 ∧
      (∀ i j : Fin 3, i ≠ j → P.real {f : Fin 3 → Fin 3 | f i = f j} = 1 / 3) ∧
      1 - (#(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) : ℝ) * p01 = 0 ∧
      1 - (#(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2) : ℝ) * p01 = -1 ∧
      1 - (#(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) : ℝ) * p01 ≠ P.real D₃ ∧
      1 - (#(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2) : ℝ) * p01 ≠ P.real D₃ := by
  intro P D₃ p01
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun f ↦ (f 0, f 1, f 2)
      invFun := fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ ↦ rfl }
  have hP_card : Fintype.card (Fin 3 → Fin 3) = 27 := by norm_num
  have he_map : P.map e = uniformOn Set.univ := e.map_uniformOn_univ
  have hD_eval : P.real D₃ = 2 / 9 := by
    have hpre : D₃ =
        e ⁻¹' {t : Fin 3 × Fin 3 × Fin 3 | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} := by
      ext f
      simp only [D₃, Set.mem_ofPred_eq, Set.mem_preimage, e, Function.Injective]
      constructor
      · intro hinj
        exact ⟨fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
          fun h ↦ absurd (hinj h) (by decide)⟩
      · rintro ⟨h01, h02, h12⟩ i j hij
        fin_cases i <;> fin_cases j <;> simp_all
    rw [hpre, ← map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
      he_map]
    let S : Finset (Fin 3 × Fin 3 × Fin 3) :=
      Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    have hS : {t : Fin 3 × Fin 3 × Fin 3 | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} =
        (S : Set (Fin 3 × Fin 3 × Fin 3)) := by
      ext t; simp [S]
    rw [hS, Finset.uniformOn_univ_real_finset]
    have hSc : #S = 6 := by decide
    have hTc : Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 := by decide
    rw [hSc, hTc]
    norm_num
  have hp_eval : ∀ i j : Fin 3, i ≠ j → P.real {f : Fin 3 → Fin 3 | f i = f j} = 1 / 3 := by
    intro i j hij
    have hmap : P.real {f : Fin 3 → Fin 3 | f i = f j} =
        (uniformOn (Set.univ : Set (Fin 3 × Fin 3 × Fin 3))).real
          {t : Fin 3 × Fin 3 × Fin 3 |
            e.symm t i = e.symm t j} := by
      rw [← he_map, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
      congr 1
      ext f
      simp
    have hset : {t : Fin 3 × Fin 3 × Fin 3 | e.symm t i = e.symm t j} =
        ((Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 ↦ e.symm t i = e.symm t j) :
          Set _) := by
      ext t; simp
    have hcard : #(Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 ↦
        e.symm t i = e.symm t j) = 9 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    rw [hmap, hset, Finset.uniformOn_univ_real_finset, hcard]
    norm_num
  have hp01 : p01 = 1 / 3 := hp_eval 0 1 (by decide)
  have hc_lt : #(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) = 3 := by decide
  have hc_ne : #(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2) = 6 := by decide
  have h1 : 1 - (#(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) : ℝ) * p01 = 0 := by
    rw [hc_lt, hp01]; norm_num
  have h2 : 1 - (#(Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2) : ℝ) * p01 = -1 := by
    rw [hc_ne, hp01]; norm_num
  refine ⟨hD_eval, hp_eval, h1, h2, ?_, ?_⟩ <;> linarith

/-- The probability of a single uniform-permutation MinHash match is `jaccardSim S₁ S₂`, not
`#(S₁ ∩ S₂) / n`: for `n = 4`, `S₁ = {0, 1}`, `S₂ = {0}`, both `jaccardSim S₁ S₂` and the
permutation match probability equal `1 / 2`, whereas `#(S₁ ∩ S₂) / 4 = 1 / 4`. -/
theorem sec3IVC_L897_div_n_counterexample :
    let S₁ : Finset (Fin 4) := {0, 1}
    let S₂ : Finset (Fin 4) := {0}
    let P : Measure (Equiv.Perm (Fin 4)) := uniformOn Set.univ
    jaccardSim S₁ S₂ = 1 / 2 ∧
      P.real {σ | minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₁ 1) =
        minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₂ 1)} = 1 / 2 ∧
      (#(S₁ ∩ S₂) : ℝ) / 4 = 1 / 4 ∧
      (#(S₁ ∩ S₂) : ℝ) / 4 ≠ jaccardSim S₁ S₂ := by
  intro S₁ S₂ P
  have hsim : jaccardSim S₁ S₂ = 1 / 2 := by
    rw [jaccardSim_def]
    have hi : #(S₁ ∩ S₂) = 1 := by decide
    have hu : #(S₁ ∪ S₂) = 2 := by decide
    rw [hi, hu]; norm_num
  have hdiv : (#(S₁ ∩ S₂) : ℝ) / 4 = 1 / 4 := by
    have hi : #(S₁ ∩ S₂) = 1 := by decide
    rw [hi]; norm_num
  have hmatch_iff : ∀ σ : Equiv.Perm (Fin 4),
      (minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₁ 1) =
        minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₂ 1)) ↔ σ 0 < σ 1 := by
    intro σ
    rw [gammaSet_one, gammaSet_one]
    have hS₁ : minHashVal 5 (fun i ↦ (σ i).1 + 1) ({0, 1} : Finset (Fin 4)) =
        min ((σ 0).1 + 1) ((σ 1).1 + 1) := by
      have h01 : ({0, 1} : Finset (Fin 4)) = {0} ∪ {1} := rfl
      rw [h01, minHashVal_union 5 _ (fun i _ ↦ (Nat.succ_le_of_lt (σ i).isLt).trans (by decide)),
        minHashVal_singleton, minHashVal_singleton]
    rw [show S₁ = {0, 1} from rfl, show S₂ = {0} from rfl, hS₁, minHashVal_singleton]
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    omega
  have hset : {σ : Equiv.Perm (Fin 4) |
      minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₁ 1) =
        minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₂ 1)} =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 0 < σ 1) : Set _) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmatch_iff σ
  have hcard_eq : #(Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 0 < σ 1) =
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 1 < σ 0) := by
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap (0 : Fin 4) 1) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right] at hσ ⊢
      exact hσ
    · intro σ₁ _ σ₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      refine ⟨τ * Equiv.swap (0 : Fin 4) 1, ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right] at hτ ⊢
      exact hτ
  have hpart : #(Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 0 < σ 1) +
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 1 < σ 0) = 24 := by
    have hunion :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 0 < σ 1) ∪
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 1 < σ 0) = Finset.univ := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (σ.injective.ne (by decide))
    have hdisj : Disjoint
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 0 < σ 1)
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 1 < σ 0) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hc : #(Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 0 < σ 1) = 12 := by omega
  have hprob : P.real {σ | minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₁ 1) =
      minHashVal 5 (fun i ↦ (σ i).1 + 1) (gammaSet S₂ 1)} = 1 / 2 := by
    rw [hset]
    change (uniformOn (Set.univ : Set (Equiv.Perm (Fin 4)))).real _ = _
    rw [Finset.uniformOn_univ_real_finset, hc, Fintype.card_perm, Fintype.card_fin]
    norm_num
  exact ⟨hsim, hprob, hdiv, by linarith⟩

/-- The Gaussian standardization hypothesis `sim ≠ 0` omits the boundary case `sim = 1`, where
`sim * (1 - sim) = 0` and `simRU = 1` deterministically for every `k ≥ 1`. -/
theorem sec3IVC_L921_sim_one_degenerate :
    let S₁ : Finset (Fin 2) := {0, 1}
    let S₂ : Finset (Fin 2) := {0, 1}
    jaccardSim S₁ S₂ ≠ 0 ∧
      jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂) = 0 ∧
      ∀ {k : ℕ}, 0 < k → ∀ Z : Fin k → Equiv.Perm (Fin 2),
        simRU (fun α ↦ minHashVal 3 (fun i ↦ (Z α i).1 + 1) (gammaSet S₁ 1))
          (fun α ↦ minHashVal 3 (fun i ↦ (Z α i).1 + 1) (gammaSet S₂ 1)) = 1 := by
  intro S₁ S₂
  have h1 : jaccardSim S₁ S₂ = 1 := jaccardSim_self_of_nonempty ⟨0, by decide⟩
  refine ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, ?_⟩
  intro k hk Z
  exact simRU_self hk _

private lemma central_binom_div_four_pow_le {m : ℕ} (hm : 2 ≤ m) :
    ((2 * m).choose m : ℝ) / 4 ^ m ≤ 3 / 8 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h42 : Nat.choose (2 * 2) 2 = 6 := by decide
    rw [h42]
    norm_num
  | succ m hm ih =>
    have h1 : (2 * m + 2) * (2 * m + 1).choose m = (2 * m + 2).choose (m + 1) * (m + 1) := by
      simpa using Nat.add_one_mul_choose_eq (2 * m + 1) m
    have h2 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) := by
      simpa using Nat.add_one_mul_choose_eq (2 * m) m
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
    have hrec : (m + 1) * (2 * (m + 1)).choose (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
      calc (m + 1) * (2 * (m + 1)).choose (m + 1)
          = (2 * m + 2).choose (m + 1) * (m + 1) := by rw [h2m, mul_comm]
        _ = (2 * m + 2) * (2 * m + 1).choose m := h1.symm
        _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [← hsym]; ring
        _ = 2 * ((2 * m + 1) * (2 * m).choose m) := by rw [← h2]
        _ = 2 * (2 * m + 1) * (2 * m).choose m := by ring
    have hrecR : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast hrec
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hstep : ((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (((2 * m).choose m : ℝ) / 4 ^ m) := by
      rw [pow_succ]
      field_simp [hm1.ne']
      linarith [hrecR]
    have hfrac : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hnonneg : 0 ≤ ((2 * m).choose m : ℝ) / 4 ^ m := by positivity
    rw [hstep]
    exact (mul_le_mul_of_nonneg_right hfrac hnonneg).trans (by linarith)

/-- Dividing the 95% confidence interval half-width by `k` instead of `√k` collapses its
coverage probability: for `n = 2`, `S₁ = {0}`, `S₂ = {0, 1}` (`jaccardSim S₁ S₂ = 1 / 2`), and
any even `k = 2 * m` (`m ≥ 2`) under i.i.d. uniform random permutations of `Fin 2`, the actual
coverage probability of the `1 / k`-scaled interval is at most `3 / 8 < 0.95` (and equals `3 / 8`
when `k = 4`). -/
theorem sec3IVC_L929_ci_width_counterexample {m : ℕ} (hm : 2 ≤ m) :
    let S₁ : Finset (Fin 2) := {0}
    let S₂ : Finset (Fin 2) := {0, 1}
    let k : ℕ := 2 * m
    let Pk : Measure (Fin k → Equiv.Perm (Fin 2)) :=
      Measure.pi fun _ : Fin k ↦ uniformOn Set.univ
    let U₁ := fun (ω : Fin k → Equiv.Perm (Fin 2)) (α : Fin k) ↦
      minHashVal 3 (fun i ↦ (ω α i).1 + 1) (gammaSet S₁ 1)
    let U₂ := fun (ω : Fin k → Equiv.Perm (Fin 2)) (α : Fin k) ↦
      minHashVal 3 (fun i ↦ (ω α i).1 + 1) (gammaSet S₂ 1)
    jaccardSim S₁ S₂ = 1 / 2 ∧
      Pk.real {ω | |jaccardSim S₁ S₂ - simRU (U₁ ω) (U₂ ω)| ≤
        (1.96 : ℝ) * Real.sqrt (simRU (U₁ ω) (U₂ ω) * (1 - simRU (U₁ ω) (U₂ ω))) / (k : ℝ)} ≤
          3 / 8 ∧
      (m = 2 → Pk.real {ω | |jaccardSim S₁ S₂ - simRU (U₁ ω) (U₂ ω)| ≤
        (1.96 : ℝ) * Real.sqrt (simRU (U₁ ω) (U₂ ω) * (1 - simRU (U₁ ω) (U₂ ω))) / (k : ℝ)} =
          3 / 8) := by
  intro S₁ S₂ k Pk U₁ U₂
  have hsim : jaccardSim S₁ S₂ = 1 / 2 := by
    rw [jaccardSim_def]
    have hi : #(S₁ ∩ S₂) = 1 := by decide
    have hu : #(S₁ ∪ S₂) = 2 := by decide
    rw [hi, hu]; norm_num
  let pHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let X : Fin k → (Fin k → Equiv.Perm (Fin 2)) → ℕ :=
    fun α ω ↦ if U₁ ω α = U₂ ω α then 1 else 0
  have hsum_law : HasLaw (fun ω ↦ ∑ α : Fin k, X α ω) Bin(k, pHalf) Pk := by
    simpa only [X, U₁, U₂, S₁, S₂, gammaSet_one] using perm2_matchCount_hasLaw_binomial k
  have hsimRU_eq : ∀ ω : Fin k → Equiv.Perm (Fin 2),
      simRU (U₁ ω) (U₂ ω) = ((∑ α : Fin k, X α ω : ℕ) : ℝ) / k := fun ω ↦ by
    rw [simRU_def, Finset.card_filter]
  have hci_iff : ∀ t : ℕ,
      (|(1 / 2 : ℝ) - (t : ℝ) / (k : ℝ)| ≤
        (1.96 : ℝ) * Real.sqrt (((t : ℝ) / k) * (1 - (t : ℝ) / k)) / (k : ℝ) ↔ t = m) := by
    intro t
    have hkpos : (0 : ℝ) < k := by positivity
    refine ⟨fun hle ↦ ?_, fun ht ↦ by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [ht, show (m : ℝ) / (k : ℝ) = 1 / 2 from by
        simp only [k, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm0], sub_self, abs_zero]
      positivity⟩
    have hprod : ((t : ℝ) / k) * (1 - (t : ℝ) / k) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((t : ℝ) / k - 1 / 2)]
    have hsqrt : Real.sqrt (((t : ℝ) / k) * (1 - (t : ℝ) / k)) ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt hprod).trans_eq <| by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlt : |(1 / 2 : ℝ) - (t : ℝ) / (k : ℝ)| < 1 / (k : ℝ) :=
      hle.trans_lt ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
        hkpos.le).trans_lt (div_lt_div_of_pos_right (by norm_num) hkpos))
    have hmul : |(m : ℝ) - (t : ℝ)| < 1 := by
      rw [show (m : ℝ) = (1 / 2 : ℝ) * (k : ℝ) from by simp [k],
        show (1 / 2 : ℝ) * (k : ℝ) - (t : ℝ) = ((1 / 2 : ℝ) - (t : ℝ) / (k : ℝ)) * k from by
          field_simp [hkpos.ne'], abs_mul, abs_of_pos hkpos]
      exact (mul_lt_mul_of_pos_right hlt hkpos).trans_eq (one_div_mul_cancel hkpos.ne')
    have hdiff : |(m : ℤ) - (t : ℤ)| < 1 := by exact_mod_cast hmul
    rw [abs_lt] at hdiff
    omega
  have hcov_eq :
      Pk.real {ω | |jaccardSim S₁ S₂ - simRU (U₁ ω) (U₂ ω)| ≤
        (1.96 : ℝ) * Real.sqrt (simRU (U₁ ω) (U₂ ω) * (1 - simRU (U₁ ω) (U₂ ω))) / (k : ℝ)} =
        ((2 * m).choose m : ℝ) / 4 ^ m := by
    have hevent :
        {ω : Fin k → Equiv.Perm (Fin 2) | |jaccardSim S₁ S₂ - simRU (U₁ ω) (U₂ ω)| ≤
          (1.96 : ℝ) * Real.sqrt (simRU (U₁ ω) (U₂ ω) * (1 - simRU (U₁ ω) (U₂ ω))) / (k : ℝ)} =
          {ω | ∑ α : Fin k, X α ω = m} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hsim, hsimRU_eq]
      exact hci_iff (∑ α : Fin k, X α ω)
    have hpre : {ω : Fin k → Equiv.Perm (Fin 2) | ∑ α : Fin k, X α ω = m} =
        (fun ω : Fin k → Equiv.Perm (Fin 2) ↦ ∑ α : Fin k, X α ω) ⁻¹' {m} := rfl
    rw [hevent, hpre, ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton m),
      hsum_law.map_eq]
    change Bin(k, pHalf).real {m} = ((2 * m).choose m : ℝ) / 4 ^ m
    rw [binomial_real_singleton]
    have hsub : k - m = m := by simp [k]; omega
    rw [hsub]
    simp only [k, pHalf]
    norm_num
    rw [mul_assoc, ← mul_pow]
    norm_num
    rw [one_div, inv_pow, ← div_eq_mul_inv]
  refine ⟨hsim, ?_, ?_⟩
  · rw [hcov_eq]
    exact central_binom_div_four_pow_le hm
  · rintro rfl
    rw [hcov_eq]
    have h42 : Nat.choose (2 * 2) 2 = 6 := by decide
    rw [h42]
    norm_num

end Section3IVC

section Section3IVD

/-- The characterization `U₁(α) = U₂(α) ↔ z₀ ∈ Z_α(I₂)` (where `z₀` is the global minimum of
the codomain) fails when `S₁ ∪ S₂ ≠ S`: for `n = 3`, `S₁ = {0, 1}`, `S₂ = {0}`, and the injective
map `Z₀` taking `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`, the MinHash signatures agree at `1` while the global
minimum `0` does not lie in `Z₀(S₁ ∩ S₂)`. -/
theorem sec3IVD_L940_global_min_counterexample :
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₂ : Finset (Fin 3) := {0}
    let Z₀ : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
    Function.Injective Z₀ ∧
      minHashVal 4 (fun i ↦ (Z₀ i).1) (gammaSet S₁ 1) =
        minHashVal 4 (fun i ↦ (Z₀ i).1) (gammaSet S₂ 1) ∧
      (0 : Fin 3) ∉ (S₁ ∩ S₂).image Z₀ := by
  intro S₁ S₂ Z₀
  refine ⟨?_, ?_, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Z₀]
  · rw [gammaSet_one, gammaSet_one]
    have hS₁ : minHashVal 4 (fun i ↦ (Z₀ i).1) ({0, 1} : Finset (Fin 3)) =
        min (Z₀ 0).1 (Z₀ 1).1 := by
      have h01 : ({0, 1} : Finset (Fin 3)) = {0} ∪ {1} := rfl
      rw [h01, minHashVal_union 4 _ (fun i _ ↦ (Z₀ i).isLt.le.trans (by decide)),
        minHashVal_singleton, minHashVal_singleton]
    rw [show S₁ = {0, 1} from rfl, show S₂ = {0} from rfl, hS₁, minHashVal_singleton]
    decide

/-- Dropping the `P(· | D_nᶜ) P(D_nᶜ)` term in the total-probability decomposition breaks the
deviation probability identity: for `n = 2`, `k = 1`, `S₁ = {0}`, `S₂ = {1}` (`S₁ ∪ S₂ = univ`),
a uniformly chosen map `Z₀ : Fin 2 → Fin 2`, and `λ = 1 / 2`, we have `P(D₂) = 1 / 2` and
conditional match probability `p = 0`, so `P(|simRU - p| > 1 / 2) = 1 / 2` whereas the
omitted-complement right-hand sides both evaluate to `0`. -/
theorem sec3IVD_L956_dropped_compl_counterexample :
    let P : Measure (Fin 1 → (Fin 2 → Fin 2)) := uniformOn Set.univ
    let S₁ : Finset (Fin 2) := {0}
    let S₂ : Finset (Fin 2) := {1}
    let D₂ : Set (Fin 1 → (Fin 2 → Fin 2)) := {ω | Function.Injective (ω 0)}
    let U₁ := fun (ω : Fin 1 → (Fin 2 → Fin 2)) (α : Fin 1) ↦
      minHashVal 3 (fun i ↦ (ω α i).1 + 1) (gammaSet S₁ 1)
    let U₂ := fun (ω : Fin 1 → (Fin 2 → Fin 2)) (α : Fin 1) ↦
      minHashVal 3 (fun i ↦ (ω α i).1 + 1) (gammaSet S₂ 1)
    let p : ℝ := (P[| D₂]).real {ω | U₁ ω 0 = U₂ ω 0}
    P.real D₂ = 1 / 2 ∧
      p = 0 ∧
      P.real {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} = 1 / 2 ∧
      (P[| D₂]).real {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} * P.real D₂ = 0 ∧
      P.real D₂ * (p * (1 - p) / ((1 : ℝ) * (1 / 2 : ℝ) ^ 2)) = 0 ∧
      P.real {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} ≠
        (P[| D₂]).real {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} * P.real D₂ ∧
      P.real {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} ≠
        P.real D₂ * (p * (1 - p) / ((1 : ℝ) * (1 / 2 : ℝ) ^ 2)) := by
  intro P S₁ S₂ D₂ U₁ U₂ p
  let e : (Fin 1 → (Fin 2 → Fin 2)) ≃ Fin 2 × Fin 2 :=
    { toFun := fun ω ↦ (ω 0 0, ω 0 1)
      invFun := fun t _ i ↦ match i with | 0 => t.1 | 1 => t.2
      left_inv := fun ω ↦ by ext α i; fin_cases α; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl }
  have he_map : P.map e = uniformOn Set.univ := e.map_uniformOn_univ
  have hU_eq : ∀ ω : Fin 1 → (Fin 2 → Fin 2),
      (U₁ ω 0 = U₂ ω 0) ↔ ω 0 0 = ω 0 1 := by
    intro ω
    have h1 : U₁ ω 0 = (ω 0 0).1 + 1 := by
      simp [U₁, S₁, gammaSet_one, minHashVal_singleton]
    have h2 : U₂ ω 0 = (ω 0 1).1 + 1 := by
      simp [U₂, S₂, gammaSet_one, minHashVal_singleton]
    rw [h1, h2]
    exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ congrArg (·.1 + 1) h⟩
  have hD₂_pre : D₂ = e ⁻¹' {t : Fin 2 × Fin 2 | t.1 ≠ t.2} := by
    ext ω
    simp only [D₂, Set.mem_ofPred_eq, Set.mem_preimage, e, Function.Injective]
    constructor
    · intro hinj h01
      exact absurd (hinj h01) (by decide)
    · intro hne i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  have hD₂_eval : P.real D₂ = 1 / 2 := by
    rw [hD₂_pre, ← map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
      he_map]
    have hset : {t : Fin 2 × Fin 2 | t.1 ≠ t.2} =
        ((Finset.univ.filter fun t : Fin 2 × Fin 2 ↦ t.1 ≠ t.2) : Set _) := by
      ext t; simp
    have hc : #(Finset.univ.filter fun t : Fin 2 × Fin 2 ↦ t.1 ≠ t.2) = 2 := by decide
    rw [hset, Finset.uniformOn_univ_real_finset, hc]
    norm_num
  have hdisj : D₂ ∩ {ω | U₁ ω 0 = U₂ ω 0} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hinj hmatch
    rw [hU_eq] at hmatch
    exact absurd (hinj hmatch) (by decide)
  have hp_eval : p = 0 := by
    simp only [p, measureReal_def, cond_apply MeasurableSet.of_discrete, hdisj, measure_empty,
      mul_zero, ENNReal.toReal_zero]
  have hsim_eq : ∀ ω : Fin 1 → (Fin 2 → Fin 2),
      simRU (U₁ ω) (U₂ ω) = if ω 0 0 = ω 0 1 then 1 else 0 := by
    intro ω
    rw [simRU_def]
    by_cases h : ω 0 0 = ω 0 1
    · have hu : U₁ ω 0 = U₂ ω 0 := (hU_eq ω).mpr h
      have hall : Finset.univ.filter (fun α : Fin 1 ↦ U₁ ω α = U₂ ω α) = Finset.univ := by
        ext α; fin_cases α; simp [hu]
      rw [hall]
      simp [h]
    · have hu : U₁ ω 0 ≠ U₂ ω 0 := fun heq ↦ h ((hU_eq ω).mp heq)
      have hall : Finset.univ.filter (fun α : Fin 1 ↦ U₁ ω α = U₂ ω α) = ∅ := by
        ext α; fin_cases α; simp [hu]
      rw [hall]
      simp [h]
  have hdev_pre : {ω : Fin 1 → (Fin 2 → Fin 2) | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} =
      e ⁻¹' {t : Fin 2 × Fin 2 | t.1 = t.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, e, hsim_eq, hp_eval, sub_zero]
    split_ifs with h
    · norm_num [h]
    · norm_num [h]
  have hdev_eval : P.real {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} = 1 / 2 := by
    rw [hdev_pre, ← map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
      he_map]
    have hset : {t : Fin 2 × Fin 2 | t.1 = t.2} =
        ((Finset.univ.filter fun t : Fin 2 × Fin 2 ↦ t.1 = t.2) : Set _) := by
      ext t; simp
    have hc : #(Finset.univ.filter fun t : Fin 2 × Fin 2 ↦ t.1 = t.2) = 2 := by decide
    rw [hset, Finset.uniformOn_univ_real_finset, hc]
    norm_num
  have hcond_dev : (P[| D₂]).real {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} = 0 := by
    have hinter : D₂ ∩ {ω | (1 / 2 : ℝ) < |simRU (U₁ ω) (U₂ ω) - p|} = ∅ := by
      rw [hD₂_pre, hdev_pre]
      ext ω
      simp [e]
    simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, hinter, measure_empty,
      mul_zero, ENNReal.toReal_zero]
  refine ⟨hD₂_eval, hp_eval, hdev_eval, ?_, ?_, ?_, ?_⟩
  · rw [hcond_dev, zero_mul]
  · rw [hp_eval]; norm_num
  · rw [hdev_eval, hcond_dev, zero_mul]; norm_num
  · rw [hdev_eval, hp_eval]; norm_num

end Section3IVD

end Papers.arxiv_2209_10031
