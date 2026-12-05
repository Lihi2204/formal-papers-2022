module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LevyConcentration
public import Papers.arxiv_2201_09861.ExtremalMeasure

import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Concentration of `T(α)` and the `2`-Separated Mixture Representation

This module establishes the exact length-`2` Lévy concentration of `2`-separated finite uniform
laws, symmetric step-`2` arithmetic-progression laws `ν^k` (`arithProgMeasure`), and Juškevičius
extremal distributions `T(α)` (`juskeviciusMeasure`), together with the representation theorem
expressing any finitely supported rational-mass probability distribution with length-`2`
concentration bounded by `m / n ∈ (1 / (k + 1), 1 / k]` as a convex combination of uniform
distributions on `(k + 1)`-element and `k`-element `2`-separated finite sets of real numbers.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_09861.levyConcMeasure_uniformOfFinset_of_twoSeparated`,
  `Papers.arxiv_2201_09861.levyConcMeasure_juskeviciusMeasure`,
  `Papers.arxiv_2201_09861.levyConcOpenMeasure_juskeviciusMeasure`,
  `Papers.arxiv_2201_09861.levyConcMeasure_arithProgMeasure`,
  `Papers.arxiv_2201_09861.levyConc_eval_pi_juskeviciusMeasure`,
  `Papers.arxiv_2201_09861.levyConc_eval_pi_arithProgMeasure`: exact length-`2` concentration
  identities for `2`-separated uniform laws, `T(α)`, `ν^k`, and coordinate projections of product
  measures.
* `Papers.arxiv_2201_09861.twoSeparatedFinset_repr_of_rational_levyConc`: mixture representation
  of a finitely supported rational-mass probability measure `μ` on `ℝ` satisfying
  `levyConcMeasure μ 2 ≤ m / n` (`m / n ∈ (1 / (k + 1), 1 / k]`) in terms of `K` uniform laws on
  `(k + 1)`-element `2`-separated `Finset ℝ`s and `L` uniform laws on `k`-element `2`-separated
  `Finset ℝ`s.
* `Papers.arxiv_2201_09861.sum_smul_arithProgMeasure_eq_juskeviciusMeasure`,
  `Papers.arxiv_2201_09861.twoSeparatedFinset_repr_inv_nat`,
  `Papers.arxiv_2201_09861.twoSeparatedFinset_repr_discretizeLaw`,
  `Papers.arxiv_2201_09861.simple_rv_representation`: extremal-mixture reconstruction,
  unit-fraction `1 / k` specialization, quantile-discretization (`discretizeLaw`) specialization,
  and simple random-variable formulation.
* `Papers.arxiv_2201_09861.twoSeparatedFinset_repr_zero_one_three_witness`: concrete
  `[Nontrivial]` witness for the three-point law on `{0, 1, 3}` with concentration `2 / 3`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Lines 134–137: exact length-`2` concentration `Q_2(T(α)) = α` and `Q_2(ν^k) = 1 / k`.
* Lines 190–213 (Section 3, ): `2`-separated uniform laws `μ^k` and the mixture
  representation lemma for simple random variables with rational atom probabilities.
* Lines 277–278, 294–314: unit-fraction specialization (`K = 0`, `τ = 1`) and `≤ m / n`
  discretized-law decomposition used in the proof of the main inequality.

## Formalization Notes

* `KolmRogArxiv.tex` (`arXiv:2201.09861v1`), lines 205, 207: line 205 prints `∏_{j ≠ i} n_i` as a
  minor subscript typo for `∏_{j ≠ i} n_j`, and line 207 writes `For l ≤ L` as a minor typo for
  `For l ≤ K` (immediately clarified by lines 208–211, which state "obtaining the first `K`
  distributions `μ_l^{k + 1}`" and "For `K + 1 ≤ l ≤ K + L`").
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset

namespace Papers.arxiv_2201_09861

/-! ### 1. Exact Lévy concentration of `2`-separated uniform laws, `ν^k`, and `T(α)` -/

section ExactConcentration

/-- Any uniform probability distribution on a `k`-element `2`-separated finite set `S ⊆ ℝ`
(`1 ≤ k`, `#S = k`, and `2 ≤ |u - v|` for distinct `u, v ∈ S`) has exact length-`2` Lévy
concentration `1 / k`. -/
theorem levyConcMeasure_uniformOfFinset_of_twoSeparated {S : Finset ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hcard : #S = k) (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ |u - v|) :
    levyConcMeasure (Measure.uniformOfFinset S) 2 = 1 / (k : ℝ) := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hprob : IsProbabilityMeasure (Measure.uniformOfFinset S) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact isProbabilityMeasure_uniformOn S.finite_toSet (Finset.coe_nonempty.mpr hne)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : ∀ (t : Set ℝ) [DecidablePred (· ∈ t)],
      (Measure.uniformOfFinset S).real t = (#(S.filter (· ∈ t)) : ℝ) / (k : ℝ) := fun t _ ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply, hcard, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    congr 3
    ext z
    simp
  refine le_antisymm ((levyConcMeasure_le_iff (Measure.uniformOfFinset S)).mpr fun x ↦ ?_) ?_
  · rw [hreal]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    have hle1 : #(S.filter (· ∈ Set.Ioc x (x + 2))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      by_contra huv
      have huI := (Finset.mem_filter.mp hu).2
      have hvI := (Finset.mem_filter.mp hv).2
      have hdist := hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hdist
        linarith [huI.1, hvI.2]
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        linarith [hvI.1, huI.2]
    exact_mod_cast hle1
  · obtain ⟨u₀, hu₀⟩ := hne
    have hmem : u₀ ∈ S.filter (· ∈ Set.Ioc (u₀ - 1) ((u₀ - 1) + 2)) :=
      Finset.mem_filter.mpr ⟨hu₀, by linarith, by linarith⟩
    have hcard_ge : (1 : ℝ) ≤ (#(S.filter (· ∈ Set.Ioc (u₀ - 1) ((u₀ - 1) + 2))) : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨u₀, hmem⟩
    calc 1 / (k : ℝ)
        ≤ (#(S.filter (· ∈ Set.Ioc (u₀ - 1) ((u₀ - 1) + 2))) : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hcard_ge hk_pos.le
      _ = (Measure.uniformOfFinset S).real (Set.Ioc (u₀ - 1) ((u₀ - 1) + 2)) :=
          (hreal (Set.Ioc (u₀ - 1) ((u₀ - 1) + 2))).symm
      _ ≤ levyConcMeasure (Measure.uniformOfFinset S) 2 :=
          measureReal_Ioc_le_levyConcMeasure (Measure.uniformOfFinset S) 2 (u₀ - 1)

/-- For every `α ∈ (0, 1]`, the Juškevičius extremal measure `juskeviciusMeasure α` has exact
length-`2` Lévy concentration `α`. -/
theorem levyConcMeasure_juskeviciusMeasure {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    levyConcMeasure (juskeviciusMeasure α) 2 = α := by
  refine le_antisymm
    ((levyConcMeasure_le_iff (juskeviciusMeasure α)).mpr
      (juskeviciusMeasure_real_Ioc_add_two_le hα)) ?_
  have hge := measureReal_Ioc_le_levyConcMeasure (juskeviciusMeasure α) 2 (-1)
  have h1 : (-1 : ℝ) + 2 = 1 := by norm_num
  rwa [h1, juskeviciusMeasure_real_Ioc_neg_one_one hα] at hge

/-- For every `α ∈ (0, 1]`, the open-interval length-`2` concentration of `juskeviciusMeasure α`
also equals `α`. -/
theorem levyConcOpenMeasure_juskeviciusMeasure {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    levyConcOpenMeasure (juskeviciusMeasure α) 2 = α := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [juskeviciusMeasure_def, h2, levyConcOpenMeasure_map_intCast_eq, ← h2,
    ← juskeviciusMeasure_def, levyConcMeasure_juskeviciusMeasure hα]

/-- For every `1 ≤ k`, the step-`2` arithmetic-progression law `arithProgMeasure k` has exact
length-`2` Lévy concentration `1 / k`. -/
theorem levyConcMeasure_arithProgMeasure {k : ℕ} (hk : 1 ≤ k) :
    levyConcMeasure (arithProgMeasure k) 2 = 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← juskeviciusMeasure_inv_nat hk]
  exact levyConcMeasure_juskeviciusMeasure
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le⟩

/-- Each coordinate `z ↦ z i` under the product measure
`Measure.pi (fun j ↦ juskeviciusMeasure (α j))` (`α j ∈ (0, 1]`) has exact length-`2` Lévy
concentration `α i`. -/
theorem levyConc_eval_pi_juskeviciusMeasure {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioc 0 1) (i : ι) :
    levyConcHalfOpen (fun z : ι → ℝ ↦ z i) (Measure.pi fun j ↦ juskeviciusMeasure (α j)) 2 =
      α i := by
  have _ : ∀ j, IsProbabilityMeasure (juskeviciusMeasure (α j)) :=
    fun j ↦ isProbabilityMeasure_juskeviciusMeasure (hα j).1
  rw [levyConcHalfOpen_def]
  have hmap : (Measure.pi fun j ↦ juskeviciusMeasure (α j)).map (fun z : ι → ℝ ↦ z i) =
      juskeviciusMeasure (α i) :=
    (measurePreserving_eval (fun j ↦ juskeviciusMeasure (α j)) i).map_eq
  rw [hmap, levyConcMeasure_juskeviciusMeasure (hα i)]

/-- Each coordinate `z ↦ z i` under `Measure.pi (fun j ↦ arithProgMeasure (k j))` (`1 ≤ k j`) has
exact length-`2` Lévy concentration `1 / k i`. -/
theorem levyConc_eval_pi_arithProgMeasure {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∀ j, 1 ≤ k j) (i : ι) :
    levyConcHalfOpen (fun z : ι → ℝ ↦ z i) (Measure.pi fun j ↦ arithProgMeasure (k j)) 2 =
      1 / (k i : ℝ) := by
  have _ : ∀ j, IsProbabilityMeasure (arithProgMeasure (k j)) :=
    fun j ↦ isProbabilityMeasure_arithProgMeasure (hk j)
  rw [levyConcHalfOpen_def]
  have hmap : (Measure.pi fun j ↦ arithProgMeasure (k j)).map (fun z : ι → ℝ ↦ z i) =
      arithProgMeasure (k i) :=
    (measurePreserving_eval (fun j ↦ arithProgMeasure (k j)) i).map_eq
  rw [hmap, levyConcMeasure_arithProgMeasure (hk i)]

end ExactConcentration

/-! ### 2. Monotone atom expansion and stride partition helpers -/

section Helpers

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma measure_coe_finset_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (T : Finset α) :
    μ (T : Set α) = ∑ y ∈ T, μ {y} := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr (by simpa using ha)) u.measurableSet,
      Finset.sum_insert ha, ih]

private lemma eq_sum_singleton_smul_dirac_of_compl_eq_zero {μ : Measure ℝ} {S : Finset ℝ}
    (hS : μ (S : Set ℝ)ᶜ = 0) :
    μ = ∑ y ∈ S, μ {y} • Measure.dirac y := by
  classical
  ext E hE
  have hdiff : μ (E \ (S : Set ℝ)) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hS
  have hinter : μ E = μ (E ∩ (S : Set ℝ)) := by
    rw [← measure_inter_add_sdiff E S.measurableSet, hdiff, add_zero]
  have hfilter : E ∩ (S : Set ℝ) = ((S.filter (· ∈ E) : Finset ℝ) : Set ℝ) := by
    ext y
    simp [and_comm]
  rw [hinter, hfilter, measure_coe_finset_eq_sum, Finset.sum_filter, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y hE]
  by_cases hy : y ∈ E <;> simp [hy]

private lemma exists_monotone_fin_sum_dirac (S : Finset ℝ) (mult : ℝ → ℕ) :
    ∃ x : Fin (∑ y ∈ S, mult y) → ℝ,
      Monotone x ∧
      (∀ j, x j ∈ S) ∧
      (∑ j : Fin (∑ y ∈ S, mult y), Measure.dirac (x j)) =
        ∑ y ∈ S, (mult y : ℝ≥0∞) • Measure.dirac y := by
  classical
  induction hcard : #S using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · let f0 : Fin (∑ y ∈ (∅ : Finset ℝ), mult y) → ℝ :=
        fun j ↦ Fin.elim0 (j.cast Finset.sum_empty)
      have hemp : IsEmpty (Fin (∑ y ∈ (∅ : Finset ℝ), mult y)) :=
        ⟨fun j ↦ Fin.elim0 (j.cast Finset.sum_empty)⟩
      refine ⟨f0, fun j ↦ Fin.elim0 (j.cast Finset.sum_empty),
        fun j ↦ Fin.elim0 (j.cast Finset.sum_empty), ?_⟩
      rw [Finset.univ_eq_empty_iff.mpr hemp, Finset.sum_empty, Finset.sum_empty]
    · let y₀ : ℝ := S.min' hne
      have hy₀ : y₀ ∈ S := S.min'_mem hne
      let S' : Finset ℝ := S.erase y₀
      have hcard_lt : #S' < c := hcard ▸ Finset.card_erase_lt_of_mem hy₀
      obtain ⟨x', hx'_mono, hx'_mem, hx'_sum⟩ := ih #S' hcard_lt S' rfl
      have hy₀_le : ∀ k : Fin (∑ y ∈ S', mult y), y₀ ≤ x' k := fun k ↦
        S.min'_le (x' k) (Finset.mem_of_mem_erase (hx'_mem k))
      let M₀ : ℕ := mult y₀
      let N' : ℕ := ∑ y ∈ S', mult y
      have hsum_eq : M₀ + N' = ∑ y ∈ S, mult y := Finset.add_sum_erase S mult hy₀
      let x₀ : Fin (M₀ + N') → ℝ := fun j ↦
        if h : j.1 < M₀ then y₀ else x' ⟨j.1 - M₀, by omega⟩
      have hx₀_mono : Monotone x₀ := by
        intro j₁ j₂ hj
        have hj_val : j₁.1 ≤ j₂.1 := hj
        dsimp only [x₀]
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact hy₀_le ⟨j₂.1 - M₀, by omega⟩
        · omega
        · exact hx'_mono (Fin.mk_le_mk.mpr (by omega))
      have hx₀_mem : ∀ j, x₀ j ∈ S := fun j ↦ by
        dsimp only [x₀]
        split_ifs with h
        · exact hy₀
        · exact Finset.mem_of_mem_erase (hx'_mem ⟨j.1 - M₀, by omega⟩)
      have hx₀_sum :
          (∑ j : Fin (M₀ + N'), Measure.dirac (x₀ j)) =
            ∑ y ∈ S, (mult y : ℝ≥0∞) • Measure.dirac y := by
        rw [Fin.sum_univ_add]
        have hleft : (∑ i : Fin M₀, Measure.dirac (x₀ (Fin.castAdd N' i))) =
            (M₀ : ℝ≥0∞) • Measure.dirac y₀ := by
          have hcongr : ∀ i : Fin M₀, x₀ (Fin.castAdd N' i) = y₀ := fun i ↦ by
            dsimp only [x₀, Fin.val_castAdd]
            split_ifs with h
            · rfl
            · exact absurd i.2 h
          simp_rw [hcongr]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ext t ht
          simp [smul_apply]
        have hright : (∑ k : Fin N', Measure.dirac (x₀ (Fin.natAdd M₀ k))) =
            ∑ y ∈ S', (mult y : ℝ≥0∞) • Measure.dirac y := by
          have hcongr : ∀ k : Fin N', x₀ (Fin.natAdd M₀ k) = x' k := fun k ↦ by
            dsimp only [x₀, Fin.val_natAdd]
            split_ifs with h
            · omega
            · congr 1
              ext
              dsimp only
              omega
          simp_rw [hcongr]
          exact hx'_sum
        rw [hleft, hright, ← Finset.add_sum_erase S (fun y ↦ (mult y : ℝ≥0∞) • Measure.dirac y) hy₀]
      let e : Fin (∑ y ∈ S, mult y) ≃o Fin (M₀ + N') := Fin.castOrderIso hsum_eq.symm
      refine ⟨fun j ↦ x₀ (e j), hx₀_mono.comp e.monotone, fun j ↦ hx₀_mem (e j), ?_⟩
      rw [← hx₀_sum]
      exact e.toEquiv.sum_comp (fun j ↦ Measure.dirac (x₀ j))

private lemma uniform_dirac_sum_real_apply {N : ℕ} (x : Fin N → ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) [DecidablePred (· ∈ E)] :
    ((N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (x j)).real E =
      (#(Finset.univ.filter fun j : Fin N ↦ x j ∈ E) : ℝ) / (N : ℝ) := by
  have heval : ((N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (x j)) E =
      (N : ℝ≥0∞)⁻¹ * (#(Finset.univ.filter fun j : Fin N ↦ x j ∈ E) : ℝ≥0∞) := by
    rw [smul_apply, smul_eq_mul, measure_finset_sum_apply]
    congr 1
    have hterm : ∀ j : Fin N, (Measure.dirac (x j)) E = if x j ∈ E then 1 else 0 := fun j ↦ by
      rw [Measure.dirac_apply' (x j) hE]
      by_cases hj : x j ∈ E <;> simp [hj]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    simp
  rw [measureReal_def, heval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

private lemma stride_two_le_sub_of_card_Ioc_le {N d : ℕ} {x : Fin N → ℝ} (hx : Monotone x)
    (hcard : ∀ t : ℝ, [DecidablePred (· ∈ Set.Ioc t (t + 2))] →
      #(Finset.univ.filter fun j : Fin N ↦ x j ∈ Set.Ioc t (t + 2)) ≤ d)
    {j₁ j₂ : Fin N} (hstep : j₁.1 + d ≤ j₂.1) :
    2 ≤ x j₂ - x j₁ := by
  classical
  by_contra! hlt
  let δ : ℝ := (2 - (x j₂ - x j₁)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let t : ℝ := x j₁ - δ
  have hsub : Finset.Icc j₁ j₂ ⊆ Finset.univ.filter (fun j : Fin N ↦ x j ∈ Set.Ioc t (t + 2)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hxj₁ : x j₁ ≤ x j := hx hj.1
    have hxj₂ : x j ≤ x j₂ := hx hj.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by dsimp only [t]; linarith,
      by dsimp only [t, δ]; linarith⟩
  have hle_d : #(Finset.Icc j₁ j₂) ≤ d := (Finset.card_le_card hsub).trans (hcard t)
  rw [Fin.card_Icc] at hle_d
  omega

private lemma card_and_twoSeparated_image_fin {m : ℕ} {g : Fin m → ℝ}
    (hg : ∀ r₁ r₂ : Fin m, r₁ < r₂ → 2 ≤ g r₂ - g r₁) :
    let T := (Finset.univ : Finset (Fin m)).image g
    #T = m ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → 2 ≤ |u - v|) ∧
      Measure.uniformOfFinset T = (m : ℝ≥0∞)⁻¹ • ∑ r : Fin m, Measure.dirac (g r) := by
  intro T
  have hstrict : StrictMono g := fun r₁ r₂ hr ↦ by linarith [hg r₁ r₂ hr]
  have hinj : Function.Injective g := hstrict.injective
  have hcard : #T = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsep : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → 2 ≤ |u - v| := by
    intro u hu v hv huv
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hv
    have hne : r₁ ≠ r₂ := fun h ↦ huv (congrArg g h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 := hg r₁ r₂ hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have h2 := hg r₂ r₁ hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hunif : Measure.uniformOfFinset T = (m : ℝ≥0∞)⁻¹ • ∑ r : Fin m, Measure.dirac (g r) := by
    classical
    ext s hs
    rw [Measure.uniformOfFinset_apply, hcard, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    have hfilt : T.filter (· ∈ s) = (Finset.univ.filter (fun r : Fin m ↦ g r ∈ s)).image g := by
      ext y
      simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨r, hr⟩, hys⟩ ↦ ⟨r, hr.symm ▸ hys, hr⟩, fun ⟨r, hrs, hr⟩ ↦ ⟨⟨r, hr⟩, hr ▸ hrs⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ hinj, div_eq_mul_inv, mul_comm]
    congr 1
    have hterm : ∀ r : Fin m, (Measure.dirac (g r)) s = if g r ∈ s then 1 else 0 := fun r ↦ by
      rw [Measure.dirac_apply' (g r) hs]
      by_cases hr : g r ∈ s <;> simp [hr]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    simp
  exact ⟨hcard, hsep, hunif⟩

private def strideSplitEquiv {K L k d N : ℕ} (hd : 1 ≤ d) (hd_eq : K + L = d)
    (hN_eq : K + k * d = N) :
    (Fin K × Fin (k + 1)) ⊕ (Fin L × Fin k) ≃ Fin N where
  toFun
    | Sum.inl (l, r) =>
      ⟨l.1 + r.1 * d, by
        have hr_le : r.1 * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
        linarith [l.2]⟩
    | Sum.inr (l, r) =>
      ⟨K + l.1 + r.1 * d, by
        have hKl : K + l.1 < d := by linarith [l.2]
        have hr_le : (r.1 + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_one_mul] at hr_le
        linarith⟩
  invFun j :=
    if hrem : j.1 % d < K then
      Sum.inl (⟨j.1 % d, hrem⟩, ⟨j.1 / d, by
        by_contra! hge
        have hmul : d * (k + 1) ≤ d * (j.1 / d) := Nat.mul_le_mul_left d hge
        have hdiv := Nat.div_add_mod j.1 d
        have hKd : K ≤ d := by omega
        have hdk : K + d * k = N := by rw [Nat.mul_comm d k]; exact hN_eq
        linarith [j.2, hKd, hdk, hmul, hdiv, Nat.zero_le (j.1 % d)]⟩)
    else
      Sum.inr (⟨j.1 % d - K, by
        have hmod : j.1 % d < d := Nat.mod_lt j.1 hd
        omega⟩, ⟨j.1 / d, by
        by_contra! hge
        have hmul : d * k ≤ d * (j.1 / d) := Nat.mul_le_mul_left d hge
        have hdiv := Nat.div_add_mod j.1 d
        have hKrem : K ≤ j.1 % d := by omega
        have hdk : K + d * k = N := by rw [Nat.mul_comm d k]; exact hN_eq
        linarith [j.2, hKrem, hdk, hmul, hdiv]⟩)
  left_inv p := by
    rcases p with ⟨l, r⟩ | ⟨l, r⟩
    · have hl_d : l.1 < d := by omega
      have hmod : (l.1 + r.1 * d) % d = l.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl_d]
      have hdiv : (l.1 + r.1 * d) / d = r.1 := by
        rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hl_d, zero_add]
      dsimp only
      split_ifs with hrem
      · simp [hmod, hdiv]
      · rw [hmod] at hrem
        exact absurd l.2 hrem
    · have hKl_d : K + l.1 < d := by omega
      have hmod : (K + l.1 + r.1 * d) % d = K + l.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hKl_d]
      have hdiv : (K + l.1 + r.1 * d) / d = r.1 := by
        rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hKl_d, zero_add]
      dsimp only
      split_ifs with hrem
      · rw [hmod] at hrem
        omega
      · simp [hmod, hdiv]
  right_inv j := by
    have hdiv := Nat.div_add_mod j.1 d
    have hcomm : (j.1 / d) * d = d * (j.1 / d) := Nat.mul_comm _ _
    dsimp only
    split_ifs with hrem
    · ext
      dsimp only
      omega
    · ext
      dsimp only
      omega

end Helpers

/-! ### 3. Mixture representation of rational-mass distributions and specializations -/

section RepresentationTheorem

/-- **Mixture representation under rational length-`2` concentration bound**: let `μ` be a
probability measure on `ℝ` supported on a finite set `S : Finset ℝ` with rational atom masses
`μ.real {y} = a y / b y` (`1 ≤ b y` for `y ∈ S`), and suppose `levyConcMeasure μ 2 ≤ m / n` with
`1 ≤ k`, `1 ≤ n`, and `1 / (k + 1) < m / n ≤ 1 / k`. Setting `P = ∏ y ∈ S, b y`, `N = n * P`,
`K = (n - k * m) * P`, `L = ((k + 1) * m - n) * P`, and `τ = k * (k + 1) * (m / n) - k`, `μ`
decomposes as a convex combination of `K` uniform distributions on `(k + 1)`-element `2`-separated
`Finset ℝ`s and `L` uniform distributions on `k`-element `2`-separated `Finset ℝ`s. -/
theorem twoSeparatedFinset_repr_of_rational_levyConc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S : Finset ℝ} (hS : μ (S : Set ℝ)ᶜ = 0) {a b : ℝ → ℕ}
    (hab : ∀ y ∈ S, 1 ≤ b y ∧ μ.real {y} = (a y : ℝ) / (b y : ℝ))
    {m n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hlo : 1 / ((k : ℝ) + 1) < (m : ℝ) / (n : ℝ))
    (hhi : (m : ℝ) / (n : ℝ) ≤ 1 / (k : ℝ))
    (hconc : levyConcMeasure μ 2 ≤ (m : ℝ) / (n : ℝ)) :
    let P := ∏ y ∈ S, b y
    let N := n * P
    let K := (n - k * m) * P
    let L := ((k + 1) * m - n) * P
    let τ := (k : ℝ) * ((k : ℝ) + 1) * ((m : ℝ) / (n : ℝ)) - (k : ℝ)
    1 ≤ P ∧ 1 ≤ N ∧ 0 < L ∧ τ ∈ Set.Icc 0 1 ∧ K * (k + 1) + L * k = N ∧
      (K = 0 → τ = 1) ∧
      (0 < K → (1 - τ) / (K : ℝ) = ((k : ℝ) + 1) / (N : ℝ)) ∧
      τ / (L : ℝ) = (k : ℝ) / (N : ℝ) ∧
      ∃ (A : Fin K → Finset ℝ) (B : Fin L → Finset ℝ),
        (∀ l : Fin K, #(A l) = k + 1 ∧ ∀ u ∈ A l, ∀ v ∈ A l, u ≠ v → 2 ≤ |u - v|) ∧
        (∀ l : Fin L, #(B l) = k ∧ ∀ u ∈ B l, ∀ v ∈ B l, u ≠ v → 2 ≤ |u - v|) ∧
        μ =
          (∑ l : Fin K, ENNReal.ofReal ((1 - τ) / (K : ℝ)) • Measure.uniformOfFinset (A l)) +
            (∑ l : Fin L, ENNReal.ofReal (τ / (L : ℝ)) • Measure.uniformOfFinset (B l)) := by
  classical
  intro P N K L τ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_lt_k1m : n < (k + 1) * m := by
    have hmul : 1 * (n : ℝ) < (m : ℝ) * ((k : ℝ) + 1) :=
      (div_lt_div_iff₀ hk1_pos hn_pos).mp hlo
    have hcast : (n : ℝ) < (((k + 1) * m : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hcast
  have hkm_le_n : k * m ≤ n := by
    have hmul : (m : ℝ) * (k : ℝ) ≤ 1 * (n : ℝ) :=
      (div_le_div_iff₀ hn_pos hk_pos).mp hhi
    have hcast : ((k * m : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp hcast
  have hm_ge : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, mul_zero] at hn_lt_k1m
    omega
  have hP : 1 ≤ P := Finset.one_le_prod fun y hy ↦ (hab y hy).1
  have hN : 1 ≤ N := Nat.mul_le_mul hn hP
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hτ_mem : τ ∈ Set.Icc 0 1 := juskeviciusMixtureWeight_mem_Icc hk ⟨hlo.le, hhi⟩
  let d : ℕ := m * P
  have hd : 1 ≤ d := Nat.mul_le_mul hm_ge hP
  have hd_eq : K + L = d := by
    dsimp only [K, L, d]
    rw [← Nat.add_mul]
    congr 1
    have hk1m : (k + 1) * m = k * m + m := Nat.add_one_mul k m
    rw [hk1m] at hn_lt_k1m ⊢
    omega
  have hN_eq : K + k * d = N := by
    dsimp only [K, d, N]
    have hmul : k * (m * P) = (k * m) * P := by ring
    rw [hmul, ← Nat.add_mul]
    congr 1
    omega
  have hKLN : K * (k + 1) + L * k = N := by
    calc K * (k + 1) + L * k
        = K + k * (K + L) := by ring
      _ = K + k * d := by rw [hd_eq]
      _ = N := hN_eq
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hK_real : (K : ℝ) = ((n : ℝ) - (k : ℝ) * (m : ℝ)) * (P : ℝ) := by
    dsimp only [K]
    rw [Nat.cast_mul, Nat.cast_sub hkm_le_n, Nat.cast_mul]
  have hL_real : (L : ℝ) = (((k : ℝ) + 1) * (m : ℝ) - (n : ℝ)) * (P : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_mul, Nat.cast_sub hn_lt_k1m.le]
    push_cast
    ring
  have hN_one_sub_τ : (N : ℝ) * (1 - τ) = ((k : ℝ) + 1) * (K : ℝ) := by
    dsimp only [N, τ]
    rw [Nat.cast_mul, hK_real]
    field_simp
    ring
  have hN_τ : (N : ℝ) * τ = (k : ℝ) * (L : ℝ) := by
    dsimp only [N, τ]
    rw [Nat.cast_mul, hL_real]
    field_simp
  have hK0_τ : K = 0 → τ = 1 := fun hK0 ↦ by
    have h0 : (N : ℝ) * (1 - τ) = 0 := by rw [hN_one_sub_τ, hK0, Nat.cast_zero, mul_zero]
    rcases mul_eq_zero.mp h0 with hN0 | hτ1
    · linarith
    · linarith
  have hKpos_wt : 0 < K → (1 - τ) / (K : ℝ) = ((k : ℝ) + 1) / (N : ℝ) := fun hKpos ↦ by
    have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKpos).ne'
    rw [div_eq_div_iff hK_ne hN_pos.ne']
    linarith [hN_one_sub_τ]
  have hL_wt : τ / (L : ℝ) = (k : ℝ) / (N : ℝ) := by
    rw [div_eq_div_iff hL_pos.ne' hN_pos.ne']
    linarith [hN_τ]
  -- Expand `μ` into `N` sorted atoms with integer multiplicities `mult y`
  let mult : ℝ → ℕ := fun y ↦ n * a y * ∏ z ∈ S.erase y, b z
  have hN_mul_atom : ∀ y ∈ S, (N : ℝ) * μ.real {y} = (mult y : ℝ) := fun y hy ↦ by
    have hP_split : P = b y * ∏ z ∈ S.erase y, b z := (Finset.mul_prod_erase S b hy).symm
    have hby_ne : (b y : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hab y hy).1).ne'
    rw [(hab y hy).2]
    dsimp only [N, mult]
    rw [hP_split]
    push_cast
    field_simp
  have hμ_dirac_S : μ = ∑ y ∈ S, μ {y} • Measure.dirac y :=
    eq_sum_singleton_smul_dirac_of_compl_eq_zero hS
  have hsum_real_one : ∑ y ∈ S, μ.real {y} = 1 := by
    have huniv : μ Set.univ = ∑ y ∈ S, μ {y} := by
      conv_lhs => rw [hμ_dirac_S]
      rw [measure_finset_sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [smul_apply]
    have h1 : (μ Set.univ).toReal = 1 := by simp
    rw [← h1, huniv, ENNReal.toReal_sum fun y _ ↦ measure_ne_top μ {y}]
    rfl
  have hsum_mult : ∑ y ∈ S, mult y = N := by
    have hreal : ((∑ y ∈ S, mult y : ℕ) : ℝ) = (N : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ y ∈ S, (mult y : ℝ)
          = ∑ y ∈ S, (N : ℝ) * μ.real {y} :=
            Finset.sum_congr rfl fun y hy ↦ (hN_mul_atom y hy).symm
        _ = (N : ℝ) * ∑ y ∈ S, μ.real {y} := (Finset.mul_sum S _ _).symm
        _ = (N : ℝ) := by rw [hsum_real_one, mul_one]
    exact Nat.cast_injective hreal
  obtain ⟨x₀, hx₀_mono, _, hx₀_sum⟩ := exists_monotone_fin_sum_dirac S mult
  let eFin : Fin N ≃o Fin (∑ y ∈ S, mult y) := Fin.castOrderIso hsum_mult.symm
  let x : Fin N → ℝ := fun j ↦ x₀ (eFin j)
  have hx_mono : Monotone x := hx₀_mono.comp eFin.monotone
  have hμ_uniform_x : μ = (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (x j) := by
    have hsum_x : (∑ j : Fin N, Measure.dirac (x j)) =
        ∑ y ∈ S, (mult y : ℝ≥0∞) • Measure.dirac y := by
      rw [← hx₀_sum]
      exact eFin.toEquiv.sum_comp (fun j ↦ Measure.dirac (x₀ j))
    rw [hsum_x, Finset.smul_sum]
    conv_lhs => rw [hμ_dirac_S]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [smul_smul]
    congr 1
    have hreal_div : μ.real {y} = (mult y : ℝ) / (N : ℝ) := by
      rw [eq_div_iff hN_pos.ne', mul_comm]
      exact hN_mul_atom y hy
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {y}), ← measureReal_def, hreal_div,
      ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm]
  have hcard_Ioc : ∀ t : ℝ, [DecidablePred (· ∈ Set.Ioc t (t + 2))] →
      #(Finset.univ.filter fun j : Fin N ↦ x j ∈ Set.Ioc t (t + 2)) ≤ d := by
    intro t _
    have hpt : μ.real (Set.Ioc t (t + 2)) ≤ (m : ℝ) / (n : ℝ) :=
      (measureReal_Ioc_le_levyConcMeasure μ 2 t).trans hconc
    rw [hμ_uniform_x, uniform_dirac_sum_real_apply x measurableSet_Ioc] at hpt
    have hdN : (m : ℝ) / (n : ℝ) = (d : ℝ) / (N : ℝ) := by
      dsimp only [d, N]
      push_cast
      field_simp
    rw [hdN, div_le_div_iff_of_pos_right hN_pos] at hpt
    exact Nat.cast_le.mp hpt
  have hstride : ∀ j₁ j₂ : Fin N, j₁.1 + d ≤ j₂.1 → 2 ≤ x j₂ - x j₁ :=
    fun j₁ j₂ hstep ↦ stride_two_le_sub_of_card_Ioc_le hx_mono hcard_Ioc hstep
  let eqv := strideSplitEquiv hd hd_eq hN_eq
  let gA : Fin K → Fin (k + 1) → ℝ := fun l r ↦ x (eqv (Sum.inl (l, r)))
  let gB : Fin L → Fin k → ℝ := fun l r ↦ x (eqv (Sum.inr (l, r)))
  let A : Fin K → Finset ℝ := fun l ↦ (Finset.univ : Finset (Fin (k + 1))).image (gA l)
  let B : Fin L → Finset ℝ := fun l ↦ (Finset.univ : Finset (Fin k)).image (gB l)
  have hgA_sep : ∀ (l : Fin K) (r₁ r₂ : Fin (k + 1)), r₁ < r₂ → 2 ≤ gA l r₂ - gA l r₁ := by
    intro l r₁ r₂ hr
    have hr_le : (r₁.1 + 1) * d ≤ r₂.1 * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_one_mul] at hr_le
    have hv1 : (eqv (Sum.inl (l, r₁))).1 = l.1 + r₁.1 * d := rfl
    have hv2 : (eqv (Sum.inl (l, r₂))).1 = l.1 + r₂.1 * d := rfl
    exact hstride (eqv (Sum.inl (l, r₁))) (eqv (Sum.inl (l, r₂))) (by rw [hv1, hv2]; omega)
  have hgB_sep : ∀ (l : Fin L) (r₁ r₂ : Fin k), r₁ < r₂ → 2 ≤ gB l r₂ - gB l r₁ := by
    intro l r₁ r₂ hr
    have hr_le : (r₁.1 + 1) * d ≤ r₂.1 * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_one_mul] at hr_le
    have hv1 : (eqv (Sum.inr (l, r₁))).1 = K + l.1 + r₁.1 * d := rfl
    have hv2 : (eqv (Sum.inr (l, r₂))).1 = K + l.1 + r₂.1 * d := rfl
    exact hstride (eqv (Sum.inr (l, r₁))) (eqv (Sum.inr (l, r₂))) (by rw [hv1, hv2]; omega)
  have hA_props : ∀ l : Fin K, #(A l) = k + 1 ∧ ∀ u ∈ A l, ∀ v ∈ A l, u ≠ v → 2 ≤ |u - v| :=
    fun l ↦
      let ⟨hc, hs, _⟩ := card_and_twoSeparated_image_fin (hgA_sep l)
      ⟨hc, hs⟩
  have hB_props : ∀ l : Fin L, #(B l) = k ∧ ∀ u ∈ B l, ∀ v ∈ B l, u ≠ v → 2 ≤ |u - v| :=
    fun l ↦
      let ⟨hc, hs, _⟩ := card_and_twoSeparated_image_fin (hgB_sep l)
      ⟨hc, hs⟩
  have hsum_A :
      (∑ l : Fin K, ENNReal.ofReal ((1 - τ) / (K : ℝ)) • Measure.uniformOfFinset (A l)) =
        (N : ℝ≥0∞)⁻¹ • ∑ l : Fin K, ∑ r : Fin (k + 1), Measure.dirac (gA l r) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hunif := (card_and_twoSeparated_image_fin (hgA_sep l)).2.2
    rw [hunif, smul_smul, hKpos_wt l.pos, ENNReal.ofReal_div_of_pos hN_pos,
      show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (k + 1)),
      one_mul]
  have hsum_B :
      (∑ l : Fin L, ENNReal.ofReal (τ / (L : ℝ)) • Measure.uniformOfFinset (B l)) =
        (N : ℝ≥0∞)⁻¹ • ∑ l : Fin L, ∑ r : Fin k, Measure.dirac (gB l r) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hunif := (card_and_twoSeparated_image_fin (hgB_sep l)).2.2
    rw [hunif, smul_smul, hL_wt, ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top k),
      one_mul]
  have hμ_decomp : μ =
      (∑ l : Fin K, ENNReal.ofReal ((1 - τ) / (K : ℝ)) • Measure.uniformOfFinset (A l)) +
        (∑ l : Fin L, ENNReal.ofReal (τ / (L : ℝ)) • Measure.uniformOfFinset (B l)) := by
    rw [hsum_A, hsum_B, ← smul_add, hμ_uniform_x]
    congr 1
    rw [← eqv.sum_comp (fun j ↦ Measure.dirac (x j)), Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact ⟨hP, hN, hL, hτ_mem, hKLN, hK0_τ, hKpos_wt, hL_wt, A, B, hA_props, hB_props, hμ_decomp⟩

/-- Replacing each `(k + 1)`-element component by `arithProgMeasure (k + 1)` and each `k`-element
component by `arithProgMeasure k` with the representation weights `(1 - τ) / K` and `τ / L`
recovers `juskeviciusMeasure α` uniformly across both `K = 0` (`τ = 1`) and `0 < K`. -/
theorem sum_smul_arithProgMeasure_eq_juskeviciusMeasure {k K L : ℕ} (hk : 1 ≤ k) (hL : 0 < L)
    {α : ℝ} (hα : α ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)))
    (hK0 : K = 0 → (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ) = 1) :
    let τ := (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)
    (∑ _l : Fin K, ENNReal.ofReal ((1 - τ) / (K : ℝ)) • arithProgMeasure (k + 1)) +
      (∑ _l : Fin L, ENNReal.ofReal (τ / (L : ℝ)) • arithProgMeasure k) =
      juskeviciusMeasure α := by
  intro τ
  obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusMeasure_eq_of_mem_Icc hk hα
  have hnsmul : ∀ (c : ℕ) (ν : Measure ℝ), c • ν = (c : ℝ≥0∞) • ν := fun c ν ↦ by
    ext s _
    simp [smul_apply]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsum_L : (∑ _l : Fin L, ENNReal.ofReal (τ / (L : ℝ)) • arithProgMeasure k) =
      ENNReal.ofReal τ • arithProgMeasure k := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hnsmul, smul_smul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hL_pos.le, mul_div_cancel₀ _ hL_pos.ne']
  have hsum_K : (∑ _l : Fin K, ENNReal.ofReal ((1 - τ) / (K : ℝ)) • arithProgMeasure (k + 1)) =
      ENNReal.ofReal (1 - τ) • arithProgMeasure (k + 1) := by
    rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hK_pos
    · have hτ_eq : τ = 1 := hK0 rfl
      simp [hτ_eq]
    · have hK_pos' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hnsmul,
        smul_smul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hK_pos'.le,
        mul_div_cancel₀ _ hK_pos'.ne']
  rw [hsum_K, hsum_L, heq]

/-- **Unit-fraction representation (`levyConcMeasure μ 2 ≤ 1 / k`)**: any probability measure `μ`
on `ℝ` supported on a finite set `S : Finset ℝ` with rational atom masses `μ.real {y} = a y / b y`
(`1 ≤ b y`) and `levyConcMeasure μ 2 ≤ 1 / k` (`1 ≤ k`) is the uniform average over
`L = ∏ y ∈ S, b y` uniform distributions on `k`-element `2`-separated `Finset ℝ`s. -/
theorem twoSeparatedFinset_repr_inv_nat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S : Finset ℝ} (hS : μ (S : Set ℝ)ᶜ = 0) {a b : ℝ → ℕ}
    (hab : ∀ y ∈ S, 1 ≤ b y ∧ μ.real {y} = (a y : ℝ) / (b y : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (hconc : levyConcMeasure μ 2 ≤ 1 / (k : ℝ)) :
    let L := ∏ y ∈ S, b y
    0 < L ∧
      ∃ B : Fin L → Finset ℝ,
        (∀ l : Fin L, #(B l) = k ∧ ∀ u ∈ B l, ∀ v ∈ B l, u ≠ v → 2 ≤ |u - v|) ∧
        μ = ∑ l : Fin L, ENNReal.ofReal (1 / (L : ℝ)) • Measure.uniformOfFinset (B l) := by
  intro L
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : 1 / ((k : ℝ) + 1) < ((1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_one]
    exact one_div_lt_one_div_of_lt hk_pos (by linarith)
  have hhi : ((1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / (k : ℝ) := by rw [Nat.cast_one]
  have hconc' : levyConcMeasure μ 2 ≤ ((1 : ℕ) : ℝ) / (k : ℝ) := by rwa [Nat.cast_one]
  obtain ⟨hP, _, _, _, _, _, _, _, A, B, _, hB, hμ_eq⟩ :=
    twoSeparatedFinset_repr_of_rational_levyConc hS hab hk hk hlo hhi hconc'
  have hL_eq : ((k + 1) * 1 - k) * L = L := by
    have h1 : (k + 1) * 1 - k = 1 := by omega
    rw [h1, one_mul]
  have hτ_one : (k : ℝ) * ((k : ℝ) + 1) * (((1 : ℕ) : ℝ) / (k : ℝ)) - (k : ℝ) = 1 := by
    rw [Nat.cast_one]
    field_simp
    ring
  refine ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hP, ?_⟩
  let eL : Fin L ≃ Fin (((k + 1) * 1 - k) * L) := finCongr hL_eq.symm
  refine ⟨fun l ↦ B (eL l), fun l ↦ hB (eL l), ?_⟩
  rw [hμ_eq]
  change (∑ l : Fin ((k - k * 1) * L),
      ENNReal.ofReal
        ((1 - ((k : ℝ) * ((k : ℝ) + 1) * (((1 : ℕ) : ℝ) / (k : ℝ)) - (k : ℝ))) /
          (((k - k * 1) * L : ℕ) : ℝ)) •
        Measure.uniformOfFinset (A l)) +
    (∑ l : Fin (((k + 1) * 1 - k) * L),
      ENNReal.ofReal
        ((((k : ℝ) * ((k : ℝ) + 1) * (((1 : ℕ) : ℝ) / (k : ℝ)) - (k : ℝ))) /
          ((((k + 1) * 1 - k) * L : ℕ) : ℝ)) •
        Measure.uniformOfFinset (B l)) =
    ∑ l : Fin L, ENNReal.ofReal (1 / (L : ℝ)) • Measure.uniformOfFinset (B (eL l))
  have hfirst_zero :
      (∑ l : Fin ((k - k * 1) * L),
        ENNReal.ofReal
          ((1 - ((k : ℝ) * ((k : ℝ) + 1) * (((1 : ℕ) : ℝ) / (k : ℝ)) - (k : ℝ))) /
            (((k - k * 1) * L : ℕ) : ℝ)) •
          Measure.uniformOfFinset (A l)) = 0 := by
    rw [hτ_one, sub_self, zero_div, ENNReal.ofReal_zero]
    simp
  rw [hfirst_zero, zero_add]
  simp_rw [hτ_one, hL_eq]
  exact (eL.sum_comp (fun l ↦ ENNReal.ofReal (1 / (L : ℝ)) • Measure.uniformOfFinset (B l))).symm

/-- **Quantile-discretization representation (`discretizeLaw`)**: for any Borel measure `μ₀` on
`ℝ`, discretization level `1 ≤ M_disc`, and rational bound `1 / (k + 1) < m / n ≤ 1 / k` (`1 ≤ k`,
`1 ≤ n`) with `levyConcMeasure (discretizeLaw μ₀ M_disc) 2 ≤ m / n`, `discretizeLaw μ₀ M_disc`
admits a mixture decomposition into `(k + 1)`-element and `k`-element `2`-separated uniform
distributions. -/
theorem twoSeparatedFinset_repr_discretizeLaw (μ₀ : Measure ℝ) {M_disc : ℕ} (hM : 1 ≤ M_disc)
    {m n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hlo : 1 / ((k : ℝ) + 1) < (m : ℝ) / (n : ℝ))
    (hhi : (m : ℝ) / (n : ℝ) ≤ 1 / (k : ℝ))
    (hconc : levyConcMeasure (discretizeLaw μ₀ M_disc) 2 ≤ (m : ℝ) / (n : ℝ)) :
    let τ_d := (k : ℝ) * ((k : ℝ) + 1) * ((m : ℝ) / (n : ℝ)) - (k : ℝ)
    τ_d ∈ Set.Icc 0 1 ∧
      ∃ P_d : ℕ,
        let N_d := n * P_d
        let K_d := (n - k * m) * P_d
        let L_d := ((k + 1) * m - n) * P_d
        1 ≤ P_d ∧ 1 ≤ N_d ∧ 0 < L_d ∧ K_d * (k + 1) + L_d * k = N_d ∧
          (K_d = 0 → τ_d = 1) ∧
          (0 < K_d → (1 - τ_d) / (K_d : ℝ) = ((k : ℝ) + 1) / (N_d : ℝ)) ∧
          τ_d / (L_d : ℝ) = (k : ℝ) / (N_d : ℝ) ∧
          ∃ (A_d : Fin K_d → Finset ℝ) (B_d : Fin L_d → Finset ℝ),
            (∀ j : Fin K_d, #(A_d j) = k + 1 ∧ ∀ u ∈ A_d j, ∀ v ∈ A_d j, u ≠ v → 2 ≤ |u - v|) ∧
            (∀ j : Fin L_d, #(B_d j) = k ∧ ∀ u ∈ B_d j, ∀ v ∈ B_d j, u ≠ v → 2 ≤ |u - v|) ∧
            discretizeLaw μ₀ M_disc =
              (∑ j : Fin K_d,
                  ENNReal.ofReal ((1 - τ_d) / (K_d : ℝ)) • Measure.uniformOfFinset (A_d j)) +
                (∑ j : Fin L_d,
                  ENNReal.ofReal (τ_d / (L_d : ℝ)) • Measure.uniformOfFinset (B_d j)) := by
  classical
  intro τ_d
  have _ : IsProbabilityMeasure (discretizeLaw μ₀ M_disc) :=
    isProbabilityMeasure_discretizeLaw μ₀ hM
  obtain ⟨S, hS, hc⟩ := exists_finset_support_discretizeLaw μ₀ hM
  let a : ℝ → ℕ := fun y ↦ if hy : y ∈ S then (hc y hy).choose else 0
  let b : ℝ → ℕ := fun _ ↦ M_disc
  have hab : ∀ y ∈ S, 1 ≤ b y ∧ (discretizeLaw μ₀ M_disc).real {y} = (a y : ℝ) / (b y : ℝ) := by
    intro y hy
    refine ⟨hM, ?_⟩
    dsimp only [a, b]
    split
    · next hy' => exact (hc y hy').choose_spec
    · next hy' => exact absurd hy hy'
  obtain ⟨hP, hN, hL, hτ, hKLN, hK0, hKpos, hLwt, A, B, hA, hB, hμ⟩ :=
    twoSeparatedFinset_repr_of_rational_levyConc hS hab hk hn hlo hhi hconc
  exact ⟨hτ, ∏ y ∈ S, b y, hP, hN, hL, hKLN, hK0, hKpos, hLwt, A, B, hA, hB, hμ⟩

/-- **Simple random-variable representation**: if `X : Ω → ℝ` is a real random variable on a
probability space `(Ω, P_prob)` taking values almost surely in a finite set `S : Finset ℝ` with
rational probabilities `P_prob.real {ω | X ω = y} = a y / b y` (`1 ≤ b y` for `y ∈ S`) and
`levyConcHalfOpen X P_prob 2 ≤ m / n` (`1 / (k + 1) < m / n ≤ 1 / k`), then its pushforward law
`P_prob.map X` decomposes into `K_rv` uniform distributions on `(k + 1)`-element `2`-separated
`Finset ℝ`s and `L_rv` uniform distributions on `k`-element `2`-separated `Finset ℝ`s. -/
theorem simple_rv_representation {Ω : Type*} [MeasurableSpace Ω] {P_prob : Measure Ω}
    [IsProbabilityMeasure P_prob] {X : Ω → ℝ} (hX : AEMeasurable X P_prob)
    {S : Finset ℝ} (hS : P_prob {ω | X ω ∉ (S : Set ℝ)} = 0) {a b : ℝ → ℕ}
    (hab : ∀ y ∈ S, 1 ≤ b y ∧ P_prob.real {ω | X ω = y} = (a y : ℝ) / (b y : ℝ))
    {m n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hlo : 1 / ((k : ℝ) + 1) < (m : ℝ) / (n : ℝ))
    (hhi : (m : ℝ) / (n : ℝ) ≤ 1 / (k : ℝ))
    (hconc : levyConcHalfOpen X P_prob 2 ≤ (m : ℝ) / (n : ℝ)) :
    let P_rv := ∏ y ∈ S, b y
    let N_rv := n * P_rv
    let K_rv := (n - k * m) * P_rv
    let L_rv := ((k + 1) * m - n) * P_rv
    let τ_rv := (k : ℝ) * ((k : ℝ) + 1) * ((m : ℝ) / (n : ℝ)) - (k : ℝ)
    1 ≤ P_rv ∧ 1 ≤ N_rv ∧ 0 < L_rv ∧ τ_rv ∈ Set.Icc 0 1 ∧ K_rv * (k + 1) + L_rv * k = N_rv ∧
      (K_rv = 0 → τ_rv = 1) ∧
      (0 < K_rv → (1 - τ_rv) / (K_rv : ℝ) = ((k : ℝ) + 1) / (N_rv : ℝ)) ∧
      τ_rv / (L_rv : ℝ) = (k : ℝ) / (N_rv : ℝ) ∧
      ∃ (A_rv : Fin K_rv → Finset ℝ) (B_rv : Fin L_rv → Finset ℝ),
        (∀ r : Fin K_rv,
          #(A_rv r) = k + 1 ∧ ∀ u ∈ A_rv r, ∀ v ∈ A_rv r, u ≠ v → 2 ≤ |u - v|) ∧
        (∀ r : Fin L_rv,
          #(B_rv r) = k ∧ ∀ u ∈ B_rv r, ∀ v ∈ B_rv r, u ≠ v → 2 ≤ |u - v|) ∧
        P_prob.map X =
          (∑ r : Fin K_rv,
              ENNReal.ofReal ((1 - τ_rv) / (K_rv : ℝ)) • Measure.uniformOfFinset (A_rv r)) +
            (∑ r : Fin L_rv,
              ENNReal.ofReal (τ_rv / (L_rv : ℝ)) • Measure.uniformOfFinset (B_rv r)) := by
  have _ : IsProbabilityMeasure (P_prob.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hS_map : (P_prob.map X) (S : Set ℝ)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX S.measurableSet.compl]
    exact hS
  have hab_map : ∀ y ∈ S, 1 ≤ b y ∧ (P_prob.map X).real {y} = (a y : ℝ) / (b y : ℝ) := by
    intro y hy
    refine ⟨(hab y hy).1, ?_⟩
    rw [map_measureReal_apply_of_aemeasurable hX (measurableSet_singleton y)]
    exact (hab y hy).2
  exact twoSeparatedFinset_repr_of_rational_levyConc hS_map hab_map hk hn hlo hhi
    (levyConcHalfOpen_def X P_prob 2 ▸ hconc)

end RepresentationTheorem

/-! ### 4. Concrete `[Nontrivial]` witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on the three-point support `S = {0, 1, 3}` with uniform mass
`1 / 3` at each atom (`k = 1`, `m = 2`, `n = 3`, `τ = 1 / 3`, `K = 27`, `L = 27`): the support
subtype `S` is nontrivial, `levyConcMeasure μ 2 = 2 / 3`, and `μ` decomposes into `27` two-point
`2`-separated uniform laws (`#(A l) = 2`) and `27` single-point uniform laws (`#(B l) = 1`). -/
theorem twoSeparatedFinset_repr_zero_one_three_witness :
    let S : Finset ℝ := {0, 1, 3}
    let μ : Measure ℝ := Measure.uniformOfFinset S
    Nontrivial S ∧
      levyConcMeasure μ 2 = 2 / 3 ∧
      ∃ (A : Fin 27 → Finset ℝ) (B : Fin 27 → Finset ℝ),
        (∀ l : Fin 27, #(A l) = 2 ∧ ∀ u ∈ A l, ∀ v ∈ A l, u ≠ v → 2 ≤ |u - v|) ∧
        (∀ l : Fin 27, #(B l) = 1 ∧ ∀ u ∈ B l, ∀ v ∈ B l, u ≠ v → 2 ≤ |u - v|) ∧
        μ =
          (∑ l : Fin 27, ENNReal.ofReal (2 / 81 : ℝ) • Measure.uniformOfFinset (A l)) +
            (∑ l : Fin 27, ENNReal.ofReal (1 / 81 : ℝ) • Measure.uniformOfFinset (B l)) := by
  classical
  intro S μ
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  have h03 : (0 : ℝ) ≠ 3 := by norm_num
  have h13 : (1 : ℝ) ≠ 3 := by norm_num
  have hcardS : #S = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h01, h03]),
      Finset.card_insert_of_notMem (by simp [h13]), Finset.card_singleton]
  have hnt : Nontrivial S := by
    refine ⟨⟨0, by simp [S]⟩, ⟨1, by simp [S]⟩, fun h ↦ h01 (congrArg Subtype.val h)⟩
  have hprob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact isProbabilityMeasure_uniformOn S.finite_toSet
      (Finset.coe_nonempty.mpr ⟨0, by simp [S]⟩)
  have hreal : ∀ (t : Set ℝ) [DecidablePred (· ∈ t)],
      μ.real t = (#(S.filter (· ∈ t)) : ℝ) / 3 := fun t _ ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply, hcardS, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_ofNat]
    congr 3
    ext z
    simp
  have hconc_eq : levyConcMeasure μ 2 = 2 / 3 := by
    refine le_antisymm ((levyConcMeasure_le_iff μ).mpr fun x ↦ ?_) ?_
    · rw [hreal]
      have hnot_all : ¬ S ⊆ S.filter (· ∈ Set.Ioc x (x + 2)) := by
        intro hsub
        have h0 : (0 : ℝ) ∈ Set.Ioc x (x + 2) := (Finset.mem_filter.mp (hsub (by simp [S]))).2
        have h3 : (3 : ℝ) ∈ Set.Ioc x (x + 2) := (Finset.mem_filter.mp (hsub (by simp [S]))).2
        linarith [h0.1, h3.2]
      have hlt : #(S.filter (· ∈ Set.Ioc x (x + 2))) < #S :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, hnot_all⟩
      rw [hcardS] at hlt
      have hle2 : (#(S.filter (· ∈ Set.Ioc x (x + 2))) : ℝ) ≤ 2 := by exact_mod_cast (by omega)
      linarith
    · have hpair : S.filter (· ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 2)) = {0, 1} := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_Ioc]
        rcases eq_or_ne y 0 with rfl | hy0
        · norm_num
        · rcases eq_or_ne y 1 with rfl | hy1
          · norm_num
          · rcases eq_or_ne y 3 with rfl | hy3
            · simp only [hy0, hy1, or_true, true_and, false_or]
              norm_num
            · simp [hy0, hy1, hy3]
      have hval : μ.real (Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 2)) = 2 / 3 := by
        rw [hreal, hpair, Finset.card_pair h01]
        norm_num
      exact hval ▸ measureReal_Ioc_le_levyConcMeasure μ 2 (-1 / 2)
  have hS_compl : μ (S : Set ℝ)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, hreal]
    have hempty : S.filter (· ∈ (S : Set ℝ)ᶜ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y hy hyc ↦ hyc hy
    rw [hempty]
    norm_num
  let a : ℝ → ℕ := fun _ ↦ 1
  let b : ℝ → ℕ := fun _ ↦ 3
  have hab : ∀ y ∈ S, 1 ≤ b y ∧ μ.real {y} = (a y : ℝ) / (b y : ℝ) := by
    intro y hy
    refine ⟨by dsimp only [b]; omega, ?_⟩
    rw [hreal]
    have hsing : S.filter (· ∈ ({y} : Set ℝ)) = {y} := by
      ext z
      simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩
    rw [hsing, Finset.card_singleton]
    dsimp only [a, b]
    norm_num
  have hP27 : (∏ y ∈ S, b y) = 27 := by
    dsimp only [b]
    rw [Finset.prod_const, hcardS]
    norm_num
  obtain ⟨_, _, _, _, _, _, _, _, A, B, hA, hB, hμ⟩ :=
    twoSeparatedFinset_repr_of_rational_levyConc hS_compl hab (k := 1) (m := 2) (n := 3)
      le_rfl (by omega) (by norm_num) (by norm_num) (by rw [hconc_eq]; norm_num)
  have hK27 : (3 - 1 * 2) * (∏ y ∈ S, b y) = 27 := by rw [hP27]
  have hL27 : ((1 + 1) * 2 - 3) * (∏ y ∈ S, b y) = 27 := by rw [hP27]
  let eK : Fin 27 ≃ Fin ((3 - 1 * 2) * (∏ y ∈ S, b y)) := finCongr hK27.symm
  let eL : Fin 27 ≃ Fin (((1 + 1) * 2 - 3) * (∏ y ∈ S, b y)) := finCongr hL27.symm
  refine ⟨hnt, hconc_eq, fun l ↦ A (eK l), fun l ↦ B (eL l), fun l ↦ hA (eK l),
    fun l ↦ hB (eL l), ?_⟩
  rw [hμ]
  have hwK : (1 - (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) -
      ((1 : ℕ) : ℝ))) / (((3 - 1 * 2) * (∏ y ∈ S, b y) : ℕ) : ℝ) = 2 / 81 := by
    rw [hK27]
    norm_num
  have hwL : ((((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) -
      ((1 : ℕ) : ℝ))) / ((((1 + 1) * 2 - 3) * (∏ y ∈ S, b y) : ℕ) : ℝ) = 1 / 81 := by
    rw [hL27]
    norm_num
  simp_rw [hwK, hwL]
  congr 1
  · exact (eK.sum_comp (fun l ↦ ENNReal.ofReal (2 / 81 : ℝ) • Measure.uniformOfFinset (A l))).symm
  · exact (eL.sum_comp (fun l ↦ ENNReal.ofReal (1 / 81 : ℝ) • Measure.uniformOfFinset (B l))).symm

end Witnesses

end Papers.arxiv_2201_09861
