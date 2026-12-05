module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yarcev, "Limit case of
   Hardy-Littlewood-Sobolev inequality for martingales", arXiv:2212.12080,
   https://arxiv.org/abs/2212.12080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12080.RieszPotential

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Counterexample to `L_∞` Continuity of the Martingale Riesz Potential

This file formalizes Section 8 (`main.tex:261-280`) of Dmitry Yarcev's
paper "Limit case of Hardy-Littlewood-Sobolev inequality for martingales" (`arXiv:2212.12080v1`):
on any atomless probability space equipped with an atomic filtration, the truncated conjugate
Riesz potentials `(I'_α)_N` with `α = (p - 1) / p` (`1 < p`) are not uniformly bounded from `L_1`
to `L_p`, and consequently the truncated Riesz potentials `I_{α,N}` are not uniformly bounded
from `L_{p'}` to `L_∞`.

## Main declarations

* `Papers.arxiv_2212_12080.nestedAtomSeq`: nested decreasing sequence of positive-measure atoms
  `a_0 ⊇ a_1 ⊇ ...` satisfying the measure dichotomy `d_{n+1} = d_n` or `d_{n+1} ≤ (1 / 2) d_n`.
* `Papers.arxiv_2212_12080.tendsto_nestedAtomSeq_measure_zero`: `P.real a_n → 0` as `n → ∞`
  whenever `P` has no atoms.
* `Papers.arxiv_2212_12080.counterexampleMartingale`: test martingale `F_n = d_n⁻¹ 1_{a_n}`.
* `Papers.arxiv_2212_12080.conjRieszPotentialPartial_counterexampleMartingale_ae_eq`:
  telescoping formula for `(I'_α)_N[F_N]`.
* `Papers.arxiv_2212_12080.not_uniformly_bounded_conjRieszPotential_L1_to_Lp`: failure of
  uniform `L_1 → L_p` boundedness of `(I'_α)_N`.
* `Papers.arxiv_2212_12080.not_uniformly_bounded_rieszPotential_Lp_to_Linfty`: failure of
  uniform `L_{p'} → L_∞` boundedness of `I_{α,N}`.

## Source correspondence

* Section 8 (`main.tex:261-280`): `nestedAtomSeq`,
  `tendsto_nestedAtomSeq_measure_zero`, `counterexampleMartingale`,
  `conjRieszPotentialPartial_counterexampleMartingale_ae_eq`,
  `not_uniformly_bounded_conjRieszPotential_L1_to_Lp`,
  `not_uniformly_bounded_rieszPotential_Lp_to_Linfty`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2212_12080

/-! ### Nested positive-measure atom sequence -/

section NestedAtoms

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Helper: if `w : ℕ → ℝ` tends to `0` at infinity and `S : Set ℕ` contains a point where `w` is
strictly positive, then `w` attains a maximum on `S`. -/
private lemma exists_max_on_set_of_tendsto_zero {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    {S : Set ℕ} {j₀ : ℕ} (hj₀ : j₀ ∈ S) (hw₀ : 0 < w j₀) :
    ∃ j_max ∈ S, ∀ j ∈ S, w j ≤ w j_max := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hw.eventually (Iio_mem_nhds hw₀))
  let M : ℕ := max (j₀ + 1) N₀
  let F : Finset ℕ := (Finset.range M).filter fun j ↦ j ∈ S ∧ w j₀ ≤ w j
  have hj₀F : j₀ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j₀) (le_max_left _ _)), hj₀, le_rfl⟩
  obtain ⟨j_max, hj_maxF, hmax⟩ := Finset.exists_max_image F w ⟨j₀, hj₀F⟩
  simp only [F, Finset.mem_filter, Finset.mem_range] at hj_maxF
  refine ⟨j_max, hj_maxF.2.1, fun j hjS ↦ ?_⟩
  by_cases hlt : w j < w j₀
  · exact hlt.le.trans hj_maxF.2.2
  · push Not at hlt
    have hj_lt : j < M := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge hlt (hN₀ j ((le_max_right _ _).trans hge))
    exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hjS, hlt⟩)

/-- Chosen countable partition generating `ℱ n`. -/
private noncomputable def levelPartition {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (n : ℕ) : ℕ → Set Ω :=
  Classical.choose (exists_partition_of_isAtomicSubalgebra (hℱ.atomic n))

private lemma levelPartition_spec {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ) (n : ℕ) :
    (∀ j, MeasurableSet[ℱ n] (levelPartition hℱ n j)) ∧
      Pairwise (Disjoint on levelPartition hℱ n) ∧
      (⋃ j, levelPartition hℱ n j = Set.univ) ∧
      ℱ n = MeasurableSpace.generateFrom (Set.range (levelPartition hℱ n)) :=
  Classical.choose_spec (exists_partition_of_isAtomicSubalgebra (hℱ.atomic n))

/-- Inductive step selecting the next atom in `ℱ (n + 1)` inside `prev`: if at least two
positive-measure atoms of `ℱ (n + 1)` intersect `prev`, pick the one with the second-largest
probability; otherwise pick the unique positive-measure atom intersecting `prev` (defaulting to
`0` only in the vacuous zero-measure case). -/
private noncomputable def nextAtom {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (prev : Set Ω) : Set Ω :=
  let b := levelPartition hℱ (n + 1)
  let S : Set ℕ := {j : ℕ | (b j ∩ prev).Nonempty ∧ 0 < P.real (b j)}
  @dite _ (∃ j₀ ∈ S, 0 < P.real (b j₀)) (Classical.propDecidable _)
    (fun hS ↦
      have hlim : Tendsto (fun j ↦ P.real (b j)) atTop (𝓝 0) := by
        obtain ⟨hb_meas, hdisj, huniv, _⟩ := levelPartition_spec hℱ (n + 1)
        exact (hasSum_atom_measure_eq_one
          (ℱ.le (n + 1)) hb_meas hdisj huniv P).summable.tendsto_atTop_zero
      let j_max := Classical.choose
        (exists_max_on_set_of_tendsto_zero hlim hS.choose_spec.1 hS.choose_spec.2)
      @dite _ (∃ j₁ ∈ S \ {j_max}, 0 < P.real (b j₁)) (Classical.propDecidable _)
        (fun hS2 ↦
          b (Classical.choose
            (exists_max_on_set_of_tendsto_zero hlim hS2.choose_spec.1 hS2.choose_spec.2)))
        (fun _ ↦ b j_max))
    (fun _ ↦ b 0)

/-- Nested decreasing sequence `a_0 ⊇ a_1 ⊇ ...` of positive-measure atoms of an atomic
filtration `ℱ` (`main.tex:263-270`), starting at `a_0 = Set.univ` and inductively selecting
either the second-largest sub-atom intersecting `a_n` in `ℱ (n + 1)` when `a_n` splits into at
least two positive-measure sub-atoms, or the unique positive-measure sub-atom otherwise. -/
noncomputable def nestedAtomSeq {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] : ℕ → Set Ω :=
  Nat.rec Set.univ (fun n prev ↦ nextAtom hℱ P n prev)

@[simp]
theorem nestedAtomSeq_zero {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    nestedAtomSeq hℱ P 0 = Set.univ := by
  unfold nestedAtomSeq; rfl

/-- One-step invariant for `nextAtom`: if `prev` is `ℱ n`-measurable and has positive probability,
then `nextAtom hℱ P n prev` is an `ℱ (n + 1)`-atom contained in `prev`, has positive probability,
and satisfies the measure dichotomy `P.real next = P.real prev` or
`P.real next ≤ (1 / 2) * P.real prev`. -/
private lemma nextAtom_props {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) {prev : Set Ω}
    (hprev_meas : MeasurableSet[ℱ n] prev) (hprev_pos : 0 < P.real prev) :
    MeasurableSet[ℱ (n + 1)] (nextAtom hℱ P n prev) ∧
      nextAtom hℱ P n prev ⊆ prev ∧
      0 < P.real (nextAtom hℱ P n prev) ∧
      (∀ ω ∈ nextAtom hℱ P n prev, atomOf (ℱ (n + 1)) ω = nextAtom hℱ P n prev) ∧
      (P.real (nextAtom hℱ P n prev) = P.real prev ∨
        P.real (nextAtom hℱ P n prev) ≤ (1 / 2) * P.real prev) := by
  classical
  obtain ⟨hb_meas, hdisj, huniv, hgen⟩ := levelPartition_spec hℱ (n + 1)
  set b := levelPartition hℱ (n + 1)
  set S : Set ℕ := {j : ℕ | (b j ∩ prev).Nonempty ∧ 0 < P.real (b j)}
  have hsub_of_inter : ∀ j : ℕ, (b j ∩ prev).Nonempty → b j ⊆ prev := by
    rintro j ⟨ω, hωb, hωp⟩
    rw [← atomOf_eq_of_mem hdisj hgen hωb]
    exact atomOf_subset_of_measurableSet (ℱ.mono (Nat.le_succ n) _ hprev_meas) hωp
  have hsum_inter : ∑' j, P.real (b j ∩ prev) = P.real prev := by
    have hi : ∫ ω in ⋃ j, b j ∩ prev, (1 : ℝ) ∂P = ∑' j, ∫ ω in b j ∩ prev, (1 : ℝ) ∂P :=
      integral_iUnion (fun j ↦ (ℱ.le (n + 1) _ (hb_meas j)).inter (ℱ.le n _ hprev_meas))
        (hdisj.mono fun _ _ hij ↦ hij.mono Set.inter_subset_left Set.inter_subset_left)
        integrableOn_const
    rw [← Set.iUnion_inter, huniv, Set.univ_inter] at hi
    simpa [setIntegral_const, smul_eq_mul, mul_one] using hi.symm
  have hS_ne : S.Nonempty := by
    by_contra hS_empty; rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hzero : ∀ j, P.real (b j ∩ prev) = 0 := fun j ↦ by
      by_cases hne : (b j ∩ prev).Nonempty
      · have hnotS : j ∉ S := hS_empty ▸ Set.notMem_empty j
        rw [Set.inter_eq_left.mpr (hsub_of_inter j hne)]
        exact le_antisymm (not_lt.mp fun hp ↦ hnotS ⟨hne, hp⟩) measureReal_nonneg
      · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]
    simp only [hzero, tsum_zero] at hsum_inter; linarith
  obtain ⟨j₀, hj₀S⟩ := hS_ne
  have hS : ∃ j₀ ∈ S, 0 < P.real (b j₀) := ⟨j₀, hj₀S, hj₀S.2⟩
  have hlim : Tendsto (fun j ↦ P.real (b j)) atTop (𝓝 0) :=
    (hasSum_atom_measure_eq_one (ℱ.le (n + 1)) hb_meas hdisj huniv P).summable.tendsto_atTop_zero
  have hex_max := exists_max_on_set_of_tendsto_zero hlim hS.choose_spec.1 hS.choose_spec.2
  set j_max := Classical.choose hex_max
  have hj_max_S : j_max ∈ S := (Classical.choose_spec hex_max).1
  have hj_max_le : ∀ j ∈ S, P.real (b j) ≤ P.real (b j_max) := (Classical.choose_spec hex_max).2
  have hbasic : ∀ j ∈ S, MeasurableSet[ℱ (n + 1)] (b j) ∧ b j ⊆ prev ∧ 0 < P.real (b j) ∧
      ∀ ω ∈ b j, atomOf (ℱ (n + 1)) ω = b j := fun j hj ↦
    ⟨hb_meas j, hsub_of_inter j hj.1, hj.2, fun ω hω ↦ atomOf_eq_of_mem hdisj hgen hω⟩
  by_cases hS2 : ∃ j₁ ∈ S \ {j_max}, 0 < P.real (b j₁)
  · have hex_sec := exists_max_on_set_of_tendsto_zero hlim hS2.choose_spec.1 hS2.choose_spec.2
    set j_sec := Classical.choose hex_sec
    have hj_sec_S2 : j_sec ∈ S \ {j_max} := (Classical.choose_spec hex_sec).1
    have hnext_eq : nextAtom hℱ P n prev = b j_sec := by
      dsimp only [nextAtom]; rw [dite_eq_left hS, dite_eq_left hS2]
    rw [hnext_eq]; obtain ⟨hm, hsub, hpos, hatom⟩ := hbasic j_sec hj_sec_S2.1
    refine ⟨hm, hsub, hpos, hatom, Or.inr ?_⟩
    have hsum_le : P.real (b j_max) + P.real (b j_sec) ≤ P.real prev := by
      rw [← measureReal_union (hdisj (Ne.symm (Set.notMem_singleton_iff.mp hj_sec_S2.2)))
        (ℱ.le (n + 1) _ (hb_meas j_sec)) (measure_ne_top P _)]
      exact measureReal_mono (Set.union_subset (hsub_of_inter j_max hj_max_S.1) hsub)
        (measure_ne_top P prev)
    linarith [hj_max_le j_sec hj_sec_S2.1]
  · have hnext_eq : nextAtom hℱ P n prev = b j_max := by
      dsimp only [nextAtom]; rw [dite_eq_left hS, dite_eq_right hS2]
    rw [hnext_eq]; obtain ⟨hm, hsub, hpos, hatom⟩ := hbasic j_max hj_max_S
    refine ⟨hm, hsub, hpos, hatom, Or.inl ?_⟩
    have htsum_single : ∑' j, P.real (b j ∩ prev) = P.real (b j_max ∩ prev) := by
      refine tsum_eq_single j_max fun j hne ↦ ?_
      by_cases hint : (b j ∩ prev).Nonempty
      · have hnotS : j ∉ S := fun hjS ↦ hne (by_contra fun hne' ↦ hS2 ⟨j, ⟨hjS, hne'⟩, hjS.2⟩)
        rw [Set.inter_eq_left.mpr (hsub_of_inter j hint)]
        exact le_antisymm (not_lt.mp fun hp ↦ hnotS ⟨hint, hp⟩) measureReal_nonneg
      · rw [Set.not_nonempty_iff_eq_empty] at hint; simp [hint]
    rwa [htsum_single, Set.inter_eq_left.mpr hsub] at hsum_inter

/-- Combined inductive properties of `nestedAtomSeq hℱ P n`. -/
private lemma nestedAtomSeq_spec {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurableSet[ℱ n] (nestedAtomSeq hℱ P n) ∧
      0 < P.real (nestedAtomSeq hℱ P n) ∧
      ∀ ω ∈ nestedAtomSeq hℱ P n, atomOf (ℱ n) ω = nestedAtomSeq hℱ P n := by
  induction n with
  | zero =>
    refine ⟨MeasurableSet.univ, by simp [probReal_univ], fun ω _ ↦ ?_⟩
    rw [nestedAtomSeq_zero, hℱ.zero_eq_bot, atomOf_bot]
  | succ k ih =>
    obtain ⟨hm', _, hpos', hatom', _⟩ := nextAtom_props hℱ P k ih.1 ih.2.1
    have hsucc : nestedAtomSeq hℱ P (k + 1) = nextAtom hℱ P k (nestedAtomSeq hℱ P k) := by
      unfold nestedAtomSeq; rfl
    rw [hsucc]; exact ⟨hm', hpos', hatom'⟩

/-- Every `nestedAtomSeq hℱ P n` is measurable with respect to `ℱ n`. -/
theorem nestedAtomSeq_measurable {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurableSet[ℱ n] (nestedAtomSeq hℱ P n) := (nestedAtomSeq_spec hℱ P n).1

/-- Every `nestedAtomSeq hℱ P n` has strictly positive probability (`main.tex:266`). -/
theorem nestedAtomSeq_pos {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    0 < P.real (nestedAtomSeq hℱ P n) := (nestedAtomSeq_spec hℱ P n).2.1

/-- Every `nestedAtomSeq hℱ P n` is the canonical atom of `ℱ n` at each of its elements
(`main.tex:263`). -/
theorem nestedAtomSeq_isAtom {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) {ω : Ω}
    (hω : ω ∈ nestedAtomSeq hℱ P n) :
    atomOf (ℱ n) ω = nestedAtomSeq hℱ P n := (nestedAtomSeq_spec hℱ P n).2.2 ω hω

/-- The sequence `n ↦ nestedAtomSeq hℱ P n` is antitone (`main.tex:266`). -/
theorem nestedAtomSeq_antitone {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    Antitone (nestedAtomSeq hℱ P) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  obtain ⟨hm, hpos, _⟩ := nestedAtomSeq_spec hℱ P n
  have hsucc : nestedAtomSeq hℱ P (n + 1) = nextAtom hℱ P n (nestedAtomSeq hℱ P n) := by
    unfold nestedAtomSeq; rfl
  rw [hsucc]; exact (nextAtom_props hℱ P n hm hpos).2.1

/-- At every step `n`, either `P.real a_{n+1} = P.real a_n` or
`P.real a_{n+1} ≤ (1 / 2) * P.real a_n` (`main.tex:267`). -/
theorem nestedAtomSeq_dichotomy {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    P.real (nestedAtomSeq hℱ P (n + 1)) = P.real (nestedAtomSeq hℱ P n) ∨
      P.real (nestedAtomSeq hℱ P (n + 1)) ≤ (1 / 2) * P.real (nestedAtomSeq hℱ P n) := by
  obtain ⟨hm, hpos, _⟩ := nestedAtomSeq_spec hℱ P n
  have hsucc : nestedAtomSeq hℱ P (n + 1) = nextAtom hℱ P n (nestedAtomSeq hℱ P n) := by
    unfold nestedAtomSeq; rfl
  rw [hsucc]; exact (nextAtom_props hℱ P n hm hpos).2.2.2.2

/-- The intersection of all nested atoms `⋂ n, nestedAtomSeq hℱ P n` contains at most one point
because `ℱ` separates distinct points of `Ω`. -/
theorem nestedAtomSeq_iInter_subsingleton {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (⋂ n : ℕ, nestedAtomSeq hℱ P n).Subsingleton := by
  intro ω₁ hω₁ ω₂ hω₂; by_contra hne
  obtain ⟨n, s, hs, hω₁s, hω₂s⟩ := hℱ.separates ω₁ ω₂ hne
  have hsub : nestedAtomSeq hℱ P n ⊆ s := by
    rw [← nestedAtomSeq_isAtom hℱ P n (Set.mem_iInter.mp hω₁ n)]
    exact atomOf_subset_of_measurableSet hs hω₁s
  exact hω₂s (hsub (Set.mem_iInter.mp hω₂ n))

/-- When `P` has no atoms, the probability `P.real (nestedAtomSeq hℱ P n)` converges to `0` as
`n → ∞` (`main.tex:269`). -/
theorem tendsto_nestedAtomSeq_measure_zero {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P] :
    Tendsto (fun n ↦ P.real (nestedAtomSeq hℱ P n)) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (ℱ.le n _ (nestedAtomSeq_measurable hℱ P n)).nullMeasurableSet)
    (nestedAtomSeq_antitone hℱ P) ⟨0, measure_ne_top P _⟩
  rw [(nestedAtomSeq_iInter_subsingleton hℱ P).measure_zero P] at ht
  have hreal : Tendsto (fun n ↦ (P (nestedAtomSeq hℱ P n)).toReal) atTop (𝓝 ((0 : ℝ≥0∞).toReal)) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  simpa [measureReal_def] using hreal

end NestedAtoms

/-! ### Test martingale and telescoping representation -/

section CounterexampleMartingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- The test martingale `F_n = (P.real a_n)⁻¹ 1_{a_n}` (`main.tex:270`) associated with the
nested atom sequence `a_n = nestedAtomSeq hℱ P n`. -/
noncomputable def counterexampleMartingale {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) : Ω → ℝ :=
  (nestedAtomSeq hℱ P n).indicator fun _ ↦ (P.real (nestedAtomSeq hℱ P n))⁻¹

theorem counterexampleMartingale_def {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    counterexampleMartingale hℱ P n =
      (nestedAtomSeq hℱ P n).indicator fun _ ↦ (P.real (nestedAtomSeq hℱ P n))⁻¹ := by
  unfold counterexampleMartingale
  rfl

/-- Every `ℱ m`-measurable set either contains `nestedAtomSeq hℱ P m` or is disjoint from it. -/
private lemma measurableSet_subset_or_disjoint_nestedAtomSeq {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ)
    {s : Set Ω} (hs : MeasurableSet[ℱ m] s) :
    nestedAtomSeq hℱ P m ⊆ s ∨ Disjoint (nestedAtomSeq hℱ P m) s := by
  have hne : (nestedAtomSeq hℱ P m).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hpos := nestedAtomSeq_pos hℱ P m; simp [hempty] at hpos
  obtain ⟨ω₀, hω₀⟩ := hne
  by_cases hω₀s : ω₀ ∈ s
  · left; rw [← nestedAtomSeq_isAtom hℱ P m hω₀]; exact atomOf_subset_of_measurableSet hs hω₀s
  · right; rw [Set.disjoint_left]; intro ω hω hωs
    have hsub : nestedAtomSeq hℱ P m ⊆ sᶜ := by
      rw [← nestedAtomSeq_isAtom hℱ P m hω₀]; exact atomOf_subset_of_measurableSet hs.compl hω₀s
    exact hsub hω hωs

/-- Conditional expectation of an indicator supported on `nestedAtomSeq hℱ P N` given `ℱ m`
for `m ≤ N`. -/
private lemma condExp_indicator_nestedAtomSeq_of_le {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (P : Measure Ω) [IsProbabilityMeasure P]
    {m N : ℕ} (hmN : m ≤ N) (c : ℝ) :
    P[(nestedAtomSeq hℱ P N).indicator (fun _ ↦ c) | ℱ m] =ᵐ[P]
      (nestedAtomSeq hℱ P m).indicator
        (fun _ ↦ c * P.real (nestedAtomSeq hℱ P N) / P.real (nestedAtomSeq hℱ P m)) := by
  symm
  have hsub : nestedAtomSeq hℱ P N ⊆ nestedAtomSeq hℱ P m := nestedAtomSeq_antitone hℱ P hmN
  have hmeasN : MeasurableSet[mΩ] (nestedAtomSeq hℱ P N) :=
    ℱ.le N _ (nestedAtomSeq_measurable hℱ P N)
  have hmeasm : MeasurableSet[mΩ] (nestedAtomSeq hℱ P m) :=
    ℱ.le m _ (nestedAtomSeq_measurable hℱ P m)
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le m)
    ((integrable_const c).indicator hmeasN)
    (fun s _ _ ↦ ((integrable_const _).indicator hmeasm).integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_const).indicator (nestedAtomSeq_measurable hℱ P m)).aestronglyMeasurable
  rcases measurableSet_subset_or_disjoint_nestedAtomSeq hℱ P m hs with hinc | hdisj
  · rw [setIntegral_indicator hmeasm, setIntegral_indicator hmeasN,
      Set.inter_eq_right.mpr hinc, Set.inter_eq_right.mpr (hsub.trans hinc)]
    simp only [setIntegral_const, smul_eq_mul]
    have hdm : P.real (nestedAtomSeq hℱ P m) ≠ 0 := (nestedAtomSeq_pos hℱ P m).ne'
    field_simp [hdm]
  · rw [setIntegral_indicator hmeasm, setIntegral_indicator hmeasN,
      hdisj.symm.inter_eq, (hdisj.mono_left hsub).symm.inter_eq]
    simp

/-- `counterexampleMartingale hℱ P n` is strongly measurable with respect to `ℱ n`. -/
@[fun_prop]
theorem stronglyMeasurable_counterexampleMartingale {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    StronglyMeasurable[ℱ n] (counterexampleMartingale hℱ P n) :=
  stronglyMeasurable_const.indicator (nestedAtomSeq_measurable hℱ P n)

/-- `counterexampleMartingale hℱ P n` is integrable. -/
@[fun_prop]
theorem integrable_counterexampleMartingale {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    Integrable (counterexampleMartingale hℱ P n) P :=
  (integrable_const _).indicator (ℱ.le n _ (nestedAtomSeq_measurable hℱ P n))

/-- Every step `F_n = counterexampleMartingale hℱ P n` has `L_1`-norm equal to `1`
(`main.tex:270`). -/
theorem integral_abs_counterexampleMartingale {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    ∫ ω, |counterexampleMartingale hℱ P n ω| ∂P = 1 := by
  have hpos : 0 < P.real (nestedAtomSeq hℱ P n) := nestedAtomSeq_pos hℱ P n
  have habs : (fun ω ↦ |counterexampleMartingale hℱ P n ω|) =
      (nestedAtomSeq hℱ P n).indicator (fun _ ↦ (P.real (nestedAtomSeq hℱ P n))⁻¹) := by
    ext ω; simp only [counterexampleMartingale_def]
    by_cases hω : ω ∈ nestedAtomSeq hℱ P n <;> simp [hω, abs_of_pos (inv_pos.mpr hpos)]
  rw [habs, integral_indicator (ℱ.le n _ (nestedAtomSeq_measurable hℱ P n))]
  simp only [setIntegral_const, smul_eq_mul]; exact mul_inv_cancel₀ hpos.ne'

/-- `{counterexampleMartingale hℱ P n}_n` is a martingale with respect to `ℱ` (`main.tex:270`). -/
theorem martingale_counterexampleMartingale {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (P : Measure Ω) [IsProbabilityMeasure P] :
    Martingale (counterexampleMartingale hℱ P) ℱ P := by
  refine ⟨fun n ↦ stronglyMeasurable_counterexampleMartingale hℱ P n, fun i j hij ↦ ?_⟩
  have hdj : P.real (nestedAtomSeq hℱ P j) ≠ 0 := (nestedAtomSeq_pos hℱ P j).ne'
  refine (condExp_indicator_nestedAtomSeq_of_le hℱ P hij
    ((P.real (nestedAtomSeq hℱ P j))⁻¹)).trans (Eventually.of_forall fun ω ↦ ?_)
  simp only [counterexampleMartingale_def]; congr 1; ext _; field_simp [hdj]

/-- Algebraic telescoping identity for `∑ n ∈ Finset.Icc 1 N, (g n - h (n - 1))`. -/
private lemma sum_Icc_sub_pred (g h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (g n - h (n - 1)) =
      g N - g 0 + ∑ n ∈ Finset.range N, (g n - h n) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Finset.sum_range_succ, Nat.add_sub_cancel]
    ring

/-- Telescoping representation (`main.tex:271`) of the truncated conjugate Riesz potential
`(I'_α)_N[F_N]` for `F_N = counterexampleMartingale hℱ P N` and `α = (p - 1) / p` (`1 < p`). -/
theorem conjRieszPotentialPartial_counterexampleMartingale_ae_eq
    [IsProbabilityMeasure P] (hℱ : IsAtomicFiltration ℱ)
    {p : ℝ} (hp : 1 < p) (N : ℕ) :
    conjRieszPotentialPartial ℱ P ((p - 1) / p) N (counterexampleMartingale hℱ P N) =ᵐ[P]
      fun ω ↦
        (nestedAtomSeq hℱ P N).indicator
          (fun _ ↦ (P.real (nestedAtomSeq hℱ P N)) ^ (-1 / p)) ω - 1 +
          ∑ n ∈ Finset.range N,
            (nestedAtomSeq hℱ P n).indicator
              (fun _ ↦
                (P.real (nestedAtomSeq hℱ P n)) ^ (-1 / p) -
                  (P.real (nestedAtomSeq hℱ P (n + 1))) ^ ((p - 1) / p) /
                    P.real (nestedAtomSeq hℱ P n)) ω := by
  set α : ℝ := (p - 1) / p
  set d : ℕ → ℝ := fun n ↦ P.real (nestedAtomSeq hℱ P n)
  have hp_ne : p ≠ 0 := by linarith
  have hterm_ae : ∀ n ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      conjRieszPotentialTerm ℱ P α n (counterexampleMartingale hℱ P N) ω =
        (nestedAtomSeq hℱ P n).indicator (fun _ ↦ (d n) ^ (-1 / p)) ω -
          (nestedAtomSeq hℱ P (n - 1)).indicator (fun _ ↦ (d n) ^ α / d (n - 1)) ω := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hM_eq : atomMulOp ℱ P α n (counterexampleMartingale hℱ P N) =
        (nestedAtomSeq hℱ P N).indicator (fun _ ↦ (d n) ^ α * (d N)⁻¹) := by
      ext ω; simp only [atomMulOp_def, counterexampleMartingale_def, atomWeight_def]
      by_cases hωN : ω ∈ nestedAtomSeq hℱ P N
      · simp [hωN, nestedAtomSeq_isAtom hℱ P n (nestedAtomSeq_antitone hℱ P hnN hωN), d]
      · simp [hωN]
    have hdN_ne : d N ≠ 0 := (nestedAtomSeq_pos hℱ P N).ne'
    have hce_n : condExpOp P ℱ n (atomMulOp ℱ P α n (counterexampleMartingale hℱ P N)) =ᵐ[P]
        (nestedAtomSeq hℱ P n).indicator (fun _ ↦ (d n) ^ (-1 / p)) := by
      rw [condExpOp_def, hM_eq]
      refine (condExp_indicator_nestedAtomSeq_of_le hℱ P hnN _).trans
        (Eventually.of_forall fun _ ↦ ?_)
      congr 1; ext _
      have hpow : (d n) ^ α / d n = (d n) ^ (-1 / p) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (nestedAtomSeq_pos hℱ P n)]
        congr 1; dsimp only [α]; field_simp [hp_ne]; ring
      calc (d n) ^ α * (d N)⁻¹ * d N / d n = (d n) ^ α / d n := by field_simp [hdN_ne]
        _ = (d n) ^ (-1 / p) := hpow
    have hce_pred :
        condExpOp P ℱ (n - 1) (atomMulOp ℱ P α n (counterexampleMartingale hℱ P N)) =ᵐ[P]
          (nestedAtomSeq hℱ P (n - 1)).indicator (fun _ ↦ (d n) ^ α / d (n - 1)) := by
      rw [condExpOp_def, hM_eq]
      refine (condExp_indicator_nestedAtomSeq_of_le hℱ P ((Nat.sub_le n 1).trans hnN) _).trans
        (Eventually.of_forall fun _ ↦ ?_)
      congr 1; ext _
      change (d n) ^ α * (d N)⁻¹ * d N / d (n - 1) = (d n) ^ α / d (n - 1)
      rw [mul_assoc, inv_mul_cancel₀ hdN_ne, mul_one]
    filter_upwards [hce_n, hce_pred] with ω h1 h2
    simp only [conjRieszPotentialTerm_def, Pi.sub_apply, h1, h2]
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm_ae] with ω hω
  simp only [conjRieszPotentialPartial_def]; rw [Finset.sum_congr rfl hω]
  let g : ℕ → ℝ := fun n ↦ (nestedAtomSeq hℱ P n).indicator (fun _ ↦ (d n) ^ (-1 / p)) ω
  let h : ℕ → ℝ := fun n ↦ (nestedAtomSeq hℱ P n).indicator (fun _ ↦ (d (n + 1)) ^ α / d n) ω
  have hrewrite :
      ∑ n ∈ Finset.Icc 1 N,
        ((nestedAtomSeq hℱ P n).indicator (fun _ ↦ (d n) ^ (-1 / p)) ω -
          (nestedAtomSeq hℱ P (n - 1)).indicator (fun _ ↦ (d n) ^ α / d (n - 1)) ω) =
        ∑ n ∈ Finset.Icc 1 N, (g n - h (n - 1)) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hpred : n - 1 + 1 = n := Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1
      simp only [g, h, hpred]
  rw [hrewrite, sum_Icc_sub_pred g h N]
  have hg0 : g 0 = 1 := by
    have hd0 : d 0 = 1 := by simp [d, nestedAtomSeq_zero, probReal_univ]
    simp [g, nestedAtomSeq_zero, hd0]
  have hdiff : ∀ n : ℕ, g n - h n = (nestedAtomSeq hℱ P n).indicator
      (fun _ ↦ (d n) ^ (-1 / p) - (d (n + 1)) ^ α / d n) ω := fun n ↦ by
    simp only [g, h]; by_cases hωn : ω ∈ nestedAtomSeq hℱ P n <;> simp [hωn]
  simp only [hg0, hdiff]; rfl

end CounterexampleMartingale

/-! ### Failure of uniform `L_1 → L_p` and `L_{p'} → L_∞` boundedness -/

section LackOfLinftyContinuity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Coefficient `c_n = d_n^{-1/p} - d_{n+1}^{(p-1)/p} / d_n` is always non-negative, and satisfies
`c_n ≥ (1 - 2^{-(p-1)/p}) * d_n^{-1/p}` whenever `d_{n+1} ≤ (1 / 2) * d_n` (`main.tex:272-273`). -/
private lemma telescopingCoeff_nonneg_and_lower_bound {p d₀ d₁ : ℝ} (hp : 1 < p)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hdich : d₁ = d₀ ∨ d₁ ≤ (1 / 2) * d₀) :
    0 ≤ d₀ ^ (-1 / p) - d₁ ^ ((p - 1) / p) / d₀ ∧
      (d₁ ≤ (1 / 2) * d₀ →
        (1 - (2 : ℝ) ^ (-((p - 1) / p))) * d₀ ^ (-1 / p) ≤
          d₀ ^ (-1 / p) - d₁ ^ ((p - 1) / p) / d₀) := by
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < (p - 1) / p := div_pos (by linarith) hp_pos
  have hpow_eq : d₀ ^ ((p - 1) / p) / d₀ = d₀ ^ (-1 / p) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hd₀]
    congr 1; field_simp [hp_pos.ne']; ring
  have hbound : d₁ ≤ (1 / 2) * d₀ →
      (1 - (2 : ℝ) ^ (-((p - 1) / p))) * d₀ ^ (-1 / p) ≤
        d₀ ^ (-1 / p) - d₁ ^ ((p - 1) / p) / d₀ := by
    intro hhalf
    have hsplit : ((1 / 2) * d₀) ^ ((p - 1) / p) =
        (2 : ℝ) ^ (-((p - 1) / p)) * d₀ ^ ((p - 1) / p) := by
      rw [Real.mul_rpow (by norm_num) hd₀.le, one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    have hdiv : d₁ ^ ((p - 1) / p) / d₀ ≤ (2 : ℝ) ^ (-((p - 1) / p)) * d₀ ^ (-1 / p) := by
      calc d₁ ^ ((p - 1) / p) / d₀
          ≤ ((2 : ℝ) ^ (-((p - 1) / p)) * d₀ ^ ((p - 1) / p)) / d₀ := by
            gcongr; exact (Real.rpow_le_rpow hd₁.le hhalf hα_pos.le).trans_eq hsplit
        _ = (2 : ℝ) ^ (-((p - 1) / p)) * (d₀ ^ ((p - 1) / p) / d₀) := by ring
        _ = (2 : ℝ) ^ (-((p - 1) / p)) * d₀ ^ (-1 / p) := by rw [hpow_eq]
    linarith
  refine ⟨?_, hbound⟩
  rcases hdich with rfl | hhalf
  · rw [hpow_eq, sub_self]
  · have hη_pos : 0 < 1 - (2 : ℝ) ^ (-((p - 1) / p)) := by
      have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (neg_lt_zero.mpr hα_pos)
      linarith
    exact (mul_nonneg hη_pos.le (Real.rpow_nonneg hd₀.le _)).trans (hbound hhalf)

/-- Existence of a strictly increasing sequence `φ : ℕ → ℕ` of branching times where
`P.real a_{φ k + 1} ≤ (1 / 2) * P.real a_{φ k}` (`main.tex:274`). -/
private lemma exists_strictMono_branching_times [IsProbabilityMeasure P] [NullSingletonClass P]
    (hℱ : IsAtomicFiltration ℱ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, P.real (nestedAtomSeq hℱ P (φ k + 1)) ≤
        (1 / 2) * P.real (nestedAtomSeq hℱ P (φ k)) := by
  classical
  set d : ℕ → ℝ := fun n ↦ P.real (nestedAtomSeq hℱ P n)
  have hex_after : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ d (n + 1) ≤ (1 / 2) * d n := by
    intro M; by_contra hno; push Not at hno
    have hconst : ∀ k : ℕ, d (M + k) = d M := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rcases nestedAtomSeq_dichotomy hℱ P (M + k) with heq | hle
        · exact heq.trans ih
        · exact (not_lt_of_ge hle (hno (M + k) (Nat.le_add_right M k))).elim
    have hlim : Tendsto (fun k ↦ d (k + M)) atTop (𝓝 0) :=
      (tendsto_nestedAtomSeq_measure_zero hℱ P).comp (tendsto_add_atTop_nat M)
    simp only [Nat.add_comm _ M, hconst] at hlim
    exact (nestedAtomSeq_pos hℱ P M).ne' (tendsto_nhds_unique tendsto_const_nhds hlim)
  let φ : ℕ → ℕ := Nat.rec (Nat.find (hex_after 0)) (fun _ prev ↦ Nat.find (hex_after (prev + 1)))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Nat.find_spec (hex_after (φ k + 1))).1, fun k ↦ ?_⟩
  cases k with
  | zero => exact (Nat.find_spec (hex_after 0)).2
  | succ k => exact (Nat.find_spec (hex_after (φ k + 1))).2

/-- Helper relating `(eLpNorm G (ENNReal.ofReal p) P).toReal` to `∫ ω, |G ω| ^ p ∂P` when `0 < p`
and `MemLp G (ENNReal.ofReal p) P`. -/
private lemma integral_abs_rpow_eq_eLpNorm_toReal_rpow {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {G : Ω → ℝ} (hG : MemLp G (ENNReal.ofReal p) P) :
    ∫ ω, |G ω| ^ p ∂P = (eLpNorm G (ENNReal.ofReal p) P).toReal ^ p := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hint_rpow : Integrable (fun ω ↦ |G ω| ^ p) P := by
    simpa [Real.norm_eq_abs, hp_toReal] using hG.integrable_norm_rpow hp_ne_zero hp_ne_top
  have hlint : ∫⁻ ω, ‖G ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, |G ω| ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_rpow
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have h_eLp : eLpNorm G (ENNReal.ofReal p) P =
      ENNReal.ofReal ((∫ ω, |G ω| ^ p ∂P) ^ (1 / p)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hG.aestronglyMeasurable,
      hp_toReal, hlint, ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  rw [h_eLp, ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Lower bound on the `L_p` integral of `(I'_α)_N[F_N]` over a single branching ring
`R_k = a_{φ k} \ a_{φ (k + 1)}` (`main.tex:276-278`). -/
private lemma conjRieszPotentialPartial_ring_lower_bound
    [IsProbabilityMeasure P] (hℱ : IsAtomicFiltration ℱ)
    {p : ℝ} (hp : 1 < p) {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_branch : ∀ k : ℕ, P.real (nestedAtomSeq hℱ P (φ k + 1)) ≤
      (1 / 2) * P.real (nestedAtomSeq hℱ P (φ k)))
    {k m : ℕ} (hkm : k ≤ m)
    (hk_large : 2 ≤ (1 - (2 : ℝ) ^ (-((p - 1) / p))) *
      (P.real (nestedAtomSeq hℱ P (φ k))) ^ (-1 / p))
    (hG_int_rpow : Integrable
      (fun ω ↦ |conjRieszPotentialPartial ℱ P ((p - 1) / p) (φ m + 1)
        (counterexampleMartingale hℱ P (φ m + 1)) ω| ^ p) P) :
    (1 / 2) * ((1 / 2) * (1 - (2 : ℝ) ^ (-((p - 1) / p)))) ^ p ≤
      ∫ ω in nestedAtomSeq hℱ P (φ k) \ nestedAtomSeq hℱ P (φ (k + 1)),
        |conjRieszPotentialPartial ℱ P ((p - 1) / p) (φ m + 1)
          (counterexampleMartingale hℱ P (φ m + 1)) ω| ^ p ∂P := by
  have hp_pos : 0 < p := by linarith
  set d : ℕ → ℝ := fun n ↦ P.real (nestedAtomSeq hℱ P n)
  set η : ℝ := 1 - (2 : ℝ) ^ (-((p - 1) / p))
  have hη_pos : 0 < η := by
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (neg_lt_zero.mpr (div_pos (by linarith : 0 < p - 1) hp_pos))
    dsimp only [η]; linarith
  have hhalfη_pos : 0 < (1 / 2) * η := by positivity
  let N : ℕ := φ m + 1
  let G : Ω → ℝ := conjRieszPotentialPartial ℱ P ((p - 1) / p) N (counterexampleMartingale hℱ P N)
  let Rk : Set Ω := nestedAtomSeq hℱ P (φ k) \ nestedAtomSeq hℱ P (φ (k + 1))
  have hRk_meas : MeasurableSet[mΩ] Rk :=
    (ℱ.le _ _ (nestedAtomSeq_measurable hℱ P (φ k))).diff
      (ℱ.le _ _ (nestedAtomSeq_measurable hℱ P (φ (k + 1))))
  have hdφk_pos : 0 < d (φ k) := nestedAtomSeq_pos hℱ P (φ k)
  have hRk_meas_lb : (1 / 2) * d (φ k) ≤ P.real Rk := by
    have hdiff : P.real Rk = d (φ k) - d (φ (k + 1)) :=
      measureReal_sdiff (nestedAtomSeq_antitone hℱ P (hφ_mono.monotone (Nat.le_succ k)))
        (ℱ.le _ _ (nestedAtomSeq_measurable hℱ P (φ (k + 1)))) (measure_ne_top P _)
    have hle_succ : d (φ (k + 1)) ≤ d (φ k + 1) :=
      measureReal_mono (nestedAtomSeq_antitone hℱ P
        (Nat.succ_le_of_lt (hφ_mono (Nat.lt_succ_self k)))) (measure_ne_top P _)
    linarith [hφ_branch k]
  have h_ae_on_R : ∀ᵐ ω ∂P.restrict Rk, ((1 / 2) * η) * (d (φ k)) ^ (-1 / p) ≤ |G ω| := by
    filter_upwards [ae_restrict_of_ae
      (conjRieszPotentialPartial_counterexampleMartingale_ae_eq (P := P) hℱ hp N),
      ae_restrict_mem hRk_meas] with ω hω hωR
    have hnonneg_N : 0 ≤ (nestedAtomSeq hℱ P N).indicator (fun _ ↦ (d N) ^ (-1 / p)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (nestedAtomSeq_pos hℱ P N).le _) _
    have hnonneg_terms : ∀ n ∈ Finset.range N, 0 ≤ (nestedAtomSeq hℱ P n).indicator
        (fun _ ↦ (d n) ^ (-1 / p) - (d (n + 1)) ^ ((p - 1) / p) / d n) ω := fun n _ ↦
      Set.indicator_nonneg (fun _ _ ↦ (telescopingCoeff_nonneg_and_lower_bound hp
        (nestedAtomSeq_pos hℱ P n) (nestedAtomSeq_pos hℱ P (n + 1))
        (nestedAtomSeq_dichotomy hℱ P n)).1) _
    have hterm_k_le : η * (d (φ k)) ^ (-1 / p) ≤ ∑ n ∈ Finset.range N,
        (nestedAtomSeq hℱ P n).indicator
          (fun _ ↦ (d n) ^ (-1 / p) - (d (n + 1)) ^ ((p - 1) / p) / d n) ω := by
      calc η * (d (φ k)) ^ (-1 / p)
          ≤ (d (φ k)) ^ (-1 / p) - (d (φ k + 1)) ^ ((p - 1) / p) / d (φ k) :=
            (telescopingCoeff_nonneg_and_lower_bound hp hdφk_pos
              (nestedAtomSeq_pos hℱ P (φ k + 1))
              (nestedAtomSeq_dichotomy hℱ P (φ k))).2 (hφ_branch k)
        _ = (nestedAtomSeq hℱ P (φ k)).indicator
              (fun _ ↦ (d (φ k)) ^ (-1 / p) - (d (φ k + 1)) ^ ((p - 1) / p) / d (φ k)) ω := by
            simp [hωR.1]
        _ ≤ ∑ n ∈ Finset.range N, (nestedAtomSeq hℱ P n).indicator
              (fun _ ↦ (d n) ^ (-1 / p) - (d (n + 1)) ^ ((p - 1) / p) / d n) ω :=
            Finset.single_le_sum hnonneg_terms
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ_mono.monotone hkm)))
    have hG_eq : G ω = (nestedAtomSeq hℱ P N).indicator (fun _ ↦ (d N) ^ (-1 / p)) ω - 1 +
        ∑ n ∈ Finset.range N, (nestedAtomSeq hℱ P n).indicator
          (fun _ ↦ (d n) ^ (-1 / p) - (d (n + 1)) ^ ((p - 1) / p) / d n) ω := hω
    exact (by linarith : ((1 / 2) * η) * (d (φ k)) ^ (-1 / p) ≤ G ω).trans (le_abs_self _)
  have h_ae_rpow : ∀ᵐ ω ∂P.restrict Rk, (((1 / 2) * η) ^ p * (d (φ k))⁻¹) ≤ |G ω| ^ p := by
    filter_upwards [h_ae_on_R] with ω hω
    have hid : (((1 / 2) * η) * (d (φ k)) ^ (-1 / p)) ^ p = ((1 / 2) * η) ^ p * (d (φ k))⁻¹ := by
      rw [Real.mul_rpow hhalfη_pos.le (Real.rpow_nonneg hdφk_pos.le _),
        ← Real.rpow_mul hdφk_pos.le,
        show (-1 / p) * p = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one]
    exact hid.symm.trans_le (Real.rpow_le_rpow (by positivity) hω hp_pos.le)
  have hmono := setIntegral_mono_ae_restrict
    (integrableOn_const (hs := measure_ne_top P _)) hG_int_rpow.integrableOn h_ae_rpow
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hprod : (1 / 2) * ((1 / 2) * η) ^ p ≤ P.real Rk * (((1 / 2) * η) ^ p * (d (φ k))⁻¹) := by
    calc (1 / 2) * ((1 / 2) * η) ^ p
        = ((1 / 2) * d (φ k)) * (((1 / 2) * η) ^ p * (d (φ k))⁻¹) := by field_simp [hdφk_pos.ne']
      _ ≤ P.real Rk * (((1 / 2) * η) ^ p * (d (φ k))⁻¹) :=
          mul_le_mul_of_nonneg_right hRk_meas_lb (by positivity)
  exact hprod.trans hmono

/-- Failure of uniform `L_1 → L_p` boundedness (`main.tex:278-279`):
on any atomless probability space equipped with an atomic filtration `ℱ`, for every `1 < p`
and `α = (p - 1) / p`, the truncated conjugate Riesz potentials `(I'_α)_N` are not uniformly
bounded from `L_1` to `L_p` on `ℱ_N`-measurable functions of unit `L_1`-norm. -/
theorem not_uniformly_bounded_conjRieszPotential_L1_to_Lp
    [IsProbabilityMeasure P] [NullSingletonClass P] (hℱ : IsAtomicFiltration ℱ)
    {p : ℝ} (hp : 1 < p) (C : ℝ) :
    ∃ N : ℕ, ∃ F : Ω → ℝ,
      StronglyMeasurable[ℱ N] F ∧ Integrable F P ∧ (∫ ω, |F ω| ∂P) = 1 ∧
      ENNReal.ofReal C <
        eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N F) (ENNReal.ofReal p) P := by
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < (p - 1) / p := div_pos (by linarith) hp_pos
  set d : ℕ → ℝ := fun n ↦ P.real (nestedAtomSeq hℱ P n)
  set η : ℝ := 1 - (2 : ℝ) ^ (-((p - 1) / p))
  have hη_pos : 0 < η := by
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (neg_lt_zero.mpr hα_pos)
    dsimp only [η]; linarith
  obtain ⟨φ, hφ_mono, hφ_branch⟩ := exists_strictMono_branching_times (P := P) hℱ
  have hdφ_lim : Tendsto (fun k ↦ d (φ k)) atTop (𝓝 0) :=
    (tendsto_nestedAtomSeq_measure_zero hℱ P).comp hφ_mono.tendsto_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hdφ_lim.eventually
    (Iio_mem_nhds (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 / η) (-p))))
  have hK_large : ∀ k : ℕ, K ≤ k → 2 ≤ η * (d (φ k)) ^ (-1 / p) := fun k hk ↦ by
    have hrpow := Real.rpow_le_rpow_of_nonpos (nestedAtomSeq_pos hℱ P (φ k)) (hK k hk).le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp_pos.le)
    have hbase : ((2 / η) ^ (-p)) ^ (-1 / p) = 2 / η := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / η),
        show (-p) * (-1 / p) = 1 by field_simp [hp_pos.ne'], Real.rpow_one]
    rw [hbase] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow hη_pos.le
    have hη_cancel : η * (2 / η) = 2 := mul_div_cancel₀ 2 hη_pos.ne'
    linarith
  let c₀ : ℝ := (1 / 2) * ((1 / 2) * η) ^ p
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt ((max C 0) ^ p / c₀)
  let m : ℕ := K + L
  let N : ℕ := φ m + 1
  let F : Ω → ℝ := counterexampleMartingale hℱ P N
  refine ⟨N, F, stronglyMeasurable_counterexampleMartingale hℱ P N,
    integrable_counterexampleMartingale hℱ P N,
    integral_abs_counterexampleMartingale hℱ P N, ?_⟩
  let G : Ω → ℝ := conjRieszPotentialPartial ℱ P ((p - 1) / p) N F
  have hF_memLp : MemLp F (ENNReal.ofReal p) P := by
    refine MemLp.of_bound
      ((stronglyMeasurable_counterexampleMartingale hℱ P N).mono (ℱ.le N)).aestronglyMeasurable
      ((d N)⁻¹) (Eventually.of_forall fun ω ↦ ?_)
    simp only [F, counterexampleMartingale_def, Real.norm_eq_abs]
    by_cases hω : ω ∈ nestedAtomSeq hℱ P N
    · simp [hω, abs_of_pos (inv_pos.mpr (nestedAtomSeq_pos hℱ P N)), d]
    · simp only [Set.indicator_of_notMem hω, abs_zero, inv_nonneg]
      exact (nestedAtomSeq_pos hℱ P N).le
  have hG_memLp : MemLp G (ENNReal.ofReal p) P :=
    conjRieszPotentialPartial_memLp hℱ hα_pos.le (ENNReal.one_le_ofReal.mpr hp.le) N hF_memLp
  have hG_int_rpow : Integrable (fun ω ↦ |G ω| ^ p) P := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hG_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  let R : ℕ → Set Ω := fun k ↦ nestedAtomSeq hℱ P (φ k) \ nestedAtomSeq hℱ P (φ (k + 1))
  have hR_meas : ∀ k : ℕ, MeasurableSet[mΩ] (R k) := fun k ↦
    (ℱ.le _ _ (nestedAtomSeq_measurable hℱ P (φ k))).diff
      (ℱ.le _ _ (nestedAtomSeq_measurable hℱ P (φ (k + 1))))
  have hR_disj : Pairwise (Disjoint on R) := by
    have hdisj_lt : ∀ {a b : ℕ}, a < b → Disjoint (R a) (R b) := fun hab ↦ by
      have hsub := nestedAtomSeq_antitone hℱ P (hφ_mono.monotone (Nat.succ_le_of_lt hab))
      exact Set.disjoint_left.mpr fun ω hωa hωb ↦ hωa.2 (hsub hωb.1)
    exact fun k₁ k₂ hne ↦ (lt_or_gt_of_ne hne).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
  have hcard : (Finset.Icc K m).card = L + 1 := by simp only [Nat.card_Icc, m]; omega
  have htotal_lb : ((L + 1 : ℕ) : ℝ) * c₀ ≤ ∫ ω, |G ω| ^ p ∂P := by
    calc ((L + 1 : ℕ) : ℝ) * c₀ = ∑ _k ∈ Finset.Icc K m, c₀ := by simp [hcard]
      _ ≤ ∑ k ∈ Finset.Icc K m, ∫ ω in R k, |G ω| ^ p ∂P := Finset.sum_le_sum fun k hk ↦
          conjRieszPotentialPartial_ring_lower_bound hℱ hp hφ_mono hφ_branch
            (Finset.mem_Icc.mp hk).2 (hK_large k (Finset.mem_Icc.mp hk).1) hG_int_rpow
      _ = ∫ ω in ⋃ k ∈ Finset.Icc K m, R k, |G ω| ^ p ∂P :=
          (integral_biUnion_finset (Finset.Icc K m) (fun k _ ↦ hR_meas k)
            (hR_disj.set_pairwise _) (fun k _ ↦ hG_int_rpow.integrableOn)).symm
      _ ≤ ∫ ω, |G ω| ^ p ∂P := setIntegral_le_integral hG_int_rpow
          (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hmax_lt : max C 0 < (eLpNorm G (ENNReal.ofReal p) P).toReal := by
    have hpow_gt : (max C 0) ^ p < (eLpNorm G (ENNReal.ofReal p) P).toReal ^ p := by
      rw [← integral_abs_rpow_eq_eLpNorm_toReal_rpow hp_pos hG_memLp]
      have h1 : (max C 0) ^ p < (L : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).mp hL
      have h2 : (L : ℝ) * c₀ ≤ ((L + 1 : ℕ) : ℝ) * c₀ := by push_cast; nlinarith
      linarith
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Real.rpow_le_rpow ENNReal.toReal_nonneg hle hp_pos.le) hpow_gt
  rw [← ENNReal.ofReal_toReal hG_memLp.eLpNorm_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right C 0) hmax_lt)).mpr
    ((le_max_left C 0).trans_lt hmax_lt)

/-- Monotone truncation approximation for `L_p` norms (`1 < p`). -/
private lemma exists_trunc_eLpNorm_gt {P : Measure Ω} {p C₀ : ℝ} (hp : 0 < p)
    {H : Ω → ℝ} (hH_meas : StronglyMeasurable[mΩ] H)
    (hH_large : ENNReal.ofReal C₀ < eLpNorm H (ENNReal.ofReal p) P) :
    ∃ M : ℕ, 0 < M ∧
      ENNReal.ofReal C₀ <
        eLpNorm (fun ω ↦ max (-(M : ℝ)) (min (M : ℝ) (H ω))) (ENNReal.ofReal p) P := by
  let trunc : ℕ → Ω → ℝ := fun M ω ↦ max (-(M : ℝ)) (min (M : ℝ) (H ω))
  have htrunc_meas : ∀ M : ℕ, StronglyMeasurable[mΩ] (trunc M) := fun M ↦
    stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hH_meas)
  have htrunc_mono : Monotone (fun M ω ↦ ‖trunc M ω‖ₑ ^ p) := fun M₁ M₂ hM ω ↦ by
    have hM' : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM
    have habs : |trunc M₁ ω| ≤ |trunc M₂ ω| := by
      dsimp only [trunc]
      rcases le_total (H ω) 0 with hle0 | hge0
      · rw [min_eq_right (hle0.trans (Nat.cast_nonneg M₁)),
          min_eq_right (hle0.trans (Nat.cast_nonneg M₂)),
          abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg M₁)) hle0),
          abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg M₂)) hle0)]
        linarith [max_le_max_right (H ω) (neg_le_neg hM')]
      · rw [max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg M₁)).trans
            (le_min (Nat.cast_nonneg M₁) hge0)),
          max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg M₂)).trans
            (le_min (Nat.cast_nonneg M₂) hge0)),
          abs_of_nonneg (le_min (Nat.cast_nonneg M₁) hge0),
          abs_of_nonneg (le_min (Nat.cast_nonneg M₂) hge0)]
        exact min_le_min_right (H ω) hM'
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal habs) hp.le
  have htrunc_sup : ∀ ω : Ω, (⨆ M : ℕ, ‖trunc M ω‖ₑ ^ p) = ‖H ω‖ₑ ^ p := fun ω ↦ by
    refine le_antisymm (iSup_le fun M ↦ ?_) ?_
    · have habs : |trunc M ω| ≤ |H ω| := by
        dsimp only [trunc]; have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; rw [abs_le]
        refine ⟨?_, max_le (by linarith [abs_nonneg (H ω)])
          ((min_le_right _ _).trans (le_abs_self _))⟩
        rcases le_total (H ω) (M : ℝ) with h | h
        · exact (neg_abs_le (H ω)).trans (le_max_of_le_right (le_min h le_rfl))
        · have habsH : |H ω| = H ω := abs_of_nonneg (hM0.trans h)
          exact le_max_of_le_left (by linarith)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal habs) hp.le
    · obtain ⟨M, hM⟩ := exists_nat_ge |H ω|
      refine le_iSup_of_le M ?_
      have heq : trunc M ω = H ω := by
        dsimp only [trunc]
        rw [min_eq_right ((le_abs_self (H ω)).trans hM),
          max_eq_right (by linarith [neg_abs_le (H ω)])]
      rw [heq]
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hC₀_lt_lint : ENNReal.ofReal C₀ ^ p < ⨆ M : ℕ, ∫⁻ ω, ‖trunc M ω‖ₑ ^ p ∂P := by
    rw [← lintegral_iSup (fun M ↦ (htrunc_meas M).measurable.eNorm.pow_const p) htrunc_mono,
      lintegral_congr htrunc_sup]
    have h1 : ENNReal.ofReal C₀ < (∫⁻ ω, ‖H ω‖ₑ ^ p ∂P) ^ (1 / p) := by
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
        hH_meas.aestronglyMeasurable, hp_toReal] at hH_large
    have h2 := ENNReal.rpow_lt_rpow h1 hp
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
  obtain ⟨M₀, hM₀⟩ := lt_iSup_iff.mp hC₀_lt_lint
  refine ⟨M₀ + 1, Nat.succ_pos M₀, ?_⟩
  have hM_lt : ENNReal.ofReal C₀ ^ p < ∫⁻ ω, ‖trunc (M₀ + 1) ω‖ₑ ^ p ∂P :=
    hM₀.trans_le (lintegral_mono fun ω ↦ htrunc_mono (Nat.le_succ M₀) ω)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
    (htrunc_meas (M₀ + 1)).aestronglyMeasurable, hp_toReal]
  have h := ENNReal.rpow_lt_rpow hM_lt (by positivity : 0 < 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h

/-- Factorization `|x| ^ p = |x| * |x| ^ (p - 1)` for `0 < p`. -/
private lemma abs_rpow_eq_mul_rpow_sub_one {x p : ℝ} (hp : 0 < p) :
    |x| ^ p = |x| * |x| ^ (p - 1) := by
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · simp [← h0, Real.zero_rpow hp.ne']
  · conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hpos, Real.rpow_one]

/-- Lack of continuity to `L_∞` (`main.tex:262, 279`): on any atomless
probability space equipped with an atomic filtration `ℱ`, for every `1 < p`, conjugate exponent
`q = p / (p - 1)`, and `α = (p - 1) / p = 1 / q`, the truncated martingale Riesz potentials
`I_{α,N}` are not uniformly bounded from `L_q` to `L_∞`. -/
theorem not_uniformly_bounded_rieszPotential_Lp_to_Linfty
    [IsProbabilityMeasure P] [NullSingletonClass P] (hℱ : IsAtomicFiltration ℱ)
    {p : ℝ} (hp : 1 < p) (C : ℝ) :
    ∃ N : ℕ, ∃ g : Ω → ℝ,
      MemLp g (ENNReal.ofReal (p / (p - 1))) P ∧
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) P ≤ 1 ∧
      ENNReal.ofReal C < eLpNorm (rieszPotentialPartial ℱ P ((p - 1) / p) N g) ∞ P := by
  by_contra hbdd; push Not at hbdd
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  have hpq_exp : (p - 1) * q = p := by dsimp only [q]; field_simp [hp1_pos.ne']
  set C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨N, F, _, hF_int, hF_norm, hF_large⟩ :=
    not_uniformly_bounded_conjRieszPotential_L1_to_Lp (P := P) hℱ hp C₀
  set H : Ω → ℝ := conjRieszPotentialPartial ℱ P ((p - 1) / p) N F
  have hH_meas : StronglyMeasurable[mΩ] H :=
    (conjRieszPotentialPartial_stronglyMeasurable ((p - 1) / p) N F).mono (ℱ.le N)
  have hH_int : Integrable H P := memLp_one_iff_integrable.mp
    (conjRieszPotentialPartial_memLp hℱ (div_pos hp1_pos hp_pos).le le_rfl N
      (memLp_one_iff_integrable.mpr hF_int))
  obtain ⟨M, hM_pos_nat, htrunc_norm_gt⟩ := exists_trunc_eLpNorm_gt hp_pos hH_meas hF_large
  let t : Ω → ℝ := fun ω ↦ max (-(M : ℝ)) (min (M : ℝ) (H ω))
  have ht_meas : StronglyMeasurable[mΩ] t :=
    stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hH_meas)
  have ht_bdd : ∀ ω : Ω, |t ω| ≤ (M : ℝ) := fun ω ↦ abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have ht_memLp_p : MemLp t (ENNReal.ofReal p) P := MemLp.of_bound ht_meas.aestronglyMeasurable
    (M : ℝ) (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ht_bdd ω)
  let A : ℝ := (eLpNorm t (ENNReal.ofReal p) P).toReal
  have hC₀_lt_A : C₀ < A := by
    rw [← ENNReal.ofReal_toReal ht_memLp_p.eLpNorm_ne_top] at htrunc_norm_gt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₀_pos.le).mp htrunc_norm_gt
  have hA_pos : 0 < A := lt_trans hC₀_pos hC₀_lt_A
  let g : Ω → ℝ := fun ω ↦ (Real.sign (t ω) * |t ω| ^ (p - 1)) / A ^ (p - 1)
  have hg_meas : StronglyMeasurable[mΩ] g := by
    have hm_t : Measurable t := ht_meas.measurable
    have hm_sign : Measurable (fun ω ↦ Real.sign (t ω)) :=
      Measurable.ite (measurableSet_lt hm_t measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const hm_t) measurable_const measurable_const)
    have hm_abs : Measurable (fun ω ↦ |t ω|) := by simpa [Real.norm_eq_abs] using hm_t.norm
    exact ((hm_sign.mul (hm_abs.pow_const (p - 1))).div_const _).stronglyMeasurable
  have hg_abs : ∀ ω : Ω, |g ω| = |t ω| ^ (p - 1) / A ^ (p - 1) := fun ω ↦ by
    dsimp only [g]
    rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
    by_cases ht0 : t ω = 0
    · simp [ht0, Real.zero_rpow hp1_pos.ne']
    · rcases lt_or_gt_of_ne ht0 with hlt | hgt
      · simp [Real.sign_of_neg hlt]
      · simp [Real.sign_of_pos hgt]
  have hg_bdd : ∀ ω : Ω, |g ω| ≤ (M : ℝ) ^ (p - 1) / A ^ (p - 1) := fun ω ↦ by
    rw [hg_abs]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (ht_bdd ω) hp1_pos.le) (Real.rpow_nonneg hA_pos.le _)
  have hg_memLp_q : MemLp g (ENNReal.ofReal q) P := MemLp.of_bound hg_meas.aestronglyMeasurable
    ((M : ℝ) ^ (p - 1) / A ^ (p - 1))
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
  have hg_memLp_top : MemLp g ∞ P := MemLp.of_bound hg_meas.aestronglyMeasurable
    ((M : ℝ) ^ (p - 1) / A ^ (p - 1))
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
  have hg_norm_le : eLpNorm g (ENNReal.ofReal q) P ≤ 1 := by
    have hg_rpow_eq : (fun ω ↦ |g ω| ^ q) = fun ω ↦ |t ω| ^ p / A ^ p := by
      ext ω
      rw [hg_abs, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hA_pos.le _),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hA_pos.le, hpq_exp]
    have h1 := integral_abs_rpow_eq_eLpNorm_toReal_rpow hq_pos hg_memLp_q
    rw [hg_rpow_eq, integral_div, integral_abs_rpow_eq_eLpNorm_toReal_rpow hp_pos ht_memLp_p,
      div_self (Real.rpow_pos_of_pos hA_pos p).ne'] at h1
    have htoReal : (eLpNorm g (ENNReal.ofReal q) P).toReal = 1 := by
      by_contra hne
      have hpos_eLp : 0 < (eLpNorm g (ENNReal.ofReal q) P).toReal := by
        by_contra hle0
        have heq0 : (eLpNorm g (ENNReal.ofReal q) P).toReal = 0 :=
          le_antisymm (not_lt.mp hle0) ENNReal.toReal_nonneg
        rw [heq0, Real.zero_rpow hq_pos.ne'] at h1; linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Real.rpow_lt_one hpos_eLp.le hlt hq_pos; linarith
      · have := Real.one_lt_rpow hgt hq_pos; linarith
    rw [← ENNReal.ofReal_toReal hg_memLp_q.eLpNorm_ne_top, htoReal, ENNReal.ofReal_one]
  have hI_ae_le : ∀ᵐ ω ∂P, |rieszPotentialPartial ℱ P ((p - 1) / p) N g ω| ≤ C₀ := by
    have hI_aesm : AEStronglyMeasurable (rieszPotentialPartial ℱ P ((p - 1) / p) N g) P :=
      ((rieszPotentialPartial_stronglyMeasurable hℱ ((p - 1) / p) N g).mono
        (ℱ.le N)).aestronglyMeasurable
    filter_upwards [ae_le_eLpNormEssSup (f := rieszPotentialPartial ℱ P ((p - 1) / p) N g)
      (μ := P)] with ω hω
    have hle_C : ‖rieszPotentialPartial ℱ P ((p - 1) / p) N g ω‖ₑ ≤ ENNReal.ofReal C₀ :=
      hω.trans ((eLpNorm_exponent_top hI_aesm).symm.trans_le
        ((hbdd N g hg_memLp_q hg_norm_le).trans (ENNReal.ofReal_le_ofReal (le_max_left C 1))))
    rw [Real.eNorm_eq_ofReal_abs] at hle_C
    exact (ENNReal.ofReal_le_ofReal_iff hC₀_pos.le).mp hle_C
  have h_pair_eq : ∫ ω, H ω * g ω ∂P =
      ∫ ω, rieszPotentialPartial ℱ P ((p - 1) / p) N g ω * F ω ∂P := by
    calc ∫ ω, H ω * g ω ∂P = ∫ ω, g ω * H ω ∂P := by simp_rw [mul_comm]
      _ = ∫ ω, rieszPotentialPartial ℱ P ((p - 1) / p) N g ω * F ω ∂P :=
          (integral_rieszPotentialPartial_mul_eq hℱ (div_pos hp1_pos hp_pos).le
            le_top le_rfl N hg_memLp_top (memLp_one_iff_integrable.mpr hF_int)).symm
  have h_upper : ∫ ω, H ω * g ω ∂P ≤ C₀ := by
    rw [h_pair_eq]
    have hint_prod1 := (rieszPotentialPartial_memLp hℱ (div_pos hp1_pos hp_pos).le
      le_top N hg_memLp_top).integrable_mul (memLp_one_iff_integrable.mpr hF_int)
    calc ∫ ω, rieszPotentialPartial ℱ P ((p - 1) / p) N g ω * F ω ∂P
        ≤ |∫ ω, rieszPotentialPartial ℱ P ((p - 1) / p) N g ω * F ω ∂P| := le_abs_self _
      _ ≤ ∫ ω, |rieszPotentialPartial ℱ P ((p - 1) / p) N g ω * F ω| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, C₀ * |F ω| ∂P := by
          refine integral_mono_ae hint_prod1.abs (hF_int.abs.const_mul C₀) ?_
          filter_upwards [hI_ae_le] with ω hω
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
      _ = C₀ * ∫ ω, |F ω| ∂P := integral_const_mul C₀ _
      _ = C₀ := by rw [hF_norm, mul_one]
  have h_pt_lower : ∀ ω : Ω, |t ω| ^ p / A ^ (p - 1) ≤ H ω * g ω := fun ω ↦ by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    dsimp only [g]; rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hA_pos.le _)
    rcases lt_trichotomy (H ω) 0 with hlt | heq | hgt
    · have ht_neg : t ω < 0 := by
        dsimp only [t]; rw [min_eq_right (hlt.le.trans hM_pos.le)]; exact max_lt (by linarith) hlt
      have ht_abs : |t ω| ≤ |H ω| := by
        dsimp only [t]; rw [min_eq_right (hlt.le.trans hM_pos.le), abs_of_neg hlt,
          abs_of_nonpos (max_le (by linarith) hlt.le)]; linarith [le_max_right (-(M : ℝ)) (H ω)]
      rw [Real.sign_of_neg ht_neg,
        show H ω * (-1 * |t ω| ^ (p - 1)) = |H ω| * |t ω| ^ (p - 1) by rw [abs_of_neg hlt]; ring,
        abs_rpow_eq_mul_rpow_sub_one hp_pos]
      exact mul_le_mul_of_nonneg_right ht_abs (Real.rpow_nonneg (abs_nonneg _) _)
    · simp [heq, t, Real.zero_rpow hp_pos.ne']
    · have ht_pos : 0 < t ω := by
        dsimp only [t]
        rw [max_eq_right ((by linarith : -(M : ℝ) ≤ 0).trans (le_min hM_pos.le hgt.le))]
        exact lt_min hM_pos hgt
      have ht_abs : |t ω| ≤ |H ω| := by
        dsimp only [t]
        rw [max_eq_right ((by linarith : -(M : ℝ) ≤ 0).trans (le_min hM_pos.le hgt.le)),
          abs_of_pos hgt, abs_of_nonneg (le_min hM_pos.le hgt.le)]
        exact min_le_right _ _
      rw [Real.sign_of_pos ht_pos,
        show H ω * (1 * |t ω| ^ (p - 1)) = |H ω| * |t ω| ^ (p - 1) by rw [abs_of_pos hgt]; ring,
        abs_rpow_eq_mul_rpow_sub_one hp_pos]
      exact mul_le_mul_of_nonneg_right ht_abs (Real.rpow_nonneg (abs_nonneg _) _)
  have h_lower : A ≤ ∫ ω, H ω * g ω ∂P := by
    have hi : Integrable (fun ω ↦ |t ω| ^ p) P := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        ht_memLp_p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hmono := integral_mono (hi.div_const _)
      ((memLp_one_iff_integrable.mpr hH_int).integrable_mul hg_memLp_top) h_pt_lower
    rw [integral_div, integral_abs_rpow_eq_eLpNorm_toReal_rpow hp_pos ht_memLp_p,
      ← Real.rpow_sub hA_pos, sub_sub_cancel, Real.rpow_one] at hmono
    exact hmono
  linarith

end LackOfLinftyContinuity

end Papers.arxiv_2212_12080
