module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su-Chan Park, Joachim Krug, Léo Touzo,
   Peter Mörters, "Branching with selection and mutation I: Mutant fitness of Fr\'echet type",
   arXiv:2212.02631, https://arxiv.org/abs/2212.02631, DOI:
   https://doi.org/10.1007/s10955-023-03125-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02631.Couplings

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Lineage-Tagged FMM Markov Chain and Conditional Laws

Formalizes the birth-generation tagged Fittest Mutant Model (`TaggedFmmState`, `taggedFmmKernel`,
`taggedFmmLaw`), its exact projection onto the untagged FMM Markov chain
(`taggedFmmLaw_map_fmmUntag`), the one-step maximum-mutant tail law, and the supercritical Poisson
Galton–Watson conditional law for individual mutant lineages from `arXiv:2212.02631` under
standard Lean axioms.

## Main declarations

- **Tagged state and observables**: `TaggedFmmState`, `fmmUntag`, `lineageCount`, `genMaxMutant`,
  `totalFitness_fmmUntag`, `maxMutant_fmmUntag_succ_eq_genMaxMutant`,
  `lineageCount_mul_le_totalFitness_of_forall_le`,
  `lineageCount_mul_genMaxMutant_le_totalFitness`.
- **Tagged FMM kernel and path law**: `taggedStepNoiseMeasure`, `taggedFmmRawStepFn`,
  `taggedFmmReduce`, `taggedFmmStepFn`, `taggedFmmKernel`, `taggedFmmStepKernel_map_fmmUntag`,
  `taggedFmmLaw`, `taggedFmmLaw_map_fmmUntag`, `taggedFmmKernel_real_lt_genMaxMutant`.
- **Lineage Galton–Watson conditional law and path invariants**: `taggedLineageInv`,
  `inhomMarkovChainLaw_taggedFmmKernel_map_lineageCount`,
  `inhomMarkovChainLaw_taggedFmmKernel_lineage_gw_lower_bound`, `taggedFmmLaw_ae_valid`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

open TauCeti.Probability (markovChainLaw)

/-! ### 1. Lineage-Tagged State, Observables, and List Measurability -/

section TaggedObservables

/-- A generation population state tagged by each individual's birth generation
`(fitness, birthGen)`. -/
abbrev TaggedFmmState := List (ℝ × ℕ)

/-- Forgetful projection from `TaggedFmmState` to `PopState` at generation `t`, marking an
individual as a current-generation mutant iff `0 < u.2 ∧ u.2 = t`. -/
def fmmUntag (t : ℕ) (s : TaggedFmmState) : PopState :=
  s.map (fun u ↦ (u.1, 0 < u.2 && decide (u.2 == t)))

/-- Definitional unfolding of `fmmUntag`. -/
theorem fmmUntag_def (t : ℕ) :
    fmmUntag t = fun s : TaggedFmmState ↦
      s.map (fun u ↦ (u.1, 0 < u.2 && decide (u.2 == t))) := by rfl

/-- Pointwise evaluation of `fmmUntag`. -/
@[simp, grind =]
theorem fmmUntag_apply (t : ℕ) (s : TaggedFmmState) :
    fmmUntag t s = s.map (fun u ↦ (u.1, 0 < u.2 && decide (u.2 == t))) := by rfl

/-- `fmmUntag t` preserves list length / population size. -/
theorem popSize_fmmUntag (t : ℕ) (s : TaggedFmmState) :
    popSize (fmmUntag t s) = s.length := by
  simp [popSize_apply, fmmUntag_apply]

/-- `fmmUntag t` is measurable. -/
@[fun_prop]
theorem measurable_fmmUntag (t : ℕ) : Measurable (fmmUntag t) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  simp only [fmmUntag_apply, List.map_ofFn]
  refine TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact (measurable_fst.comp (measurable_pi_apply i)).prodMk
    ((Measurable.of_discrete (f := fun b : ℕ ↦ 0 < b && decide (b == t))).comp
      (measurable_snd.comp (measurable_pi_apply i)))

/-- Total fitness of `fmmUntag t s` equals `∑ u ∈ s, max u.1 0` independently of `t`. -/
theorem totalFitness_fmmUntag (t : ℕ) (s : TaggedFmmState) :
    totalFitness (fmmUntag t s) = (s.map (fun u ↦ max u.1 0)).sum := by
  rw [totalFitness_apply, fmmUntag_apply, List.map_map]; rfl

/-- Number of individuals `N_{i, t}` in `s` belonging to the lineage born at generation `i`. -/
def lineageCount (i : ℕ) (s : TaggedFmmState) : ℕ :=
  (s.filter (fun u ↦ decide (u.2 == i))).length

/-- Definitional unfolding of `lineageCount`. -/
theorem lineageCount_def (i : ℕ) :
    lineageCount i = fun s : TaggedFmmState ↦
      (s.filter (fun u ↦ decide (u.2 == i))).length := by rfl

/-- Pointwise evaluation of `lineageCount`. -/
@[simp, grind =]
theorem lineageCount_apply (i : ℕ) (s : TaggedFmmState) :
    lineageCount i s = (s.filter (fun u ↦ decide (u.2 == i))).length := by rfl

/-- Sum representation of `lineageCount i s`. -/
theorem lineageCount_eq_sum (i : ℕ) (s : TaggedFmmState) :
    lineageCount i s =
      (s.map (fun u ↦ Set.indicator (Set.univ ×ˢ ({i} : Set ℕ)) (fun _ ↦ (1 : ℕ)) u)).sum := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [lineageCount_apply, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hu : u.2 = i
    · have hind : u ∈ (Set.univ : Set ℝ) ×ˢ ({i} : Set ℕ) := ⟨Set.mem_univ _, hu⟩
      have hbeq : decide (u.2 == i) = true := by simp [hu]
      rw [hbeq]
      simp only [↓reduceIte, Set.indicator_of_mem hind, List.length_cons, ih]
      ring
    · have hind : u ∉ (Set.univ : Set ℝ) ×ˢ ({i} : Set ℕ) := fun h ↦ hu h.2
      have hbeq : decide (u.2 == i) = false := by simp [hu]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Set.indicator_of_notMem hind, zero_add, ih]

/-- Measurability of `lineageCount i`. -/
@[fun_prop]
theorem measurable_lineageCount (i : ℕ) : Measurable (lineageCount i) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  simp only [lineageCount_eq_sum, List.map_ofFn, List.sum_ofFn]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const.indicator (MeasurableSet.univ.prod (measurableSet_singleton i))).comp
      (measurable_pi_apply j)

/-- `lineageCount i s` is at most `s.length`. -/
theorem lineageCount_le_length (i : ℕ) (s : TaggedFmmState) :
    lineageCount i s ≤ s.length := by
  rw [lineageCount_apply]; exact List.length_filter_le _ _

/-- Maximum fitness among individuals in `s` with birth generation `i`, or `0` if none. -/
def genMaxMutant (i : ℕ) (s : TaggedFmmState) : ℝ :=
  ((s.filter (fun u ↦ decide (u.2 == i))).map Prod.fst).foldr max 0

/-- Definitional unfolding of `genMaxMutant`. -/
theorem genMaxMutant_def (i : ℕ) :
    genMaxMutant i = fun s : TaggedFmmState ↦
      ((s.filter (fun u ↦ decide (u.2 == i))).map Prod.fst).foldr max 0 := by rfl

/-- Pointwise evaluation of `genMaxMutant`. -/
@[simp, grind =]
theorem genMaxMutant_apply (i : ℕ) (s : TaggedFmmState) :
    genMaxMutant i s = ((s.filter (fun u ↦ decide (u.2 == i))).map Prod.fst).foldr max 0 := by
  rfl

private lemma le_foldr_max_zero (fs : List ℝ) : 0 ≤ fs.foldr max 0 := by
  induction fs with | nil => simp | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma le_foldr_max_of_mem_list {l : List ℝ} {a b : ℝ} (hb : b ∈ l) :
    b ≤ l.foldr max a := by
  induction l with
  | nil => cases hb
  | cons _ _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    exacts [le_max_left _ _, (ih hb').trans (le_max_right _ _)]

private lemma lt_foldr_max_zero_iff_list {l : List ℝ} {x : ℝ} (hx : 0 ≤ x) :
    x < l.foldr max 0 ↔ ∃ a ∈ l, x < a := by
  induction l with
  | nil => simp [hx.not_gt]
  | cons a l ih => simp only [List.foldr_cons, lt_max_iff, List.mem_cons, exists_eq_or_imp, ih]

/-- `genMaxMutant i s` is always nonnegative. -/
theorem genMaxMutant_nonneg (i : ℕ) (s : TaggedFmmState) : 0 ≤ genMaxMutant i s :=
  le_foldr_max_zero _

/-- Characterization of `x < genMaxMutant i s` for `x ≥ 0`. -/
theorem lt_genMaxMutant_iff {i : ℕ} {s : TaggedFmmState} {x : ℝ} (hx : 0 ≤ x) :
    x < genMaxMutant i s ↔ ∃ u ∈ s, u.2 = i ∧ x < u.1 := by
  rw [genMaxMutant_apply, lt_foldr_max_zero_iff_list hx]
  simp [List.mem_map, List.mem_filter]

/-- Every individual in `s` with birth generation `i` has fitness at most `genMaxMutant i s`. -/
theorem le_genMaxMutant_of_mem {i : ℕ} {s : TaggedFmmState} {u : ℝ × ℕ}
    (hu : u ∈ s) (hi : u.2 = i) : u.1 ≤ genMaxMutant i s := by
  rw [genMaxMutant_apply]
  exact le_foldr_max_of_mem_list
    (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [hi]⟩, rfl⟩)

private lemma genMaxMutant_eq_foldr_map (i : ℕ) (s : TaggedFmmState) :
    genMaxMutant i s = (s.map (fun u ↦ if u.2 = i then u.1 else 0)).foldr max 0 := by
  induction s with
  | nil => simp
  | cons u s ih =>
    by_cases hu : u.2 = i
    · simpa [genMaxMutant_apply, hu] using congrArg (max u.1) ih
    · rw [genMaxMutant_apply, List.filter_cons_of_neg (by simp [hu]), ← genMaxMutant_apply, ih]
      simp [hu, max_eq_right (le_foldr_max_zero _)]

private lemma measurable_foldr_max_tagged {X : Type*} [MeasurableSpace X] {n : ℕ}
    (k : List (Fin n)) (f : Fin n → X → ℝ) (hf : ∀ i, Measurable (f i)) {b : X → ℝ}
    (hb : Measurable b) :
    Measurable fun x ↦ (k.map fun i ↦ f i x).foldr max (b x) := by
  induction k with
  | nil => simpa using hb
  | cons j k ih => simpa [List.map_cons, List.foldr_cons] using (hf j).max ih

/-- Measurability of `genMaxMutant i`. -/
@[fun_prop]
theorem measurable_genMaxMutant (i : ℕ) : Measurable (genMaxMutant i) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  simp only [genMaxMutant_eq_foldr_map, List.ofFn_eq_map, List.map_map]
  exact measurable_foldr_max_tagged (List.finRange n)
    (fun j (g : Fin n → ℝ × ℕ) ↦ if (g j).2 = i then (g j).1 else 0)
    (fun j ↦ Measurable.ite ((measurableSet_singleton i).preimage
      (measurable_snd.comp (measurable_pi_apply j)))
      (measurable_fst.comp (measurable_pi_apply j)) measurable_const) measurable_const

/-- At generation `t + 1`, `maxMutant (fmmUntag (t + 1) s)` equals `genMaxMutant (t + 1) s`. -/
theorem maxMutant_fmmUntag_succ_eq_genMaxMutant (t : ℕ) (s : TaggedFmmState) :
    maxMutant (fmmUntag (t + 1) s) = genMaxMutant (t + 1) s := by
  have hlist : ((fmmUntag (t + 1) s).filter (·.2)).map Prod.fst =
      (s.filter (fun u ↦ decide (u.2 == t + 1))).map Prod.fst := by
    induction s with
    | nil => simp [fmmUntag_apply]
    | cons u s ih =>
      by_cases hu : u.2 = t + 1
      · have h1 : (0 < u.2 && decide (u.2 == t + 1)) = true := by simp [hu]
        have h2 : decide (u.2 == t + 1) = true := by simp [hu]
        conv_lhs => rw [fmmUntag_apply, List.map_cons, ← fmmUntag_apply]
        rw [List.filter_cons, List.filter_cons]
        rw [h1, h2]
        simp only [↓reduceIte, List.map_cons]
        exact congrArg (List.cons u.1) ih
      · have h1 : (0 < u.2 && decide (u.2 == t + 1)) = false := by simp [hu]
        have h2 : decide (u.2 == t + 1) = false := by simp [hu]
        conv_lhs => rw [fmmUntag_apply, List.map_cons, ← fmmUntag_apply]
        rw [List.filter_cons, List.filter_cons]
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih
  rw [maxMutant_apply, genMaxMutant_apply, hlist]

/-- If every individual in `s` with birth generation `i` has fitness at least `x`, then
`(lineageCount i s : ℝ) * x ≤ totalFitness (fmmUntag t s)`. -/
theorem lineageCount_mul_le_totalFitness_of_forall_le {i t : ℕ} {s : TaggedFmmState} {x : ℝ}
    (hfit : ∀ u ∈ s, u.2 = i → x ≤ u.1) :
    (lineageCount i s : ℝ) * x ≤ totalFitness (fmmUntag t s) := by
  rw [totalFitness_fmmUntag]
  induction s with
  | nil => simp
  | cons u s ih =>
    have ih' := ih fun v hv hvi ↦ hfit v (List.mem_cons_of_mem _ hv) hvi
    simp only [lineageCount_apply, List.filter_cons, List.map_cons, List.sum_cons] at ih' ⊢
    by_cases hu : u.2 = i
    · have hxu : x ≤ max u.1 0 := (hfit u List.mem_cons_self hu).trans (le_max_left _ _)
      have hbeq : decide (u.2 == i) = true := by simp [hu]
      rw [hbeq]
      simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · have h0 : 0 ≤ max u.1 0 := le_max_right _ _
      have hbeq : decide (u.2 == i) = false := by simp [hu]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith

/-- If every individual in `s` with birth generation `i` has the same nonnegative fitness, then
`(lineageCount i s : ℝ) * genMaxMutant i s ≤ totalFitness (fmmUntag t s)`. -/
theorem lineageCount_mul_genMaxMutant_le_totalFitness {i t : ℕ} {s : TaggedFmmState}
    (hnn : ∀ u ∈ s, u.2 = i → 0 ≤ u.1)
    (heq : ∀ u ∈ s, ∀ v ∈ s, u.2 = i → v.2 = i → u.1 = v.1) :
    (lineageCount i s : ℝ) * genMaxMutant i s ≤ totalFitness (fmmUntag t s) := by
  refine lineageCount_mul_le_totalFitness_of_forall_le fun u hu hui ↦ ?_
  by_contra hlt
  obtain ⟨v, hv, hvi, huv⟩ := (lt_genMaxMutant_iff (hnn u hu hui)).mp (not_le.mp hlt)
  exact huv.not_ge ((heq v hv u hu hvi hui).symm ▸ le_rfl)

/-- Universal membership predicate `{l : List α | ∀ u ∈ l, u ∈ S}` is measurable whenever `S` is
measurable. -/
theorem measurableSet_forall_mem_list {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : MeasurableSet {l : List α | ∀ u ∈ l, u ∈ S} := by
  classical
  let ind : List α → Bool := fun l ↦ if ∀ u ∈ l, u ∈ S then true else false
  have hind : Measurable ind := TauCeti.measurable_from_list_iff.mpr fun n ↦ by
    have hpre : {g : Fin n → α | ∀ u ∈ List.ofFn g, u ∈ S} =
        ⋂ j : Fin n, (fun g : Fin n → α ↦ g j) ⁻¹' S := by
      ext g
      simp only [Set.mem_ofPred_eq, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
        Set.mem_iInter, Set.mem_preimage]
    exact Measurable.ite
      (hpre ▸ MeasurableSet.iInter fun j ↦ hS.preimage (measurable_pi_apply j))
      measurable_const measurable_const
  exact (by ext l; simp [ind] : {l : List α | ∀ u ∈ l, u ∈ S} = ind ⁻¹' {true}) ▸
    hind (measurableSet_singleton true)

/-- The singleton-list event `{l : List α | l = [a]}` is measurable whenever `{a}` is measurable.
-/
theorem measurableSet_list_eq_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) : MeasurableSet {l : List α | l = [a]} := by
  classical
  let ind : List α → Bool := fun l ↦ if l = [a] then true else false
  have hind : Measurable ind := TauCeti.measurable_from_list_iff.mpr fun n ↦ by
    by_cases hn : n = 1
    · subst hn
      have heq : (fun g : Fin 1 → α ↦ ind (List.ofFn g)) =
          fun g ↦ if g 0 = a then true else false := by
        funext g
        simp [ind, List.ofFn_succ, List.ofFn_zero]
      exact heq ▸ Measurable.ite ((measurableSet_singleton a).preimage (measurable_pi_apply 0))
        measurable_const measurable_const
    · have heq : (fun g : Fin n → α ↦ ind (List.ofFn g)) = fun _ ↦ false := by
        funext g
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using congrArg List.length h) hn
      exact heq ▸ measurable_const
  exact (by ext l; simp [ind] : {l : List α | l = [a]} = ind ⁻¹' {true}) ▸
    hind (measurableSet_singleton true)

end TaggedObservables

/-! ### 2. Tagged FMM Kernel, Projection to `fmmLaw`, and Mutant Tail Law -/

section TaggedKernel

/-- Canonical step randomness `(k, c)` for `n` parents in `TaggedFmmState`. -/
def taggedStepNoiseMeasure {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    (g : Fin n → ℝ × ℕ) : Measure ((Fin n → ℕ) × (ℕ → Bool × ℝ)) :=
  (Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)).prod
    (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)

/-- Definitional unfolding of `taggedStepNoiseMeasure`. -/
theorem taggedStepNoiseMeasure_def {n : ℕ} (β : unitInterval) (μ : Measure ℝ) :
    @taggedStepNoiseMeasure n β μ = fun g ↦
      (Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) := by rfl

/-- Pointwise evaluation of `taggedStepNoiseMeasure`. -/
@[simp, grind =]
theorem taggedStepNoiseMeasure_apply {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    (g : Fin n → ℝ × ℕ) :
    taggedStepNoiseMeasure β μ g =
      (Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) := by rfl

/-- `taggedStepNoiseMeasure β μ g` is a probability measure. -/
instance instIsProbabilityMeasureTaggedStepNoiseMeasure {n : ℕ} (β : unitInterval)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : Fin n → ℝ × ℕ) :
    IsProbabilityMeasure (taggedStepNoiseMeasure β μ g) := by
  rw [taggedStepNoiseMeasure_apply]; infer_instance

/-- Raw tagged offspring list before FMM reduction: non-mutants inherit `((g i).1, min (g i).2 t)`
and mutants receive `(off.2, t + 1)`. -/
def taggedFmmRawStepFn {n : ℕ} (t : ℕ) (g : Fin n → ℝ × ℕ) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) : List ((ℝ × ℕ) × Bool) :=
  (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (k i) ↦
    let off := c (globalOffset k i + j.1)
    if off.1 then ((off.2, t + 1), true) else (((g i).1, min (g i).2 t), false)

/-- Definitional unfolding of `taggedFmmRawStepFn`. -/
theorem taggedFmmRawStepFn_def {n : ℕ} (t : ℕ) :
    @taggedFmmRawStepFn n t = fun g k c ↦ (List.finRange n).flatMap fun i ↦
      List.ofFn fun j : Fin (k i) ↦
        let off := c (globalOffset k i + j.1)
        if off.1 then ((off.2, t + 1), true) else (((g i).1, min (g i).2 t), false) := by rfl

/-- Pointwise evaluation of `taggedFmmRawStepFn`. -/
@[simp, grind =]
theorem taggedFmmRawStepFn_apply {n : ℕ} (t : ℕ) (g : Fin n → ℝ × ℕ) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) :
    taggedFmmRawStepFn t g k c = (List.finRange n).flatMap fun i ↦
      List.ofFn fun j : Fin (k i) ↦
        let off := c (globalOffset k i + j.1)
        if off.1 then ((off.2, t + 1), true) else (((g i).1, min (g i).2 t), false) := by rfl

/-- Tagged FMM reduction: keeps all non-mutants and appends only the single fittest mutant with
birth generation `t + 1`. -/
def taggedFmmReduce (t : ℕ) (l : List ((ℝ × ℕ) × Bool)) : TaggedFmmState :=
  (l.filter (fun u ↦ !u.2)).map Prod.fst ++
    match (l.filter (·.2)).map (fun u ↦ u.1.1) with
    | [] => []
    | f0 :: fs => [(fs.foldr max f0, t + 1)]

/-- Definitional unfolding of `taggedFmmReduce`. -/
theorem taggedFmmReduce_def (t : ℕ) :
    taggedFmmReduce t = fun l : List ((ℝ × ℕ) × Bool) ↦
      (l.filter (fun u ↦ !u.2)).map Prod.fst ++
        match (l.filter (·.2)).map (fun u ↦ u.1.1) with
        | [] => []
        | f0 :: fs => [(fs.foldr max f0, t + 1)] := by rfl

/-- Pointwise evaluation of `taggedFmmReduce`. -/
@[simp, grind =]
theorem taggedFmmReduce_apply (t : ℕ) (l : List ((ℝ × ℕ) × Bool)) :
    taggedFmmReduce t l = (l.filter (fun u ↦ !u.2)).map Prod.fst ++
      match (l.filter (·.2)).map (fun u ↦ u.1.1) with
      | [] => []
      | f0 :: fs => [(fs.foldr max f0, t + 1)] := by rfl

/-- Measurability of `taggedFmmReduce t`. -/
@[fun_prop]
theorem measurable_taggedFmmReduce (t : ℕ) : Measurable (taggedFmmReduce t) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  let idxNM (b : Fin n → Bool) := (List.finRange n).filter (fun i ↦ !b i)
  let idxM (b : Fin n → Bool) := (List.finRange n).filter (fun i ↦ b i)
  let piece (b : Fin n → Bool) (g : Fin n → (ℝ × ℕ) × Bool) : TaggedFmmState :=
    (idxNM b).map (fun i ↦ (g i).1) ++ match idxM b with
      | [] => []
      | i0 :: is => [((is.map (fun i ↦ (g i).1.1)).foldr max (g i0).1.1, t + 1)]
  have hpiece_eq : ∀ b g, (fun i ↦ (g i).2) = b →
      taggedFmmReduce t (List.ofFn g) = piece b g := by
    intro b g hgb
    have hnm : ((List.ofFn g).filter (fun u ↦ !u.2)).map Prod.fst =
        (idxNM b).map (fun i ↦ (g i).1) := by
      rw [List.ofFn_eq_map, List.filter_map, List.map_map]; dsimp only [idxNM]; congr 1
      exact List.filter_congr fun i _ ↦ by simp [← hgb]
    have hm : ((List.ofFn g).filter (·.2)).map (fun u ↦ u.1.1) =
        (idxM b).map (fun i ↦ (g i).1.1) := by
      rw [List.ofFn_eq_map, List.filter_map, List.map_map]; dsimp only [idxM]; congr 1
      exact List.filter_congr fun i _ ↦ by simp [← hgb]
    rw [taggedFmmReduce_apply, hnm, hm]; cases hidx : idxM b <;> simp [piece, hidx]
  have hpiece_meas : ∀ b : Fin n → Bool, Measurable (piece b) := fun b ↦ by
    have hmap_nm (g : Fin n → (ℝ × ℕ) × Bool) :
        (idxNM b).map (fun i ↦ (g i).1) =
          List.ofFn fun j : Fin (idxNM b).length ↦ (g (idxNM b)[j]).1 := by
      (conv_lhs => rw [← List.ofFn_getElem (xs := idxNM b), List.map_ofFn]); rfl
    cases hm : idxM b with
    | nil =>
      rw [show piece b = fun g ↦ List.ofFn fun j : Fin (idxNM b).length ↦ (g (idxNM b)[j]).1 from
        funext fun g ↦ by simp only [piece, hm, List.append_nil]; exact hmap_nm g]
      exact TauCeti.measurable_list_ofFn.comp
        (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply (idxNM b)[j]))
    | cons i0 is =>
      let w : (Fin n → (ℝ × ℕ) × Bool) → ℝ :=
        fun g ↦ (is.map (fun i ↦ (g i).1.1)).foldr max (g i0).1.1
      have hw : Measurable w := measurable_foldr_max_tagged is
        (fun i (g : Fin n → (ℝ × ℕ) × Bool) ↦ (g i).1.1)
        (fun i ↦ measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))
        (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i0)))
      rw [show piece b = fun g ↦ List.ofFn
          (Fin.snoc (fun j : Fin (idxNM b).length ↦ (g (idxNM b)[j]).1) (w g, t + 1)) from
        funext fun g ↦ by
          simp only [piece, hm, w]; rw [List.ofFn_succ', List.concat_eq_append, hmap_nm g]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]]
      exact TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun j ↦ Fin.lastCases
        (by simpa only [Fin.snoc_last] using hw.prodMk measurable_const)
        (fun j' ↦ by
          simpa only [Fin.snoc_castSucc] using
            (show Measurable fun g : Fin n → (ℝ × ℕ) × Bool ↦ (g (idxNM b)[j']).1 from
              measurable_fst.comp (measurable_pi_apply (idxNM b)[j']))) j)
  intro S hS
  rw [show (fun g : Fin n → (ℝ × ℕ) × Bool ↦ taggedFmmReduce t (List.ofFn g)) ⁻¹' S =
      ⋃ b : Fin n → Bool, {g | (fun i ↦ (g i).2) = b} ∩ piece b ⁻¹' S by
    ext g; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hg ↦ ⟨_, rfl, by rwa [← hpiece_eq _ g rfl]⟩,
      fun ⟨b, hgb, hb⟩ ↦ by rwa [hpiece_eq b g hgb]⟩]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.inter
    ((measurableSet_singleton b).preimage (measurable_pi_iff.mpr fun i ↦
      measurable_snd.comp (measurable_pi_apply i))) ((hpiece_meas b) hS)

/-- Deterministic one-step offspring assembly for the tagged FMM model. -/
def taggedFmmStepFn {n : ℕ} (t : ℕ) (g : Fin n → ℝ × ℕ) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) : TaggedFmmState :=
  taggedFmmReduce t (taggedFmmRawStepFn t g k c)

/-- Definitional unfolding of `taggedFmmStepFn`. -/
theorem taggedFmmStepFn_def {n : ℕ} (t : ℕ) :
    @taggedFmmStepFn n t = fun g k c ↦ taggedFmmReduce t (taggedFmmRawStepFn t g k c) := by rfl

/-- Pointwise evaluation of `taggedFmmStepFn`. -/
@[simp, grind =]
theorem taggedFmmStepFn_apply {n : ℕ} (t : ℕ) (g : Fin n → ℝ × ℕ) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) :
    taggedFmmStepFn t g k c = taggedFmmReduce t (taggedFmmRawStepFn t g k c) := by rfl

private lemma mem_taggedFmmStepFn {n t : ℕ} {g : Fin n → ℝ × ℕ} {k : Fin n → ℕ}
    {c : ℕ → Bool × ℝ} {u : ℝ × ℕ} (hu : u ∈ taggedFmmStepFn t g k c) :
    (∃ j : Fin n, u = ((g j).1, min (g j).2 t)) ∨ u.2 = t + 1 := by
  rw [taggedFmmStepFn_apply, taggedFmmReduce_apply] at hu
  rcases List.mem_append.mp hu with hnm | hm
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hnm
    have hv' := (List.mem_filter.mp hv).1
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (taggedFmmRawStepFn_apply t _ k c ▸ hv')
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hj
    dsimp only at hv ⊢
    split_ifs at hv ⊢ with hc
    · have hfalse := (List.mem_filter.mp hv).2; simp at hfalse
    · exact Or.inl ⟨j, rfl⟩
  · cases hmut : ((taggedFmmRawStepFn t g k c).filter (·.2)).map (fun u ↦ u.1.1) with
    | nil => rw [hmut] at hm; cases hm
    | cons f0 fs =>
      rw [hmut] at hm; simp only [List.mem_singleton] at hm; subst hm; exact Or.inr rfl

private lemma filter_succ_length_taggedFmmStepFn_le_one {n : ℕ} (t : ℕ) (g : Fin n → ℝ × ℕ)
    (k : Fin n → ℕ) (c : ℕ → Bool × ℝ) :
    ((taggedFmmStepFn t g k c).filter (fun u ↦ decide (u.2 == t + 1))).length ≤ 1 := by
  rw [taggedFmmStepFn_apply, taggedFmmReduce_apply, List.filter_append]
  have hnm_nil : (((taggedFmmRawStepFn t g k c).filter (fun u ↦ !u.2)).map Prod.fst).filter
      (fun u ↦ decide (u.2 == t + 1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hv' := (List.mem_filter.mp hv).1
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (taggedFmmRawStepFn_apply t _ k c ▸ hv')
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hj
    dsimp only at hv ⊢
    split_ifs at hv ⊢ with hc
    · have hfalse := (List.mem_filter.mp hv).2; simp at hfalse
    · have hne : min (g j).2 t ≠ t + 1 := by have := min_le_right (g j).2 t; omega
      simp [hne]
  rw [hnm_nil, List.nil_append]
  cases ((taggedFmmRawStepFn t g k c).filter (·.2)).map (fun u ↦ u.1.1) with
  | nil => simp
  | cons f0 fs => simp

private lemma flatMap_ofFn_tagged_meas {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    {n : ℕ} (k : Fin n → ℕ) (f : ∀ i : Fin n, Fin (k i) → X → α)
    (hf : ∀ i j, Measurable (f i j)) :
    Measurable (fun x : X ↦ (List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ f i j x) := by
  let idxList : List ((i : Fin n) × Fin (k i)) :=
    (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (k i) ↦ ⟨i, j⟩
  rw [show (fun x : X ↦ (List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ f i j x) =
      fun x ↦ List.ofFn fun m : Fin idxList.length ↦ f idxList[m].1 idxList[m].2 x from
    funext fun x ↦ by
      rw [show ((List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ f i j x) =
          idxList.map (fun p : (i : Fin n) × Fin (k i) ↦ f p.1 p.2 x) from by
        simp only [idxList, List.map_flatMap]; congr 1; funext i; rw [List.map_ofFn]; rfl]
      exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp]
  exact TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun _ ↦ hf _ _)

private lemma measurable_taggedFmmRawStepFn (n t : ℕ) :
    Measurable (fun p : (Fin n → ℝ × ℕ) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦
      taggedFmmRawStepFn t p.1 p.2.1 p.2.2) := by
  refine Measurable.comp (g := fun q : ((Fin n → ℝ × ℕ) × (ℕ → Bool × ℝ)) × (Fin n → ℕ) ↦
      taggedFmmRawStepFn t q.1.1 q.2 q.1.2) ?_ ((measurable_fst.prodMk
    (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd))
  refine measurable_from_prod_countable_left fun k ↦ flatMap_ofFn_tagged_meas k
    (fun i j (gc : (Fin n → ℝ × ℕ) × (ℕ → Bool × ℝ)) ↦
      let off := gc.2 (globalOffset k i + j.1)
      if off.1 then ((off.2, t + 1), true) else (((gc.1 i).1, min (gc.1 i).2 t), false))
    fun i j ↦ ?_
  have hbool : Measurable (fun gc : (Fin n → ℝ × ℕ) × (ℕ → Bool × ℝ) ↦
      (gc.2 (globalOffset k i + j.1)).1) :=
    measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
  have hmut : Measurable (fun gc : (Fin n → ℝ × ℕ) × (ℕ → Bool × ℝ) ↦
      ((gc.2 (globalOffset k i + j.1)).2, t + 1)) :=
    (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)).prodMk measurable_const
  have hnm : Measurable (fun gc : (Fin n → ℝ × ℕ) × (ℕ → Bool × ℝ) ↦
      ((gc.1 i).1, min (gc.1 i).2 t)) :=
    (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((Measurable.of_discrete (f := fun m : ℕ ↦ min m t)).comp
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
  have hp : MeasurableSet {gc : (Fin n → ℝ × ℕ) × (ℕ → Bool × ℝ) |
      (gc.2 (globalOffset k i + j.1)).1 = true} :=
    (measurableSet_singleton true).preimage hbool
  exact Measurable.ite hp (hmut.prodMk measurable_const) (hnm.prodMk measurable_const)

private lemma measurable_taggedFmmStepFn_snd {n : ℕ} (t : ℕ) (g : Fin n → ℝ × ℕ) :
    Measurable (fun p : (Fin n → ℕ) × (ℕ → Bool × ℝ) ↦ taggedFmmStepFn t g p.1 p.2) :=
  ((measurable_taggedFmmReduce t).comp
    (measurable_taggedFmmRawStepFn n t)).comp measurable_prodMk_left

/-- Untagging at generation `t + 1` sends `taggedFmmStepFn t g k c` to `fmmStepFn g' k c` for any
untagged parent vector `g'` sharing the first (fitness) coordinate of `g`. -/
theorem fmmUntag_taggedFmmStepFn {n : ℕ} (t : ℕ) (g : Fin n → ℝ × ℕ) (g' : Fin n → ℝ × Bool)
    (hg : ∀ i : Fin n, (g' i).1 = (g i).1) (k : Fin n → ℕ) (c : ℕ → Bool × ℝ) :
    fmmUntag (t + 1) (taggedFmmStepFn t g k c) = fmmStepFn g' k c := by
  have hnm_le : ∀ u ∈ taggedFmmRawStepFn t g k c, (!u.2) = true → u.1.2 ≤ t := by
    intro u hu hnu
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (taggedFmmRawStepFn_apply t g k c ▸ hu)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    dsimp only at hnu ⊢
    split_ifs at hnu ⊢
    · simp at hnu
    · exact min_le_right _ t
  have hproj : (taggedFmmRawStepFn t g k c).map (fun u ↦ (u.1.1, u.2)) = mmmStepFn g' k c := by
    rw [taggedFmmRawStepFn_apply, mmmStepFn_apply, List.map_flatMap]
    congr 1; funext i
    rw [List.map_ofFn]
    congr 1; funext j
    cases hc : (c (globalOffset k i + j.1)).1 <;> simp [hc, hg i, -globalOffset_apply]
  have hfl : ((taggedFmmRawStepFn t g k c).filter (·.2)).map (fun u ↦ u.1.1) =
      ((mmmStepFn g' k c).filter (·.2)).map Prod.fst := by
    rw [← hproj, List.filter_map, List.map_map]; rfl
  rw [taggedFmmStepFn_apply, fmmStepFn_apply, taggedFmmReduce_apply, fmmReduce_apply,
    fmmUntag_apply, List.map_append]
  congr 1
  · rw [← hproj, List.filter_map, List.map_map]
    refine List.map_congr_left fun u hu ↦ ?_
    have hle := hnm_le u (List.mem_filter.mp hu).1 (List.mem_filter.mp hu).2
    have hne : u.1.2 ≠ t + 1 := by omega
    have hbf : (u.2) = false := by simpa using (List.mem_filter.mp hu).2
    simp [hne, hbf]
  · rw [hfl]
    cases ((mmmStepFn g' k c).filter (·.2)).map Prod.fst with
    | nil => rfl
    | cons f0 fs => simp

private noncomputable def taggedStepCountKernel (n : ℕ) : Kernel (Fin n → ℝ × ℕ) (Fin n → ℕ) where
  toFun g := Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)
  measurable' := TauCeti.Probability.measurable_pi_poissonMeasure.comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).real_toNNReal)

private instance instIsMarkovKernelTaggedStepCountKernel (n : ℕ) :
    IsMarkovKernel (taggedStepCountKernel n) :=
  ⟨fun _ ↦ by
    change IsProbabilityMeasure (Measure.pi fun i : Fin n ↦ poissonMeasure _); infer_instance⟩

private noncomputable def taggedStepNoiseKernel (n : ℕ) (β : unitInterval) (μ : Measure ℝ) :
    Kernel (Fin n → ℝ × ℕ) ((Fin n → ℕ) × (ℕ → Bool × ℝ)) :=
  (taggedStepCountKernel n) ×ₖ Kernel.const _ (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)

private instance instIsMarkovKernelTaggedStepNoiseKernel (n : ℕ) (β : unitInterval)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsMarkovKernel (taggedStepNoiseKernel n β μ) :=
  Kernel.IsMarkovKernel.prod _ _

/-- One-step inhomogeneous Markov kernel for the lineage-tagged FMM chain at generation `t`. -/
def taggedFmmKernel (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℕ) :
    Kernel TaggedFmmState TaggedFmmState where
  toFun s := (taggedStepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
    (fun p ↦ taggedFmmStepFn t (fun i : Fin s.length ↦ s[i]) p.1 p.2)
  measurable' := by
    let tk (n : ℕ) : Kernel (Fin n → ℝ × ℕ) TaggedFmmState :=
      (Kernel.id ×ₖ taggedStepNoiseKernel n β μ).map
        (fun p : (Fin n → ℝ × ℕ) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦
          taggedFmmStepFn t p.1 p.2.1 p.2.2)
    have hmeas_step (n : ℕ) : Measurable
        (fun p : (Fin n → ℝ × ℕ) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦
          taggedFmmStepFn t p.1 p.2.1 p.2.2) :=
      (measurable_taggedFmmReduce t).comp (measurable_taggedFmmRawStepFn n t)
    refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
    rw [show (fun g : Fin n → ℝ × ℕ ↦ (taggedStepNoiseMeasure β μ
        (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i])).map
          (fun p ↦ taggedFmmStepFn t
            (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i]) p.1 p.2)) =
        tk n from funext fun g ↦ by
      have hcast : ∀ {m : ℕ} (h : m = n) (g' : Fin n → ℝ × ℕ),
          tk m (fun i : Fin m ↦ g' (Fin.cast h i)) = tk n g' := fun h _ ↦ by subst h; rfl
      rw [show (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i]) =
          fun i ↦ g (Fin.cast List.length_ofFn i) from
        funext fun i ↦ by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl,
        ← hcast List.length_ofFn g, Kernel.map_apply _ (hmeas_step _),
        Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, taggedStepNoiseKernel,
        Kernel.prod_apply, taggedStepNoiseMeasure_apply,
        Measure.map_map (hmeas_step _) measurable_prodMk_left]; rfl]
    exact (tk n).measurable

/-- Definitional unfolding of `taggedFmmKernel`. -/
theorem taggedFmmKernel_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℕ) :
    ⇑(taggedFmmKernel β μ t) = fun s ↦
      (taggedStepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
        (fun p ↦ taggedFmmStepFn t (fun i : Fin s.length ↦ s[i]) p.1 p.2) := by rfl

/-- Pointwise evaluation of `taggedFmmKernel`. -/
@[simp, grind =]
theorem taggedFmmKernel_apply (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℕ) (s : TaggedFmmState) :
    taggedFmmKernel β μ t s =
      (taggedStepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
        (fun p ↦ taggedFmmStepFn t (fun i : Fin s.length ↦ s[i]) p.1 p.2) := by rfl

/-- `taggedFmmKernel β μ t` is a Markov kernel. -/
instance instIsMarkovKernelTaggedFmmKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℕ) : IsMarkovKernel (taggedFmmKernel β μ t) :=
  ⟨fun s ↦ by rw [taggedFmmKernel_apply]; exact instIsProbabilityMeasureMap⟩

/-- One-step projection: untagging `taggedFmmKernel β μ t s` at time `t + 1` equals
`fmmStepKernel β μ (fmmUntag t s)` unconditionally for all `s` and `t`. -/
theorem taggedFmmStepKernel_map_fmmUntag (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℕ) (s : TaggedFmmState) :
    (taggedFmmKernel β μ t s).map (fmmUntag (t + 1)) = fmmStepKernel β μ (fmmUntag t s) := by
  let g : Fin s.length → ℝ × ℕ := fun i ↦ s[i]
  let g' : Fin (fmmUntag t s).length → ℝ × Bool := fun i ↦ (fmmUntag t s)[i]
  let hlen : (fmmUntag t s).length = s.length := by simp [fmmUntag_apply]
  let g'' : Fin s.length → ℝ × Bool := fun i ↦ g' (Fin.cast hlen.symm i)
  have hg_fst : ∀ i : Fin s.length, (g'' i).1 = (g i).1 := fun i ↦ by
    simp [g'', g', g, fmmUntag_apply]
  have hcast_eq : ∀ {m : ℕ} (hm : m = s.length) (f : Fin m → ℝ × Bool),
      (∀ i, f i = g'' (Fin.cast hm i)) →
      (stepNoiseMeasure β μ f).map (fun p ↦ fmmStepFn f p.1 p.2) =
      (stepNoiseMeasure β μ g'').map (fun p ↦ fmmStepFn g'' p.1 p.2) := by
    intro m hm f hf; subst hm; obtain rfl : f = g'' := funext hf; rfl
  have hnoise : taggedStepNoiseMeasure β μ g = stepNoiseMeasure β μ g'' := by
    rw [taggedStepNoiseMeasure_apply, stepNoiseMeasure_apply]
    congr 1; congr 1; funext i; rw [hg_fst i]
  have hmeas_t : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedFmmStepFn t g p.1 p.2) :=
    ((measurable_taggedFmmReduce t).comp
      (measurable_taggedFmmRawStepFn s.length t)).comp measurable_prodMk_left
  rw [taggedFmmKernel_apply, Measure.map_map (measurable_fmmUntag (t + 1)) hmeas_t,
    show fmmUntag (t + 1) ∘ (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
        taggedFmmStepFn t g p.1 p.2) =
      fun p ↦ fmmStepFn g'' p.1 p.2 from funext fun ⟨k, c⟩ ↦
        fmmUntag_taggedFmmStepFn t g g'' hg_fst k c,
    hnoise, fmmStepKernel_apply]
  exact (hcast_eq hlen g' fun i ↦ by simp [g'']).symm

/-- Canonical path law of the lineage-tagged FMM Markov chain starting from `[(f, 0)]`. -/
def taggedFmmLaw (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    Measure (ℕ → TaggedFmmState) :=
  inhomMarkovChainLaw (Measure.dirac [(f, 0)]) (taggedFmmKernel β μ)

/-- Definitional unfolding of `taggedFmmLaw`. -/
theorem taggedFmmLaw_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    taggedFmmLaw β μ f =
      inhomMarkovChainLaw (Measure.dirac [(f, 0)]) (taggedFmmKernel β μ) := by rfl

/-- Pointwise evaluation of `taggedFmmLaw`. -/
@[simp, grind =]
theorem taggedFmmLaw_apply (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    taggedFmmLaw β μ f =
      inhomMarkovChainLaw (Measure.dirac [(f, 0)]) (taggedFmmKernel β μ) := by rfl

/-- `taggedFmmLaw β μ f` is a probability measure. -/
instance instIsProbabilityMeasureTaggedFmmLaw (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) : IsProbabilityMeasure (taggedFmmLaw β μ f) := by
  rw [taggedFmmLaw_apply]; infer_instance

/-- Pushing `taggedFmmLaw β μ f` forward along `fun ω t ↦ fmmUntag t (ω t)` yields `fmmLaw β μ f`.
-/
theorem taggedFmmLaw_map_fmmUntag (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) :
    (taggedFmmLaw β μ f).map (fun ω t ↦ fmmUntag t (ω t)) = fmmLaw β μ f := by
  let π : (ℕ → TaggedFmmState) → (ℕ → PopState) := fun ω t ↦ fmmUntag t (ω t)
  have hπ : Measurable π := measurable_pi_iff.mpr fun t ↦
    (measurable_fmmUntag t).comp (measurable_pi_apply t)
  rw [fmmLaw_apply, taggedFmmLaw_apply]
  refine Measure.eq_markovChainLaw (Measure.dirac [(f, false)]) (fmmStepKernel β μ) ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ,
      show (fun x : ℕ → PopState ↦ x 0) ∘ π = fmmUntag 0 ∘ fun ω ↦ ω 0 from rfl,
      ← Measure.map_map (measurable_fmmUntag 0) (measurable_pi_apply 0),
      inhomMarkovChainLaw_map_eval_zero, Measure.map_dirac' (measurable_fmmUntag 0)]
    simp [fmmUntag_apply]
  · let liftP : (Π _ : Finset.Iic n, TaggedFmmState) → (Fin (n + 1) → PopState) :=
      fun w i ↦ fmmUntag i.1 (w ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩)
    have hlift : Measurable liftP := measurable_pi_iff.mpr fun i ↦
      (measurable_fmmUntag i.1).comp (measurable_pi_apply _)
    have hK_map : ((inhomMarkovStep (taggedFmmKernel β μ) n).map (fmmUntag (n + 1))) =
        ((fmmStepKernel β μ).comap (fun w : Fin (n + 1) → PopState ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap liftP hlift := by
      ext w : 1
      rw [Kernel.map_apply _ (measurable_fmmUntag (n + 1)), Kernel.comap_apply,
        inhomMarkovStep_apply, taggedFmmStepKernel_map_fmmUntag, Kernel.comap_apply]
      rfl
    have hcomp1 : (fun x : ℕ → PopState ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) ∘ π =
        Prod.map liftP (fmmUntag (n + 1)) ∘
          (fun ω : ℕ → TaggedFmmState ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := by
      funext ω; ext <;> rfl
    have hcomp2 : liftP ∘ Preorder.frestrictLe n = (fun x (i : Fin (n + 1)) ↦ x i.1) ∘ π := by
      funext ω i; rfl
    rw [Measure.map_map (by fun_prop) hπ, hcomp1,
      ← Measure.map_map (hlift.prodMap (measurable_fmmUntag (n + 1)))
        ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))),
      inhomMarkovChainLaw_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite,
      show Prod.map liftP (fmmUntag (n + 1)) = Prod.map liftP id ∘ Prod.map id (fmmUntag (n + 1))
        from rfl,
      ← Measure.map_map (hlift.prodMap measurable_id)
        (measurable_id.prodMap (measurable_fmmUntag (n + 1))),
      ← Measure.compProd_map (measurable_fmmUntag (n + 1)), hK_map,
      Measure.map_prodMap_compProd_comap _ _ hlift,
      Measure.map_map hlift (Preorder.measurable_frestrictLe n), hcomp2,
      ← Measure.map_map (by fun_prop) hπ]

/-- One-step mutant tail law for `taggedFmmKernel β μ t s`: for `x ≥ 0`,
`P(x < genMaxMutant (t + 1) s') = 1 - exp (-β * (∑ u ∈ s, max u.1 0) * μ (x, ∞))`. -/
theorem taggedFmmKernel_real_lt_genMaxMutant (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : TaggedFmmState) (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (taggedFmmKernel β μ t s).real {s' | x < genMaxMutant (t + 1) s'} =
      1 - Real.exp (-((β : ℝ) * (s.map (fun u ↦ max u.1 0)).sum * μ.real (Set.Ioi x))) := by
  have hm : MeasurableSet {u : PopState | x < maxMutant u} :=
    measurable_maxMutant measurableSet_Ioi
  have hpre : fmmUntag (t + 1) ⁻¹' {u : PopState | x < maxMutant u} =
      {s' : TaggedFmmState | x < genMaxMutant (t + 1) s'} := by
    ext s'
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      maxMutant_fmmUntag_succ_eq_genMaxMutant]
  rw [← hpre, ← map_measureReal_apply (measurable_fmmUntag (t + 1)) hm,
    taggedFmmStepKernel_map_fmmUntag, fmmStepKernel_real_lt_maxMutant β μ (fmmUntag t s) hx,
    totalFitness_fmmUntag]

end TaggedKernel

/-! ### 3. Lineage Galton–Watson Conditional Law and Path Invariants -/

section LineageGW

private def taggedOffspringIndex {n : ℕ} (k : Fin n → ℕ) (p : Fin n × ℕ) : ℕ :=
  if p.2 < k p.1 then globalOffset k p.1 + p.2
  else (∑ i : Fin n, k i) + (p.1.1 + n * (p.2 - k p.1))

private lemma taggedGlobalOffset_add_eq_sum {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    globalOffset k i + k i = ∑ i' : Fin n, if i' ≤ i then k i' else 0 := by
  rw [globalOffset_apply, show k i = ∑ i' : Fin n, if i' = i then k i' else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rcases lt_trichotomy i' i with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [h.ne.symm, h.not_gt, h.not_ge]

private lemma taggedGlobalOffset_add_le_of_lt {n : ℕ} (k : Fin n → ℕ) {i₁ i₂ : Fin n}
    (h : i₁ < i₂) : globalOffset k i₁ + k i₁ ≤ globalOffset k i₂ := by
  rw [taggedGlobalOffset_add_eq_sum, globalOffset_apply]
  exact Finset.sum_le_sum fun i' _ ↦ by
    split_ifs with h1 h2 <;>
      [exact le_rfl; exact absurd (h1.trans_lt h) h2; exact Nat.zero_le _; exact le_rfl]

private lemma taggedGlobalOffset_add_lt_sum {n : ℕ} (k : Fin n → ℕ) {i : Fin n} {j : ℕ}
    (hj : j < k i) : globalOffset k i + j < ∑ i' : Fin n, k i' := by
  have hle : globalOffset k i + k i ≤ ∑ i' : Fin n, k i' := by
    rw [taggedGlobalOffset_add_eq_sum]
    exact Finset.sum_le_sum fun i' _ ↦ by split_ifs <;> simp
  omega

private lemma taggedOffspringIndex_injective {n : ℕ} (k : Fin n → ℕ) :
    Function.Injective (taggedOffspringIndex k) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq; dsimp only [taggedOffspringIndex] at heq
  by_cases h1 : j₁ < k i₁ <;> by_cases h2 : j₂ < k i₂ <;> simp only [h1, h2, ↓reduceIte] at heq
  · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := taggedGlobalOffset_add_le_of_lt k hlt; omega
    · simp [show j₁ = j₂ by omega]
    · have := taggedGlobalOffset_add_le_of_lt k hgt; omega
  · have := taggedGlobalOffset_add_lt_sum k h1; omega
  · have := taggedGlobalOffset_add_lt_sum k h2; omega
  · have hrem : i₁.1 + n * (j₁ - k i₁) = i₂.1 + n * (j₂ - k i₂) := by omega
    obtain rfl : i₁ = i₂ := Fin.ext <| by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2]
        using congrArg (· % n) hrem
    have hn : 0 < n := Fin.pos i₁
    have hq : j₁ - k i₁ = j₂ - k i₁ := by have := congrArg (· / n) hrem; nlinarith
    simp [show j₁ = j₂ by omega]

private def taggedSplitOffspring (n : ℕ) :
    ((Fin n → ℕ) × (ℕ → Bool × ℝ)) → (Fin n → ℕ × (ℕ → Bool × ℝ)) :=
  fun p i ↦ (p.1 i, fun j ↦ p.2 (taggedOffspringIndex p.1 (i, j)))

private lemma measurable_taggedSplitOffspring (n : ℕ) : Measurable (taggedSplitOffspring n) :=
  measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun j ↦
      measurable_from_prod_countable_right fun k ↦
        measurable_pi_apply (taggedOffspringIndex k (i, j)))

private lemma taggedStepNoiseMeasure_map_split {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (g : Fin n → ℝ × ℕ) :
    (taggedStepNoiseMeasure β μ g).map (taggedSplitOffspring n) =
      Measure.pi fun i : Fin n ↦ (poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) := by
  let Q : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [taggedStepNoiseMeasure_apply, Measure.map_apply (measurable_taggedSplitOffspring n)
    (MeasurableSet.univ_pi hS), Measure.prod_apply
    ((MeasurableSet.univ_pi hS).preimage (measurable_taggedSplitOffspring n))]
  have hinner : ∀ k : Fin n → ℕ,
      Q (Prod.mk k ⁻¹' (taggedSplitOffspring n ⁻¹' Set.univ.pi S)) =
        ∏ i, Q (Prod.mk (k i) ⁻¹' S i) := fun k ↦ by
    let ψ : (ℕ → Bool × ℝ) → (Fin n → ℕ → Bool × ℝ) :=
      fun c i j ↦ c (taggedOffspringIndex k (i, j))
    let cur : ((Fin n × ℕ) → Bool × ℝ) → (Fin n → ℕ → Bool × ℝ) := fun f i j ↦ f (i, j)
    have hψ : Measurable ψ :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcur : Measurable cur :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
    have hψ_law : Q.map ψ = Measure.pi (fun _ : Fin n ↦ Q) := by
      have hmap_cur : (Measure.infinitePi fun _ : Fin n ↦ Q).map
          (fun c (p : Fin n × ℕ) ↦ c p.1 p.2) =
          Measure.infinitePi (fun _ : Fin n × ℕ ↦ mutStepLaw β μ) := by
        rw [(iIndepFun_uncurry_infinitePi' (X := fun (_ : Fin n) (_ : ℕ) (x : Bool × ℝ) ↦ x)
            (fun _ _ ↦ mutStepLaw β μ) (fun _ _ ↦ measurable_id)).map_fun_eq_infinitePi_map
            fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)]
        exact congrArg Measure.infinitePi (funext fun p ↦ by
          rw [show (fun c : Fin n → ℕ → Bool × ℝ ↦ c p.1 p.2) =
              (fun f : ℕ → Bool × ℝ ↦ f p.2) ∘ (fun c ↦ c p.1) from rfl,
            ← Measure.map_map (measurable_pi_apply p.2) (measurable_pi_apply p.1),
            Measure.infinitePi_map_eval, Measure.infinitePi_map_eval])
      rw [show ψ = cur ∘ (fun c p ↦ c (taggedOffspringIndex k p)) from rfl,
        ← Measure.map_map hcur (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _),
        Measure.map_infinitePi_infinitePi_of_inj (taggedOffspringIndex_injective k), ← hmap_cur,
        Measure.map_map hcur (measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))]
      change (Measure.infinitePi fun _ : Fin n ↦ Q).map id = _
      rw [Measure.map_id, Measure.infinitePi_eq_pi]
    rw [show Prod.mk k ⁻¹' (taggedSplitOffspring n ⁻¹' Set.univ.pi S) =
        ψ ⁻¹' (Set.univ.pi fun i ↦ Prod.mk (k i) ⁻¹' S i) by
      ext c; simp [taggedSplitOffspring, ψ],
      ← Measure.map_apply hψ
        (MeasurableSet.univ_pi fun i ↦ (hS i).preimage measurable_prodMk_left),
      hψ_law, Measure.pi_pi]
  rw [lintegral_congr hinner, TauCeti.lintegral_fintype_prod_eq_prod
    (fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1))
    (f := fun i k_i ↦ Q (Prod.mk k_i ⁻¹' S i)) (fun _ ↦ Measurable.of_discrete)]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hS i)).symm

/-- Structural invariant for tracking the generation-`i` lineage at time `i + k`: every
individual has birth generation at most `i + k`, and every individual born at generation `i` has
fitness `W`. -/
def taggedLineageInv (i : ℕ) (W : ℝ) (k : ℕ) : Set TaggedFmmState :=
  {s' | ∀ u ∈ s', u.2 ≤ i + k ∧ (u.2 = i → u.1 = W)}

/-- Definitional unfolding of `taggedLineageInv`. -/
theorem taggedLineageInv_def (i : ℕ) (W : ℝ) (k : ℕ) :
    taggedLineageInv i W k = {s' | ∀ u ∈ s', u.2 ≤ i + k ∧ (u.2 = i → u.1 = W)} := by rfl

/-- Membership characterization for `taggedLineageInv`. -/
@[simp, grind =]
theorem mem_taggedLineageInv_iff (i : ℕ) (W : ℝ) (k : ℕ) (s' : TaggedFmmState) :
    s' ∈ taggedLineageInv i W k ↔ ∀ u ∈ s', u.2 ≤ i + k ∧ (u.2 = i → u.1 = W) := by rfl

/-- `taggedLineageInv i W k` is measurable. -/
theorem measurableSet_taggedLineageInv (i : ℕ) (W : ℝ) (k : ℕ) :
    MeasurableSet (taggedLineageInv i W k) := by
  refine measurableSet_forall_mem_list
    (S := {u : ℝ × ℕ | u.2 ≤ i + k ∧ (u.2 = i → u.1 = W)}) ?_
  have h1 : MeasurableSet {u : ℝ × ℕ | u.2 ≤ i + k} :=
    measurable_snd measurableSet_Iic
  have h2 : MeasurableSet {u : ℝ × ℕ | u.2 = i → u.1 = W} := by
    rw [show {u : ℝ × ℕ | u.2 = i → u.1 = W} =
        {u : ℝ × ℕ | u.2 = i}ᶜ ∪ ({W} ×ˢ {i}) by
      ext ⟨x, g⟩; simp [imp_iff_not_or, eq_comm]; tauto]
    exact (measurable_snd (measurableSet_singleton i)).compl.union
      ((measurableSet_singleton W).prod (measurableSet_singleton i))
  exact h1.inter h2

private lemma taggedFmmStepFn_mem_taggedLineageInv {i k : ℕ} {W : ℝ} {s' : TaggedFmmState}
    (hs' : s' ∈ taggedLineageInv i W k) (m : Fin s'.length → ℕ) (c : ℕ → Bool × ℝ) :
    taggedFmmStepFn (i + k) (fun j ↦ s'[j]) m c ∈ taggedLineageInv i W (k + 1) := by
  intro u hu
  rcases mem_taggedFmmStepFn hu with ⟨j, rfl⟩ | hu2
  · have hj := hs' s'[j] (List.getElem_mem j.2)
    have hmin : min s'[j].2 (i + k) = s'[j].2 := min_eq_left hj.1
    dsimp only
    rw [hmin]
    exact ⟨hj.1.trans (Nat.le_succ _), fun heq ↦ hj.2 heq⟩
  · exact ⟨by omega, fun h ↦ absurd (hu2.symm.trans h) (by omega)⟩

private lemma taggedFmmKernel_taggedLineageInv_compl_eq_zero (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i k : ℕ} {W : ℝ} {s' : TaggedFmmState}
    (hs' : s' ∈ taggedLineageInv i W k) :
    (taggedFmmKernel β μ (i + k) s') (taggedLineageInv i W (k + 1))ᶜ = 0 := by
  rw [taggedFmmKernel_apply,
    Measure.map_apply (measurable_taggedFmmStepFn_snd (i + k) (fun j ↦ s'[j]))
      (measurableSet_taggedLineageInv i W (k + 1)).compl]
  have hpre : (fun p : (Fin s'.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedFmmStepFn (i + k) (fun j ↦ s'[j]) p.1 p.2) ⁻¹'
      (taggedLineageInv i W (k + 1))ᶜ = ∅ := by
    ext ⟨m, c⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact taggedFmmStepFn_mem_taggedLineageInv hs' m c
  rw [hpre, measure_empty]

private lemma lineageCount_taggedFmmStepFn_of_inv {i k : ℕ} {W : ℝ} {s' : TaggedFmmState}
    (hs' : s' ∈ taggedLineageInv i W k) (m : Fin s'.length → ℕ) (c : ℕ → Bool × ℝ) :
    lineageCount i (taggedFmmStepFn (i + k) (fun j ↦ s'[j]) m c) =
      ∑ j : Fin s'.length, if s'[j].2 = i then
        ((Finset.range (m j)).filter fun l ↦ (c (taggedOffspringIndex m (j, l))).1 = false).card
      else 0 := by
  have hmut_len : ∀ l : List ((ℝ × ℕ) × Bool),
      ((taggedFmmReduce (i + k) l).filter (fun u ↦ decide (u.2 == i))).length =
      (((l.filter (fun u ↦ !u.2)).map Prod.fst).filter (fun u ↦ decide (u.2 == i))).length := by
    intro l
    rw [taggedFmmReduce_apply, List.filter_append, List.length_append]
    cases (l.filter (·.2)).map (fun u ↦ u.1.1) with
    | nil => simp
    | cons f0 fs =>
      have hne : i + k + 1 ≠ i := by omega
      simp [hne]
  rw [lineageCount_apply, taggedFmmStepFn_apply, hmut_len, List.filter_map, List.length_map,
    List.filter_filter, taggedFmmRawStepFn_apply, List.filter_flatMap, List.length_flatMap,
    ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  have hle : s'[j].2 ≤ i + k := (hs' s'[j] (List.getElem_mem j.2)).1
  have hmin : min s'[j].2 (i + k) = s'[j].2 := min_eq_left hle
  by_cases hji : s'[j].2 = i
  · simp only [hji, ↓reduceIte]
    have hfilt : ∀ p : Fin (m j) → Bool,
        (∀ l, p l = decide ((c (globalOffset m j + l.1)).1 = false)) →
        ((List.finRange (m j)).filter p).length =
          ((Finset.range (m j)).filter fun l ↦
            (c (taggedOffspringIndex m (j, l))).1 = false).card := by
      intro p hp
      rw [List.filter_congr fun l _ ↦ hp l,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange (m j)).filter _)]
      refine Finset.card_bij (fun l _ ↦ l.1) (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun l hl ↦ ?_)
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hl
        simp only [Finset.mem_filter, Finset.mem_range, taggedOffspringIndex, l.2, ↓reduceIte,
          hl, and_self]
      · rcases Finset.mem_filter.mp hl with ⟨hl1, hl2⟩
        rw [Finset.mem_range] at hl1
        refine ⟨⟨l, hl1⟩, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        simpa [taggedOffspringIndex, hl1] using hl2
    refine hfilt _ fun l ↦ ?_
    dsimp only [Function.comp_def]
    cases (c (globalOffset m j + l.1)).1
    · simp
    · simp
  · simp only [hji, ↓reduceIte]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro l _
    dsimp only [Function.comp_def]
    cases (c (globalOffset m j + l.1)).1
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Bool.not_false, Bool.and_true,
        decide_eq_true_eq]
      exact fun heq ↦ hji (hmin ▸ heq)
    · simp

/-- On any state `s' ∈ taggedLineageInv i W k` (with `0 ≤ W`), one step of `taggedFmmKernel` at
time `i + k` pushes `lineageCount i` forward to `gwStepKernel (poissonMeasure r)` applied to
`lineageCount i s'`, where `r = Real.toNNReal ((1 - (β : ℝ)) * W)`. -/
theorem taggedFmmKernel_map_lineageCount_eq_gwStepKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i k : ℕ} {W : ℝ} (hW : 0 ≤ W) {s' : TaggedFmmState}
    (hs' : s' ∈ taggedLineageInv i W k) :
    (taggedFmmKernel β μ (i + k) s').map (lineageCount i) =
      gwStepKernel (poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * W))) (lineageCount i s') := by
  let r : ℝ≥0 := Real.toNNReal ((1 - (β : ℝ)) * W)
  let cntF (z : ℕ × (ℕ → Bool × ℝ)) : ℕ :=
    ((Finset.range z.1).filter fun l ↦ (z.2 l).1 = false).card
  have hm_cntF : Measurable cntF := measurable_from_prod_countable_right fun n ↦ by
    simp_rw [cntF, Finset.card_filter]
    exact Finset.measurable_sum (Finset.range n) fun l _ ↦
      Measurable.ite ((measurableSet_singleton false).preimage
        (measurable_fst.comp (measurable_pi_apply l))) measurable_const measurable_const
  let g_i (j : Fin s'.length) (z : ℕ × (ℕ → Bool × ℝ)) : ℕ :=
    if s'[j].2 = i then cntF z else 0
  have hm_gi (j : Fin s'.length) : Measurable (g_i j) := by
    by_cases hj : s'[j].2 = i
    · rw [show g_i j = cntF from funext fun z ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      exact hm_cntF
    · rw [show g_i j = fun _ ↦ 0 from funext fun z ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact measurable_const
  have hcomp : (lineageCount i) ∘ (fun p : (Fin s'.length → ℕ) × (ℕ → Bool × ℝ) ↦
        taggedFmmStepFn (i + k) (fun j ↦ s'[j]) p.1 p.2) =
      (fun v : Fin s'.length → ℕ ↦ ∑ j : Fin s'.length, v j) ∘
        (fun z : Fin s'.length → ℕ × (ℕ → Bool × ℝ) ↦ fun j ↦ g_i j (z j)) ∘
        taggedSplitOffspring s'.length := by
    funext ⟨m, c⟩
    exact lineageCount_taggedFmmStepFn_of_inv hs' m c
  have hm_step : Measurable (fun p : (Fin s'.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedFmmStepFn (i + k) (fun j ↦ s'[j]) p.1 p.2) :=
    ((measurable_taggedFmmReduce (i + k)).comp
      (measurable_taggedFmmRawStepFn s'.length (i + k))).comp measurable_prodMk_left
  have hm_vec : Measurable (fun (z : Fin s'.length → ℕ × (ℕ → Bool × ℝ)) (j : Fin s'.length) ↦
      g_i j (z j)) :=
    measurable_pi_iff.mpr fun j ↦ (hm_gi j).comp (measurable_pi_apply j)
  have hthin : ∀ j : Fin s'.length,
      ((poissonMeasure (Real.toNNReal s'[j].1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)).map (g_i j) =
      poissonMeasure (if s'[j].2 = i then r else 0) := fun j ↦ by
    by_cases hj : s'[j].2 = i
    · simp only [g_i, hj, ↓reduceIte]
      have hfit : s'[j].1 = W := (hs' s'[j] (List.getElem_mem j.2)).2 hj
      rw [hfit]
      let πB : (ℕ → Bool × ℝ) → (ℕ → Bool) := fun c l ↦ (c l).1
      have hπB : Measurable πB := measurable_pi_iff.mpr fun l ↦
        measurable_fst.comp (measurable_pi_apply l)
      have hmap_inf : (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ).map πB =
          Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false β := by
        rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ mutStepLaw β μ)
          (f := fun _ (x : Bool × ℝ) ↦ x.1) (fun _ ↦ measurable_fst)]
        exact congrArg Measure.infinitePi (funext fun _ ↦ by
          rw [mutStepLaw_def]; exact Measure.fst_prod)
      let cntB (z : ℕ × (ℕ → Bool)) : ℕ := ((Finset.range z.1).filter fun l ↦ z.2 l = false).card
      have hm_cntB : Measurable cntB := measurable_from_prod_countable_right fun n ↦ by
        simp_rw [cntB, Finset.card_filter]
        exact Finset.measurable_sum (Finset.range n) fun l _ ↦
          Measurable.ite ((measurableSet_singleton false).preimage (measurable_pi_apply l))
            measurable_const measurable_const
      have hm_cntB2 : Measurable (fun z : ℕ × (ℕ → Bool) ↦
          (((Finset.range z.1).filter fun l ↦ z.2 l = false).card,
           ((Finset.range z.1).filter fun l ↦ z.2 l = true).card)) :=
        hm_cntB.prodMk (measurable_from_prod_countable_right fun n ↦ by
          simp_rw [Finset.card_filter]
          exact Finset.measurable_sum (Finset.range n) fun l _ ↦
            Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply l))
              measurable_const measurable_const)
      rw [show cntF = cntB ∘ Prod.map id πB from rfl,
        ← Measure.map_map hm_cntB (measurable_id.prodMap hπB),
        ← Measure.map_prod_map _ _ measurable_id hπB, Measure.map_id, hmap_inf,
        show cntB = Prod.fst ∘ (fun z : ℕ × (ℕ → Bool) ↦
          (((Finset.range z.1).filter fun l ↦ z.2 l = false).card,
           ((Finset.range z.1).filter fun l ↦ z.2 l = true).card)) from rfl,
        ← Measure.map_map measurable_fst hm_cntB2,
        bernoulliThinning_poissonMeasure,
        show (Measure.prod _ _).map Prod.fst = _ from Measure.fst_prod]
      congr 1; apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_sub (by exact_mod_cast β.2.2), NNReal.coe_one,
        unitInterval.coe_toNNReal, Real.coe_toNNReal W hW,
        Real.coe_toNNReal ((1 - (β : ℝ)) * W) (mul_nonneg (sub_nonneg.mpr β.2.2) hW)]
    · simp only [g_i, hj, ↓reduceIte]
      rw [Measure.map_const, measure_univ, one_smul, TauCeti.Probability.poissonMeasure_zero]
  have hsum_rate : (∑ j : Fin s'.length, if s'[j].2 = i then r else 0) =
      (lineageCount i s' : ℝ≥0) * r := by
    have hcount : (Finset.univ.filter fun j : Fin s'.length ↦ s'[j].2 = i).card =
        lineageCount i s' := by
      rw [lineageCount_apply]
      conv_rhs => arg 1; arg 2; rw [← List.ofFn_getElem (xs := s'), List.ofFn_eq_map]
      rw [List.filter_map, List.length_map]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange s'.length).filter _),
        List.toFinset_filter]
      congr 1; ext j; simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount]
  rw [taggedFmmKernel_apply, Measure.map_map (measurable_lineageCount i) hm_step, hcomp,
    ← Measure.map_map Measurable.of_discrete
      (hm_vec.comp (measurable_taggedSplitOffspring s'.length)),
    ← Measure.map_map hm_vec (measurable_taggedSplitOffspring s'.length),
    taggedStepNoiseMeasure_map_split,
    (Measure.pi_map_pi fun j ↦ (hm_gi j).aemeasurable).trans (congrArg Measure.pi (funext hthin)),
    TauCeti.Probability.map_sum_pi_poissonMeasure, hsum_rate,
    ← convolutionPower_poissonMeasure, gwStepKernel_apply]

/-- Lineage Galton–Watson conditional law: starting from a state `s` where every individual has
birth generation `≤ i` and `s.filter (·.2 == i) = [(W, i)]` (`0 ≤ W`), the lineage count
process `k ↦ lineageCount i (ω (i + k))` has the law of a Galton–Watson chain with offspring
distribution `poissonMeasure (Real.toNNReal ((1 - β) * W))` starting from `1`. -/
theorem inhomMarkovChainLaw_taggedFmmKernel_map_lineageCount (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i : ℕ} {W : ℝ} (hW : 0 ≤ W) {s : TaggedFmmState}
    (hs_le : ∀ u ∈ s, u.2 ≤ i)
    (hs_filt : s.filter (fun u ↦ decide (u.2 == i)) = [(W, i)]) :
    (inhomMarkovChainLaw (Measure.dirac s) (fun k ↦ taggedFmmKernel β μ (i + k))).map
        (fun ω k ↦ lineageCount i (ω k)) =
      markovChainLaw (Measure.dirac 1)
        (gwStepKernel (poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * W)))) := by
  let Q := inhomMarkovChainLaw (Measure.dirac s) (fun k ↦ taggedFmmKernel β μ (i + k))
  let κ_gw := gwStepKernel (poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * W)))
  let π : (ℕ → TaggedFmmState) → (ℕ → ℕ) := fun ω k ↦ lineageCount i (ω k)
  have hπ : Measurable π := measurable_pi_iff.mpr fun k ↦
    (measurable_lineageCount i).comp (measurable_pi_apply k)
  have hs_inv : s ∈ taggedLineageInv i W 0 := by
    intro u hu
    refine ⟨by simpa using hs_le u hu, fun hui ↦ ?_⟩
    have hum : u ∈ [(W, i)] := hs_filt ▸ List.mem_filter.mpr ⟨hu, by simp [hui]⟩
    rw [List.mem_singleton] at hum
    exact congrArg Prod.fst hum
  have hQ_inv : ∀ k : ℕ, ∀ᵐ ω ∂Q, ω k ∈ taggedLineageInv i W k := fun k ↦ by
    have hnull : Q {ω | ω k ∈ (taggedLineageInv i W k)ᶜ} = 0 := by
      induction k with
      | zero =>
        rw [show {ω : ℕ → TaggedFmmState | ω 0 ∈ (taggedLineageInv i W 0)ᶜ} =
            (fun ω ↦ ω 0) ⁻¹' (taggedLineageInv i W 0)ᶜ from rfl,
          ← Measure.map_apply (measurable_pi_apply 0)
            (measurableSet_taggedLineageInv i W 0).compl,
          inhomMarkovChainLaw_map_eval_zero,
          Measure.dirac_apply' _ (measurableSet_taggedLineageInv i W 0).compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs_inv)]
      | succ k _ =>
        have hae : ∀ᵐ s' ∂(Q.map (fun ω ↦ ω k)), s' ∈ taggedLineageInv i W k := ae_iff.mpr (by
          rwa [show {a : TaggedFmmState | a ∉ taggedLineageInv i W k} =
              (taggedLineageInv i W k)ᶜ from rfl,
            Measure.map_apply (measurable_pi_apply k)
              (measurableSet_taggedLineageInv i W k).compl])
        rw [show {ω : ℕ → TaggedFmmState | ω (k + 1) ∈ (taggedLineageInv i W (k + 1))ᶜ} =
            (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' (Set.univ ×ˢ (taggedLineageInv i W (k + 1))ᶜ) by
          ext; simp,
          ← Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
            (MeasurableSet.univ.prod (measurableSet_taggedLineageInv i W (k + 1)).compl),
          inhomMarkovChainLaw_map_pair_succ,
          Measure.compProd_apply
            (MeasurableSet.univ.prod (measurableSet_taggedLineageInv i W (k + 1)).compl)]
        refine (lintegral_congr_ae (hae.mono fun s' hs' ↦ ?_)).trans lintegral_zero
        rw [show Prod.mk s' ⁻¹' (Set.univ ×ˢ (taggedLineageInv i W (k + 1))ᶜ) =
            (taggedLineageInv i W (k + 1))ᶜ by ext; simp]
        exact taggedFmmKernel_taggedLineageInv_compl_eq_zero β μ hs'
    exact ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull)
  refine Measure.eq_markovChainLaw (Measure.dirac 1) κ_gw ?_ fun n ↦ ?_
  · have hcount_s : lineageCount i s = 1 := by
      rw [lineageCount_apply, hs_filt, List.length_singleton]
    rw [Measure.map_map (measurable_pi_apply 0) hπ,
      show (fun x : ℕ → ℕ ↦ x 0) ∘ π = lineageCount i ∘ fun ω ↦ ω 0 from rfl,
      ← Measure.map_map (measurable_lineageCount i) (measurable_pi_apply 0),
      inhomMarkovChainLaw_map_eval_zero, Measure.map_dirac' (measurable_lineageCount i), hcount_s]
  · let liftC : (Π _ : Finset.Iic n, TaggedFmmState) → (Fin (n + 1) → ℕ) :=
      fun w j ↦ lineageCount i (w ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 j.2)⟩)
    have hlift : Measurable liftC := measurable_pi_iff.mpr fun j ↦
      (measurable_lineageCount i).comp (measurable_pi_apply _)
    have hcomp1 : (fun x : ℕ → ℕ ↦ ((fun j : Fin (n + 1) ↦ x j.1), x (n + 1))) ∘ π =
        Prod.map liftC (lineageCount i) ∘
          (fun ω : ℕ → TaggedFmmState ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := by
      funext ω; ext <;> rfl
    have hcomp2 : liftC ∘ Preorder.frestrictLe n = (fun x (j : Fin (n + 1)) ↦ x j.1) ∘ π := by
      funext ω j; rfl
    let ν := Q.map (Preorder.frestrictLe n)
    have hae_ν : ∀ᵐ u ∂ν, u ⟨n, Finset.mem_Iic.2 le_rfl⟩ ∈ taggedLineageInv i W n := by
      refine ae_iff.mpr ?_
      dsimp only [ν]
      rw [show {u : Π _ : Finset.Iic n, TaggedFmmState |
            u ⟨n, Finset.mem_Iic.2 le_rfl⟩ ∉ taggedLineageInv i W n} =
          (fun w : Π _ : Finset.Iic n, TaggedFmmState ↦
            w ⟨n, Finset.mem_Iic.2 le_rfl⟩) ⁻¹' (taggedLineageInv i W n)ᶜ by ext; simp,
        Measure.map_apply (Preorder.measurable_frestrictLe n)
          ((measurableSet_taggedLineageInv i W n).compl.preimage
            (measurable_pi_apply (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n)))]
      exact ae_iff.mp (hQ_inv n)
    have hcomp_eq :
        (ν ⊗ₘ inhomMarkovStep (fun k ↦ taggedFmmKernel β μ (i + k)) n).map
            (Prod.map liftC (lineageCount i)) =
          (ν.map liftC) ⊗ₘ κ_gw.comap (fun w : Fin (n + 1) → ℕ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
      have hm_prod : Measurable (Prod.map liftC (lineageCount i)) :=
        hlift.prodMap (measurable_lineageCount i)
      ext S hS
      rw [Measure.map_apply hm_prod hS, Measure.compProd_apply (hS.preimage hm_prod),
        Measure.compProd_apply hS, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hlift]
      refine lintegral_congr_ae (hae_ν.mono fun u hu ↦ ?_)
      dsimp only
      have hpre_u : Prod.mk u ⁻¹' (Prod.map liftC (lineageCount i) ⁻¹' S) =
          lineageCount i ⁻¹' (Prod.mk (liftC u) ⁻¹' S) := by ext x; simp
      rw [hpre_u, ← Measure.map_apply (measurable_lineageCount i)
          (hS.preimage (measurable_prodMk_left (x := liftC u))),
        inhomMarkovStep_apply, Kernel.comap_apply,
        taggedFmmKernel_map_lineageCount_eq_gwStepKernel β μ hW hu]
      rfl
    rw [Measure.map_map (by fun_prop) hπ, hcomp1,
      ← Measure.map_map (hlift.prodMap (measurable_lineageCount i))
        ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
    change (Q.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))).map
        (Prod.map liftC (lineageCount i)) = _
    dsimp only [Q]
    rw [inhomMarkovChainLaw_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    change (ν ⊗ₘ inhomMarkovStep (fun k ↦ taggedFmmKernel β μ (i + k)) n).map
      (Prod.map liftC (lineageCount i)) = _
    rw [hcomp_eq, show ν.map liftC = (Q.map π).map (fun x (j : Fin (n + 1)) ↦ x j.1) by
      rw [Measure.map_map hlift (Preorder.measurable_frestrictLe n), hcomp2,
        ← Measure.map_map (by fun_prop) hπ]]
    dsimp only [Q, π]
    rw [inhomMarkovChainLaw_def]

/-- Galton–Watson lower bound along a tagged lineage: if `s` has all birth generations `≤ i`,
`s.filter (·.2 == i) = [(W, i)]`, and `0 < n_val < w_val ≤ W` with `(1 - β) * w_val > 1`, then
the restarted tagged chain satisfies the simultaneous growth bound on `Finset.Icc 1 T'` with
probability at least `1 - T' * (1 - n_val / w_val) ^ (-2) / ((1 - β) * w_val - 1)`. -/
theorem inhomMarkovChainLaw_taggedFmmKernel_lineage_gw_lower_bound (β : unitInterval)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hβ₁ : (β : ℝ) < 1) {i : ℕ} (T' : ℕ)
    {W n_val w_val : ℝ} (hn0 : 0 < n_val) (hnw : n_val < w_val) (hwW : w_val ≤ W)
    (hcrit : 1 < (1 - (β : ℝ)) * w_val) {s : TaggedFmmState} (hs_le : ∀ u ∈ s, u.2 ≤ i)
    (hs_filt : s.filter (fun u ↦ decide (u.2 == i)) = [(W, i)]) :
    1 - (T' : ℝ) * (1 - n_val / w_val) ^ (-2 : ℝ) / ((1 - (β : ℝ)) * w_val - 1) ≤
      (inhomMarkovChainLaw (Measure.dirac s) (fun k ↦ taggedFmmKernel β μ (i + k))).real
        {ω | ∀ k ∈ Finset.Icc 1 T',
          ((1 - (β : ℝ)) * n_val) ^ k ≤ (lineageCount i (ω k) : ℝ)} := by
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ₁
  have hw_pos : 0 < w_val := hn0.trans hnw
  have hW_pos : 0 < W := hw_pos.trans_le hwW
  let θ : ℝ≥0 := Real.toNNReal ((1 - (β : ℝ)) * W)
  have hθ_coe : (θ : ℝ) = (1 - (β : ℝ)) * W :=
    Real.coe_toNNReal _ (mul_nonneg h1β.le hW_pos.le)
  have hθ : 1 < (θ : ℝ) := by
    rw [hθ_coe]; exact hcrit.trans_le (mul_le_mul_of_nonneg_left hwW h1β.le)
  let x : ℝ := n_val / W
  have hx0 : 0 < x := div_pos hn0 hW_pos
  have hxw : x ≤ n_val / w_val := div_le_div_of_nonneg_left hn0.le hw_pos hwW
  have hnw1 : n_val / w_val < 1 := (div_lt_one hw_pos).mpr hnw
  have hx1 : x < 1 := hxw.trans_lt hnw1
  have hgw := markovChainLaw_poisson_gw_lower_bound (θ := θ) hθ hx0 hx1 T'
  have hxθ : x * (θ : ℝ) = (1 - (β : ℝ)) * n_val := by
    rw [hθ_coe]; dsimp only [x]; field_simp [hW_pos.ne']
  let E_gw : Set (ℕ → ℕ) := {ω | ∀ k ∈ Finset.Icc 1 T', ((1 - (β : ℝ)) * n_val) ^ k ≤ (ω k : ℝ)}
  have hE_gw : MeasurableSet E_gw := by
    have hEq : E_gw = ⋂ k : {k : ℕ // k ∈ Finset.Icc 1 T'},
        (fun ω : ℕ → ℕ ↦ (ω k.1 : ℝ)) ⁻¹' Set.Ici (((1 - (β : ℝ)) * n_val) ^ k.1) := by
      ext ω; simp [E_gw]
    exact hEq ▸ MeasurableSet.iInter fun k ↦
      (Measurable.of_discrete.comp (measurable_pi_apply k.1)) measurableSet_Ici
  have hmap := inhomMarkovChainLaw_taggedFmmKernel_map_lineageCount β μ hW_pos.le hs_le hs_filt
  have hπ : Measurable (fun (ω : ℕ → TaggedFmmState) (k : ℕ) ↦ lineageCount i (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_lineageCount i).comp (measurable_pi_apply k)
  rw [show {ω : ℕ → TaggedFmmState |
        ∀ k ∈ Finset.Icc 1 T', ((1 - (β : ℝ)) * n_val) ^ k ≤ (lineageCount i (ω k) : ℝ)} =
      (fun ω k ↦ lineageCount i (ω k)) ⁻¹' E_gw from rfl,
    ← map_measureReal_apply hπ hE_gw, hmap]
  have hgw' : 1 - (T' : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) ≤
      (markovChainLaw (Measure.dirac 1) (gwStepKernel (poissonMeasure θ))).real E_gw := by
    simpa [E_gw, hxθ] using hgw
  refine le_trans ?_ hgw'
  have h1x_pos : 0 < 1 - n_val / w_val := sub_pos.mpr hnw1
  have h1x_le : 1 - n_val / w_val ≤ 1 - x := sub_le_sub_left hxw 1
  have hrpow : (1 - x) ^ (-2 : ℝ) ≤ (1 - n_val / w_val) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (sub_pos.mpr hx1).le,
      Real.rpow_neg h1x_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (sq_pos_of_pos h1x_pos) (by nlinarith)
  have hden_pos : 0 < (1 - (β : ℝ)) * w_val - 1 := sub_pos.mpr hcrit
  have hden_le : (1 - (β : ℝ)) * w_val - 1 ≤ (θ : ℝ) - 1 := by
    rw [hθ_coe]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left hwW h1β.le) 1
  have hdiv : (T' : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) ≤
      (T' : ℝ) * (1 - n_val / w_val) ^ (-2 : ℝ) / ((1 - (β : ℝ)) * w_val - 1) := by
    gcongr
  linarith

/-- If `s` has at most one individual with birth generation `i` and `0 < genMaxMutant i s`, then
`s.filter (·.2 == i) = [(genMaxMutant i s, i)]`. -/
theorem filter_eq_singleton_genMaxMutant {i : ℕ} {s : TaggedFmmState}
    (hlen : (s.filter (fun u ↦ decide (u.2 == i))).length ≤ 1)
    (hpos : 0 < genMaxMutant i s) :
    s.filter (fun u ↦ decide (u.2 == i)) = [(genMaxMutant i s, i)] := by
  cases h : s.filter (fun u ↦ decide (u.2 == i)) with
  | nil => rw [genMaxMutant_apply, h] at hpos; simp at hpos
  | cons u l =>
    have hl : l = [] := by
      rw [h] at hlen; exact List.length_eq_zero_iff.mp (by simpa using hlen)
    subst hl
    have hu_mem := List.mem_filter.mp (h ▸ List.mem_cons_self)
    have hui : u.2 = i := by simpa using hu_mem.2
    have hmax : genMaxMutant i s = max u.1 0 := by rw [genMaxMutant_apply, h]; simp
    have hu1 : 0 < u.1 := by
      rw [hmax] at hpos
      exact lt_max_iff.mp hpos |>.resolve_right (lt_irrefl 0)
    have hmax_eq : genMaxMutant i s = u.1 := by rw [hmax, max_eq_left hu1.le]
    rw [hmax_eq, ← hui]

private lemma measurableSet_taggedStepInherit (t : ℕ) :
    MeasurableSet {p : TaggedFmmState × TaggedFmmState |
      ∀ u ∈ p.2, u.2 ≤ t → ∃ v ∈ p.1, v.2 = u.2 ∧ u.1 = v.1} := by
  classical
  let ind : TaggedFmmState × TaggedFmmState → Bool := fun p ↦
    if ∀ u ∈ p.2, u.2 ≤ t → ∃ v ∈ p.1, v.2 = u.2 ∧ u.1 = v.1 then true else false
  have hind : Measurable ind := measurable_from_list_prod_iff.mpr fun n₁ n₂ ↦ by
    have hpre : {q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) |
        ∀ u ∈ List.ofFn q.2, u.2 ≤ t → ∃ v ∈ List.ofFn q.1, v.2 = u.2 ∧ u.1 = v.1} =
        ⋂ j : Fin n₂, ({q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) | (q.2 j).2 ≤ t}ᶜ ∪
          ⋃ i : Fin n₁, {q | (q.1 i).2 = (q.2 j).2 ∧ (q.1 i).1 - (q.2 j).1 = 0}) := by
      ext ⟨g₁, g₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, not_le,
        Set.mem_iUnion, sub_eq_zero]
      constructor
      · intro h j
        by_cases hjt : (g₂ j).2 ≤ t
        · obtain ⟨v, hv, h1, h2⟩ := h (g₂ j) (List.mem_ofFn.mpr ⟨j, rfl⟩) hjt
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
          exact Or.inr ⟨i, h1, h2.symm⟩
        · exact Or.inl (not_le.mp hjt)
      · intro h u hu hut
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
        rcases h j with hlt | ⟨i, hi1, hi2⟩
        · exact absurd hut hlt.not_ge
        · exact ⟨g₁ i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi1, hi2.symm⟩
    have hm_set : MeasurableSet {q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) |
        ∀ u ∈ List.ofFn q.2, u.2 ≤ t → ∃ v ∈ List.ofFn q.1, v.2 = u.2 ∧ u.1 = v.1} := by
      rw [hpre]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hm_j : Measurable (fun q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) ↦ (q.2 j).2) :=
        measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
      have hm_j1 : Measurable (fun q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) ↦ (q.2 j).1) :=
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
      refine (hm_j measurableSet_Iic).compl.union (MeasurableSet.iUnion fun i ↦ ?_)
      have hm_i : Measurable (fun q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) ↦ (q.1 i).2) :=
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
      have hm_i1 : Measurable (fun q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) ↦ (q.1 i).1) :=
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
      have hm_nat : MeasurableSet {q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) |
          (q.1 i).2 = (q.2 j).2} := by
        rw [show {q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) | (q.1 i).2 = (q.2 j).2} =
            (fun q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) ↦ decide ((q.1 i).2 = (q.2 j).2)) ⁻¹'
              {true} by ext; simp]
        exact ((Measurable.of_discrete (f := fun a : ℕ × ℕ ↦ decide (a.1 = a.2))).comp
          (hm_i.prodMk hm_j)) (measurableSet_singleton true)
      have hm_real : MeasurableSet {q : (Fin n₁ → ℝ × ℕ) × (Fin n₂ → ℝ × ℕ) |
          (q.1 i).1 - (q.2 j).1 = 0} :=
        (hm_i1.sub hm_j1) (measurableSet_singleton 0)
      exact hm_nat.inter hm_real
    exact Measurable.ite hm_set measurable_const measurable_const
  exact (by ext p; simp [ind] :
    {p : TaggedFmmState × TaggedFmmState |
      ∀ u ∈ p.2, u.2 ≤ t → ∃ v ∈ p.1, v.2 = u.2 ∧ u.1 = v.1} = ind ⁻¹' {true}) ▸
    hind (measurableSet_singleton true)

/-- Almost surely along `taggedFmmLaw β μ f`, trajectories start at `[(f, 0)]`, all tags at time
`t` are `≤ t`, at most one individual carries tag `t` at time `t`, and non-mutant tags/fitnesses
are inherited from generation `t` to `t + 1`. -/
theorem taggedFmmLaw_ae_valid (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) :
    ∀ᵐ ω ∂(taggedFmmLaw β μ f),
      ω 0 = [(f, 0)] ∧
      (∀ t : ℕ, (∀ u ∈ ω t, u.2 ≤ t) ∧
        ((ω t).filter (fun u ↦ decide (u.2 == t))).length ≤ 1) ∧
      (∀ t : ℕ, ∀ u ∈ ω (t + 1), u.2 ≤ t → ∃ v ∈ ω t, v.2 = u.2 ∧ u.1 = v.1) := by
  let P := taggedFmmLaw β μ f
  let V : ℕ → Set TaggedFmmState := fun t ↦
    {s | (∀ u ∈ s, u.2 ≤ t) ∧ (s.filter (fun u ↦ decide (u.2 == t))).length ≤ 1}
  have hV : ∀ t : ℕ, MeasurableSet (V t) := fun t ↦
    (measurableSet_forall_mem_list (measurable_snd measurableSet_Iic)).inter
      ((measurable_lineageCount t) measurableSet_Iic)
  have h0_eq : ∀ᵐ ω ∂P, ω 0 = [(f, 0)] := by
    have hms := measurableSet_list_eq_singleton (f, (0 : ℕ))
    have hzero : P ((fun ω ↦ ω 0) ⁻¹' {s | s = [(f, 0)]}ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hms.compl]
      dsimp only [P]
      rw [taggedFmmLaw_apply, inhomMarkovChainLaw_map_eval_zero, Measure.dirac_apply' _ hms.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr rfl)]
    exact ae_iff.mpr (by
      rwa [show {a : ℕ → TaggedFmmState | a 0 ≠ [(f, 0)]} =
        (fun ω ↦ ω 0) ⁻¹' {s | s = [(f, 0)]}ᶜ by ext; simp])
  have hstep_V : ∀ t : ℕ, ∀ s ∈ V t, (taggedFmmKernel β μ t s) (V (t + 1))ᶜ = 0 := by
    intro t s _
    rw [taggedFmmKernel_apply,
      Measure.map_apply (measurable_taggedFmmStepFn_snd t (fun i ↦ s[i])) (hV (t + 1)).compl]
    have hpre : (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
        taggedFmmStepFn t (fun i ↦ s[i]) p.1 p.2) ⁻¹' (V (t + 1))ᶜ = ∅ := by
      ext ⟨k, c⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not,
        V, Set.mem_ofPred_eq]
      refine ⟨fun u hu ↦ ?_, filter_succ_length_taggedFmmStepFn_le_one t _ k c⟩
      rcases mem_taggedFmmStepFn hu with ⟨_, rfl⟩ | hu2
      · exact (min_le_right _ t).trans (Nat.le_succ t)
      · exact hu2.le
    rw [hpre, measure_empty]
  have hV_ae : ∀ t : ℕ, ∀ᵐ ω ∂P, ω t ∈ V t := fun t ↦ by
    have hnull : P {ω | ω t ∈ (V t)ᶜ} = 0 := by
      induction t with
      | zero =>
        rw [show {ω : ℕ → TaggedFmmState | ω 0 ∈ (V 0)ᶜ} = (fun ω ↦ ω 0) ⁻¹' (V 0)ᶜ from rfl,
          ← Measure.map_apply (measurable_pi_apply 0) (hV 0).compl]
        dsimp only [P]
        rw [taggedFmmLaw_apply, inhomMarkovChainLaw_map_eval_zero,
          Measure.dirac_apply' _ (hV 0).compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp [V]))]
      | succ t _ =>
        have hae : ∀ᵐ s' ∂(P.map (fun ω ↦ ω t)), s' ∈ V t := ae_iff.mpr (by
          rwa [show {a : TaggedFmmState | a ∉ V t} = (V t)ᶜ from rfl,
            Measure.map_apply (measurable_pi_apply t) (hV t).compl])
        rw [show {ω : ℕ → TaggedFmmState | ω (t + 1) ∈ (V (t + 1))ᶜ} =
            (fun ω ↦ (ω t, ω (t + 1))) ⁻¹' (Set.univ ×ˢ (V (t + 1))ᶜ) by ext; simp,
          ← Measure.map_apply ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
            (MeasurableSet.univ.prod (hV (t + 1)).compl)]
        dsimp only [P]
        rw [taggedFmmLaw_apply, inhomMarkovChainLaw_map_pair_succ,
          Measure.compProd_apply (MeasurableSet.univ.prod (hV (t + 1)).compl)]
        refine (lintegral_congr_ae (hae.mono fun s' hs' ↦ ?_)).trans lintegral_zero
        rw [show Prod.mk s' ⁻¹' (Set.univ ×ˢ (V (t + 1))ᶜ) = (V (t + 1))ᶜ by ext; simp]
        exact hstep_V t s' hs'
    exact ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull)
  have hInh_ae : ∀ t : ℕ,
      ∀ᵐ ω ∂P, ∀ u ∈ ω (t + 1), u.2 ≤ t → ∃ v ∈ ω t, v.2 = u.2 ∧ u.1 = v.1 := fun t ↦ by
    let R := {p : TaggedFmmState × TaggedFmmState |
      ∀ u ∈ p.2, u.2 ≤ t → ∃ v ∈ p.1, v.2 = u.2 ∧ u.1 = v.1}
    have hR : MeasurableSet R := measurableSet_taggedStepInherit t
    have hae : ∀ᵐ s' ∂(P.map (fun ω ↦ ω t)), s' ∈ V t := ae_iff.mpr (by
      rw [show {a : TaggedFmmState | a ∉ V t} = (V t)ᶜ from rfl,
        Measure.map_apply (measurable_pi_apply t) (hV t).compl]
      exact ae_iff.mp (hV_ae t))
    have hnull : P {ω | (ω t, ω (t + 1)) ∈ Rᶜ} = 0 := by
      rw [show {ω : ℕ → TaggedFmmState | (ω t, ω (t + 1)) ∈ Rᶜ} =
          (fun ω ↦ (ω t, ω (t + 1))) ⁻¹' Rᶜ from rfl,
        ← Measure.map_apply ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
          hR.compl]
      dsimp only [P]
      rw [taggedFmmLaw_apply, inhomMarkovChainLaw_map_pair_succ, Measure.compProd_apply hR.compl]
      refine (lintegral_congr_ae (hae.mono fun s' hs' ↦ ?_)).trans lintegral_zero
      rw [taggedFmmKernel_apply,
        Measure.map_apply (measurable_taggedFmmStepFn_snd t (fun i ↦ s'[i]))
          (hR.compl.preimage (measurable_prodMk_left (x := s')))]
      have hpre : (fun p : (Fin s'.length → ℕ) × (ℕ → Bool × ℝ) ↦
          taggedFmmStepFn t (fun i ↦ s'[i]) p.1 p.2) ⁻¹'
          (Prod.mk s' ⁻¹' Rᶜ) = ∅ := by
        ext ⟨k, c⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not, R, Set.mem_ofPred_eq]
        intro u hu hut
        rcases mem_taggedFmmStepFn hu with ⟨j, rfl⟩ | hu2
        · have hmin : min s'[j].2 t = s'[j].2 := min_eq_left (hs'.1 s'[j] (List.getElem_mem j.2))
          exact ⟨s'[j], List.getElem_mem j.2, hmin.symm, rfl⟩
        · exact absurd hut (by omega)
      rw [hpre, measure_empty]
    exact ae_iff.mpr (by simpa [R, Set.compl_ofPred] using hnull)
  exact h0_eq.and ((ae_all_iff.mpr hV_ae).and (ae_all_iff.mpr hInh_ae))

end LineageGW

end Papers.arxiv_2212_02631

end
