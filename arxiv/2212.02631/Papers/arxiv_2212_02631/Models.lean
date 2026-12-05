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

public import Papers.arxiv_2212_02631.BranchingBounds
public import PaperLib.Probability.Renewal.HeavyTail.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Population Models (`FMM` and `MMM`), One-Step Distributions, and Unbounded Records

Formalizes the regularly varying right-tail power bounds, the canonical discrete-generation
population state `PopState = List (ℝ × Bool)` and observables, the Fittest Mutant Model (`FMM`)
and Multiple Mutant Model (`MMM`) Markov kernels and path laws, `Th:Wa`, `Th:thmmut` / `Eq:bY`,
`Re:Zm` (`Eq:ZmM`, `Eq:ZmC`, `Eq:Z0`), and `Th:Wun` from `arXiv:2212.02631` (`fre_arxiv.tex`)
under standard Lean axioms.

## Main declarations

- **Regularly varying tail bounds**: `eventually_rpow_le_measureReal_Ioi`,
  `eventually_measureReal_Ioi_le_rpow`, `measureReal_Ioi_pos_of_hasRegularlyVaryingRightTail`.
- **Population states and observables**: `PopState`, `fitnessList`, `popSize`, `totalFitness`,
  `totalFitnessRaw`, `maxMutant`, `countMutantsIn`, `survivalEvent`.
- **FMM / MMM kernels and path laws**: `fmmReduce`, `mutStepLaw`, `globalOffset`,
  `stepNoiseMeasure`, `mmmStepFn`, `fmmStepFn`, `mmmStepKernel`, `fmmStepKernel`,
  `mmmStepKernel_eq_pi_bind`, `fmmStepKernel_eq_pi_bind`, `fmmLaw`, `mmmLaw`.
- **One-step mutant laws and unbounded records**: `fmmStepKernel_real_lt_maxMutant` (`Th:Wa`),
  `mmmStepKernel_real_lt_maxMutant`, `hasLaw_countMutantsIn_mmmStepKernel`,
  `hasLaw_countMutantsIn_partition_mmmStepKernel`, `thmmut_prob_gt` (`Th:thmmut`), `reZm_markov`,
  `reZm_chebyshev`, `reZm_zero` (`Re:Zm`), `fmm_maxMutant_unbounded_on_survival`,
  `mmm_maxMutant_unbounded_on_survival` (`Th:Wun`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2212_02631

/-! ### 1. Regularly Varying Right-Tail Bounds -/

section TailBounds

/-- The real tail function `t ↦ μ.real (Set.Ioi t)` of a finite measure on `ℝ` is antitone. -/
theorem antitone_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (fun t : ℝ ↦ μ.real (Set.Ioi t)) :=
  fun _ _ hst ↦ measureReal_mono (Set.Ioi_subset_Ioi hst)

/-- The real tail function `t ↦ μ.real (Set.Ioi t)` of a finite measure on `ℝ` is measurable. -/
theorem measurable_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun t : ℝ ↦ μ.real (Set.Ioi t)) :=
  (antitone_measureReal_Ioi μ).measurable

private noncomputable def tailSlowFactor (μ : Measure ℝ) (α t : ℝ) : ℝ :=
  if 0 < t then t ^ α * μ.real (Set.Ioi t) else 1

private lemma measurable_tailSlowFactor (μ : Measure ℝ) [IsFiniteMeasure μ] (α : ℝ) :
    Measurable (tailSlowFactor μ α) :=
  Measurable.ite measurableSet_Ioi
    ((measurable_id.pow_const α).mul (measurable_measureReal_Ioi μ)) measurable_const

private lemma isSlowlyVarying_tailSlowFactor {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) :
    Asymptotics.IsSlowlyVarying (tailSlowFactor μ α) := by
  refine hμ.isSlowlyVarying.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  simp only [tailSlowFactor, ht, ↓reduceIte]
  rw [hμ.measureReal_Ioi ht, mul_left_comm, ← Real.rpow_add ht, add_neg_cancel,
    Real.rpow_zero, mul_one]

/-- Power-law lower tail bound for a regularly varying right tail: for any `ε₀ > 0`, eventually
`x ^ (-α * (1 + ε₀)) ≤ μ.real (Set.Ioi x)`. -/
theorem eventually_rpow_le_measureReal_Ioi (μ : Measure ℝ) {α : ℝ} {L : ℝ → ℝ} (hα : 0 < α)
    (hμ : μ.HasRegularlyVaryingRightTail α L) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ x in atTop, x ^ (-α * (1 + ε₀)) ≤ μ.real (Set.Ioi x) := by
  have := hμ.isProbabilityMeasure
  have hlim := (isSlowlyVarying_tailSlowFactor hμ).tendsto_rpow_mul_atTop
    (measurable_tailSlowFactor μ α) (mul_pos hα hε₀)
  refine ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_ge_atTop 1)).mono
    fun x ⟨hx, hx1⟩ ↦ ?_
  simp only [tailSlowFactor, hx, ↓reduceIte] at hx1
  refine (le_mul_of_one_le_right (Real.rpow_pos_of_pos hx _).le hx1).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hx, ← Real.rpow_add hx,
    show -α * (1 + ε₀) + α * ε₀ + α = 0 by ring, Real.rpow_zero, one_mul]

/-- Power-law upper tail bound for a regularly varying right tail: for any `ε₀ > 0`, eventually
`μ.real (Set.Ioi x) ≤ x ^ (-α * (1 - ε₀))`. -/
theorem eventually_measureReal_Ioi_le_rpow (μ : Measure ℝ) {α : ℝ} {L : ℝ → ℝ} (hα : 0 < α)
    (hμ : μ.HasRegularlyVaryingRightTail α L) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ x in atTop, μ.real (Set.Ioi x) ≤ x ^ (-α * (1 - ε₀)) := by
  have := hμ.isProbabilityMeasure
  have hlim := (isSlowlyVarying_tailSlowFactor hμ).tendsto_rpow_neg_mul_nhds_zero
    (measurable_tailSlowFactor μ α) (mul_pos hα hε₀)
  refine ((eventually_gt_atTop (0 : ℝ)).and
    ((hlim.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le)).mono fun x ⟨hx, hx1⟩ ↦ ?_
  simp only [tailSlowFactor, hx, ↓reduceIte] at hx1
  refine le_trans (le_of_eq ?_)
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 (Real.rpow_pos_of_pos hx _).le)
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hx, ← Real.rpow_add hx,
    show -α * (1 - ε₀) + -(α * ε₀) + α = 0 by ring, Real.rpow_zero, one_mul]

/-- If `μ.real (Set.Ioi x) > 0` for all sufficiently large `x`, then `μ.real (Set.Ioi x) > 0`
for every `x : ℝ`. -/
theorem measureReal_Ioi_pos_of_eventually_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ᶠ x in atTop, 0 < μ.real (Set.Ioi x)) (x : ℝ) : 0 < μ.real (Set.Ioi x) := by
  obtain ⟨y, hxy, hy⟩ := ((eventually_ge_atTop x).and h).exists
  exact hy.trans_le (measureReal_mono (Set.Ioi_subset_Ioi hxy))

/-- Any measure with a regularly varying right tail satisfies `0 < μ.real (Set.Ioi x)` for all
`x : ℝ`. -/
theorem measureReal_Ioi_pos_of_hasRegularlyVaryingRightTail {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (x : ℝ) : 0 < μ.real (Set.Ioi x) := by
  have := hμ.isProbabilityMeasure
  rcases lt_or_ge 0 x with hx | hx
  · exact hμ.measureReal_Ioi_pos hx
  · have h0 : 0 < μ.real (Set.Ioi ((0 : ℕ) : ℝ)) := hμ.measureReal_Ioi_nat_pos 0
    rw [Nat.cast_zero] at h0; exact h0.trans_le (measureReal_mono (Set.Ioi_subset_Ioi hx))

end TailBounds

/-! ### 2. Canonical Population State and Observables -/

section StateAndObservables

/-- A generation population state: each individual carries `(fitness, bornAsMutantThisGen)`. -/
abbrev PopState := List (ℝ × Bool)

/-- List of fitnesses of individuals in a population state. -/
def fitnessList (s : PopState) : List ℝ := s.map Prod.fst

/-- Definitional unfolding of `fitnessList`. -/
theorem fitnessList_def : fitnessList = fun s : PopState ↦ s.map Prod.fst := by rfl

/-- Pointwise evaluation of `fitnessList`. -/
@[simp, grind =] theorem fitnessList_apply (s : PopState) :
    fitnessList s = s.map Prod.fst := by rfl

/-- Total number of individuals `X(t)` in a population state. -/
def popSize (s : PopState) : ℕ := s.length

/-- Definitional unfolding of `popSize`. -/
theorem popSize_def : popSize = List.length := by rfl

/-- Pointwise evaluation of `popSize`. -/
@[simp, grind =] theorem popSize_apply (s : PopState) : popSize s = s.length := by rfl

/-- Measurability of `popSize`. -/
@[fun_prop] theorem measurable_popSize : Measurable popSize := TauCeti.measurable_list_length

/-- Total branching rate `∑ u ∈ s, max u.1 0`, agreeing with `∑ u ∈ s, u.1` on nonnegative
fitnesses. -/
def totalFitness (s : PopState) : ℝ := (s.map (fun u ↦ max u.1 0)).sum

/-- Definitional unfolding of `totalFitness`. -/
theorem totalFitness_def : totalFitness = fun s : PopState ↦
    (s.map (fun u ↦ max u.1 0)).sum := by rfl

/-- Pointwise evaluation of `totalFitness`. -/
@[simp, grind =] theorem totalFitness_apply (s : PopState) :
    totalFitness s = (s.map (fun u ↦ max u.1 0)).sum := by rfl

/-- `totalFitness s` is always nonnegative. -/
theorem totalFitness_nonneg (s : PopState) : 0 ≤ totalFitness s := by
  rw [totalFitness_apply]; exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact le_max_right _ _

/-- Raw sum of fitnesses in a population state without clamping at `0`. -/
def totalFitnessRaw (s : PopState) : ℝ := (s.map Prod.fst).sum

/-- Definitional unfolding of `totalFitnessRaw`. -/
theorem totalFitnessRaw_def : totalFitnessRaw = fun s : PopState ↦ (s.map Prod.fst).sum := by rfl

/-- Pointwise evaluation of `totalFitnessRaw`. -/
@[simp, grind =] theorem totalFitnessRaw_apply (s : PopState) :
    totalFitnessRaw s = (s.map Prod.fst).sum := by rfl

/-- On states with nonnegative fitnesses, `totalFitness` agrees with `totalFitnessRaw`. -/
theorem totalFitness_eq_totalFitnessRaw_of_nonneg {s : PopState} (hs : ∀ u ∈ s, 0 ≤ u.1) :
    totalFitness s = totalFitnessRaw s := by
  rw [totalFitness_apply, totalFitnessRaw_apply]
  exact congrArg List.sum (List.map_congr_left fun u hu ↦ max_eq_left (hs u hu))

/-- Measurability of `totalFitness`. -/
@[fun_prop] theorem measurable_totalFitness : Measurable totalFitness := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  simp only [totalFitness_apply, List.map_ofFn, List.sum_ofFn]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_fst.comp (measurable_pi_apply i)).max measurable_const)

/-- Measurability of `totalFitnessRaw`. -/
@[fun_prop] theorem measurable_totalFitnessRaw : Measurable totalFitnessRaw := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  simp only [totalFitnessRaw_apply, List.map_ofFn, List.sum_ofFn]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)

/-- Maximum fitness `W_t` among mutants born in the current generation, or `0` if none. -/
def maxMutant (s : PopState) : ℝ := ((s.filter (·.2)).map Prod.fst).foldr max 0

/-- Definitional unfolding of `maxMutant`. -/
theorem maxMutant_def : maxMutant = fun s : PopState ↦
    ((s.filter (·.2)).map Prod.fst).foldr max 0 := by rfl

/-- Pointwise evaluation of `maxMutant`. -/
@[simp, grind =] theorem maxMutant_apply (s : PopState) :
    maxMutant s = ((s.filter (·.2)).map Prod.fst).foldr max 0 := by rfl

private lemma le_foldr_max_base (f0 : ℝ) (fs : List ℝ) : f0 ≤ fs.foldr max f0 := by
  induction fs with | nil => simp | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma le_foldr_max_of_mem {l : List ℝ} {a b : ℝ} (hb : b ∈ l) : b ≤ l.foldr max a := by
  induction l with
  | nil => cases hb
  | cons _ _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    exacts [le_max_left _ _, (ih hb').trans (le_max_right _ _)]

private lemma lt_foldr_max_zero_iff {l : List ℝ} {x : ℝ} (hx : 0 ≤ x) :
    x < l.foldr max 0 ↔ ∃ a ∈ l, x < a := by
  induction l with
  | nil => simp [hx.not_gt]
  | cons a l ih => simp only [List.foldr_cons, lt_max_iff, List.mem_cons, exists_eq_or_imp, ih]

/-- `maxMutant s` is always nonnegative. -/
theorem maxMutant_nonneg (s : PopState) : 0 ≤ maxMutant s := le_foldr_max_base 0 _

/-- Characterization of `x < maxMutant s` for `x ≥ 0`. -/
theorem lt_maxMutant_iff {s : PopState} {x : ℝ} (hx : 0 ≤ x) :
    x < maxMutant s ↔ ∃ u ∈ s, u.2 = true ∧ x < u.1 := by
  rw [maxMutant_apply, lt_foldr_max_zero_iff hx]; simp [List.mem_map, List.mem_filter]

/-- Characterization of `maxMutant s ≤ x` for `x ≥ 0`. -/
theorem maxMutant_le_iff {s : PopState} {x : ℝ} (hx : 0 ≤ x) :
    maxMutant s ≤ x ↔ ∀ u ∈ s, u.2 = true → u.1 ≤ x := by
  rw [← not_lt, lt_maxMutant_iff hx]; push Not; rfl

/-- Every mutant in `s` has fitness at most `maxMutant s`. -/
theorem le_maxMutant_of_mem {s : PopState} {u : ℝ × Bool} (hu : u ∈ s) (hmut : u.2 = true) :
    u.1 ≤ maxMutant s := by
  rw [maxMutant_apply]
  exact le_foldr_max_of_mem (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hmut⟩, rfl⟩)

private lemma maxMutant_eq_foldr_map (s : PopState) :
    maxMutant s = (s.map (fun u ↦ if u.2 then u.1 else 0)).foldr max 0 := by
  induction s with
  | nil => simp
  | cons u s ih =>
    cases h : u.2
    · rw [maxMutant_apply, List.filter_cons_of_neg (by simp [h]), ← maxMutant_apply, ih]
      simp [h, max_eq_right (le_foldr_max_base 0 _)]
    · simpa [maxMutant_apply, h] using congrArg (max u.1) ih

private lemma measurable_foldr_max {X : Type*} [MeasurableSpace X] {n : ℕ} (k : List (Fin n))
    (f : Fin n → X → ℝ) (hf : ∀ i, Measurable (f i)) {b : X → ℝ} (hb : Measurable b) :
    Measurable fun x ↦ (k.map fun i ↦ f i x).foldr max (b x) := by
  induction k with
  | nil => simpa using hb
  | cons j k ih => simpa [List.map_cons, List.foldr_cons] using (hf j).max ih

/-- Measurability of `maxMutant`. -/
@[fun_prop] theorem measurable_maxMutant : Measurable maxMutant := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  simp only [maxMutant_eq_foldr_map, List.ofFn_eq_map, List.map_map]
  exact measurable_foldr_max (List.finRange n)
    (fun i (g : Fin n → ℝ × Bool) ↦ if (g i).2 then (g i).1 else 0)
    (fun i ↦ Measurable.ite ((measurableSet_singleton true).preimage
      (measurable_snd.comp (measurable_pi_apply i)))
      (measurable_fst.comp (measurable_pi_apply i)) measurable_const) measurable_const

/-- Number of mutants in `s` whose fitness belongs to `S`. -/
def countMutantsIn (S : Set ℝ) [DecidablePred (· ∈ S)] (s : PopState) : ℕ :=
  (s.filter (fun u ↦ u.2 && decide (u.1 ∈ S))).length

/-- Definitional unfolding of `countMutantsIn`. -/
theorem countMutantsIn_def (S : Set ℝ) [DecidablePred (· ∈ S)] : countMutantsIn S =
    fun s : PopState ↦ (s.filter (fun u ↦ u.2 && decide (u.1 ∈ S))).length := by rfl

/-- Pointwise evaluation of `countMutantsIn`. -/
@[simp, grind =] theorem countMutantsIn_apply (S : Set ℝ) [DecidablePred (· ∈ S)] (s : PopState) :
    countMutantsIn S s = (s.filter (fun u ↦ u.2 && decide (u.1 ∈ S))).length := by rfl

/-- Sum representation of `countMutantsIn` independent of the `DecidablePred` instance. -/
theorem countMutantsIn_eq_sum (S : Set ℝ) [DecidablePred (· ∈ S)] (s : PopState) :
    countMutantsIn S s =
      (s.map (fun u ↦ Set.indicator (S ×ˢ ({true} : Set Bool)) (fun _ ↦ (1 : ℕ)) u)).sum := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [countMutantsIn_apply, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hmem : u.2 = true ∧ u.1 ∈ S
    · have hind : u ∈ S ×ˢ ({true} : Set Bool) := ⟨hmem.2, hmem.1⟩
      simp [hmem.1, hmem.2, hind, ih, add_comm]
    · have hind : u ∉ S ×ˢ ({true} : Set Bool) := fun h ↦ hmem ⟨h.2, h.1⟩
      have hcond : (u.2 && decide (u.1 ∈ S)) = false := by cases hb : u.2 <;> simp_all
      simp [hcond, Set.indicator_of_notMem hind, ih]

/-- Measurability of `countMutantsIn S` for measurable `S`. -/
@[fun_prop] theorem measurable_countMutantsIn {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) : Measurable (countMutantsIn S) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  simp only [countMutantsIn_eq_sum, List.map_ofFn, List.sum_ofFn]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator (hS.prod (measurableSet_singleton true))).comp
      (measurable_pi_apply i)

/-- Survival event `{ω | ∀ t, 0 < popSize (ω t)}`. -/
def survivalEvent : Set (ℕ → PopState) := {ω | ∀ t : ℕ, 0 < popSize (ω t)}

/-- Definitional unfolding of `survivalEvent`. -/
theorem survivalEvent_def :
    survivalEvent = {ω : ℕ → PopState | ∀ t : ℕ, 0 < popSize (ω t)} := by rfl

/-- Membership characterization for `survivalEvent`. -/
@[simp, grind =] theorem mem_survivalEvent_iff (ω : ℕ → PopState) :
    ω ∈ survivalEvent ↔ ∀ t : ℕ, 0 < popSize (ω t) := by rfl

/-- Measurability of `survivalEvent`. -/
theorem measurableSet_survivalEvent : MeasurableSet survivalEvent :=
  (show survivalEvent = ⋂ t : ℕ, (fun ω : ℕ → PopState ↦ popSize (ω t)) ⁻¹' Set.Ioi 0 by
    ext ω; simp) ▸ MeasurableSet.iInter fun t ↦
      (measurable_popSize.comp (measurable_pi_apply t)) measurableSet_Ioi

end StateAndObservables

/-! ### 3. One-Step FMM and MMM Kernels and Markov Chain Laws -/

section StepKernels

/-- Projection from an `MMM` offspring population to the `FMM` population: keeps all non-mutants
and, if any mutant is present, keeps only the single fittest mutant. -/
def fmmReduce (s : PopState) : PopState :=
  s.filter (fun u ↦ !u.2) ++
    match (s.filter (·.2)).map Prod.fst with
    | [] => []
    | f0 :: fs => [(fs.foldr max f0, true)]

/-- Definitional unfolding of `fmmReduce`. -/
theorem fmmReduce_def : fmmReduce = fun s : PopState ↦ s.filter (fun u ↦ !u.2) ++
    match (s.filter (·.2)).map Prod.fst with
    | [] => [] | f0 :: fs => [(fs.foldr max f0, true)] := by rfl

/-- Pointwise evaluation of `fmmReduce`. -/
@[simp, grind =]
theorem fmmReduce_apply (s : PopState) : fmmReduce s = s.filter (fun u ↦ !u.2) ++
    match (s.filter (·.2)).map Prod.fst with
    | [] => [] | f0 :: fs => [(fs.foldr max f0, true)] := by rfl

/-- `fmmReduce s` is nonempty if and only if `s` is nonempty. -/
theorem popSize_fmmReduce_pos_iff (s : PopState) :
    0 < popSize (fmmReduce s) ↔ 0 < popSize s := by
  cases s with
  | nil => simp [fmmReduce_apply]
  | cons u s => cases h : u.2 <;> simp [fmmReduce_apply, h, List.length_append]

private lemma lt_foldr_max_cons_iff {f0 : ℝ} {fs : List ℝ} {x : ℝ} :
    x < fs.foldr max f0 ↔ x < f0 ∨ ∃ f ∈ fs, x < f := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    simp only [List.foldr_cons, lt_max_iff, List.mem_cons, exists_eq_or_imp, ih]; tauto

/-- For `x ≥ 0`, the record mutant exceeds `x` after `fmmReduce` iff it exceeded `x` before. -/
theorem lt_maxMutant_fmmReduce_iff (s : PopState) {x : ℝ} (hx : 0 ≤ x) :
    x < maxMutant (fmmReduce s) ↔ x < maxMutant s := by
  rw [lt_maxMutant_iff hx, lt_maxMutant_iff hx, fmmReduce_apply]
  cases hm : (s.filter (·.2)).map Prod.fst with
  | nil =>
    have hnone : ¬ ∃ u ∈ s, u.2 = true ∧ x < u.1 := fun ⟨u, hu, hm', _⟩ ↦ by
      cases hm ▸ List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hm'⟩, rfl⟩
    simp [hnone]
  | cons f0 fs =>
    have hmem : ∀ r ∈ f0 :: fs, ∃ v ∈ s, v.2 = true ∧ v.1 = r := fun r hr ↦ by
      rw [← hm] at hr; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      exact ⟨v, (List.mem_filter.mp hv).1, (List.mem_filter.mp hv).2, rfl⟩
    constructor
    · rintro ⟨u, hu, hmut, hux⟩
      rcases List.mem_append.mp hu with hnm | hm'
      · have : (!u.2) = true := (List.mem_filter.mp hnm).2; simp [hmut] at this
      · rw [List.mem_singleton] at hm'; subst hm'
        rcases lt_foldr_max_cons_iff.mp hux with h0 | ⟨f, hf, hfx⟩
        · obtain ⟨v, hv, hvm, rfl⟩ := hmem f0 List.mem_cons_self; exact ⟨v, hv, hvm, h0⟩
        · obtain ⟨v, hv, hvm, rfl⟩ := hmem f (List.mem_cons_of_mem _ hf); exact ⟨v, hv, hvm, hfx⟩
    · rintro ⟨u, hu, hmut, hux⟩
      refine ⟨(fs.foldr max f0, true), List.mem_append_right _ (List.mem_singleton.mpr rfl),
        rfl, lt_foldr_max_cons_iff.mpr ?_⟩
      rcases List.mem_cons.mp (hm ▸ List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hmut⟩, rfl⟩)
        with rfl | hfs
      exacts [Or.inl hux, Or.inr ⟨u.1, hfs, hux⟩]

/-- For every mutant `u ∈ s`, its fitness is bounded by `maxMutant (fmmReduce s)`. -/
theorem le_maxMutant_fmmReduce_of_mem {s : PopState} {u : ℝ × Bool} (hu : u ∈ s)
    (hmut : u.2 = true) : u.1 ≤ maxMutant (fmmReduce s) := by
  by_cases hx : 0 ≤ u.1
  · have hmem : u.1 ∈ (s.filter (·.2)).map Prod.fst :=
      List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hmut⟩, rfl⟩
    cases hm : (s.filter (·.2)).map Prod.fst with
    | nil => rw [hm] at hmem; cases hmem
    | cons f0 fs =>
      exact ((List.mem_cons.mp (hm ▸ hmem)).elim
        (fun h ↦ h ▸ le_foldr_max_base _ _) le_foldr_max_of_mem).trans
        (le_maxMutant_of_mem (u := (fs.foldr max f0, true)) (by simp [fmmReduce_apply, hm]) rfl)
  · exact (not_le.mp hx).le.trans (maxMutant_nonneg _)

/-- Measurability of `fmmReduce`. -/
@[fun_prop]
theorem measurable_fmmReduce : Measurable fmmReduce := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  let idxNM (b : Fin n → Bool) := (List.finRange n).filter (fun i ↦ !b i)
  let idxM (b : Fin n → Bool) := (List.finRange n).filter (fun i ↦ b i)
  let piece (b : Fin n → Bool) (g : Fin n → ℝ × Bool) : PopState :=
    (idxNM b).map g ++ match idxM b with
      | [] => [] | i0 :: is => [((is.map (fun i ↦ (g i).1)).foldr max (g i0).1, true)]
  have hpiece_eq : ∀ b g, (fun i ↦ (g i).2) = b → fmmReduce (List.ofFn g) = piece b g := by
    intro b g hgb
    have hnm : (List.ofFn g).filter (fun u ↦ !u.2) = (idxNM b).map g := by
      rw [List.ofFn_eq_map, List.filter_map]; dsimp only [idxNM]; congr 1
      exact List.filter_congr fun i _ ↦ by simp [congrFun hgb i]
    have hm : ((List.ofFn g).filter (·.2)).map Prod.fst = (idxM b).map (fun i ↦ (g i).1) := by
      rw [List.ofFn_eq_map, List.filter_map, List.map_map]; dsimp only [idxM]; congr 1
      exact List.filter_congr fun i _ ↦ by simp [congrFun hgb i]
    rw [fmmReduce_apply, hnm, hm]; cases hidx : idxM b <;> simp [piece, hidx]
  have hpiece_meas : ∀ b : Fin n → Bool, Measurable (piece b) := fun b ↦ by
    have hmap_nm (g : Fin n → ℝ × Bool) : (idxNM b).map g =
        List.ofFn fun j : Fin (idxNM b).length ↦ g (idxNM b)[j] := by
      (conv_lhs => rw [← List.ofFn_getElem (xs := idxNM b), List.map_ofFn]); rfl
    cases hm : idxM b with
    | nil =>
      rw [show piece b = fun g ↦ List.ofFn fun j : Fin (idxNM b).length ↦ g (idxNM b)[j] from
        funext fun g ↦ by simp only [piece, hm, List.append_nil]; exact hmap_nm g]
      exact TauCeti.measurable_list_ofFn.comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (idxNM b)[j])
    | cons i0 is =>
      let w : (Fin n → ℝ × Bool) → ℝ := fun g ↦ (is.map (fun i ↦ (g i).1)).foldr max (g i0).1
      have hw : Measurable w := measurable_foldr_max is (fun i (g : Fin n → ℝ × Bool) ↦ (g i).1)
        (fun i ↦ measurable_fst.comp (measurable_pi_apply i))
        (measurable_fst.comp (measurable_pi_apply i0))
      rw [show piece b = fun g ↦ List.ofFn
          (Fin.snoc (fun j : Fin (idxNM b).length ↦ g (idxNM b)[j]) (w g, true)) from
        funext fun g ↦ by
          simp only [piece, hm, w]; rw [List.ofFn_succ', List.concat_eq_append, hmap_nm g]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]]
      exact TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun j ↦ Fin.lastCases
        (by simpa only [Fin.snoc_last] using hw.prodMk measurable_const)
        (fun j' ↦ by simpa only [Fin.snoc_castSucc] using measurable_pi_apply (idxNM b)[j']) j)
  intro S hS
  rw [show (fun g : Fin n → ℝ × Bool ↦ fmmReduce (List.ofFn g)) ⁻¹' S =
      ⋃ b : Fin n → Bool, {g | (fun i ↦ (g i).2) = b} ∩ piece b ⁻¹' S by
    ext g; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hg ↦ ⟨_, rfl, by rwa [← hpiece_eq _ g rfl]⟩,
      fun ⟨b, hgb, hb⟩ ↦ by rwa [hpiece_eq b g hgb]⟩]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.inter
    ((measurableSet_singleton b).preimage (measurable_pi_iff.mpr fun i ↦
      measurable_snd.comp (measurable_pi_apply i))) ((hpiece_meas b) hS)

/-- Law of a single offspring's mutation flag and mutant fitness `(isMutant, mutantFitness)`. -/
def mutStepLaw (β : unitInterval) (μ : Measure ℝ) : Measure (Bool × ℝ) :=
  (bernoulliMeasure true false β).prod μ

/-- Definitional unfolding of `mutStepLaw`. -/
theorem mutStepLaw_def (β : unitInterval) (μ : Measure ℝ) :
    mutStepLaw β μ = (bernoulliMeasure true false β).prod μ := by rfl

/-- Pointwise evaluation of `mutStepLaw`. -/
@[simp, grind =] theorem mutStepLaw_apply (β : unitInterval) (μ : Measure ℝ) :
    mutStepLaw β μ = (bernoulliMeasure true false β).prod μ := by rfl

/-- `mutStepLaw β μ` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureMutStepLaw (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (mutStepLaw β μ) := by
  rw [mutStepLaw_apply]; infer_instance

/-- Cumulative offspring offset across parents strictly preceding `i : Fin n`. -/
def globalOffset {n : ℕ} (k : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ i' : Fin n, if i' < i then k i' else 0

/-- Definitional unfolding of `globalOffset`. -/
theorem globalOffset_def {n : ℕ} :
    @globalOffset n = fun k i ↦ ∑ i' : Fin n, if i' < i then k i' else 0 := by rfl

/-- Pointwise evaluation of `globalOffset`. -/
@[simp, grind =] theorem globalOffset_apply {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    globalOffset k i = ∑ i' : Fin n, if i' < i then k i' else 0 := by rfl

private lemma globalOffset_add_eq_sum {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    globalOffset k i + k i = ∑ i' : Fin n, if i' ≤ i then k i' else 0 := by
  rw [globalOffset_apply, show k i = ∑ i' : Fin n, if i' = i then k i' else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rcases lt_trichotomy i' i with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [h.ne.symm, h.not_gt, h.not_ge]

private lemma globalOffset_add_le_of_lt {n : ℕ} (k : Fin n → ℕ) {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    globalOffset k i₁ + k i₁ ≤ globalOffset k i₂ := by
  rw [globalOffset_add_eq_sum, globalOffset_apply]
  exact Finset.sum_le_sum fun i' _ ↦ by
    split_ifs with h1 h2 <;>
      [exact le_rfl; exact absurd (h1.trans_lt h) h2; exact Nat.zero_le _; exact le_rfl]

private lemma globalOffset_add_lt_sum {n : ℕ} (k : Fin n → ℕ) {i : Fin n} {j : ℕ}
    (hj : j < k i) : globalOffset k i + j < ∑ i' : Fin n, k i' := by
  have hle : globalOffset k i + k i ≤ ∑ i' : Fin n, k i' := by
    rw [globalOffset_add_eq_sum]; exact Finset.sum_le_sum fun i' _ ↦ by split_ifs <;> simp
  omega

private lemma flatMap_globalOffset_eq_range {n : ℕ} (k : Fin n → ℕ) :
    ((List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (k i) ↦ globalOffset k i + j.1) =
      List.range (∑ i : Fin n, k i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let k' : Fin n → ℕ := fun i ↦ k i.castSucc
    have hfin : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
      refine List.ext_getElem (by simp) fun m hm1 _ ↦ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (List.length_finRange ▸ hm1)) with hm | rfl
      · simp [List.getElem_append_left, hm]
      · simp [List.getElem_append_right, Fin.last]
    have hc : ∀ i : Fin n, globalOffset k i.castSucc = globalOffset k' i := fun i ↦ by
      rw [globalOffset_apply, globalOffset_apply, Fin.sum_univ_castSucc]
      simp [k', not_lt.mpr (Fin.le_last _), Fin.castSucc_lt_castSucc_iff]
    rw [hfin, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    simp_rw [hc]
    rw [ih k', show (List.ofFn fun j : Fin (k (Fin.last n)) ↦
          globalOffset k (Fin.last n) + j.1) =
        (List.range (k (Fin.last n))).map (globalOffset k (Fin.last n) + ·) from
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp,
      show globalOffset k (Fin.last n) = ∑ i : Fin n, k' i by
        rw [globalOffset_apply, Fin.sum_univ_castSucc]; simp [k', Fin.castSucc_lt_last],
      Fin.sum_univ_castSucc, List.range_add]

/-- Canonical step randomness `(k, c)` for `n` parents with tuple `g : Fin n → ℝ × Bool`. -/
def stepNoiseMeasure {n : ℕ} (β : unitInterval) (μ : Measure ℝ) (g : Fin n → ℝ × Bool) :
    Measure ((Fin n → ℕ) × (ℕ → Bool × ℝ)) :=
  (Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)).prod
    (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)

/-- Definitional unfolding of `stepNoiseMeasure`. -/
theorem stepNoiseMeasure_def {n : ℕ} (β : unitInterval) (μ : Measure ℝ) :
    @stepNoiseMeasure n β μ = fun g ↦
      (Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) := by rfl

/-- Pointwise evaluation of `stepNoiseMeasure`. -/
@[simp, grind =] theorem stepNoiseMeasure_apply {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    (g : Fin n → ℝ × Bool) : stepNoiseMeasure β μ g =
      (Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) := by rfl

/-- `stepNoiseMeasure β μ g` is a probability measure. -/
instance instIsProbabilityMeasureStepNoiseMeasure {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (g : Fin n → ℝ × Bool) :
    IsProbabilityMeasure (stepNoiseMeasure β μ g) := by
  rw [stepNoiseMeasure_apply]; infer_instance

/-- Deterministic one-step offspring assembly for `MMM` from `(g, k, c)`. -/
def mmmStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ) (c : ℕ → Bool × ℝ) : PopState :=
  (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (k i) ↦
    let off := c (globalOffset k i + j.1); (if off.1 then off.2 else (g i).1, off.1)

/-- Definitional unfolding of `mmmStepFn`. -/
theorem mmmStepFn_def {n : ℕ} : @mmmStepFn n = fun g k c ↦ (List.finRange n).flatMap fun i ↦
    List.ofFn fun j : Fin (k i) ↦ let off := c (globalOffset k i + j.1)
      (if off.1 then off.2 else (g i).1, off.1) := by rfl

/-- Pointwise evaluation of `mmmStepFn`. -/
@[simp, grind =] theorem mmmStepFn_apply {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) : mmmStepFn g k c = (List.finRange n).flatMap fun i ↦ List.ofFn
      fun j : Fin (k i) ↦ let off := c (globalOffset k i + j.1)
        (if off.1 then off.2 else (g i).1, off.1) := by rfl

/-- Deterministic one-step offspring assembly for `FMM` from `(g, k, c)`. -/
def fmmStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ) (c : ℕ → Bool × ℝ) : PopState :=
  fmmReduce (mmmStepFn g k c)

/-- Definitional unfolding of `fmmStepFn`. -/
theorem fmmStepFn_def {n : ℕ} : @fmmStepFn n = fun g k c ↦ fmmReduce (mmmStepFn g k c) := by rfl

/-- Pointwise evaluation of `fmmStepFn`. -/
@[simp, grind =] theorem fmmStepFn_apply {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) : fmmStepFn g k c = fmmReduce (mmmStepFn g k c) := by rfl

/-- Total `MMM` population size after one step equals `∑ i, k i`. -/
theorem popSize_mmmStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ) (c : ℕ → Bool × ℝ) :
    popSize (mmmStepFn g k c) = ∑ i : Fin n, k i := by
  rw [popSize_apply, mmmStepFn_apply, List.length_flatMap]
  simp only [List.length_ofFn]; rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- Positivity of `FMM` population size after one step is equivalent to `0 < ∑ i, k i`. -/
theorem popSize_fmmStepFn_pos_iff {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) : 0 < popSize (fmmStepFn g k c) ↔ 0 < ∑ i : Fin n, k i := by
  rw [fmmStepFn_apply, popSize_fmmReduce_pos_iff, popSize_mmmStepFn]

private lemma filter_mut_mmmStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) :
    (mmmStepFn g k c).filter (·.2) =
      ((List.range (∑ i : Fin n, k i)).filter fun m ↦ (c m).1).map fun m ↦ ((c m).2, true) := by
  rw [mmmStepFn_apply, List.filter_flatMap, ← flatMap_globalOffset_eq_range k,
    List.filter_flatMap, List.map_flatMap]
  congr 1; funext i
  rw [List.ofFn_eq_map, List.filter_map, List.ofFn_eq_map, List.filter_map, List.map_map]
  refine List.map_congr_left fun j hj ↦ ?_
  have htrue : (c (globalOffset k i + j.1)).1 = true := (List.mem_filter.mp hj).2
  simp only [Function.comp_def, htrue, ↓reduceIte]

/-- Exact offspring-index representation of `countMutantsIn S (mmmStepFn g k c)`. -/
theorem countMutantsIn_mmmStepFn {n : ℕ} (S : Set ℝ) [DecidablePred (· ∈ S)]
    (g : Fin n → ℝ × Bool) (k : Fin n → ℕ) (c : ℕ → Bool × ℝ) :
    countMutantsIn S (mmmStepFn g k c) =
      ((Finset.range (∑ i : Fin n, k i)).filter fun m ↦
        (c m).1 && decide ((c m).2 ∈ S)).card := by
  rw [countMutantsIn_apply,
    show (mmmStepFn g k c).filter (fun u ↦ u.2 && decide (u.1 ∈ S)) =
        ((mmmStepFn g k c).filter (·.2)).filter (fun u ↦ decide (u.1 ∈ S)) from by
      rw [List.filter_filter]; congr 1; funext u; simp [Bool.and_comm],
    filter_mut_mmmStepFn, List.filter_map, List.length_map]
  change (((List.range (∑ i : Fin n, k i)).filter fun m ↦ (c m).1).filter
      (fun m ↦ decide ((c m).2 ∈ S))).length = _
  rw [show ((List.range (∑ i : Fin n, k i)).filter fun m ↦ (c m).1).filter
        (fun m ↦ decide ((c m).2 ∈ S)) =
        (List.range (∑ i : Fin n, k i)).filter (fun m ↦ (c m).1 && decide ((c m).2 ∈ S)) from by
      rw [List.filter_filter]; congr 1; funext m; simp [Bool.and_comm],
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range]

/-- For `x ≥ 0`, `x < maxMutant (mmmStepFn g k c)` iff `0 < countMutantsIn (Set.Ioi x)`. -/
theorem lt_maxMutant_mmmStepFn_iff {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) {x : ℝ} (hx : 0 ≤ x) [DecidablePred (· ∈ Set.Ioi x)] :
    x < maxMutant (mmmStepFn g k c) ↔ 0 < countMutantsIn (Set.Ioi x) (mmmStepFn g k c) := by
  rw [lt_maxMutant_iff hx, countMutantsIn_apply, List.length_pos_iff_exists_mem]
  simp [List.mem_filter, Set.mem_Ioi]

/-- For `x ≥ 0`, `x < maxMutant (fmmStepFn g k c)` iff `x < maxMutant (mmmStepFn g k c)`. -/
theorem lt_maxMutant_fmmStepFn_iff {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) {x : ℝ} (hx : 0 ≤ x) :
    x < maxMutant (fmmStepFn g k c) ↔ x < maxMutant (mmmStepFn g k c) :=
  lt_maxMutant_fmmReduce_iff (mmmStepFn g k c) hx

/-- Whenever at least one offspring is born (`0 < popSize`), the very first random draw `c 0`
lower-bounds `maxMutant` in `MMM`. -/
theorem firstOffspring_le_maxMutant_mmmStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) (hpos : 0 < popSize (mmmStepFn g k c)) :
    (if (c 0).1 then (c 0).2 else 0) ≤ maxMutant (mmmStepFn g k c) := by
  cases h0 : (c 0).1
  · exact maxMutant_nonneg _
  · simp only [↓reduceIte]; rw [popSize_mmmStepFn] at hpos
    rw [maxMutant_apply, filter_mut_mmmStepFn]
    exact le_foldr_max_of_mem (List.mem_map.mpr ⟨((c 0).2, true),
      List.mem_map.mpr ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr hpos, h0⟩, rfl⟩, rfl⟩)

/-- Whenever at least one offspring is born (`0 < popSize`), the very first random draw `c 0`
lower-bounds `maxMutant` in `FMM`. -/
theorem firstOffspring_le_maxMutant_fmmStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) (hpos : 0 < popSize (fmmStepFn g k c)) :
    (if (c 0).1 then (c 0).2 else 0) ≤ maxMutant (fmmStepFn g k c) := by
  rw [fmmStepFn_apply, popSize_fmmReduce_pos_iff, popSize_mmmStepFn] at hpos
  cases h0 : (c 0).1
  · exact maxMutant_nonneg _
  · simp only [↓reduceIte, fmmStepFn_apply]
    have hmut : ((c 0).2, true) ∈ (mmmStepFn g k c).filter (·.2) := by
      rw [filter_mut_mmmStepFn]
      exact List.mem_map.mpr ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr hpos, h0⟩, rfl⟩
    exact le_maxMutant_fmmReduce_of_mem (List.mem_filter.mp hmut).1 rfl

private noncomputable def stepCountKernel (n : ℕ) : Kernel (Fin n → ℝ × Bool) (Fin n → ℕ) where
  toFun g := Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)
  measurable' := TauCeti.Probability.measurable_pi_poissonMeasure.comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).real_toNNReal)

private instance instIsMarkovKernelStepCountKernel (n : ℕ) :
    IsMarkovKernel (stepCountKernel n) :=
  ⟨fun _ ↦ by
    change IsProbabilityMeasure (Measure.pi fun i : Fin n ↦ poissonMeasure _); infer_instance⟩

private noncomputable def stepNoiseKernel (n : ℕ) (β : unitInterval) (μ : Measure ℝ) :
    Kernel (Fin n → ℝ × Bool) ((Fin n → ℕ) × (ℕ → Bool × ℝ)) :=
  (stepCountKernel n) ×ₖ Kernel.const _ (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)

private instance instIsMarkovKernelStepNoiseKernel (n : ℕ) (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsMarkovKernel (stepNoiseKernel n β μ) :=
  Kernel.IsMarkovKernel.prod _ _

private lemma measurable_flatMap_ofFn {X : Type*} [MeasurableSpace X] {n : ℕ} (k : Fin n → ℕ)
    (f : ∀ i : Fin n, Fin (k i) → X → ℝ × Bool) (hf : ∀ i j, Measurable (f i j)) :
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

private lemma measurable_mmmStepFn (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ × Bool) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦
      mmmStepFn p.1 p.2.1 p.2.2) := by
  refine Measurable.comp (g := fun q : ((Fin n → ℝ × Bool) × (ℕ → Bool × ℝ)) × (Fin n → ℕ) ↦
      mmmStepFn q.1.1 q.2 q.1.2) ?_ ((measurable_fst.prodMk
    (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd))
  refine measurable_from_prod_countable_left fun k ↦ measurable_flatMap_ofFn k
    (fun i j (gc : (Fin n → ℝ × Bool) × (ℕ → Bool × ℝ)) ↦
      let off := gc.2 (globalOffset k i + j.1); (if off.1 then off.2 else (gc.1 i).1, off.1))
    fun i j ↦ ?_
  have hbool : Measurable (fun gc : (Fin n → ℝ × Bool) × (ℕ → Bool × ℝ) ↦
      (gc.2 (globalOffset k i + j.1)).1) :=
    measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
  exact (Measurable.ite ((measurableSet_singleton true).preimage hbool)
    (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
    (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk hbool

/-- One-step Markov kernel for the Multiple Mutant Model (`MMM`). -/
def mmmStepKernel (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Kernel PopState PopState where
  toFun s := (stepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
    (fun p ↦ mmmStepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2)
  measurable' := by
    let tk (n : ℕ) : Kernel (Fin n → ℝ × Bool) PopState :=
      (Kernel.id ×ₖ stepNoiseKernel n β μ).map
        (fun p : (Fin n → ℝ × Bool) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦ mmmStepFn p.1 p.2.1 p.2.2)
    refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
    rw [show (fun g : Fin n → ℝ × Bool ↦ (stepNoiseMeasure β μ
        (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i])).map
          (fun p ↦ mmmStepFn (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i]) p.1 p.2)) =
        tk n from funext fun g ↦ by
      have hcast : ∀ {m : ℕ} (h : m = n) (g' : Fin n → ℝ × Bool),
          tk m (fun i : Fin m ↦ g' (Fin.cast h i)) = tk n g' := fun h _ ↦ by subst h; rfl
      rw [show (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i]) =
          fun i ↦ g (Fin.cast List.length_ofFn i) from
        funext fun i ↦ by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl,
        ← hcast List.length_ofFn g, Kernel.map_apply _ (measurable_mmmStepFn _),
        Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, stepNoiseKernel,
        Kernel.prod_apply, stepNoiseMeasure_apply,
        Measure.map_map (measurable_mmmStepFn _) measurable_prodMk_left]; rfl]
    exact (tk n).measurable

/-- Definitional unfolding of `mmmStepKernel`. -/
theorem mmmStepKernel_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ⇑(mmmStepKernel β μ) = fun s ↦ (stepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
      (fun p ↦ mmmStepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2) := by rfl

/-- Pointwise evaluation of `mmmStepKernel`. -/
@[simp, grind =] theorem mmmStepKernel_apply (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) : mmmStepKernel β μ s =
      (stepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
        (fun p ↦ mmmStepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2) := by rfl

/-- `mmmStepKernel β μ` is a Markov kernel. -/
instance instIsMarkovKernelMmmStepKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsMarkovKernel (mmmStepKernel β μ) :=
  ⟨fun s ↦ by rw [mmmStepKernel_apply]; exact instIsProbabilityMeasureMap⟩

/-- One-step Markov kernel for the Fittest Mutant Model (`FMM`). -/
def fmmStepKernel (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Kernel PopState PopState := (mmmStepKernel β μ).map fmmReduce

/-- Definitional unfolding of `fmmStepKernel`. -/
theorem fmmStepKernel_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    fmmStepKernel β μ = (mmmStepKernel β μ).map fmmReduce := by rfl

/-- Pointwise relation `fmmStepKernel β μ s = (mmmStepKernel β μ s).map fmmReduce`. -/
theorem fmmStepKernel_eq_map_fmmReduce (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) :
    fmmStepKernel β μ s = (mmmStepKernel β μ s).map fmmReduce := by
  rw [fmmStepKernel_def, Kernel.map_apply _ measurable_fmmReduce s]

/-- Pointwise evaluation of `fmmStepKernel` in terms of `stepNoiseMeasure` and `fmmStepFn`. -/
@[simp, grind =] theorem fmmStepKernel_apply (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) :
    fmmStepKernel β μ s = (stepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
      (fun p ↦ fmmStepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2) := by
  have hm : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      mmmStepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
    (measurable_mmmStepFn s.length).comp measurable_prodMk_left
  rw [fmmStepKernel_eq_map_fmmReduce, mmmStepKernel_apply,
    Measure.map_map measurable_fmmReduce hm]; rfl

/-- `fmmStepKernel β μ` is a Markov kernel. -/
instance instIsMarkovKernelFmmStepKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsMarkovKernel (fmmStepKernel β μ) := by
  rw [fmmStepKernel_def]; exact Kernel.IsMarkovKernel.map _ measurable_fmmReduce

/-- Deterministic one-step `MMM` assembly from independent per-parent `(k_i, c_i)` streams. -/
def mmmIndepStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (ind : Fin n → ℕ × (ℕ → Bool × ℝ)) :
    PopState :=
  (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (ind i).1 ↦
    let off := (ind i).2 j.1; (if off.1 then off.2 else (g i).1, off.1)

/-- Definitional unfolding of `mmmIndepStepFn`. -/
theorem mmmIndepStepFn_def {n : ℕ} : @mmmIndepStepFn n = fun g ind ↦ (List.finRange n).flatMap
    fun i ↦ List.ofFn fun j : Fin (ind i).1 ↦
      let off := (ind i).2 j.1; (if off.1 then off.2 else (g i).1, off.1) := by rfl

/-- Pointwise evaluation of `mmmIndepStepFn`. -/
@[simp, grind =] theorem mmmIndepStepFn_apply {n : ℕ} (g : Fin n → ℝ × Bool)
    (ind : Fin n → ℕ × (ℕ → Bool × ℝ)) : mmmIndepStepFn g ind = (List.finRange n).flatMap
      fun i ↦ List.ofFn fun j : Fin (ind i).1 ↦
        let off := (ind i).2 j.1; (if off.1 then off.2 else (g i).1, off.1) := by rfl

/-- Deterministic one-step `FMM` assembly from independent per-parent `(k_i, c_i)` streams. -/
def fmmIndepStepFn {n : ℕ} (g : Fin n → ℝ × Bool) (ind : Fin n → ℕ × (ℕ → Bool × ℝ)) :
    PopState := fmmReduce (mmmIndepStepFn g ind)

/-- Definitional unfolding of `fmmIndepStepFn`. -/
theorem fmmIndepStepFn_def {n : ℕ} :
    @fmmIndepStepFn n = fun g ind ↦ fmmReduce (mmmIndepStepFn g ind) := by rfl

/-- Pointwise evaluation of `fmmIndepStepFn`. -/
@[simp, grind =] theorem fmmIndepStepFn_apply {n : ℕ} (g : Fin n → ℝ × Bool)
    (ind : Fin n → ℕ × (ℕ → Bool × ℝ)) :
    fmmIndepStepFn g ind = fmmReduce (mmmIndepStepFn g ind) := by rfl

private def offspringIndex {n : ℕ} (k : Fin n → ℕ) (p : Fin n × ℕ) : ℕ :=
  if p.2 < k p.1 then globalOffset k p.1 + p.2
  else (∑ i : Fin n, k i) + (p.1.1 + n * (p.2 - k p.1))

private lemma offspringIndex_injective {n : ℕ} (k : Fin n → ℕ) :
    Function.Injective (offspringIndex k) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq; dsimp only [offspringIndex] at heq
  by_cases h1 : j₁ < k i₁ <;> by_cases h2 : j₂ < k i₂ <;> simp only [h1, h2, ↓reduceIte] at heq
  · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := globalOffset_add_le_of_lt k hlt; omega
    · simp [show j₁ = j₂ by omega]
    · have := globalOffset_add_le_of_lt k hgt; omega
  · have := globalOffset_add_lt_sum k h1; omega
  · have := globalOffset_add_lt_sum k h2; omega
  · have hrem : i₁.1 + n * (j₁ - k i₁) = i₂.1 + n * (j₂ - k i₂) := by omega
    obtain rfl : i₁ = i₂ := Fin.ext <| by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2]
        using congrArg (· % n) hrem
    have hn : 0 < n := Fin.pos i₁
    have hq : j₁ - k i₁ = j₂ - k i₁ := by have := congrArg (· / n) hrem; nlinarith
    simp [show j₁ = j₂ by omega]

private lemma measurable_mmmIndepStepFn {n : ℕ} (g : Fin n → ℝ × Bool) :
    Measurable (mmmIndepStepFn g) := by
  refine Measurable.comp (g := fun p : (Fin n → ℕ) × (Fin n → ℕ → Bool × ℝ) ↦
      (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (p.1 i) ↦
        let off := p.2 i j.1; (if off.1 then off.2 else (g i).1, off.1)) ?_
    ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)))
  refine measurable_from_prod_countable_right fun k ↦ measurable_flatMap_ofFn k
    (fun i j (cs : Fin n → ℕ → Bool × ℝ) ↦
      let off := cs i j.1; (if off.1 then off.2 else (g i).1, off.1)) fun i j ↦ ?_
  have hbool : Measurable (fun cs : Fin n → ℕ → Bool × ℝ ↦ (cs i j.1).1) :=
    measurable_fst.comp ((measurable_pi_apply j.1).comp (measurable_pi_apply i))
  exact (Measurable.ite ((measurableSet_singleton true).preimage hbool)
    (measurable_snd.comp ((measurable_pi_apply j.1).comp (measurable_pi_apply i)))
    measurable_const).prodMk hbool

private def splitOffspring (n : ℕ) :
    ((Fin n → ℕ) × (ℕ → Bool × ℝ)) → (Fin n → ℕ × (ℕ → Bool × ℝ)) :=
  fun p i ↦ (p.1 i, fun j ↦ p.2 (offspringIndex p.1 (i, j)))

private lemma measurable_splitOffspring (n : ℕ) : Measurable (splitOffspring n) :=
  measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun j ↦
      measurable_from_prod_countable_right fun k ↦ measurable_pi_apply (offspringIndex k (i, j)))

private lemma stepNoiseMeasure_map_offspringIndex {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (g : Fin n → ℝ × Bool) :
    (stepNoiseMeasure β μ g).map (splitOffspring n) =
      Measure.pi fun i : Fin n ↦ (poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) := by
  let Q : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [stepNoiseMeasure_apply, Measure.map_apply (measurable_splitOffspring n)
    (MeasurableSet.univ_pi hS), Measure.prod_apply
    ((MeasurableSet.univ_pi hS).preimage (measurable_splitOffspring n))]
  have hinner : ∀ k : Fin n → ℕ,
      Q (Prod.mk k ⁻¹' (splitOffspring n ⁻¹' Set.univ.pi S)) = ∏ i, Q (Prod.mk (k i) ⁻¹' S i) :=
    fun k ↦ by
      let ψ : (ℕ → Bool × ℝ) → (Fin n → ℕ → Bool × ℝ) := fun c i j ↦ c (offspringIndex k (i, j))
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
        rw [show ψ = cur ∘ (fun c p ↦ c (offspringIndex k p)) from rfl,
          ← Measure.map_map hcur (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _),
          Measure.map_infinitePi_infinitePi_of_inj (offspringIndex_injective k), ← hmap_cur,
          Measure.map_map hcur (measurable_pi_iff.mpr fun p ↦
            (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))]
        change (Measure.infinitePi fun _ : Fin n ↦ Q).map id = _
        rw [Measure.map_id, Measure.infinitePi_eq_pi]
      rw [show Prod.mk k ⁻¹' (splitOffspring n ⁻¹' Set.univ.pi S) =
          ψ ⁻¹' (Set.univ.pi fun i ↦ Prod.mk (k i) ⁻¹' S i) by ext c; simp [splitOffspring, ψ],
        ← Measure.map_apply hψ
          (MeasurableSet.univ_pi fun i ↦ (hS i).preimage measurable_prodMk_left),
        hψ_law, Measure.pi_pi]
  rw [lintegral_congr hinner, TauCeti.lintegral_fintype_prod_eq_prod
    (fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1))
    (f := fun i k_i ↦ Q (Prod.mk k_i ⁻¹' S i)) (fun _ ↦ Measurable.of_discrete)]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hS i)).symm

/-- Equivalence between the global-offspring `MMM` step kernel and the product over independent
individuals `(poissonMeasure _).prod (Measure.infinitePi _)`. -/
theorem mmmStepKernel_eq_pi_bind (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : PopState) :
    mmmStepKernel β μ s = (Measure.pi fun i : Fin s.length ↦
        (poissonMeasure (Real.toNNReal s[i].1)).prod
          (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)).map
        (mmmIndepStepFn fun i : Fin s.length ↦ s[i]) := by
  let g := fun i : Fin s.length ↦ s[i]
  have hcomp : mmmIndepStepFn g ∘ splitOffspring s.length = fun p ↦ mmmStepFn g p.1 p.2 := by
    funext ⟨k, c⟩; simp only [Function.comp_def, mmmIndepStepFn_apply, mmmStepFn_apply,
      splitOffspring]; congr 1; funext i; congr 1; funext j; simp [offspringIndex, j.2]
  rw [← stepNoiseMeasure_map_offspringIndex β μ g,
    Measure.map_map (measurable_mmmIndepStepFn g) (measurable_splitOffspring s.length), hcomp,
    mmmStepKernel_apply]

/-- Equivalence between the global-offspring `FMM` step kernel and the product over independent
individuals `(poissonMeasure _).prod (Measure.infinitePi _)`. -/
theorem fmmStepKernel_eq_pi_bind (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : PopState) :
    fmmStepKernel β μ s = (Measure.pi fun i : Fin s.length ↦
        (poissonMeasure (Real.toNNReal s[i].1)).prod
          (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)).map
        (fmmIndepStepFn fun i : Fin s.length ↦ s[i]) := by
  rw [fmmStepKernel_eq_map_fmmReduce, mmmStepKernel_eq_pi_bind,
    Measure.map_map measurable_fmmReduce (measurable_mmmIndepStepFn _)]; rfl

/-- Canonical path law of the Fittest Mutant Model (`FMM`) starting from a single individual of
fitness `f`. -/
def fmmLaw (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    Measure (ℕ → PopState) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac [(f, false)]) (fmmStepKernel β μ)

/-- Definitional unfolding of `fmmLaw`. -/
theorem fmmLaw_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    fmmLaw β μ f = TauCeti.Probability.markovChainLaw
      (Measure.dirac [(f, false)]) (fmmStepKernel β μ) := by rfl

/-- Pointwise evaluation of `fmmLaw`. -/
@[simp, grind =] theorem fmmLaw_apply (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) : fmmLaw β μ f = TauCeti.Probability.markovChainLaw
      (Measure.dirac [(f, false)]) (fmmStepKernel β μ) := by rfl

/-- `fmmLaw β μ f` is a probability measure. -/
instance instIsProbabilityMeasureFmmLaw (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) :
    IsProbabilityMeasure (fmmLaw β μ f) := by rw [fmmLaw_apply]; infer_instance

/-- Canonical path law of the Multiple Mutant Model (`MMM`) starting from a single individual of
fitness `f`. -/
def mmmLaw (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    Measure (ℕ → PopState) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac [(f, false)]) (mmmStepKernel β μ)

/-- Definitional unfolding of `mmmLaw`. -/
theorem mmmLaw_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    mmmLaw β μ f = TauCeti.Probability.markovChainLaw
      (Measure.dirac [(f, false)]) (mmmStepKernel β μ) := by rfl

/-- Pointwise evaluation of `mmmLaw`. -/
@[simp, grind =] theorem mmmLaw_apply (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) : mmmLaw β μ f = TauCeti.Probability.markovChainLaw
      (Measure.dirac [(f, false)]) (mmmStepKernel β μ) := by rfl

/-- `mmmLaw β μ f` is a probability measure. -/
instance instIsProbabilityMeasureMmmLaw (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) :
    IsProbabilityMeasure (mmmLaw β μ f) := by rw [mmmLaw_apply]; infer_instance

end StepKernels

/-! ### 4. `Th:thmmut`, `Re:Zm`, `Th:Wa`, and `Th:Wun` -/

section OneStepAndUnbounded

private lemma stepNoiseMeasure_map_sum_offspring (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) :
    (stepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
        (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦ (∑ i : Fin s.length, p.1 i, p.2)) =
      (poissonMeasure (Real.toNNReal (totalFitness s))).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) := by
  have hsum_rate : (∑ i : Fin s.length, Real.toNNReal s[i].1) =
      Real.toNNReal (totalFitness s) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, Real.coe_toNNReal', Real.coe_toNNReal _ (totalFitness_nonneg s)]
    rw [totalFitness_apply]
    conv_rhs => rw [← List.ofFn_getElem (xs := s), List.map_ofFn, List.sum_ofFn]
    rfl
  rw [stepNoiseMeasure_apply]
  change (Measure.prod _ _).map (Prod.map (fun k : Fin s.length → ℕ ↦ ∑ i, k i) id) = _
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id,
    TauCeti.Probability.map_sum_pi_poissonMeasure, hsum_rate]

private lemma mutStepLaw_real_true_prod (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {S : Set ℝ} :
    (mutStepLaw β μ).real (({true} : Set Bool) ×ˢ S) = (β : ℝ) * μ.real S := by
  rw [mutStepLaw_apply, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real_def, ← Measure.real_def, bernoulliMeasure_real_apply_of_mem_of_notMem β
      (measurableSet_singleton true) rfl (by simp)]

/-- Joint independent Poisson law for mutant counts across any finite measurable partition
`f : ℝ → ι` under one step of `MMM`. -/
theorem hasLaw_countMutantsIn_partition_mmmStepKernel {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) (f : ℝ → ι) (hf : Measurable f)
    [∀ i : ι, DecidablePred (· ∈ f ⁻¹' {i})] :
    HasLaw (fun s' i ↦ countMutantsIn (f ⁻¹' {i}) s')
      (Measure.pi fun i : ι ↦
        poissonMeasure (Real.toNNReal ((β : ℝ) * totalFitness s * μ.real (f ⁻¹' {i}))))
      (mmmStepKernel β μ s) := by
  classical
  have hm_vec : Measurable (fun (s' : PopState) (i : ι) ↦ countMutantsIn (f ⁻¹' {i}) s') :=
    measurable_pi_iff.mpr fun i ↦ measurable_countMutantsIn (hf (measurableSet_singleton i))
  refine ⟨hm_vec.aemeasurable, ?_⟩
  let g : Bool × ℝ → ι ⊕ Unit := fun u ↦ if u.1 then Sum.inl (f u.2) else Sum.inr ()
  have hg : Measurable g :=
    Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
      (measurable_inl.comp (hf.comp measurable_snd)) measurable_const
  let : MeasurableSingletonClass (ι ⊕ Unit) := ⟨fun o ↦ o.casesOn
    (fun i ↦ by simpa only [Set.image_singleton] using (measurableSet_singleton i).inl_image)
    (fun u ↦ by simpa only [Set.image_singleton] using (measurableSet_singleton u).inr_image)⟩
  have hproj := congrArg (Measure.map fun h : ι ⊕ Unit → ℕ ↦ fun i : ι ↦ h (Sum.inl i))
    (partitionThinning_poissonMeasure (Real.toNNReal (totalFitness s)) (mutStepLaw β μ) g hg)
  have hm_map : Measurable (fun h : ι ⊕ Unit → ℕ ↦ fun i : ι ↦ h (Sum.inl i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)
  let r_o : ι ⊕ Unit → ℝ≥0 := fun o ↦ ⟨(mutStepLaw β μ).real (g ⁻¹' {o}), measureReal_nonneg⟩
  have hpi_proj : (Measure.pi fun o ↦ poissonMeasure (Real.toNNReal (totalFitness s) * r_o o)).map
        (fun h : ι ⊕ Unit → ℕ ↦ fun i : ι ↦ h (Sum.inl i)) =
      Measure.pi fun i : ι ↦
        poissonMeasure (Real.toNNReal ((β : ℝ) * totalFitness s * μ.real (f ⁻¹' {i}))) := by
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.map_apply hm_map (MeasurableSet.univ_pi hS),
      show (fun h : ι ⊕ Unit → ℕ ↦ fun i : ι ↦ h (Sum.inl i)) ⁻¹' Set.univ.pi S =
        Set.univ.pi (Sum.elim S fun _ ↦ Set.univ) by ext h; simp [Set.mem_pi, Sum.forall],
      Measure.pi_pi, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, measure_univ, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 2; apply NNReal.coe_injective
    have hg_pre : g ⁻¹' {Sum.inl i} = ({true} : Set Bool) ×ˢ (f ⁻¹' {i}) := by
      ext ⟨b, x⟩; cases b <;> simp [g]
    rw [NNReal.coe_mul, show (r_o (Sum.inl i) : ℝ) = (mutStepLaw β μ).real (g ⁻¹' {Sum.inl i})
      from rfl, hg_pre, mutStepLaw_real_true_prod β μ,
      Real.coe_toNNReal _ (totalFitness_nonneg s), Real.coe_toNNReal _ (mul_nonneg (mul_nonneg
        (unitInterval.nonneg β) (totalFitness_nonneg s)) measureReal_nonneg)]; ring
  have hm_filt : Measurable (fun z : ℕ × (ℕ → Bool × ℝ) ↦ fun o : ι ⊕ Unit ↦
      ((Finset.range z.1).filter fun j ↦ g (z.2 j) = o).card) := by
    refine measurable_pi_iff.mpr fun o ↦ measurable_from_prod_countable_right fun k ↦ ?_
    simp_rw [Finset.card_filter]
    exact Finset.measurable_sum (Finset.range k) fun j _ ↦
      Measurable.ite ((measurableSet_singleton o).preimage (hg.comp (measurable_pi_apply j)))
        measurable_const measurable_const
  change _ = (Measure.pi fun o ↦ poissonMeasure (Real.toNNReal (totalFitness s) * r_o o)).map _
    at hproj
  rw [hpi_proj, Measure.map_map hm_map hm_filt] at hproj
  have hcomp_l : ((fun s' i ↦ countMutantsIn (f ⁻¹' {i}) s') ∘
        fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
          mmmStepFn (fun j : Fin s.length ↦ s[j]) p.1 p.2) =
      ((fun h : ι ⊕ Unit → ℕ ↦ fun i : ι ↦ h (Sum.inl i)) ∘
        (fun z : ℕ × (ℕ → Bool × ℝ) ↦ fun o : ι ⊕ Unit ↦
          ((Finset.range z.1).filter fun j ↦ g (z.2 j) = o).card)) ∘
        (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦ (∑ j : Fin s.length, p.1 j, p.2)) := by
    funext ⟨k, c⟩ i; simp only [Function.comp_def, countMutantsIn_mmmStepFn]
    congr 1; ext m; cases hb : (c m).1 <;> simp [g, hb]
  have hm_sum : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      (∑ j : Fin s.length, p.1 j, p.2)) :=
    ((Measurable.of_discrete (f := fun k : Fin s.length → ℕ ↦ ∑ j : Fin s.length, k j)).comp
      measurable_fst).prodMk measurable_snd
  have hm_step : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      mmmStepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
    (measurable_mmmStepFn s.length).comp measurable_prodMk_left
  rw [mmmStepKernel_apply, Measure.map_map hm_vec hm_step, hcomp_l,
    ← Measure.map_map (hm_map.comp hm_filt) hm_sum, stepNoiseMeasure_map_sum_offspring]
  exact hproj

/-- Exact Poisson law for the mutant count `countMutantsIn S` under one step of `MMM`. -/
theorem hasLaw_countMutantsIn_mmmStepKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    HasLaw (countMutantsIn S)
      (poissonMeasure (Real.toNNReal ((β : ℝ) * totalFitness s * μ.real S)))
      (mmmStepKernel β μ s) := by
  classical
  let f : ℝ → Bool := fun x ↦ if x ∈ S then true else false
  have hpre : f ⁻¹' {true} = S := by ext x; simp [f]
  have hev := (measurePreserving_eval (fun i : Bool ↦ poissonMeasure
    (Real.toNNReal ((β : ℝ) * totalFitness s * μ.real (f ⁻¹' {i})))) true).hasLaw.comp
    (hasLaw_countMutantsIn_partition_mmmStepKernel β μ s f
      (Measurable.ite hS measurable_const measurable_const))
  have hfun : (fun s' ↦ countMutantsIn (f ⁻¹' {true}) s') = countMutantsIn S := by
    funext s'; rw [countMutantsIn_eq_sum, countMutantsIn_eq_sum, hpre]
  rw [hpre] at hev; exact hfun ▸ hev

private lemma mmmStepKernel_real_countMutantsIn_preimage (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (T : Set ℕ) :
    (mmmStepKernel β μ s).real (countMutantsIn S ⁻¹' T) =
      (poissonMeasure (Real.toNNReal ((β : ℝ) * totalFitness s * μ.real S))).real T := by
  rw [← map_measureReal_apply (measurable_countMutantsIn hS) MeasurableSet.of_discrete,
    (hasLaw_countMutantsIn_mmmStepKernel β μ s hS).map_eq]

private lemma poissonMeasure_real_set (r : ℝ≥0) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    (poissonMeasure r).real S = Real.exp (-(r : ℝ)) *
      ∑' n : ℕ, if n ∈ S then (r : ℝ) ^ n / (Nat.factorial n : ℝ) else 0 := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet S),
    integral_poissonMeasure, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_; by_cases hn : n ∈ S <;> simp [hn, mul_div_assoc]

/-- `Th:thmmut` (`Eq:bY`): tail probability of `countMutantsIn (Set.Ioc a b)` under one `MMM`
step (`K : ℝ`). -/
theorem thmmut_prob_gt (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : PopState)
    (a b K : ℝ) [DecidablePred (· ∈ Set.Ioc a b)] :
    (mmmStepKernel β μ s).real {s' | K < (countMutantsIn (Set.Ioc a b) s' : ℝ)} =
      Real.exp (-((β : ℝ) * totalFitness s * μ.real (Set.Ioc a b))) *
        ∑' n : ℕ, if K < (n : ℝ) then
            ((β : ℝ) * totalFitness s * μ.real (Set.Ioc a b)) ^ n / (Nat.factorial n : ℝ)
          else 0 := by
  classical
  rw [show {s' : PopState | K < (countMutantsIn (Set.Ioc a b) s' : ℝ)} =
      countMutantsIn (Set.Ioc a b) ⁻¹' {n : ℕ | K < (n : ℝ)} from rfl,
    mmmStepKernel_real_countMutantsIn_preimage β μ s measurableSet_Ioc, poissonMeasure_real_set,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (unitInterval.nonneg β)
      (totalFitness_nonneg s)) measureReal_nonneg)]; rfl

/-- Natural-threshold `Th:thmmut` (`Eq:bY`):
`P(Z > K) = e^{-Y p} ∑' k, (Y p)^(K+1+k)/(K+1+k)!`. -/
theorem thmmut_prob_gt_nat (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : PopState) (a b : ℝ) (K : ℕ) [DecidablePred (· ∈ Set.Ioc a b)] :
    (mmmStepKernel β μ s).real {s' | K < countMutantsIn (Set.Ioc a b) s'} =
      Real.exp (-((β : ℝ) * totalFitness s * μ.real (Set.Ioc a b))) *
        ∑' k : ℕ,
          ((β : ℝ) * totalFitness s * μ.real (Set.Ioc a b)) ^ (K + 1 + k) /
            (Nat.factorial (K + 1 + k) : ℝ) := by
  rw [show {s' : PopState | K < countMutantsIn (Set.Ioc a b) s'} =
      {s' : PopState | (K : ℝ) < (countMutantsIn (Set.Ioc a b) s' : ℝ)} by
        ext; simp [Nat.cast_lt], thmmut_prob_gt]
  congr 1; let r := (β : ℝ) * totalFitness s * μ.real (Set.Ioc a b)
  have hr0 : 0 ≤ r :=
    mul_nonneg (mul_nonneg (unitInterval.nonneg β) (totalFitness_nonneg s)) measureReal_nonneg
  have ht : ∀ n : ℕ, 0 ≤ r ^ n / (Nat.factorial n : ℝ) := fun n ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦
      if (K : ℝ) < (n : ℝ) then r ^ n / (Nat.factorial n : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun n ↦ by by_cases hn : (K : ℝ) < n <;> simp [hn, ht n])
      (fun n ↦ by by_cases hn : (K : ℝ) < n <;> simp [hn, ht n])
      (Real.summable_pow_div_factorial r)
  have hsplit := hsum.sum_add_tsum_nat_add (K + 1)
  rw [Finset.sum_eq_zero fun n hn ↦ by
      simp [not_lt.mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))],
    zero_add] at hsplit
  dsimp only [r] at hsplit; rw [← hsplit]; refine tsum_congr fun k ↦ ?_
  simp only [Nat.add_comm k (K + 1), Nat.cast_lt.mpr (show K < K + 1 + k by omega), ↓reduceIte]

/-- `Re:Zm` (`Eq:ZmM`): Markov upper bound on the upper tail of `countMutantsIn S` under one
`MMM` step. -/
theorem reZm_markov (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : PopState)
    {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {K : ℝ} (hK : 0 < K) :
    (mmmStepKernel β μ s).real {s' | K < (countMutantsIn S s' : ℝ)} ≤
      (β : ℝ) * totalFitness s * μ.real S / K := by
  let r := Real.toNNReal ((β : ℝ) * totalFitness s * μ.real S)
  have hr : (r : ℝ) = (β : ℝ) * totalFitness s * μ.real S := Real.coe_toNNReal _
    (mul_nonneg (mul_nonneg (unitInterval.nonneg β) (totalFitness_nonneg s)) measureReal_nonneg)
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  refine (measureReal_mono (s₁ := {s' | K < (countMutantsIn S s' : ℝ)})
      (s₂ := countMutantsIn S ⁻¹' {n : ℕ | K ≤ (n : ℝ)}) fun _ (h : K < _) ↦ h.le).trans ?_
  rw [mmmStepKernel_real_countMutantsIn_preimage β μ s hS _]
  exact ((le_div_iff₀' hK).mpr (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun n : ℕ ↦ Nat.cast_nonneg n) hint K)).trans_eq
    (by rw [TauCeti.Probability.integral_natCast_poissonMeasure, hr])

/-- `Re:Zm` (`Eq:ZmC`): Chebyshev upper bound on the upper tail of `countMutantsIn S` under one
`MMM` step (`Y < K`). -/
theorem reZm_chebyshev (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : PopState)
    {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {K : ℝ}
    (hYK : (β : ℝ) * totalFitness s < K) :
    (mmmStepKernel β μ s).real {s' | K < (countMutantsIn S s' : ℝ)} ≤
        (β : ℝ) * totalFitness s * μ.real S /
          (K - (β : ℝ) * totalFitness s * μ.real S) ^ 2 ∧
      (β : ℝ) * totalFitness s * μ.real S /
          (K - (β : ℝ) * totalFitness s * μ.real S) ^ 2 ≤
        (β : ℝ) * totalFitness s / (K - (β : ℝ) * totalFitness s) ^ 2 := by
  let Y := (β : ℝ) * totalFitness s; let p := μ.real S; let r := Real.toNNReal (Y * p)
  have hY0 : 0 ≤ Y := mul_nonneg (unitInterval.nonneg β) (totalFitness_nonneg s)
  have hYp1 : Y * p ≤ Y := mul_le_of_le_one_right hY0 measureReal_le_one
  have hr : (r : ℝ) = Y * p := Real.coe_toNNReal _ (mul_nonneg hY0 measureReal_nonneg)
  have hmem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)).mpr
      (integrable_sq_poissonMeasure r)
  have hsub : {s' : PopState | K < (countMutantsIn S s' : ℝ)} ⊆ countMutantsIn S ⁻¹'
      {n : ℕ | K - Y * p ≤ |(n : ℝ) - (poissonMeasure r)[fun k : ℕ ↦ (k : ℝ)]|} := by
    intro s' hs'; rw [Set.mem_preimage, Set.mem_ofPred_eq,
      TauCeti.Probability.integral_natCast_poissonMeasure r, hr]
    rw [Set.mem_ofPred_eq] at hs'; linarith [le_abs_self ((countMutantsIn S s' : ℝ) - Y * p)]
  refine ⟨?_, (div_le_div_of_nonneg_right hYp1 (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left hY0 (sq_pos_of_pos (sub_pos.mpr hYK)) (by nlinarith))⟩
  refine (measureReal_mono hsub).trans ?_
  rw [mmmStepKernel_real_countMutantsIn_preimage β μ s hS _]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hmem (by linarith : 0 < K - Y * p))
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
    TauCeti.Probability.variance_natCast_poissonMeasure r, hr] at h2

/-- `Re:Zm` (`Eq:Z0`): exact zero-mutant probability and linear lower bound on `S`. -/
theorem reZm_zero (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : PopState)
    {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    (mmmStepKernel β μ s).real {s' | countMutantsIn S s' = 0} =
        Real.exp (-((β : ℝ) * totalFitness s * μ.real S)) ∧
      1 - (β : ℝ) * totalFitness s * μ.real S ≤
        (mmmStepKernel β μ s).real {s' | countMutantsIn S s' = 0} := by
  have heq : (mmmStepKernel β μ s).real {s' | countMutantsIn S s' = 0} =
      Real.exp (-((β : ℝ) * totalFitness s * μ.real S)) := by
    rw [show {s' : PopState | countMutantsIn S s' = 0} = countMutantsIn S ⁻¹' {0} from rfl,
      mmmStepKernel_real_countMutantsIn_preimage β μ s hS {0},
      TauCeti.Probability.poissonMeasure_real_singleton_zero,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (unitInterval.nonneg β)
        (totalFitness_nonneg s)) measureReal_nonneg)]
  exact ⟨heq, by
    rw [heq]; linarith [Real.add_one_le_exp (-((β : ℝ) * totalFitness s * μ.real S))]⟩

/-- Interval `(a, b]` specialization of `Eq:Z0`: `1 - Y_t G(a) ≤ 1 - Y_t p ≤ P(Z = 0)`. -/
theorem reZm_zero_Ioc (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : PopState)
    (a b : ℝ) [DecidablePred (· ∈ Set.Ioc a b)] :
    (mmmStepKernel β μ s).real {s' | countMutantsIn (Set.Ioc a b) s' = 0} =
        Real.exp (-((β : ℝ) * totalFitness s * μ.real (Set.Ioc a b))) ∧
      1 - (β : ℝ) * totalFitness s * μ.real (Set.Ioi a) ≤
        1 - (β : ℝ) * totalFitness s * μ.real (Set.Ioc a b) ∧
      1 - (β : ℝ) * totalFitness s * μ.real (Set.Ioc a b) ≤
        (mmmStepKernel β μ s).real {s' | countMutantsIn (Set.Ioc a b) s' = 0} := by
  have hz := reZm_zero β μ s (S := Set.Ioc a b) measurableSet_Ioc
  refine ⟨hz.1, ?_, hz.2⟩
  linarith [mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ)
    (Set.Ioc_subset_Ioi_self : Set.Ioc a b ⊆ Set.Ioi a))
    (mul_nonneg (unitInterval.nonneg β) (totalFitness_nonneg s))]

/-- `Th:Wa` for `MMM`: one-step tail probability of `maxMutant`. -/
theorem mmmStepKernel_real_lt_maxMutant (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) {x : ℝ} (hx : 0 ≤ x) :
    (mmmStepKernel β μ s).real {s' | x < maxMutant s'} =
      1 - Real.exp (-((β : ℝ) * totalFitness s * μ.real (Set.Ioi x))) := by
  classical
  have hcompl : {s' : PopState | x < maxMutant s'} =
      ({s' : PopState | countMutantsIn (Set.Ioi x) s' = 0})ᶜ := by
    ext s'; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, lt_maxMutant_iff hx,
      countMutantsIn_apply, List.length_eq_zero_iff, List.filter_eq_nil_iff, Set.mem_Ioi,
      not_forall, not_not, Bool.and_eq_true, decide_eq_true_eq]; tauto
  have hm0 : MeasurableSet {s' : PopState | countMutantsIn (Set.Ioi x) s' = 0} :=
    (measurable_countMutantsIn measurableSet_Ioi) (measurableSet_singleton 0)
  rw [hcompl, probReal_compl_eq_one_sub hm0,
    (reZm_zero β μ s (S := Set.Ioi x) measurableSet_Ioi).1]

/-- `Th:Wa` for `FMM`: one-step tail probability of `maxMutant`. -/
theorem fmmStepKernel_real_lt_maxMutant (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : PopState) {x : ℝ} (hx : 0 ≤ x) :
    (fmmStepKernel β μ s).real {s' | x < maxMutant s'} =
      1 - Real.exp (-((β : ℝ) * totalFitness s * μ.real (Set.Ioi x))) := by
  have hm : MeasurableSet {s' : PopState | x < maxMutant s'} :=
    measurable_maxMutant measurableSet_Ioi
  have hpre : fmmReduce ⁻¹' {s' : PopState | x < maxMutant s'} = {s' | x < maxMutant s'} :=
    Set.ext fun s' ↦ lt_maxMutant_fmmReduce_iff s' hx
  rw [fmmStepKernel_eq_map_fmmReduce, map_measureReal_apply measurable_fmmReduce hm, hpre]
  exact mmmStepKernel_real_lt_maxMutant β μ s hx

private lemma markovChainLaw_real_prefix_inter_succ_lt_maxMutant {κ : Kernel PopState PopState}
    [IsMarkovKernel κ] (β : unitInterval) (μ : Measure ℝ) (f : ℝ)
    (hκ : ∀ s : PopState, ∀ {x : ℝ}, 0 ≤ x → (κ s).real {s' | x < maxMutant s'} =
        1 - Real.exp (-((β : ℝ) * totalFitness s * μ.real (Set.Ioi x))))
    (t : ℕ) {A : Set (Π _ : Finset.Iic t, PopState)} (hA : MeasurableSet A) {x : ℝ} (hx : 0 ≤ x) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac [(f, false)]) κ)
        (Preorder.frestrictLe t ⁻¹' A ∩ {ω | x < maxMutant (ω (t + 1))}) =
      ∫⁻ p in A, ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
        totalFitness (p ⟨t, Finset.mem_Iic.2 le_rfl⟩) * μ.real (Set.Ioi x))))
        ∂((TauCeti.Probability.markovChainLaw (Measure.dirac [(f, false)]) κ).map
          (Preorder.frestrictLe t)) := by
  let B : Set (ℕ → PopState) := {ω | x < maxMutant (ω 1)}
  have hB : MeasurableSet B :=
    (measurable_maxMutant.comp (measurable_pi_apply 1)) measurableSet_Ioi
  rw [show {ω : ℕ → PopState | x < maxMutant (ω (t + 1))} = shiftPath t ⁻¹' B by
      ext ω; simp [B, shiftPath_apply], markovChainLaw_prefix_inter_shift _ _ t hA hB]
  refine setLIntegral_congr_fun hA fun p _ ↦ ?_
  let s := p ⟨t, Finset.mem_Iic.2 le_rfl⟩
  have h1 : TauCeti.Probability.markovChainLaw (Measure.dirac s) κ B =
      κ s {s' | x < maxMutant s'} := by
    rw [show B = (fun ω : ℕ → PopState ↦ ω 1) ⁻¹' {s' | x < maxMutant s'} from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) (measurable_maxMutant measurableSet_Ioi),
      TauCeti.Probability.markovChainLaw_map_eval_succ,
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.dirac_bind κ.measurable]
  rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top (κ s) _), ← Measure.real_def, hκ s hx]

/-- One-step conditional `Th:Wa` formula along the `FMM` Markov chain. -/
theorem fmmLaw_prefix_inter_succ_lt_maxMutant (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) (t : ℕ) {A : Set (Π _ : Finset.Iic t, PopState)}
    (hA : MeasurableSet A) {x : ℝ} (hx : 0 ≤ x) :
    fmmLaw β μ f (Preorder.frestrictLe t ⁻¹' A ∩ {ω | x < maxMutant (ω (t + 1))}) =
      ∫⁻ p in A, ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
        totalFitness (p ⟨t, Finset.mem_Iic.2 le_rfl⟩) * μ.real (Set.Ioi x))))
        ∂((fmmLaw β μ f).map (Preorder.frestrictLe t)) :=
  (fmmLaw_apply β μ f).symm ▸ markovChainLaw_real_prefix_inter_succ_lt_maxMutant β μ f
    (fun s ↦ fmmStepKernel_real_lt_maxMutant β μ s) t hA hx

/-- One-step conditional `Th:Wa` formula along the `MMM` Markov chain. -/
theorem mmmLaw_prefix_inter_succ_lt_maxMutant (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) (t : ℕ) {A : Set (Π _ : Finset.Iic t, PopState)}
    (hA : MeasurableSet A) {x : ℝ} (hx : 0 ≤ x) :
    mmmLaw β μ f (Preorder.frestrictLe t ⁻¹' A ∩ {ω | x < maxMutant (ω (t + 1))}) =
      ∫⁻ p in A, ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
        totalFitness (p ⟨t, Finset.mem_Iic.2 le_rfl⟩) * μ.real (Set.Ioi x))))
        ∂((mmmLaw β μ f).map (Preorder.frestrictLe t)) :=
  (mmmLaw_apply β μ f).symm ▸ markovChainLaw_real_prefix_inter_succ_lt_maxMutant β μ f
    (fun s ↦ mmmStepKernel_real_lt_maxMutant β μ s) t hA hx

private lemma unbounded_maxMutant_of_step_coupling
    (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hβ : 0 < (β : ℝ)) (hG : ∀ x : ℝ, 0 < μ.real (Set.Ioi x)) (f : ℝ)
    (κ : Kernel PopState PopState) [IsMarkovKernel κ]
    (stepFn : ∀ {n : ℕ}, (Fin n → ℝ × Bool) → (Fin n → ℕ) → (ℕ → Bool × ℝ) → PopState)
    (hmeas_step : ∀ n : ℕ, Measurable
      (fun p : (Fin n → ℝ × Bool) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦ stepFn p.1 p.2.1 p.2.2))
    (hfirst : ∀ {n : ℕ} (g : Fin n → ℝ × Bool) (k : Fin n → ℕ) (c : ℕ → Bool × ℝ),
      0 < popSize (stepFn g k c) → (if (c 0).1 then (c 0).2 else 0) ≤ maxMutant (stepFn g k c))
    (hκ_eq : ∀ s : PopState, κ s = (stepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i])).map
      (fun p ↦ stepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2)) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac [(f, false)]) κ).real
        (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) = 0 := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac [(f, false)]) κ
  have hbound_x : ∀ x : ℝ, 0 ≤ x →
      P.real (survivalEvent ∩ {ω | ∀ t : ℕ, maxMutant (ω t) ≤ x}) = 0 := fun x hx ↦ by
    let S_x : Set (Bool × ℝ) := {u | (if u.1 then u.2 else 0) ≤ x}
    have hrect : S_x = ({false} ×ˢ Set.univ) ∪ ({true} ×ˢ Set.Iic x) := by
      ext ⟨b, r⟩; cases b <;> simp [S_x, hx]
    have hS_x : MeasurableSet S_x := hrect ▸ ((measurableSet_singleton false).prod .univ).union
      ((measurableSet_singleton true).prod measurableSet_Iic)
    let p_x : ℝ := (mutStepLaw β μ).real S_x
    have hp_lt : p_x < 1 := by
      have hdisj : Disjoint (({false} : Set Bool) ×ˢ (Set.univ : Set ℝ))
          (({true} : Set Bool) ×ˢ Set.Iic x) :=
        Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
          simp only [Set.mem_singleton_iff] at h1 h2; cases h1.symm.trans h2
      have hp_val : p_x = (1 - (β : ℝ)) + (β : ℝ) * μ.real (Set.Iic x) := by
        rw [show p_x = (mutStepLaw β μ).real S_x from rfl, hrect,
          measureReal_union hdisj ((measurableSet_singleton true).prod measurableSet_Iic),
          mutStepLaw_real_true_prod, mutStepLaw_apply, Measure.real_def, Measure.prod_prod,
          ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, probReal_univ, mul_one,
          bernoulliMeasure_real_apply_of_notMem_of_mem β (measurableSet_singleton false)
            (by simp) rfl]
      rw [hp_val, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]; nlinarith [hG x]
    let E1 : Set PopState := {s' | 0 < popSize s' ∧ maxMutant s' ≤ x}
    have hE1 : MeasurableSet E1 :=
      (measurable_popSize measurableSet_Ioi).inter (measurable_maxMutant measurableSet_Iic)
    let B : Set (ℕ → PopState) := {ω | 0 < popSize (ω 1) ∧ maxMutant (ω 1) ≤ x}
    have hstep_one : ∀ s : PopState,
        (TauCeti.Probability.markovChainLaw (Measure.dirac s) κ).real B ≤ p_x := fun s ↦ by
      have hB_eval : TauCeti.Probability.markovChainLaw (Measure.dirac s) κ B = κ s E1 := by
        rw [show B = (fun ω : ℕ → PopState ↦ ω 1) ⁻¹' E1 from rfl,
          ← Measure.map_apply (measurable_pi_apply 1) hE1,
          TauCeti.Probability.markovChainLaw_map_eval_succ,
          TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.dirac_bind κ.measurable]
      have hC_eq : (stepNoiseMeasure β μ (fun i : Fin s.length ↦ s[i]))
          (Set.univ ×ˢ {c : ℕ → Bool × ℝ | c 0 ∈ S_x}) = mutStepLaw β μ S_x := by
        rw [stepNoiseMeasure_apply, Measure.prod_prod, measure_univ, one_mul,
          show {c : ℕ → Bool × ℝ | c 0 ∈ S_x} = (fun c : ℕ → Bool × ℝ ↦ c 0) ⁻¹' S_x from rfl,
          ← Measure.map_apply (measurable_pi_apply 0) hS_x, Measure.infinitePi_map_eval]
      have hm_step : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
            stepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
        (hmeas_step s.length).comp measurable_prodMk_left
      rw [Measure.real_def, hB_eval, ← Measure.real_def, hκ_eq s,
        map_measureReal_apply hm_step hE1]
      exact (measureReal_mono (fun ⟨k, c⟩ ⟨hpos, hmax⟩ ↦
        ⟨Set.mem_univ k, (hfirst (fun i : Fin s.length ↦ s[i]) k c hpos).trans hmax⟩ :
        (fun p ↦ stepFn (fun i : Fin s.length ↦ s[i]) p.1 p.2) ⁻¹' E1 ⊆
          Set.univ ×ˢ {c : ℕ → Bool × ℝ | c 0 ∈ S_x})).trans
        (by rw [Measure.real_def, hC_eq, ← Measure.real_def])
    let A : ∀ m : ℕ, Set (Π _ : Finset.Iic m, PopState) := fun m ↦
      {p | ∀ i : Fin m, 0 < popSize (p ⟨i.1 + 1, Finset.mem_Iic.2 (by omega)⟩) ∧
        maxMutant (p ⟨i.1 + 1, Finset.mem_Iic.2 (by omega)⟩) ≤ x}
    have hA : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
      (show A m = ⋂ i : Fin m, (fun p : Π _ : Finset.Iic m, PopState ↦
          p ⟨i.1 + 1, Finset.mem_Iic.2 (by omega)⟩) ⁻¹' E1 by ext p; simp [A, E1]) ▸
        MeasurableSet.iInter fun i ↦ hE1.preimage (measurable_pi_apply _)
    have hstep_le : ∀ m : ℕ, P.real (Preorder.frestrictLe m ⁻¹' A m) ≤ p_x ^ m := fun m ↦ by
      induction m with
      | zero => simp [A, pow_zero]
      | succ m ih =>
        rw [show Preorder.frestrictLe (m + 1) ⁻¹' A (m + 1) =
            Preorder.frestrictLe m ⁻¹' A m ∩ shiftPath m ⁻¹' B by
          ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Preorder.frestrictLe_apply, shiftPath_apply, A, B, Fin.forall_fin_succ']; rfl,
          pow_succ']
        exact (markovChainLaw_real_prefix_inter_shift_le (Measure.dirac [(f, false)]) κ m
          (hA m) (hE1.preimage (measurable_pi_apply 1)) measureReal_nonneg fun _ _ ↦
          hstep_one _).trans (mul_le_mul_of_nonneg_left ih measureReal_nonneg)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hp_lt) fun m ↦
      (measureReal_mono (show survivalEvent ∩ {ω | ∀ t, maxMutant (ω t) ≤ x} ⊆
          Preorder.frestrictLe m ⁻¹' A m from fun ω ⟨hs, hm⟩ i ↦ ⟨hs _, hm _⟩)).trans
        (hstep_le m)) measureReal_nonneg
  rw [Measure.real_def, measure_mono_null (fun ω ⟨hsurv, x, hx⟩ ↦
      let ⟨n, hn⟩ := exists_nat_ge x; Set.mem_iUnion.mpr ⟨n, hsurv, fun t ↦ (hx t).trans hn⟩ :
      survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x} ⊆
        ⋃ n : ℕ, survivalEvent ∩ {ω | ∀ t : ℕ, maxMutant (ω t) ≤ (n : ℝ)})
    (measure_iUnion_null fun n ↦ (measureReal_eq_zero_iff).mp (hbound_x n (Nat.cast_nonneg n))),
    ENNReal.toReal_zero]

/-- `Th:Wun` for `MMM` (real-measure form): survival with bounded `maxMutant` has measure zero. -/
theorem mmm_survival_inter_bounded_maxMutant_real_eq_zero (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hβ : 0 < (β : ℝ)) (hG : ∀ x : ℝ, 0 < μ.real (Set.Ioi x)) (f : ℝ) :
    (mmmLaw β μ f).real (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) = 0 :=
  (mmmLaw_apply β μ f).symm ▸ unbounded_maxMutant_of_step_coupling β μ hβ hG f (mmmStepKernel β μ)
    mmmStepFn measurable_mmmStepFn firstOffspring_le_maxMutant_mmmStepFn (mmmStepKernel_apply β μ)

/-- `Th:Wun` for `FMM` (real-measure form): survival with bounded `maxMutant` has measure zero. -/
theorem fmm_survival_inter_bounded_maxMutant_real_eq_zero (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hβ : 0 < (β : ℝ)) (hG : ∀ x : ℝ, 0 < μ.real (Set.Ioi x)) (f : ℝ) :
    (fmmLaw β μ f).real (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) = 0 :=
  (fmmLaw_apply β μ f).symm ▸ unbounded_maxMutant_of_step_coupling β μ hβ hG f (fmmStepKernel β μ)
    fmmStepFn (fun n ↦ measurable_fmmReduce.comp (measurable_mmmStepFn n))
    firstOffspring_le_maxMutant_fmmStepFn (fmmStepKernel_apply β μ)

private lemma ae_unbounded_of_survival_inter_bounded_eq_zero {P : Measure (ℕ → PopState)}
    [IsFiniteMeasure P] (h0_ae : ∀ᵐ ω ∂P, maxMutant (ω 0) = 0)
    (hnull : P.real (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) = 0) :
    ∀ᵐ ω ∂P, ω ∈ survivalEvent → ∀ x : ℝ, ∃ t : ℕ, 1 ≤ t ∧ x < maxMutant (ω t) := by
  have hae : ∀ᵐ ω ∂P, ¬ (ω ∈ survivalEvent ∧ ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x) :=
    ae_iff.mpr (by simpa [Set.inter_def] using (measureReal_eq_zero_iff).mp hnull)
  refine (h0_ae.and hae).mono fun ω ⟨h0, hω⟩ hsurv x ↦ ?_
  have hnot : ¬ ∀ t : ℕ, maxMutant (ω t) ≤ max x 0 := fun h ↦ hω ⟨hsurv, max x 0, h⟩
  push Not at hnot; obtain ⟨t, ht⟩ := hnot
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [h0] at ht; exact absurd ht (not_lt.mpr (le_max_right x 0))
  · exact ⟨t, ht_pos, (le_max_left x 0).trans_lt ht⟩

private lemma maxMutant_eval_zero_ae (κ : Kernel PopState PopState) [IsMarkovKernel κ] (f : ℝ) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac [(f, false)]) κ),
      maxMutant (ω 0) = 0 :=
  HasLaw.ae_eq_of_dirac ⟨(measurable_maxMutant.comp (measurable_pi_apply 0)).aemeasurable, by
    rw [show (fun ω : ℕ → PopState ↦ maxMutant (ω 0)) = maxMutant ∘ (fun ω ↦ ω 0) from rfl,
      ← Measure.map_map measurable_maxMutant (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.map_dirac' measurable_maxMutant]
    simp [maxMutant_apply]⟩

/-- `Th:Wun` for `MMM`: almost surely on survival, `(maxMutant (ω t))` is unbounded. -/
theorem mmm_maxMutant_unbounded_on_survival (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hβ : 0 < (β : ℝ)) (hG : ∀ x : ℝ, 0 < μ.real (Set.Ioi x)) (f : ℝ) :
    ∀ᵐ ω ∂(mmmLaw β μ f), ω ∈ survivalEvent → ∀ x : ℝ, ∃ t : ℕ, 1 ≤ t ∧ x < maxMutant (ω t) :=
  ae_unbounded_of_survival_inter_bounded_eq_zero
    ((mmmLaw_apply β μ f).symm ▸ maxMutant_eval_zero_ae (mmmStepKernel β μ) f)
    (mmm_survival_inter_bounded_maxMutant_real_eq_zero β μ hβ hG f)

/-- `Th:Wun` for `FMM`: almost surely on survival, `(maxMutant (ω t))` is unbounded. -/
theorem fmm_maxMutant_unbounded_on_survival (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hβ : 0 < (β : ℝ)) (hG : ∀ x : ℝ, 0 < μ.real (Set.Ioi x)) (f : ℝ) :
    ∀ᵐ ω ∂(fmmLaw β μ f), ω ∈ survivalEvent → ∀ x : ℝ, ∃ t : ℕ, 1 ≤ t ∧ x < maxMutant (ω t) :=
  ae_unbounded_of_survival_inter_bounded_eq_zero
    ((fmmLaw_apply β μ f).symm ▸ maxMutant_eval_zero_ae (fmmStepKernel β μ) f)
    (fmm_survival_inter_bounded_maxMutant_real_eq_zero β μ hβ hG f)

end OneStepAndUnbounded

end Papers.arxiv_2212_02631
