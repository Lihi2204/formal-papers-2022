module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Order.Partition.Coarsening
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Structured Entropy, Coarsenings, and Random-Block Representation

Formalization of finite-partition coarsenings, structured Shannon entropy `H(Y_Z)`, the random-block
conditional entropy representation `H(Y_Z) = H(Z(Y) | Z)`, trivial random partitions, the block
cardinality bound `|𝒯| ≤ 2^n - 1`, and a strict separation witness on `Fin 3`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Partition block-mass API and coarsening bounds: `map_part_apply_of_mem`,
  `map_part_apply_of_notMem`, `toReal_map_part_apply_of_mem`, `map_part_part`,
  `toReal_map_part_part`, `coarsen_shannonEntropy_le`, `coarsen_shannonEntropyRV_le`,
  `structure_blocks_card_le`.
- Structured Shannon entropy on finite PMFs: `pmfStructuredEntropy`, `pmfStructuredEntropy_def`,
  `pmfShannonEntropyReal_map_part`, `pmfStructuredEntropy_eq_sum_parts`,
  `pmfStructuredEntropy_eq_sum_of_support_subset`, `pmfStructuredEntropy_eq_doubleSum`,
  `pmfStructuredEntropy_pure`, `pmfStructuredEntropy_pure_bot`, `pmfStructuredEntropy_pure_top`,
  `pmfStructuredEntropy_nonneg`, `pmfStructuredEntropy_le`, `pmfStructuredEntropy_le_log_card`,
  `pmfStructuredEntropy_eq_condEntropyReal`.
- Random-variable structured entropy and random-block equivalence: `structuredEntropyRV`,
  `structuredEntropyRV_def`, `structuredEntropyRV_eq_pmfStructuredEntropy`,
  `structuredEntropyRV_eq_condEntropyRVReal`.
- Non-vacuity and separation witness: `exists_fin_three_pmfStructuredEntropy_pos_lt`.

## Source correspondence

Corresponds to Section 3.1 of `arXiv:2206.07122v1`:
- Partition coarsening and monotonicity remark $H(\mathcal{S}(Y)) \le H(Y)$:
  `coarsen_shannonEntropy_le`, `coarsen_shannonEntropyRV_le`.
- Structured entropy $H(Y_Z)$ and double-sum form: `pmfStructuredEntropy`,
  `pmfStructuredEntropy_eq_sum_parts`, `pmfStructuredEntropy_eq_sum_of_support_subset`,
  `pmfStructuredEntropy_eq_doubleSum`.
- Random block $Z(Y)$ and equivalence $H(Y_Z) = H(Z(Y) \mid Z)$: `structuredEntropyRV`,
  `structuredEntropyRV_eq_condEntropyRVReal`, `pmfStructuredEntropy_eq_condEntropyReal`.
- Trivial random partition remark $H(Y_Z) = H(Y)$: `pmfStructuredEntropy_pure_bot`.
- Block-universe bound $|\mathcal{T}| \le 2^n - 1$: `structure_blocks_card_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2206_07122

section BlockMassHelpers

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Pushforward probability mass of a partition block `B ∈ S.parts` equals the sum of masses over
`y ∈ B`. -/
theorem map_part_apply_of_mem (p : PMF Y) (S : Finpartition (Finset.univ : Finset Y))
    {B : Finset Y} (hB : B ∈ S.parts) :
    p.map S.part B = ∑ y ∈ B, p y := by
  rw [PMF.map_apply, tsum_fintype,
    show ∑ y ∈ B, p y = ∑ y : Y, if y ∈ B then p y else 0 from
      by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ B
  · have h1 : B = S.part y := ((S.part_eq_iff_mem hB).2 hy).symm
    simp [h1]
  · have h1 : B ≠ S.part y := fun h ↦ hy ((S.part_eq_iff_mem hB).1 h.symm)
    simp [hy, h1]

/-- Pushforward probability mass vanishes on any subset `B ∉ S.parts`. -/
theorem map_part_apply_of_notMem (p : PMF Y) (S : Finpartition (Finset.univ : Finset Y))
    {B : Finset Y} (hB : B ∉ S.parts) :
    p.map S.part B = 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have hmem : S.part y ∈ S.parts := S.part_mem.2 (Finset.mem_univ y)
  have hne : B ≠ S.part y := fun h ↦ hB (h ▸ hmem)
  simp [hne]

/-- Real-valued pushforward mass of a block `B ∈ S.parts` equals `∑ y ∈ B, (p y).toReal`. -/
theorem toReal_map_part_apply_of_mem (p : PMF Y) (S : Finpartition (Finset.univ : Finset Y))
    {B : Finset Y} (hB : B ∈ S.parts) :
    (p.map S.part B).toReal = ∑ y ∈ B, (p y).toReal := by
  rw [map_part_apply_of_mem p S hB, ENNReal.toReal_sum fun y _ ↦ p.apply_ne_top y]

/-- Block-sum formula for the coarsened probability mass `p.map S.part (S.part y)` in `[0, ∞]`. -/
theorem map_part_part (p : PMF Y) (S : Finpartition (Finset.univ : Finset Y)) (y : Y) :
    p.map S.part (S.part y) = ∑ j ∈ S.part y, p j :=
  map_part_apply_of_mem p S (S.part_mem.2 (Finset.mem_univ y))

/-- Real-valued block-sum formula `(p.map S.part (S.part y)).toReal = ∑ j ∈ S.part y, (p j).toReal`.
-/
theorem toReal_map_part_part (p : PMF Y) (S : Finpartition (Finset.univ : Finset Y)) (y : Y) :
    (p.map S.part (S.part y)).toReal = ∑ j ∈ S.part y, (p j).toReal := by
  rw [map_part_part, ENNReal.toReal_sum fun j _ ↦ p.apply_ne_top j]

private lemma condEntropyReal_of_mul {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (w : β → ℝ) (u : β → α → ℝ)
    (hρ : ∀ a b, ρ.real {(a, b)} = u b a * w b)
    (hsnd : ∀ b, ρ.snd.real {b} = w b) :
    condEntropyReal ρ = ∑ b : β, w b * ∑ a : α, Real.negMulLog (u b a) := by
  rw [condEntropyReal_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hρ a b, hsnd b]
  by_cases hw : w b = 0
  · simp [hw]
  · by_cases hu : u b a = 0
    · simp [hu]
    · rw [show w b / (u b a * w b) = (u b a)⁻¹ by field_simp, Real.log_inv, Real.negMulLog]
      ring

/-- The block map `(⊥ : Finpartition univ).part` of the singleton partition is injective. -/
theorem part_bot_injective :
    Function.Injective (⊥ : Finpartition (Finset.univ : Finset Y)).part := by
  intro y₁ y₂ heq
  rw [Finpartition.part_bot (Finset.mem_univ y₁),
    Finpartition.part_bot (Finset.mem_univ y₂)] at heq
  exact Finset.singleton_injective heq

end BlockMassHelpers

section CoarseningAndBlockBound

/-- Coarsening a finite probability mass function `p` along a partition `S` does not increase
Shannon entropy: `H(S(Y)) ≤ H(Y)`. -/
theorem coarsen_shannonEntropy_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : PMF Y) (S : Finpartition (Finset.univ : Finset Y)) :
    pmfShannonEntropyReal (p.map S.part) ≤ pmfShannonEntropyReal p :=
  pmfShannonEntropyReal_map_le p S.part

/-- Random-variable coarsening contraction: for a finite-valued random variable `U` and a finite
partition `S` of its state space, `H(S ∘ U) ≤ H(U)`. -/
theorem coarsen_shannonEntropyRV_le {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → Y) (S : Finpartition (Finset.univ : Finset Y)) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    shannonEntropyRVReal (S.part ∘ U) P ≤ shannonEntropyRVReal U P := by
  have hS : Measurable S.part := fun _ _ ↦ (Set.toFinite _).measurableSet
  have _ : MeasurableSingletonClass (Finset Y) := ⟨fun _ ↦ (Set.toFinite _).measurableSet⟩
  exact shannonEntropyRVReal_comp_le hU hS

/-- Any finite structure `𝕊` of partitions of `univ : Finset Y` uses at most `2 ^ |Y| - 1`
distinct blocks in total, since every block is a nonempty subset of `univ`. -/
theorem structure_blocks_card_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (𝕊 : Finset (Finpartition (Finset.univ : Finset Y))) :
    (𝕊.biUnion Finpartition.parts).card ≤ 2 ^ Fintype.card Y - 1 := by
  have hsub : 𝕊.biUnion Finpartition.parts ⊆ (Finset.univ : Finset Y).powerset.erase ∅ := by
    intro B hB
    obtain ⟨S, -, hBS⟩ := Finset.mem_biUnion.1 hB
    exact Finset.mem_erase.2 ⟨S.ne_empty hBS, Finset.mem_powerset.2 (S.le hBS)⟩
  calc (𝕊.biUnion Finpartition.parts).card
      ≤ ((Finset.univ : Finset Y).powerset.erase ∅).card := Finset.card_le_card hsub
    _ = (Finset.univ : Finset Y).powerset.card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_powerset.2 (Finset.empty_subset _))
    _ = 2 ^ Fintype.card Y - 1 := by rw [Finset.card_powerset, Finset.card_univ]

end CoarseningAndBlockBound

section StructuredEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Structured discrete Shannon entropy `H(Y_Z)` of `p : PMF Y` relative to a random finite
partition `q : PMF (Finpartition (Finset.univ : Finset Y))`, defined as the `q`-expected block
Shannon entropy `∑' S, (q S).toReal * pmfShannonEntropyReal (p.map S.part)`. -/
def pmfStructuredEntropy (p : PMF Y) (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  ∑' S : Finpartition (Finset.univ : Finset Y),
    (q S).toReal * pmfShannonEntropyReal (p.map S.part)

/-- Finite-sum formula for `pmfStructuredEntropy`. -/
lemma pmfStructuredEntropy_def (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredEntropy p q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (q S).toReal * pmfShannonEntropyReal (p.map S.part) := by
  exact tsum_fintype _

/-- Block-sum formula for the Shannon entropy of the partition-block pushforward `p.map S.part`. -/
theorem pmfShannonEntropyReal_map_part (p : PMF Y)
    (S : Finpartition (Finset.univ : Finset Y)) :
    pmfShannonEntropyReal (p.map S.part) =
      ∑ B ∈ S.parts, Real.negMulLog (∑ y ∈ B, (p y).toReal) := by
  rw [pmfShannonEntropyReal_def,
    ← Finset.sum_subset (Finset.subset_univ S.parts) fun B _ hB ↦ by
      rw [map_part_apply_of_notMem p S hB, ENNReal.toReal_zero, Real.negMulLog_zero]]
  exact Finset.sum_congr rfl fun B hB ↦ by rw [toReal_map_part_apply_of_mem p S hB]

/-- Block-sum expansion of `pmfStructuredEntropy`. -/
theorem pmfStructuredEntropy_eq_sum_parts (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredEntropy p q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (q S).toReal * ∑ B ∈ S.parts, Real.negMulLog (∑ y ∈ B, (p y).toReal) := by
  rw [pmfStructuredEntropy_def]
  simp_rw [pmfShannonEntropyReal_map_part]

/-- Support-restricted sum formula for `pmfStructuredEntropy` when `q.support ⊆ 𝕊`. -/
theorem pmfStructuredEntropy_eq_sum_of_support_subset (p : PMF Y)
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    (hsupp : q.support ⊆ (𝕊 : Set (Finpartition (Finset.univ : Finset Y)))) :
    pmfStructuredEntropy p q =
      ∑ S ∈ 𝕊, (q S).toReal * pmfShannonEntropyReal (p.map S.part) := by
  rw [pmfStructuredEntropy_def]
  refine (Finset.sum_subset (Finset.subset_univ 𝕊) fun S _ hS ↦ ?_).symm
  have hq0 : q S = 0 := (q.apply_eq_zero_iff S).2 fun h ↦ hS (hsupp h)
  simp [hq0]

/-- Double-sum formula for structured entropy over a finite structure `𝕊` containing `q.support`. -/
theorem pmfStructuredEntropy_eq_doubleSum (p : PMF Y)
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    (hsupp : q.support ⊆ (𝕊 : Set (Finpartition (Finset.univ : Finset Y)))) :
    pmfStructuredEntropy p q =
      ∑ S ∈ 𝕊, (q S).toReal * ∑ B ∈ S.parts, Real.negMulLog (∑ y ∈ B, (p y).toReal) := by
  rw [pmfStructuredEntropy_eq_sum_of_support_subset p hsupp]
  simp_rw [pmfShannonEntropyReal_map_part]

/-- Structured entropy under a deterministic partition `PMF.pure S` reduces to the block Shannon
entropy `pmfShannonEntropyReal (p.map S.part)`. -/
@[simp, grind =]
theorem pmfStructuredEntropy_pure (p : PMF Y)
    (S : Finpartition (Finset.univ : Finset Y)) :
    pmfStructuredEntropy p (PMF.pure S) = pmfShannonEntropyReal (p.map S.part) := by
  classical
  rw [pmfStructuredEntropy_def, Finset.sum_eq_single S]
  · simp
  · intro S' _ hne
    simp [PMF.pure_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- Structured entropy under the trivial random partition supported at the discrete singleton
partition `PMF.pure ⊥` equals ordinary discrete Shannon entropy `pmfShannonEntropyReal p`. -/
@[grind =]
theorem pmfStructuredEntropy_pure_bot (p : PMF Y) :
    pmfStructuredEntropy p (PMF.pure (⊥ : Finpartition (Finset.univ : Finset Y))) =
      pmfShannonEntropyReal p := by
  rw [pmfStructuredEntropy_pure, pmfShannonEntropyReal_map_of_injective p part_bot_injective]

/-- Structured entropy under the deterministic indiscrete partition `PMF.pure ⊤` vanishes. -/
@[grind =]
theorem pmfStructuredEntropy_pure_top [Nonempty Y] (p : PMF Y) :
    pmfStructuredEntropy p (PMF.pure (⊤ : Finpartition (Finset.univ : Finset Y))) = 0 := by
  rw [pmfStructuredEntropy_pure, pmfShannonEntropyReal_map_part,
    Finpartition.parts_top Finset.univ_nonempty.ne_empty, Finset.sum_singleton,
    PMF.sum_toReal_eq_one, Real.negMulLog_one]

/-- Structured Shannon entropy is nonnegative. -/
theorem pmfStructuredEntropy_nonneg (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    0 ≤ pmfStructuredEntropy p q := by
  rw [pmfStructuredEntropy_def]
  exact Finset.sum_nonneg fun S _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)

/-- Structured Shannon entropy never exceeds unstructured Shannon entropy `pmfShannonEntropyReal p`.
-/
theorem pmfStructuredEntropy_le (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredEntropy p q ≤ pmfShannonEntropyReal p := by
  rw [pmfStructuredEntropy_def]
  exact PMF.sum_toReal_mul_le q Finset.univ (pmfShannonEntropyReal_nonneg p)
    fun S _ ↦ pmfShannonEntropyReal_map_le p S.part

/-- Structured Shannon entropy on a finite type `Y` is at most `Real.log (Fintype.card Y)`. -/
theorem pmfStructuredEntropy_le_log_card (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredEntropy p q ≤ Real.log (Fintype.card Y) :=
  (pmfStructuredEntropy_le p q).trans (pmfShannonEntropyReal_le_log_card p)

/-- Equivalence between `pmfStructuredEntropy p q` and the conditional Shannon entropy of the
coupled law `(S.part y, S)` where `S ~ q` and `y ~ p` independently (with the discrete σ-algebra
`⊤` on `Finpartition (Finset.univ : Finset Y)`). -/
theorem pmfStructuredEntropy_eq_condEntropyReal
    (p : PMF Y) (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    let : MeasurableSpace (Finpartition (Finset.univ : Finset Y)) := ⊤
    pmfStructuredEntropy p q =
      condEntropyReal (q.bind fun S ↦ p.map fun y ↦ (S.part y, S)).toMeasure := by
  classical
  intro _
  let joint : PMF (Finset Y × Finpartition (Finset.univ : Finset Y)) :=
    q.bind fun S ↦ p.map fun y ↦ (S.part y, S)
  have hjoint : ∀ B S, joint (B, S) = q S * p.map S.part B := fun B S ↦ by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single S]
    · congr 1
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [Prod.mk.injEq]
    · intro S' _ hne
      have h0 : (p.map fun y ↦ (S'.part y, S')) (B, S) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun y _ ↦ by
          have hpair : (B, S) ≠ (S'.part y, S') := fun h ↦ hne (congrArg Prod.snd h).symm
          simp [hpair]
      rw [h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ S) h
  have hreal : ∀ B S, joint.toMeasure.real {(B, S)} =
      (p.map S.part B).toReal * (q S).toReal := fun B S ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      hjoint, ENNReal.toReal_mul, mul_comm]
  have hsnd : ∀ S, joint.toMeasure.snd.real {S} = (q S).toReal := fun S ↦ by
    have hsnd_pmf : joint.map Prod.snd = q := by
      change (q.bind fun S ↦ p.map fun y ↦ (S.part y, S)).map Prod.snd = q
      rw [PMF.map_bind]
      have hconst : ∀ S' : Finpartition (Finset.univ : Finset Y),
          (p.map fun y ↦ (S'.part y, S')).map Prod.snd = PMF.pure S' := fun S' ↦ by
        rw [PMF.map_comp]
        change p.map (Function.const Y S') = PMF.pure S'
        exact PMF.map_const p S'
      simp_rw [hconst, PMF.bind_pure]
    rw [Measure.snd, PMF.toMeasure_map _ _ Measurable.of_discrete, hsnd_pmf,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [pmfStructuredEntropy_def, condEntropyReal_of_mul joint.toMeasure
    (fun S ↦ (q S).toReal) (fun S B ↦ (p.map S.part B).toReal) hreal hsnd]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [pmfShannonEntropyReal_def]

end StructuredEntropy

section StructuredEntropyRV

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]

/-- Random-variable structured Shannon entropy `H(Y_Z)` of `Y : Ω → α` under a random partition
`Z : Ω → Finpartition (Finset.univ : Finset α)` with respect to `P : Measure Ω` (with the discrete
σ-algebra `⊤` on `Finpartition (Finset.univ : Finset α)`). -/
def structuredEntropyRV (Y : Ω → α) (Z : Ω → Finpartition (Finset.univ : Finset α))
    (P : Measure Ω) : ℝ :=
  let : MeasurableSpace (Finpartition (Finset.univ : Finset α)) := ⊤
  ∑ S : Finpartition (Finset.univ : Finset α),
    (P.map Z).real {S} * shannonEntropyRVReal (S.part ∘ Y) P

/-- Definitional unfolding of `structuredEntropyRV`. -/
lemma structuredEntropyRV_def (Y : Ω → α) (Z : Ω → Finpartition (Finset.univ : Finset α))
    (P : Measure Ω) :
    let : MeasurableSpace (Finpartition (Finset.univ : Finset α)) := ⊤
    structuredEntropyRV Y Z P =
      ∑ S : Finpartition (Finset.univ : Finset α),
        (P.map Z).real {S} * shannonEntropyRVReal (S.part ∘ Y) P := by rfl

/-- Random-variable structured entropy equals `pmfStructuredEntropy` of the marginal laws of `Y`
and `Z` (with the discrete σ-algebra `⊤` on `Finpartition (Finset.univ : Finset α)`). -/
theorem structuredEntropyRV_eq_pmfStructuredEntropy
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {Y : Ω → α} {Z : Ω → Finpartition (Finset.univ : Finset α)} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    let : MeasurableSpace (Finpartition (Finset.univ : Finset α)) := ⊤
    AEMeasurable Y P → AEMeasurable Z P →
      structuredEntropyRV Y Z P = pmfStructuredEntropy (P.map Y).toPMF (P.map Z).toPMF := by
  intro _ hY hZ
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  rw [structuredEntropyRV_def, pmfStructuredEntropy_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hZ_eq : (P.map Z).real {S} = ((P.map Z).toPMF S).toReal := by
    rw [Measure.toPMF_apply, Measure.real]
  have hS_meas : Measurable S.part := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hPY : P.map Y = (P.map Y).toPMF.toMeasure := (P.map Y).toPMF_toMeasure.symm
  have hY_eq : shannonEntropyRVReal (S.part ∘ Y) P =
      pmfShannonEntropyReal ((P.map Y).toPMF.map S.part) := by
    rw [shannonEntropyRVReal_def, ← AEMeasurable.map_map_of_aemeasurable hS_meas.aemeasurable hY]
    conv_lhs => rw [hPY, PMF.toMeasure_map S.part (P.map Y).toPMF hS_meas]
    exact shannonEntropyReal_toMeasure _
  rw [hZ_eq, hY_eq]

/-- When `Y` and `Z` are independent (`Y ⟂ᵢ[P] Z`), random-variable structured entropy satisfies
`H(Y_Z) = H(Z(Y) | Z)` (with the discrete σ-algebra `⊤` on `Finpartition (Finset.univ : Finset α)`).
-/
theorem structuredEntropyRV_eq_condEntropyRVReal
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {Y : Ω → α} {Z : Ω → Finpartition (Finset.univ : Finset α)} {P : Measure Ω} :
    let : MeasurableSpace (Finpartition (Finset.univ : Finset α)) := ⊤
    AEMeasurable Y P → AEMeasurable Z P → Y ⟂ᵢ[P] Z →
      structuredEntropyRV Y Z P = condEntropyRVReal (fun ω ↦ (Z ω).part (Y ω)) Z P := by
  intro _ hY hZ hYZ
  have hpart_meas :
      Measurable (fun p : Finpartition (Finset.univ : Finset α) × α ↦ p.1.part p.2) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hZY : AEMeasurable (fun ω ↦ (Z ω).part (Y ω)) P :=
    hpart_meas.comp_aemeasurable (hZ.prodMk hY)
  let ρ := P.map fun ω ↦ ((Z ω).part (Y ω), Z ω)
  have hρ_apply : ∀ (B : Finset α) (S : Finpartition (Finset.univ : Finset α)),
      ρ.real {(B, S)} = (P.map (S.part ∘ Y)).real {B} * (P.map Z).real {S} := fun B S ↦ by
    have hS_meas : Measurable S.part := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hcomp : (S.part ∘ Y) ⟂ᵢ[P] Z := hYZ.comp hS_meas measurable_id
    have hpre : (fun ω ↦ ((Z ω).part (Y ω), Z ω)) ⁻¹' {(B, S)} =
        (S.part ∘ Y) ⁻¹' {B} ∩ Z ⁻¹' {S} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨hB, hS⟩ ↦ ⟨hS ▸ hB, hS⟩, fun ⟨hB, hS⟩ ↦ ⟨hS ▸ hB, hS⟩⟩
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hZY.prodMk hZ)
      (measurableSet_singleton _), hpre,
      show P ((S.part ∘ Y) ⁻¹' {B} ∩ Z ⁻¹' {S}) =
          P ((S.part ∘ Y) ⁻¹' {B}) * P (Z ⁻¹' {S}) from
        hcomp.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton B)
          (measurableSet_singleton S),
      ENNReal.toReal_mul]
    symm
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hS_meas.comp_aemeasurable hY)
        (measurableSet_singleton B),
      Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton S)]
  have hsnd : ∀ S : Finpartition (Finset.univ : Finset α),
      ρ.snd.real {S} = (P.map Z).real {S} := fun S ↦ by
    rw [Measure.snd_map_prodMk₀ hZY hZ]
  rw [structuredEntropyRV_def, condEntropyRVReal_def,
    condEntropyReal_of_mul ρ (fun S ↦ (P.map Z).real {S})
      (fun S B ↦ (P.map (S.part ∘ Y)).real {B}) hρ_apply hsnd]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def]

end StructuredEntropyRV

section Witness

/-- Witness on `Fin 3` separating structured entropy from both `0` and full Shannon entropy:
`0 < pmfStructuredEntropy p q < pmfShannonEntropyReal p`. -/
theorem exists_fin_three_pmfStructuredEntropy_pos_lt :
    ∃ (p : PMF (Fin 3)) (q : PMF (Finpartition (Finset.univ : Finset (Fin 3)))),
      0 < pmfStructuredEntropy p q ∧ pmfStructuredEntropy p q < pmfShannonEntropyReal p := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hhalf_pos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let B : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥
  let T : Finpartition (Finset.univ : Finset (Fin 3)) := ⊤
  let q : PMF (Finpartition (Finset.univ : Finset (Fin 3))) := (PMF.pure B).mix hhalf (PMF.pure T)
  have hBT : B ≠ T := by
    refine ne_of_lt (Finpartition.lt_top_of_two_le_card_parts B ?_)
    rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]
    omega
  have hsupp : q.support ⊆ ({B, T} : Finset (Finpartition (Finset.univ : Finset (Fin 3)))) := by
    intro S hS
    simp only [q, PMF.support_mix hhalf_pos hhalf_pos hhalf, PMF.support_pure, Set.mem_union,
      Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff] at hS ⊢
    exact hS
  have hval : pmfStructuredEntropy p q = (2⁻¹ : ℝ) * pmfShannonEntropyReal p := by
    rw [pmfStructuredEntropy_eq_sum_of_support_subset p hsupp, Finset.sum_pair hBT]
    have hB_q : (q B).toReal = (2⁻¹ : ℝ) := by
      simp [q, PMF.mix_apply, PMF.pure_apply, hBT]
    have hT_q : (q T).toReal = (2⁻¹ : ℝ) := by
      simp [q, PMF.mix_apply, PMF.pure_apply, hBT.symm]
    have hB_ent : pmfShannonEntropyReal (p.map B.part) = pmfShannonEntropyReal p := by
      rw [← pmfStructuredEntropy_pure p B]
      exact pmfStructuredEntropy_pure_bot p
    have hT_ent : pmfShannonEntropyReal (p.map T.part) = 0 := by
      rw [← pmfStructuredEntropy_pure p T]
      exact pmfStructuredEntropy_pure_top p
    rw [hB_q, hT_q, hB_ent, hT_ent, mul_zero, add_zero]
  have hp_pos : 0 < pmfShannonEntropyReal p := by
    rw [(pmfShannonEntropyReal_eq_log_card_iff p).2 rfl, Fintype.card_fin]
    exact Real.log_pos (by norm_num)
  refine ⟨p, q, ?_, ?_⟩ <;> rw [hval] <;> linarith

end Witness

end Papers.arxiv_2206_07122

end
