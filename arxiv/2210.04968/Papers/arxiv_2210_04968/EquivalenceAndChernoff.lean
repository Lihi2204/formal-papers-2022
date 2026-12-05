module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. de Carvalho, Fábio P. Machado,
   "The coverage ratio of the frog model on complete graphs", arXiv:2210.04968v1,
   https://arxiv.org/abs/2210.04968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2210_04968.AuxProcess

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Independence.InfinitePi

/-!
# Binomial Chernoff Lower Tail, Complete-Graph Transitions, and Distributional Equivalence

This module links the synchronous frog model (`FrogModel.lean`) with the sequential auxiliary
process (`AuxProcess.lean`), proves the complete-graph auxiliary transition law, and derives the
binomial lower-tail Chernoff inequality for `arXiv:2210.04968v1`:

1. **Binomial lower-tail Chernoff bound**: derived from
   `ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial` for
   `HasLaw X Bin(n, p) P` and `HasLaw Y Bin(ℝ, n, p) P` (both `(p : ℝ) * n > 0` and
   `(p : ℝ) * n = 0`).
2. **Prefix factorization and exact complete-graph transitions**: independence of prefix coordinates
   `< k` and round `k` under `frogAuxMeasure G p`, joint and conditional laws for
   `auxOffspring v₀ · k` given `auxPotVisited v₀ · k = v` on `K_{n+1}` (`1 ≤ n`), identification
   with `ProbabilityTheory.binaryOffspringMeasure`, prefix bounds, and non-vacuity of reachable
   level sets.
3. **Distributional equivalence**: for every finite graph `(V, G)` and `p < 1`, Abelian trace
   decomposition over pairwise-distinct particle-step coordinates equates `frogVisitedInfty v₀`
   under `frogWalkMeasure G p` with `auxVisitedInfty v₀` under `frogAuxMeasure G p`.

## Main declarations

- `Papers.arxiv_2210_04968.binomial_chernoff_lower_tail`,
  `Papers.arxiv_2210_04968.binomial_cast_chernoff_lower_tail`,
  `Papers.arxiv_2210_04968.binomial_real_chernoff_lower_tail`
- `Papers.arxiv_2210_04968.indepFun_domRestrict_eval_frogAuxMeasure`,
  `Papers.arxiv_2210_04968.measure_prefix_inter_eval_frogAuxMeasure`,
  `Papers.arxiv_2210_04968.measureReal_prefix_inter_auxOffspring_eq_zero`,
  `Papers.arxiv_2210_04968.measureReal_prefix_inter_auxOffspring_pos`
- `Papers.arxiv_2210_04968.measureReal_prefix_inter_auxPotVisited_auxOffspring_eq`,
  `Papers.arxiv_2210_04968.measureReal_cond_auxPotVisited_auxOffspring_eq`,
  `Papers.arxiv_2210_04968.cond_map_auxOffspring_eq_binaryOffspringMeasure`,
  `Papers.arxiv_2210_04968.frogAuxMeasure_auxPotVisited_ne_zero`
- `Papers.arxiv_2210_04968.map_frogVisitedInfty_eq_map_auxVisitedInfty`,
  `Papers.arxiv_2210_04968.identDistrib_frogVisitedInfty_auxVisitedInfty`,
  `Papers.arxiv_2210_04968.measureReal_frogVisitedInfty_le_eq`,
  `Papers.arxiv_2210_04968.measureReal_frogVisitedInfty_ge_eq`

## Source correspondence

- `CovRatio-Out10.tex`:
  - Section 2 (distributional equivalence of $V_\infty$):
    `identDistrib_frogVisitedInfty_auxVisitedInfty`, `map_frogVisitedInfty_eq_map_auxVisitedInfty`.
  - Section 2:
    `measureReal_cond_auxPotVisited_auxOffspring_eq_zero`,
    `measureReal_cond_auxPotVisited_auxOffspring_eq_one`,
    `measureReal_cond_auxPotVisited_auxOffspring_eq_two`,
    `measureReal_cond_auxPotVisited_auxOffspring_eq`.
  - Section 3:
    `binomial_chernoff_lower_tail`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04968

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ENNReal unitInterval

/-! ### 1. Binomial lower-tail Chernoff inequality -/

section ChernoffLowerTail

/-- Additive-deviation lower-tail Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P` and `0 < t`:
`P.real {ω | Y ω ≤ (p : ℝ) * n - t} ≤ exp (-t ^ 2 / (2 * ((p : ℝ) * n)))`. -/
theorem binomial_cast_chernoff_lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {n : ℕ} {p : unitInterval} {t : ℝ}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (ht : 0 < t) :
    P.real {ω : Ω | Y ω ≤ (p : ℝ) * n - t} ≤
      Real.exp (-t ^ 2 / (2 * ((p : ℝ) * n))) := by
  rcases (mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)).eq_or_lt with hm0 | hm_pos
  · have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
      ⟨measurable_from_top.aemeasurable, rfl⟩
    have hneg : P {ω : Ω | Y ω < 0} = 0 := by
      rw [hY.measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio,
        ← hcast.measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio,
        show {k : ℕ | (k : ℝ) < 0} = ∅ by ext k; simp, measure_empty]
    rw [measureReal_def, measure_mono_null (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hm0.symm]) hneg, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · let δ : ℝ := t / ((p : ℝ) * n)
    have hbound := measureReal_le_one_sub_mul_le_exp_of_hasLaw_map_cast_binomial hY
      (div_nonneg ht.le hm_pos.le)
    have hp_ne : (p : ℝ) ≠ 0 := fun h ↦ by simp [h] at hm_pos
    have hn_ne : (n : ℝ) ≠ 0 := fun h ↦ by simp [h] at hm_pos
    rwa [show (1 - δ) * ((p : ℝ) * n) = (p : ℝ) * n - t by
        dsimp only [δ]; field_simp [hp_ne, hn_ne],
      show -((p : ℝ) * n) * δ ^ 2 / 2 = -t ^ 2 / (2 * ((p : ℝ) * n)) by
        dsimp only [δ]; field_simp [hp_ne, hn_ne]] at hbound

/-- Additive-deviation lower-tail Chernoff bound for `HasLaw X Bin(n, p) P` and `0 < t`:
`P.real {ω | (X ω : ℝ) ≤ (p : ℝ) * n - t} ≤ exp (-t ^ 2 / (2 * ((p : ℝ) * n)))`. -/
theorem binomial_chernoff_lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {t : ℝ}
    (hX : HasLaw X Bin(n, p) P) (ht : 0 < t) :
    P.real {ω : Ω | (X ω : ℝ) ≤ (p : ℝ) * n - t} ≤
      Real.exp (-t ^ 2 / (2 * ((p : ℝ) * n))) :=
  binomial_cast_chernoff_lower_tail
    ((⟨measurable_from_top.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hX) ht

/-- Lower-tail Chernoff bound with `0 ≤ t` for `HasLaw X Bin(n, p) P`. -/
theorem binomial_chernoff_lower_tail_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {t : ℝ}
    (hX : HasLaw X Bin(n, p) P) (ht : 0 ≤ t) :
    P.real {ω : Ω | (X ω : ℝ) ≤ (p : ℝ) * n - t} ≤
      Real.exp (-t ^ 2 / (2 * ((p : ℝ) * n))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero]
    exact measureReal_le_one
  · exact binomial_chernoff_lower_tail hX ht_pos

/-- Lower-tail Chernoff bound directly on the binomial measure `Bin(n, p)`. -/
theorem binomial_real_chernoff_lower_tail (n : ℕ) (p : unitInterval) {t : ℝ} (ht : 0 < t) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (p : ℝ) * n - t} ≤
      Real.exp (-t ^ 2 / (2 * ((p : ℝ) * n))) :=
  binomial_chernoff_lower_tail HasLaw.id ht

end ChernoffLowerTail

/-! ### 2. Prefix factorization and exact auxiliary transitions on complete graphs -/

section PrefixFactorizationAndCompleteGraph

private lemma auxVisitedSet_congr_of_lt {V : Type*} [DecidableEq V] {v₀ : V}
    {ξ₁ ξ₂ : ℕ → Bool × (V → V)} {k : ℕ} (h : ∀ j < k, ξ₁ j = ξ₂ j) :
    auxVisitedSet v₀ ξ₁ k = auxVisitedSet v₀ ξ₂ k := by
  simp only [auxVisitedSet_apply]; rw [frogAuxState_congr_of_lt h]

private lemma auxPotVisited_congr_of_lt {V : Type*} [DecidableEq V] {v₀ : V}
    {ξ₁ ξ₂ : ℕ → Bool × (V → V)} {k : ℕ} (h : ∀ j < k, ξ₁ j = ξ₂ j) :
    auxPotVisited v₀ ξ₁ k = auxPotVisited v₀ ξ₂ k := by
  simp only [auxPotVisited_apply]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ congrArg (fun x ↦ if x = 2 then 1 else 0)
    (auxOffspring_congr_of_le fun i hi ↦ h i (lt_of_le_of_lt hi (Finset.mem_range.mp hj)))

private lemma auxActingVertex_eq {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxActingVertex v₀ ξ k = match auxActiveQueue v₀ ξ k with | [] => v₀ | u :: _ => u := rfl

private lemma auxActingVertex_congr_of_lt {V : Type*} [DecidableEq V] {v₀ : V}
    {ξ₁ ξ₂ : ℕ → Bool × (V → V)} {k : ℕ} (h : ∀ j < k, ξ₁ j = ξ₂ j) :
    auxActingVertex v₀ ξ₁ k = auxActingVertex v₀ ξ₂ k := by
  rw [auxActingVertex_eq, auxActingVertex_eq, auxActiveQueue_apply, auxActiveQueue_apply,
    frogAuxState_congr_of_lt h]

private noncomputable def patchPrefixAux (V : Type*) (k : ℕ)
    (η : ↥(Set.Iio k) → Bool × (V → V)) : ℕ → Bool × (V → V) :=
  fun j ↦ if h : j < k then η ⟨j, h⟩ else (false, fun w ↦ w)

private lemma measurable_patchPrefixAux {V : Type*} [MeasurableSpace V] (k : ℕ) :
    Measurable (patchPrefixAux V k) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j < k <;> simp only [patchPrefixAux, hj, ↓reduceDIte]
  · exact measurable_pi_apply (⟨j, hj⟩ : Set.Iio k)
  · exact measurable_const

private lemma preimage_patchPrefixAux_of_local {V : Type*} (k : ℕ)
    {B : Set (ℕ → Bool × (V → V))}
    (hB : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) :
    (fun ξ : ℕ → Bool × (V → V) ↦ (Set.Iio k).domRestrict ξ) ⁻¹'
      (patchPrefixAux V k ⁻¹' B) = B := by
  ext ξ; exact hB _ ξ fun j hj ↦ by simp [patchPrefixAux, hj, Set.domRestrict_apply]

section GeneralGraphPrefix

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Under `frogAuxMeasure G p`, the first `k` coordinates `(Set.Iio k).domRestrict ξ` are
independent of the round-`k` innovation `ξ k`. -/
theorem indepFun_domRestrict_eval_frogAuxMeasure (G : SimpleGraph V) (p : unitInterval) (k : ℕ) :
    IndepFun (fun ξ : ℕ → Bool × (V → V) ↦ (Set.Iio k).domRestrict ξ) (fun ξ ↦ ξ k)
      (frogAuxMeasure G p) := by
  rw [frogAuxMeasure_def, show (fun ξ : ℕ → Bool × (V → V) ↦ ξ k) =
      (fun ζ : ↥({k} : Set ℕ) → Bool × (V → V) ↦ ζ ⟨k, Set.mem_singleton k⟩) ∘
        (fun ξ ↦ ({k} : Set ℕ).domRestrict ξ) from rfl]
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ frogLocalStepMeasure G p)
      (Set.disjoint_singleton_right.mpr (Set.mem_Iio.not.mpr (lt_irrefl k)))).comp
    measurable_id (measurable_pi_apply _)

/-- Factorization of `frogAuxMeasure G p` for any measurable prefix-local event `B` and
round-`k` event `E`. -/
theorem measure_prefix_inter_eval_frogAuxMeasure (G : SimpleGraph V) (p : unitInterval) (k : ℕ)
    {B : Set (ℕ → Bool × (V → V))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B))
    (E : Set (Bool × (V → V))) :
    frogAuxMeasure G p (B ∩ {ξ | ξ k ∈ E}) =
      frogAuxMeasure G p B * frogLocalStepMeasure G p E := by
  let S₁ : Set (↥(Set.Iio k) → Bool × (V → V)) := patchPrefixAux V k ⁻¹' B
  have hpre₁ : B = (fun ξ : ℕ → Bool × (V → V) ↦ (Set.Iio k).domRestrict ξ) ⁻¹' S₁ :=
    (preimage_patchPrefixAux_of_local k hB_loc).symm
  have hlaw : frogAuxMeasure G p ((fun ξ ↦ ξ k) ⁻¹' E) = frogLocalStepMeasure G p E := by
    rw [← Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete,
      (hasLaw_eval_frogAuxMeasure G p k).map_eq]
  rw [hpre₁, show {ξ : ℕ → Bool × (V → V) | ξ k ∈ E} = (fun ξ ↦ ξ k) ⁻¹' E from rfl,
    (indepFun_domRestrict_eval_frogAuxMeasure G p k).measure_inter_preimage_eq_mul S₁ E
      ((measurable_patchPrefixAux k) hB_meas) MeasurableSet.of_discrete, ← hpre₁, hlaw]

/-- Real-valued prefix factorization under `frogAuxMeasure G p`. -/
theorem measureReal_prefix_inter_eval_frogAuxMeasure (G : SimpleGraph V) (p : unitInterval)
    (k : ℕ) {B : Set (ℕ → Bool × (V → V))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B))
    (E : Set (Bool × (V → V))) :
    (frogAuxMeasure G p).real (B ∩ {ξ | ξ k ∈ E}) =
      (frogAuxMeasure G p).real B * (frogLocalStepMeasure G p).real E := by
  simp only [measureReal_def, measure_prefix_inter_eval_frogAuxMeasure G p k hB_meas hB_loc E,
    ENNReal.toReal_mul]

/-- Real-valued probability that a prefix-local event `B` produces `auxOffspring v₀ · k = 0`. -/
theorem measureReal_prefix_inter_auxOffspring_eq_zero [DecidableEq V] (G : SimpleGraph V) (v₀ : V)
    (p : unitInterval) (k : ℕ) {B : Set (ℕ → Bool × (V → V))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) :
    (frogAuxMeasure G p).real (B ∩ {ξ | auxOffspring v₀ ξ k = 0}) =
      (1 - (p : ℝ)) * (frogAuxMeasure G p).real B := by
  have hstep :
      (frogLocalStepMeasure G p).real {x : Bool × (V → V) | x.1 = false} = 1 - (p : ℝ) := by
    rw [show {x : Bool × (V → V) | x.1 = false} =
        {x : Bool × (V → V) | x.1 = false ∧ x.2 v₀ ∈ Set.univ} by ext x; simp,
      frogLocalStepMeasure_real_prod_event, probReal_univ, mul_one,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
  rw [show {ξ : ℕ → Bool × (V → V) | auxOffspring v₀ ξ k = 0} =
      {ξ | ξ k ∈ {x : Bool × (V → V) | x.1 = false}} by ext ξ; simp [auxOffspring_eq_zero_iff],
    measureReal_prefix_inter_eval_frogAuxMeasure G p k hB_meas hB_loc, hstep, mul_comm]

/-- Real-valued probability that a prefix-local event `B` survives (`auxOffspring v₀ · k ≥ 1`). -/
theorem measureReal_prefix_inter_auxOffspring_pos [DecidableEq V] (G : SimpleGraph V) (v₀ : V)
    (p : unitInterval) (k : ℕ) {B : Set (ℕ → Bool × (V → V))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) :
    (frogAuxMeasure G p).real (B ∩ {ξ | 1 ≤ auxOffspring v₀ ξ k}) =
      (p : ℝ) * (frogAuxMeasure G p).real B := by
  have hset : {ξ : ℕ → Bool × (V → V) | 1 ≤ auxOffspring v₀ ξ k} =
      {ξ | ξ k ∈ {x : Bool × (V → V) | x.1 = true}} := by
    ext ξ; simp only [Set.mem_ofPred_eq]; have h0 := auxOffspring_eq_zero_iff v₀ ξ k
    cases h : (ξ k).1
    · simp only [Bool.false_eq_true, iff_false, not_le, Nat.lt_one_iff]; exact h0.mpr h
    · simp only [iff_true]; by_contra hle; push Not at hle
      have hz : auxOffspring v₀ ξ k = 0 := by omega
      rw [h0] at hz; simp [h] at hz
  have hstep : (frogLocalStepMeasure G p).real {x : Bool × (V → V) | x.1 = true} = (p : ℝ) := by
    rw [show {x : Bool × (V → V) | x.1 = true} =
        {x : Bool × (V → V) | x.1 = true ∧ x.2 v₀ ∈ Set.univ} by ext x; simp,
      frogLocalStepMeasure_real_prod_event, probReal_univ, mul_one,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
  rw [hset, measureReal_prefix_inter_eval_frogAuxMeasure G p k hB_meas hB_loc, hstep, mul_comm]

omit [Fintype V] in
private lemma measurableSet_state_cell [Finite V] [DecidableEq V] (v₀ : V) (k : ℕ)
    (S : Finset V) (u : V) :
    MeasurableSet {ξ : ℕ → Bool × (V → V) |
      auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u} :=
  (measurableSet_eq_fun (measurable_auxVisitedSet v₀ k) measurable_const).inter
    (measurableSet_eq_fun (measurable_auxActingVertex v₀ k) measurable_const)

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma local_state_cell [DecidableEq V] (v₀ : V) (k : ℕ) (S : Finset V) (u : V) :
    ∀ ξ₁ ξ₂ : ℕ → Bool × (V → V), (∀ j < k, ξ₁ j = ξ₂ j) →
      (auxVisitedSet v₀ ξ₁ k = S ∧ auxActingVertex v₀ ξ₁ k = u ↔
        auxVisitedSet v₀ ξ₂ k = S ∧ auxActingVertex v₀ ξ₂ k = u) := fun _ _ h ↦ by
  rw [auxVisitedSet_congr_of_lt h, auxActingVertex_congr_of_lt h]

private lemma measureReal_prefix_inter_state_auxOffspring_of_true [DecidableEq V]
    (G : SimpleGraph V) (v₀ : V) (p : unitInterval) (k : ℕ)
    {B : Set (ℕ → Bool × (V → V))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B))
    (S : Finset V) (u : V) (x : ℕ) (T : Set V)
    (hiff : ∀ ξ, auxVisitedSet v₀ ξ k = S → auxActingVertex v₀ ξ k = u →
      (auxOffspring v₀ ξ k = x ↔ (ξ k).1 = true ∧ (ξ k).2 u ∈ T)) :
    (frogAuxMeasure G p).real
        ((B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}) ∩
          {ξ | auxOffspring v₀ ξ k = x}) =
      (p : ℝ) * (frogStepMeasure G u).real T *
        (frogAuxMeasure G p).real
          (B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}) := by
  let B' := B ∩ {ξ : ℕ → Bool × (V → V) | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}
  have hinter : B' ∩ {ξ | auxOffspring v₀ ξ k = x} =
      B' ∩ {ξ | ξ k ∈ {y : Bool × (V → V) | y.1 = true ∧ y.2 u ∈ T}} := by
    ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B']
    exact and_congr_right fun ⟨_, hS, hu⟩ ↦ hiff ξ hS hu
  have hstep : (frogLocalStepMeasure G p).real {y : Bool × (V → V) | y.1 = true ∧ y.2 u ∈ T} =
      (p : ℝ) * (frogStepMeasure G u).real T := by
    rw [frogLocalStepMeasure_real_prod_event,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
  rw [hinter, measureReal_prefix_inter_eval_frogAuxMeasure G p k
      (hB_meas.inter (measurableSet_state_cell v₀ k S u))
      (fun ξ₁ ξ₂ h ↦ and_congr (hB_loc ξ₁ ξ₂ h) (local_state_cell v₀ k S u ξ₁ ξ₂ h)),
    hstep, mul_comm]

/-- Joint probability of a prefix-local cell `(auxVisitedSet = S, auxActingVertex = u)` and
`auxOffspring v₀ · k = 1` on any finite graph `G`. -/
theorem measureReal_prefix_inter_state_auxOffspring_eq_one [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (p : unitInterval) (k : ℕ) {B : Set (ℕ → Bool × (V → V))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) (S : Finset V) (u : V) :
    (frogAuxMeasure G p).real
        ((B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}) ∩
          {ξ | auxOffspring v₀ ξ k = 1}) =
      (p : ℝ) * (frogStepMeasure G u).real (S : Set V) *
        (frogAuxMeasure G p).real
          (B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}) :=
  measureReal_prefix_inter_state_auxOffspring_of_true G v₀ p k hB_meas hB_loc S u 1 (S : Set V)
    fun ξ hS hu ↦ by rw [auxOffspring_eq_one_iff, hS, hu]; simp

/-- Joint probability of a prefix-local cell `(auxVisitedSet = S, auxActingVertex = u)` and
`auxOffspring v₀ · k = 2` on any finite graph `G`. -/
theorem measureReal_prefix_inter_state_auxOffspring_eq_two [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (p : unitInterval) (k : ℕ) {B : Set (ℕ → Bool × (V → V))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) (S : Finset V) (u : V) :
    (frogAuxMeasure G p).real
        ((B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}) ∩
          {ξ | auxOffspring v₀ ξ k = 2}) =
      (p : ℝ) * (frogStepMeasure G u).real (S : Set V)ᶜ *
        (frogAuxMeasure G p).real
          (B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}) :=
  measureReal_prefix_inter_state_auxOffspring_of_true G v₀ p k hB_meas hB_loc S u 2 (S : Set V)ᶜ
    fun ξ hS hu ↦ by rw [auxOffspring_eq_two_iff, hS, hu]; simp

end GeneralGraphPrefix

section CompleteGraphTransitions

private lemma completeGraph_degree_eq {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1)) :
    (⊤ : SimpleGraph (Fin (n + 1))).degree u = n ∧
      ((⊤ : SimpleGraph (Fin (n + 1))).neighborFinset u).Nonempty := by
  have hdeg : (⊤ : SimpleGraph (Fin (n + 1))).degree u = n := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]; omega
  refine ⟨hdeg, Finset.card_pos.mp ?_⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega

/-- On `K_{n+1}` (`1 ≤ n`), a uniform step from `u ∈ S` lands inside `S` with probability
`(S.card - 1) / n`. -/
theorem frogStepMeasure_completeGraph_real_finset_of_mem {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin (n + 1))} {u : Fin (n + 1)} (hu : u ∈ S) :
    (frogStepMeasure (⊤ : SimpleGraph (Fin (n + 1))) u).real (S : Set (Fin (n + 1))) =
      ((S.card : ℝ) - 1) / n := by
  obtain ⟨hdeg, hne⟩ := completeGraph_degree_eq hn u
  rw [frogStepMeasure_real_finset_of_nonempty hne S, hdeg]
  have hinter : S ∩ (⊤ : SimpleGraph (Fin (n + 1))).neighborFinset u = S.erase u := by
    ext w; simp [Finset.mem_erase, and_comm]
  rw [hinter, Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]

/-- On `K_{n+1}` (`1 ≤ n`), a uniform step from `u ∈ S` lands outside `S` with probability
`(n - S.card + 1) / n`. -/
theorem frogStepMeasure_completeGraph_real_compl_of_mem {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin (n + 1))} {u : Fin (n + 1)} (hu : u ∈ S) :
    (frogStepMeasure (⊤ : SimpleGraph (Fin (n + 1))) u).real (S : Set (Fin (n + 1)))ᶜ =
      ((n : ℝ) - S.card + 1) / n := by
  obtain ⟨hdeg, hne⟩ := completeGraph_degree_eq hn u
  rw [← Finset.coe_compl, frogStepMeasure_real_finset_of_nonempty hne Sᶜ, hdeg]
  have hinter : Sᶜ ∩ (⊤ : SimpleGraph (Fin (n + 1))).neighborFinset u = Sᶜ := by
    ext w; simp only [Finset.mem_inter, Finset.mem_compl, SimpleGraph.mem_neighborFinset,
      SimpleGraph.top_adj, ne_eq, and_iff_left_iff_imp]
    intro hw heq; exact hw (heq ▸ hu)
  have hle : S.card ≤ n + 1 := by simpa using Finset.card_le_univ S
  rw [hinter, Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  ring

private lemma measurableSet_auxPotVisited_eq {V : Type*} [Finite V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (v₀ : V) (k v : ℕ) :
    MeasurableSet {ξ : ℕ → Bool × (V → V) | auxPotVisited v₀ ξ k = v} :=
  measurableSet_eq_fun (measurable_auxPotVisited v₀ k) measurable_const

private lemma local_auxPotVisited_eq {V : Type*} [DecidableEq V] (v₀ : V) (k v : ℕ) :
    ∀ ξ₁ ξ₂ : ℕ → Bool × (V → V), (∀ j < k, ξ₁ j = ξ₂ j) →
      (auxPotVisited v₀ ξ₁ k = v ↔ auxPotVisited v₀ ξ₂ k = v) := fun _ _ h ↦ by
  rw [auxPotVisited_congr_of_lt h]

private lemma measureReal_prefix_inter_auxPotVisited_of_cell {n : ℕ} (v₀ : Fin (n + 1))
    (p : unitInterval) (k v x : ℕ) (c : ℝ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (hcell : ∀ S : Finset (Fin (n + 1)), ∀ u : Fin (n + 1), S.card = v → u ∈ S →
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          ((B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u}) ∩
            {ξ | auxOffspring v₀ ξ k = x}) =
        c * (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          (B ∩ {ξ | auxVisitedSet v₀ ξ k = S ∧ auxActingVertex v₀ ξ k = u})) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = x}) =
      c * (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v}) := by
  let idxSet := Finset.univ.filter fun q : Finset (Fin (n + 1)) × Fin (n + 1) ↦
    q.1.card = v ∧ q.2 ∈ q.1
  let cell : Finset (Fin (n + 1)) × Fin (n + 1) →
      Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    fun q ↦ B ∩ {ξ | auxVisitedSet v₀ ξ k = q.1 ∧ auxActingVertex v₀ ξ k = q.2}
  have hpart : B ∩ {ξ | auxPotVisited v₀ ξ k = v} = ⋃ q ∈ idxSet, cell q := by
    ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop, idxSet, cell]
    exact ⟨fun ⟨hB, hv⟩ ↦ ⟨(auxVisitedSet v₀ ξ k, auxActingVertex v₀ ξ k),
      ⟨by rw [← auxPotVisited_eq_card_auxVisitedSet, hv],
        auxActingVertex_mem_auxVisitedSet v₀ ξ k⟩, hB, rfl, rfl⟩,
      fun ⟨q, ⟨hcard, _⟩, hB, hS, _⟩ ↦ ⟨hB, by rw [auxPotVisited_eq_card_auxVisitedSet, hS, hcard]⟩⟩
  have hdisj : (idxSet : Set (Finset (Fin (n + 1)) × Fin (n + 1))).PairwiseDisjoint cell :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (Prod.ext (h₁.2.1.symm.trans h₂.2.1) (h₁.2.2.symm.trans h₂.2.2))
  rw [show B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = x} =
        ⋃ q ∈ idxSet, (cell q ∩ {ξ | auxOffspring v₀ ξ k = x}) by rw [hpart, Set.iUnion₂_inter],
    measureReal_biUnion_finset (hdisj.mono fun _ ↦ Set.inter_subset_left) fun q _ ↦
      (hB_meas.inter (measurableSet_state_cell v₀ k q.1 q.2)).inter
        (measurableSet_eq_fun (measurable_auxOffspring v₀ k) measurable_const),
    hpart, measureReal_biUnion_finset hdisj
      (fun q _ ↦ hB_meas.inter (measurableSet_state_cell v₀ k q.1 q.2)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun q hq ↦
    let ⟨hcard, hu⟩ := (Finset.mem_filter.mp hq).2; hcell q.1 q.2 hcard hu

/-- Joint probability of a prefix-local event `B`, `auxPotVisited v₀ · k = v`, and
`auxOffspring v₀ · k = 0` on `K_{n+1}`. -/
theorem measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_zero {n : ℕ}
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v : ℕ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = 0}) =
      (1 - (p : ℝ)) *
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          (B ∩ {ξ | auxPotVisited v₀ ξ k = v}) :=
  measureReal_prefix_inter_auxOffspring_eq_zero ⊤ v₀ p k
    (hB_meas.inter (measurableSet_auxPotVisited_eq v₀ k v)) fun ξ₁ ξ₂ h ↦
      and_congr (hB_loc ξ₁ ξ₂ h) (local_auxPotVisited_eq v₀ k v ξ₁ ξ₂ h)

/-- Joint probability of a prefix-local event `B`, `auxPotVisited v₀ · k = v`, and
`auxOffspring v₀ · k = 1` on `K_{n+1}` (`1 ≤ n`). -/
theorem measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_one {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v : ℕ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = 1}) =
      ((p : ℝ) * ((v : ℝ) - 1) / n) *
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          (B ∩ {ξ | auxPotVisited v₀ ξ k = v}) :=
  measureReal_prefix_inter_auxPotVisited_of_cell v₀ p k v 1
    ((p : ℝ) * ((v : ℝ) - 1) / n) hB_meas fun S u hcard hu ↦ by
      rw [measureReal_prefix_inter_state_auxOffspring_eq_one ⊤ v₀ p k hB_meas hB_loc S u,
        frogStepMeasure_completeGraph_real_finset_of_mem hn hu, hcard, mul_div_assoc]

/-- Joint probability of a prefix-local event `B`, `auxPotVisited v₀ · k = v`, and
`auxOffspring v₀ · k = 2` on `K_{n+1}` (`1 ≤ n`). -/
theorem measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_two {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v : ℕ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = 2}) =
      ((p : ℝ) * ((n : ℝ) - v + 1) / n) *
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          (B ∩ {ξ | auxPotVisited v₀ ξ k = v}) :=
  measureReal_prefix_inter_auxPotVisited_of_cell v₀ p k v 2
    ((p : ℝ) * ((n : ℝ) - v + 1) / n) hB_meas fun S u hcard hu ↦ by
      rw [measureReal_prefix_inter_state_auxOffspring_eq_two ⊤ v₀ p k hB_meas hB_loc S u,
        frogStepMeasure_completeGraph_real_compl_of_mem hn hu, hcard, mul_div_assoc]

/-- Unified joint probability formula for a prefix-local event `B`, `auxPotVisited v₀ · k = v`,
and `auxOffspring v₀ · k = x` on `K_{n+1}` (`1 ≤ n`). -/
theorem measureReal_prefix_inter_auxPotVisited_auxOffspring_eq {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v x : ℕ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B)) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = x}) =
      (if x = 0 then 1 - (p : ℝ)
       else if x = 1 then (p : ℝ) * ((v : ℝ) - 1) / n
       else if x = 2 then (p : ℝ) * ((n : ℝ) - v + 1) / n
       else 0) *
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          (B ∩ {ξ | auxPotVisited v₀ ξ k = v}) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_zero v₀ p k v hB_meas hB_loc
  · rcases eq_or_ne x 1 with rfl | hx1
    · simpa using
        measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_one hn v₀ p k v hB_meas hB_loc
    · rcases eq_or_ne x 2 with rfl | hx2
      · simpa using
          measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_two hn v₀ p k v hB_meas hB_loc
      · rw [show B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = x} = ∅ by
          ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro _ hx; have hle := auxOffspring_le_two v₀ ξ k; omega, measureReal_empty]
        simp [hx0, hx1, hx2]

/-- Joint probability of `auxPotVisited v₀ · k = v` and `auxOffspring v₀ · k = x` on `K_{n+1}`
(`1 ≤ n`). -/
theorem measureReal_auxPotVisited_inter_auxOffspring_eq {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v x : ℕ) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        ({ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = x}) =
      (if x = 0 then 1 - (p : ℝ)
       else if x = 1 then (p : ℝ) * ((v : ℝ) - 1) / n
       else if x = 2 then (p : ℝ) * ((n : ℝ) - v + 1) / n
       else 0) *
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ | auxPotVisited v₀ ξ k = v} := by
  simpa using measureReal_prefix_inter_auxPotVisited_auxOffspring_eq hn v₀ p k v x
    MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)

private lemma cond_real_auxPotVisited_auxOffspring_of_inter {n : ℕ} (v₀ : Fin (n + 1))
    (p : unitInterval) (k v x : ℕ) (c : ℝ)
    (hv : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ | auxPotVisited v₀ ξ k = v} ≠ 0)
    (hinter : (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        ({ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = x}) =
      c * (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | auxPotVisited v₀ ξ k = v}) :
    ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[| {ξ | auxPotVisited v₀ ξ k = v}]).real
        {ξ | auxOffspring v₀ ξ k = x} = c := by
  let P := frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
  have hv_real : P.real {ξ | auxPotVisited v₀ ξ k = v} ≠ 0 :=
    (ENNReal.toReal_pos hv (measure_ne_top P _)).ne'
  rw [measureReal_def, cond_apply' (measurableSet_eq_fun (measurable_auxOffspring v₀ k)
    measurable_const), ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, hinter, mul_comm, mul_assoc, mul_inv_cancel₀ hv_real, mul_one]

/-- Conditional probability that `auxOffspring v₀ · k = 0` given `auxPotVisited v₀ · k = v`
on `K_{n+1}` (`1 ≤ n`). -/
theorem measureReal_cond_auxPotVisited_auxOffspring_eq_zero {n : ℕ} (v₀ : Fin (n + 1))
    (p : unitInterval) (k v : ℕ)
    (hv : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ | auxPotVisited v₀ ξ k = v} ≠ 0) :
    ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[| {ξ | auxPotVisited v₀ ξ k = v}]).real
        {ξ | auxOffspring v₀ ξ k = 0} = 1 - (p : ℝ) :=
  cond_real_auxPotVisited_auxOffspring_of_inter v₀ p k v 0 (1 - (p : ℝ)) hv <| by
    simpa only [Set.univ_inter] using measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_zero
      v₀ p k v MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)

/-- Conditional probability that `auxOffspring v₀ · k = 1` given `auxPotVisited v₀ · k = v`
on `K_{n+1}` (`1 ≤ n`). -/
theorem measureReal_cond_auxPotVisited_auxOffspring_eq_one {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v : ℕ)
    (hv : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ | auxPotVisited v₀ ξ k = v} ≠ 0) :
    ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[| {ξ | auxPotVisited v₀ ξ k = v}]).real
        {ξ | auxOffspring v₀ ξ k = 1} = (p : ℝ) * ((v : ℝ) - 1) / n :=
  cond_real_auxPotVisited_auxOffspring_of_inter v₀ p k v 1 ((p : ℝ) * ((v : ℝ) - 1) / n) hv <| by
    simpa only [Set.univ_inter] using measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_one
      hn v₀ p k v MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)

/-- Conditional probability that `auxOffspring v₀ · k = 2` given `auxPotVisited v₀ · k = v`
on `K_{n+1}` (`1 ≤ n`). -/
theorem measureReal_cond_auxPotVisited_auxOffspring_eq_two {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v : ℕ)
    (hv : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ | auxPotVisited v₀ ξ k = v} ≠ 0) :
    ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[| {ξ | auxPotVisited v₀ ξ k = v}]).real
        {ξ | auxOffspring v₀ ξ k = 2} = (p : ℝ) * ((n : ℝ) - v + 1) / n :=
  cond_real_auxPotVisited_auxOffspring_of_inter v₀ p k v 2
    ((p : ℝ) * ((n : ℝ) - v + 1) / n) hv <| by
      simpa only [Set.univ_inter] using measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_two
        hn v₀ p k v MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)

/-- Exact piecewise conditional distribution of `auxOffspring v₀ · k` given
`auxPotVisited v₀ · k = v` on `K_{n+1}` (`1 ≤ n`). -/
theorem measureReal_cond_auxPotVisited_auxOffspring_eq {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v x : ℕ)
    (hv : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ | auxPotVisited v₀ ξ k = v} ≠ 0) :
    ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[| {ξ | auxPotVisited v₀ ξ k = v}]).real
        {ξ | auxOffspring v₀ ξ k = x} =
      if x = 0 then 1 - (p : ℝ)
      else if x = 1 then (p : ℝ) * ((v : ℝ) - 1) / n
      else if x = 2 then (p : ℝ) * ((n : ℝ) - v + 1) / n
      else 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using measureReal_cond_auxPotVisited_auxOffspring_eq_zero v₀ p k v hv
  · rcases eq_or_ne x 1 with rfl | hx1
    · simpa using measureReal_cond_auxPotVisited_auxOffspring_eq_one hn v₀ p k v hv
    · rcases eq_or_ne x 2 with rfl | hx2
      · simpa using measureReal_cond_auxPotVisited_auxOffspring_eq_two hn v₀ p k v hv
      · rw [show {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) | auxOffspring v₀ ξ k = x} = ∅ by
          ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have hle := auxOffspring_le_two v₀ ξ k; omega, measureReal_empty]
        simp [hx0, hx1, hx2]

/-- The conditional distribution of `auxOffspring v₀ · k` given `auxPotVisited v₀ · k = v` on
`K_{n+1}` (`1 ≤ n`) equals `ProbabilityTheory.binaryOffspringMeasure`. -/
theorem cond_map_auxOffspring_eq_binaryOffspringMeasure {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k v : ℕ)
    (hv : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ | auxPotVisited v₀ ξ k = v} ≠ 0) :
    ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[|
        {ξ | auxPotVisited v₀ ξ k = v}]).map (auxOffspring v₀ · k) =
      binaryOffspringMeasure (1 - (p : ℝ)) ((p : ℝ) * ((v : ℝ) - 1) / n)
        ((p : ℝ) * ((n : ℝ) - v + 1) / n) := by
  let C := (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[| {ξ | auxPotVisited v₀ ξ k = v}]
  have hprob : IsProbabilityMeasure C := cond_isProbabilityMeasure hv
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply (measurable_auxOffspring v₀ k) (measurableSet_singleton x),
    ← ENNReal.ofReal_toReal (measure_ne_top C _), ← measureReal_def,
    show C.real ((auxOffspring v₀ · k) ⁻¹' {x}) = C.real {ξ | auxOffspring v₀ ξ k = x} from rfl,
    measureReal_cond_auxPotVisited_auxOffspring_eq hn v₀ p k v x hv]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [binaryOffspringMeasure_apply]
  · rcases eq_or_ne x 1 with rfl | hx1
    · simp [binaryOffspringMeasure_apply]
    · rcases eq_or_ne x 2 with rfl | hx2
      · simp [binaryOffspringMeasure_apply]
      · simp [binaryOffspringMeasure_apply, hx0, hx1, hx2, hx0.symm, hx1.symm, hx2.symm]

private lemma measureReal_prefix_inter_auxOffspring_eq_two_decomp {n : ℕ}
    (v₀ : Fin (n + 1)) (p : unitInterval) (k : ℕ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (idxSet : Finset ℕ) (hpart : ∀ ξ ∈ B, auxPotVisited v₀ ξ k ∈ idxSet) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real B =
      ∑ v ∈ idxSet, (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v}) ∧
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxOffspring v₀ ξ k = 2}) =
      ∑ v ∈ idxSet, (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxPotVisited v₀ ξ k = v} ∩ {ξ | auxOffspring v₀ ξ k = 2}) := by
  let piece : ℕ → Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    fun v ↦ B ∩ {ξ | auxPotVisited v₀ ξ k = v}
  have hB : B = ⋃ v ∈ idxSet, piece v := by
    ext ξ; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, piece]
    exact ⟨fun h ↦ ⟨auxPotVisited v₀ ξ k, hpart ξ h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : (idxSet : Set ℕ).PairwiseDisjoint piece := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hB]
    exact measureReal_biUnion_finset hdisj fun v _ ↦
      hB_meas.inter (measurableSet_auxPotVisited_eq v₀ k v)
  · rw [show B ∩ {ξ | auxOffspring v₀ ξ k = 2} = ⋃ v ∈ idxSet,
        (piece v ∩ {ξ | auxOffspring v₀ ξ k = 2}) by conv_lhs => rw [hB, Set.iUnion₂_inter],
      measureReal_biUnion_finset (hdisj.mono fun _ ↦ Set.inter_subset_left) fun v _ ↦
        (hB_meas.inter (measurableSet_auxPotVisited_eq v₀ k v)).inter
          (measurableSet_eq_fun (measurable_auxOffspring v₀ k) measurable_const)]

/-- Lower bound on round-`k` discovery over a prefix-local `B` with `auxPotVisited ≤ m`. -/
theorem measureReal_prefix_inter_auxOffspring_eq_two_ge {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k m : ℕ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B))
    (hB_le : ∀ ξ ∈ B, auxPotVisited v₀ ξ k ≤ m) :
    ((p : ℝ) * ((n : ℝ) - m + 1) / n) * (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real B ≤
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxOffspring v₀ ξ k = 2}) := by
  obtain ⟨hsumB, hsumB'⟩ := measureReal_prefix_inter_auxOffspring_eq_two_decomp v₀ p k hB_meas
    (Finset.Icc 1 m) fun ξ hB ↦ Finset.mem_Icc.mpr ⟨auxPotVisited_pos v₀ ξ k, hB_le ξ hB⟩
  rw [hsumB, hsumB', Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hvm : (v : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).2
  rw [measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_two hn v₀ p k v hB_meas hB_loc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (unitInterval.nonneg p)) (Nat.cast_nonneg n))
    measureReal_nonneg

/-- Upper bound on round-`k` discovery over a prefix-local `B` with `m ≤ auxPotVisited`. -/
theorem measureReal_prefix_inter_auxOffspring_eq_two_le {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k m : ℕ)
    {B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1)))} (hB_meas : MeasurableSet B)
    (hB_loc : ∀ ξ₁ ξ₂, (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ B ↔ ξ₂ ∈ B))
    (hB_ge : ∀ ξ ∈ B, m ≤ auxPotVisited v₀ ξ k) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (B ∩ {ξ | auxOffspring v₀ ξ k = 2}) ≤
      ((p : ℝ) * ((n : ℝ) - m + 1) / n) *
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real B := by
  obtain ⟨hsumB, hsumB'⟩ := measureReal_prefix_inter_auxOffspring_eq_two_decomp v₀ p k hB_meas
    (Finset.Icc m (n + 1)) fun ξ hB ↦ Finset.mem_Icc.mpr
      ⟨hB_ge ξ hB, by simpa [Fintype.card_fin] using auxPotVisited_le_card v₀ ξ k⟩
  rw [hsumB, hsumB', Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hmv : (m : ℝ) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).1
  rw [measureReal_prefix_inter_auxPotVisited_auxOffspring_eq_two hn v₀ p k v hB_meas hB_loc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (unitInterval.nonneg p)) (Nat.cast_nonneg n))
    measureReal_nonneg

private lemma exists_pos_step_path_auxPotVisited {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin (n + 1))
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ k v : ℕ, 1 ≤ v → v ≤ k + 1 → v ≤ n + 1 →
      ∃ ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)), auxPotVisited v₀ ξ k = v ∧
        ∀ j < k, 0 < frogLocalStepMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ j} := by
  have h1ne0 : (1 : Fin (n + 1)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at hv
  have hshift_ne : ∀ z : Fin (n + 1), z + 1 ≠ z := fun z hz ↦
    h1ne0 (add_left_cancel (a := z) (by simpa using hz))
  have hstep_pos : ∀ (b : Bool) (f : Fin (n + 1) → Fin (n + 1)), (∀ z, f z ≠ z) →
      0 < frogLocalStepMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {(b, f)} := by
    intro b f hf
    rw [show ({(b, f)} : Set (Bool × (Fin (n + 1) → Fin (n + 1)))) =
          ({b} : Set Bool) ×ˢ Set.univ.pi (fun z ↦ {f z}) by ext x; simp [Prod.ext_iff, funext_iff],
      frogLocalStepMeasure_def, Measure.prod_prod, Measure.pi_pi, pos_iff_ne_zero]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun z _ ↦ ?_)
    · cases b
      · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
        have hsymm : 0 < (unitInterval.symm p : ℝ) := by rw [unitInterval.coe_symm_eq]; linarith
        exact ne_of_gt (ENNReal.coe_pos.mpr
          (NNReal.coe_pos.mp (by simpa [unitInterval.coe_toNNReal] using hsymm)))
      · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
        exact ne_of_gt (ENNReal.coe_pos.mpr
          (NNReal.coe_pos.mp (by simpa [unitInterval.coe_toNNReal] using hp0)))
    · have hadj : (⊤ : SimpleGraph (Fin (n + 1))).Adj z (f z) := by
        simp [SimpleGraph.top_adj, (hf z).symm]
      rw [frogStepMeasure_apply_singleton_of_nonempty
          ⟨f z, (SimpleGraph.mem_neighborSet _ _ _).mpr hadj⟩ (f z), ite_eq_left hadj]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  intro k; induction k with
  | zero =>
      intro v _ hvk _; obtain rfl : v = 1 := by omega
      exact ⟨fun _ ↦ (false, fun z ↦ z + 1), by simp, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      intro v hv1 hvk hvn
      rcases le_or_gt v (k + 1) with hle | hgt
      · obtain ⟨ξ', hξ'v, hξ'pos⟩ := ih v hv1 hle hvn
        let ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) :=
          fun j ↦ if j = k then (false, fun z ↦ z + 1) else ξ' j
        have heq : ∀ j < k, ξ j = ξ' j := fun j hj ↦ by simp [ξ, hj.ne]
        refine ⟨ξ, ?_, fun j hj ↦ ?_⟩
        · rw [auxPotVisited_succ, auxPotVisited_congr_of_lt heq, hξ'v,
            show auxOffspring v₀ ξ k = 0 from (auxOffspring_eq_zero_iff v₀ ξ k).mpr (by simp [ξ])]
          simp
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rw [heq j hlt]; exact hξ'pos j hlt
          · simp only [ξ, ↓reduceIte]; exact hstep_pos false (fun z ↦ z + 1) hshift_ne
      · obtain ⟨ξ', hξ'v, hξ'pos⟩ := ih (v - 1) (by omega) (by omega) (by omega)
        have hlt_card : (auxVisitedSet v₀ ξ' k).card < Fintype.card (Fin (n + 1)) := by
          rw [← auxPotVisited_eq_card_auxVisitedSet, hξ'v, Fintype.card_fin]; omega
        obtain ⟨w, hw_notMem⟩ : ∃ w : Fin (n + 1), w ∉ auxVisitedSet v₀ ξ' k := by
          by_contra h_all; push Not at h_all
          rw [Finset.eq_univ_iff_forall.mpr h_all, Finset.card_univ] at hlt_card
          exact lt_irrefl _ hlt_card
        let f : Fin (n + 1) → Fin (n + 1) := fun z ↦ if z ∈ auxVisitedSet v₀ ξ' k then w else z + 1
        have hf_ne : ∀ z : Fin (n + 1), f z ≠ z := fun z ↦ by
          by_cases hz : z ∈ auxVisitedSet v₀ ξ' k
          · simp only [f, hz, ↓reduceIte]; exact fun heq ↦ hw_notMem (heq ▸ hz)
          · simp only [f, hz, ↓reduceIte]; exact hshift_ne z
        let ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) := fun j ↦ if j = k then (true, f) else ξ' j
        have heq : ∀ j < k, ξ j = ξ' j := fun j hj ↦ by simp [ξ, hj.ne]
        refine ⟨ξ, ?_, fun j hj ↦ ?_⟩
        · rw [auxPotVisited_succ, auxPotVisited_congr_of_lt heq, hξ'v]
          have hoff : auxOffspring v₀ ξ k = 2 := by
            rw [auxOffspring_eq_two_iff, auxVisitedSet_congr_of_lt heq]
            have hu_mem : auxActingVertex v₀ ξ k ∈ auxVisitedSet v₀ ξ' k := by
              rw [← auxVisitedSet_congr_of_lt heq]; exact auxActingVertex_mem_auxVisitedSet v₀ ξ k
            rw [show ξ k = (true, f) by simp [ξ]]
            refine ⟨rfl, ?_⟩; simp only [f, hu_mem, ↓reduceIte]; exact hw_notMem
          simp [hoff]; omega
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rw [heq j hlt]; exact hξ'pos j hlt
          · simp only [ξ, ↓reduceIte]; exact hstep_pos true f hf_ne

/-- Non-vacuity of the conditioning event `{ξ | auxPotVisited v₀ ξ k = v}` on `K_{n+1}` when
`1 ≤ n`, `0 < p < 1`, and `1 ≤ v ≤ min (k + 1) (n + 1)`. -/
theorem frogAuxMeasure_auxPotVisited_ne_zero {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin (n + 1))
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {k v : ℕ}
    (hv1 : 1 ≤ v) (hvk : v ≤ k + 1) (hvn : v ≤ n + 1) :
    frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ | auxPotVisited v₀ ξ k = v} ≠ 0 := by
  obtain ⟨ξ₀, hξ₀v, hξ₀pos⟩ := exists_pos_step_path_auxPotVisited hn v₀ hp0 hp1 k v hv1 hvk hvn
  let cyl : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    ⋂ j : Fin k, (fun ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) ↦ ξ j.1) ⁻¹' {ξ₀ j.1}
  have hsub : cyl ⊆ {ξ | auxPotVisited v₀ ξ k = v} := fun ξ hξ ↦ by
    simp only [cyl, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hξ
    change auxPotVisited v₀ ξ k = v
    rw [auxPotVisited_congr_of_lt fun j hj ↦ hξ ⟨j, hj⟩, hξ₀v]
  have hcyl : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p cyl =
      ∏ j : Fin k, frogLocalStepMeasure (⊤ : SimpleGraph (Fin (n + 1))) p {ξ₀ j.1} := by
    rw [show cyl = ⋂ j : Fin k, (fun ξ ↦ ξ j.1) ⁻¹' {ξ₀ j.1} from rfl,
      ((iIndepFun_eval_frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).precomp
        (Fin.val_injective (n := k))).meas_iInter
        fun j ↦ ⟨{ξ₀ j.1}, MeasurableSet.of_discrete, rfl⟩]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply j.1) MeasurableSet.of_discrete,
      (hasLaw_eval_frogAuxMeasure ⊤ p j.1).map_eq]
  exact fun h0 ↦ (by rw [hcyl]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hξ₀pos j.1 j.2).ne' :
    frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p cyl ≠ 0) (measure_mono_null hsub h0)

end CompleteGraphTransitions

end PrefixFactorizationAndCompleteGraph

/-! ### 3. Distributional equivalence of total visited counts for `p < 1` -/

section DistributionalEquivalence

variable {V : Type*} [DecidableEq V]

private def seqStep (st : Finset V × List (V × ℕ × V)) (step : Bool × (V → V)) :
    Finset V × List (V × ℕ × V) :=
  match st.2 with
  | [] => st
  | (u, m, pos) :: rest =>
      if step.1 = false then (st.1, rest)
      else let y : V := step.2 pos
        if y ∈ st.1 then (st.1, rest ++ [(u, m + 1, y)])
        else (insert y st.1, rest ++ [(u, m + 1, y), (y, 0, y)])

private lemma seqStep_nil (vis : Finset V) (step : Bool × (V → V)) :
    seqStep (vis, []) step = (vis, []) := rfl

private lemma seqStep_cons (vis : Finset V) (u : V) (m : ℕ) (pos : V)
    (rest : List (V × ℕ × V)) (step : Bool × (V → V)) :
    seqStep (vis, (u, m, pos) :: rest) step =
      if step.1 = false then (vis, rest)
      else if step.2 pos ∈ vis then (vis, rest ++ [(u, m + 1, step.2 pos)])
      else (insert (step.2 pos) vis,
        rest ++ [(u, m + 1, step.2 pos), (step.2 pos, 0, step.2 pos)]) := rfl

private def seqState (v₀ : V) (ξ : ℕ → Bool × (V → V)) : ℕ → Finset V × List (V × ℕ × V)
  | 0 => ({v₀}, [(v₀, 0, v₀)])
  | k + 1 => seqStep (seqState v₀ ξ k) (ξ k)

private def seqUsed (v₀ : V) (ξ : ℕ → Bool × (V → V)) : ℕ → Finset (V × ℕ)
  | 0 => ∅
  | k + 1 => match (seqState v₀ ξ k).2 with
    | [] => seqUsed v₀ ξ k | (u, m, _) :: _ => insert (u, m) (seqUsed v₀ ξ k)

private def seqCoord (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) : V × ℕ :=
  match (seqState v₀ ξ k).2 with | [] => (v₀, 0) | (u, m, _) :: _ => (u, m)

private lemma seqState_congr_of_lt {v₀ : V} {ξ₁ ξ₂ : ℕ → Bool × (V → V)} {k : ℕ}
    (h : ∀ j < k, ξ₁ j = ξ₂ j) : seqState v₀ ξ₁ k = seqState v₀ ξ₂ k := by
  induction k with | zero => rfl | succ k ih =>
    simp only [seqState]
    rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma seqUsed_mono (v₀ : V) (ξ : ℕ → Bool × (V → V)) : Monotone (seqUsed v₀ ξ) :=
  monotone_nat_of_le_succ fun k ↦ by
    simp only [seqUsed]; cases (seqState v₀ ξ k).2 with
    | nil => exact Subset.rfl | cons _ _ => exact Finset.subset_insert _ _

private lemma seqState_inv (v₀ : V) (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    (∀ t ∈ (seqState v₀ ξ k).2, t.1 ∈ (seqState v₀ ξ k).1 ∧ (t.1, t.2.1) ∉ seqUsed v₀ ξ k) ∧
    (∀ um ∈ seqUsed v₀ ξ k, um.1 ∈ (seqState v₀ ξ k).1) ∧
    ((seqState v₀ ξ k).2.map Prod.fst).Nodup ∧
    (∀ t ∈ (seqState v₀ ξ k).2, ∀ i : ℕ, (t.1, i) ∈ seqUsed v₀ ξ k → i < t.2.1) := by
  induction k with | zero => simp [seqState, seqUsed] | succ k ih =>
      rcases ih with ⟨hq, hused, hnodup, hlt⟩; simp only [seqState, seqUsed]
      rcases hst : seqState v₀ ξ k with ⟨vis, q⟩; rw [hst] at hq hused hnodup hlt
      cases q with
      | nil => rw [seqStep_nil]
               exact ⟨fun _ ht ↦ by simp at ht, hused, by simp, fun _ ht ↦ by simp at ht⟩
      | cons hd rest =>
          rcases hd with ⟨u, m, pos⟩; simp only [List.map_cons, List.nodup_cons] at hnodup
          have hu_mem : u ∈ vis := (hq (u, m, pos) (by simp)).1
          have hused' : ∀ um ∈ insert (u, m) (seqUsed v₀ ξ k), um.1 ∈ vis := fun um hum ↦
            (Finset.mem_insert.mp hum).elim (fun h ↦ h ▸ hu_mem) (hused um)
          have hrest : ∀ t ∈ rest,
              (t.1 ∈ vis ∧ (t.1, t.2.1) ∉ insert (u, m) (seqUsed v₀ ξ k)) ∧
              (∀ i : ℕ, (t.1, i) ∈ insert (u, m) (seqUsed v₀ ξ k) → i < t.2.1) := by
            intro t ht; have ht0 := hq t (List.mem_cons_of_mem _ ht)
            have hne : t.1 ≠ u := fun heq ↦ hnodup.1 (heq ▸ List.mem_map_of_mem ht)
            refine ⟨⟨ht0.1, fun hmem ↦ (Finset.mem_insert.mp hmem).elim
              (fun h ↦ hne (congrArg Prod.fst h)) ht0.2⟩, fun i hi ↦ (Finset.mem_insert.mp hi).elim
                (fun heq ↦ absurd (congrArg Prod.fst heq) hne)
                (hlt t (List.mem_cons_of_mem _ ht) i)⟩
          rw [seqStep_cons]
          by_cases hsurv : (ξ k).1 = false
          · simp only [hsurv, ↓reduceIte]
            exact ⟨fun t ht ↦ (hrest t ht).1, hused', hnodup.2, fun t ht ↦ (hrest t ht).2⟩
          · have htrue : (ξ k).1 = true := Bool.eq_true_of_not_eq_false hsurv
            simp only [htrue, Bool.true_eq_false, ↓reduceIte]
            have hum_lt : ∀ i : ℕ, (u, i) ∈ insert (u, m) (seqUsed v₀ ξ k) → i < m + 1 :=
              fun i hi ↦ (Finset.mem_insert.mp hi).elim
                (fun heq ↦ by have hs := congrArg Prod.snd heq; omega)
                (fun h ↦ by have hlt' := hlt (u, m, pos) (by simp) i h; dsimp at hlt'; omega)
            have hum1 : (u, m + 1) ∉ insert (u, m) (seqUsed v₀ ξ k) :=
              fun h ↦ absurd (hum_lt (m + 1) h) (lt_irrefl _)
            by_cases hy : (ξ k).2 pos ∈ vis
            · simp only [hy, ↓reduceIte]
              refine ⟨fun t ht ↦ (List.mem_append.mp ht).elim (fun h ↦ (hrest t h).1)
                (fun h ↦ by simp only [List.mem_singleton] at h; subst h; exact ⟨hu_mem, hum1⟩),
                hused', ?_, fun t ht ↦ (List.mem_append.mp ht).elim (fun h ↦ (hrest t h).2)
                (fun h ↦ by simp only [List.mem_singleton] at h; subst h; exact hum_lt)⟩
              rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
              refine ⟨hnodup.2, by simp, fun a ha b hb heq ↦ ?_⟩
              simp only [List.mem_singleton] at hb; subst hb; exact hnodup.1 (heq ▸ ha)
            · simp only [hy, ↓reduceIte]
              have hyu : (ξ k).2 pos ≠ u := fun heq ↦ hy (heq ▸ hu_mem)
              refine ⟨fun t ht ↦ ?_, fun um hum ↦ Finset.mem_insert_of_mem (hused' um hum),
                ?_, fun t ht i hi ↦ ?_⟩
              · rcases List.mem_append.mp ht with ht' | ht'
                · exact ⟨Finset.mem_insert_of_mem (hrest t ht').1.1, (hrest t ht').1.2⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
                  rcases ht' with rfl | rfl
                  · exact ⟨Finset.mem_insert_of_mem hu_mem, hum1⟩
                  · exact ⟨Finset.mem_insert_self _ _, fun hmem ↦ (Finset.mem_insert.mp hmem).elim
                      (fun heq ↦ hyu (congrArg Prod.fst heq))
                      (fun hmem' ↦ hy (hused ((ξ k).2 pos, 0) hmem'))⟩
              · rw [List.map_append, List.map_cons, List.map_cons, List.map_nil, List.nodup_append]
                refine ⟨hnodup.2, by simp [hyu.symm], fun a ha b hb heq ↦ ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl
                · exact hnodup.1 (heq ▸ ha)
                · rcases List.mem_map.mp ha with ⟨z, hz, rfl⟩
                  exact hy (heq ▸ (hq z (List.mem_cons_of_mem _ hz)).1)
              · rcases List.mem_append.mp ht with ht' | ht'
                · exact (hrest t ht').2 i hi
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
                  rcases ht' with rfl | rfl
                  · exact hum_lt i hi
                  · exact (Finset.mem_insert.mp hi).elim
                      (fun heq ↦ absurd (congrArg Prod.fst heq) hyu)
                      (fun hi' ↦ absurd (hused ((ξ k).2 pos, i) hi') hy)

private lemma seqCoord_mem_seqUsed_of_lt {v₀ : V} {ξ : ℕ → Bool × (V → V)} {i j : ℕ}
    (hij : i < j) (hne : (seqState v₀ ξ i).2 ≠ []) : seqCoord v₀ ξ i ∈ seqUsed v₀ ξ j := by
  refine seqUsed_mono v₀ ξ hij ?_; simp only [seqCoord, seqUsed]
  cases hst : (seqState v₀ ξ i).2 with
  | nil => exact absurd hst hne | cons _ _ => exact Finset.mem_insert_self _ _

private lemma seqCoord_notMem_seqUsed {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hne : (seqState v₀ ξ k).2 ≠ []) : seqCoord v₀ ξ k ∉ seqUsed v₀ ξ k := by
  have hq := (seqState_inv v₀ ξ k).1; simp only [seqCoord]
  cases hst : (seqState v₀ ξ k).2 with
  | nil => exact absurd hst hne
  | cons hd _ => exact (hq hd (by simp [hst])).2

private lemma seqCoord_injOn {v₀ : V} {ξ : ℕ → Bool × (V → V)} {r : ℕ}
    (hr : ∀ j < r, (seqState v₀ ξ j).2 ≠ []) :
    Function.Injective (fun j : Fin r ↦ seqCoord v₀ ξ j.1) := by
  intro j₁ j₂ heq; change seqCoord v₀ ξ j₁.1 = seqCoord v₀ ξ j₂.1 at heq
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | h_eq | hlt
  · exact absurd (heq ▸ seqCoord_mem_seqUsed_of_lt hlt (hr j₁.1 j₁.2))
      (seqCoord_notMem_seqUsed (hr j₂.1 j₂.2))
  · exact Fin.ext h_eq
  · exact absurd (heq.symm ▸ seqCoord_mem_seqUsed_of_lt hlt (hr j₂.1 j₂.2))
      (seqCoord_notMem_seqUsed (hr j₁.1 j₁.2))

private lemma seqUsed_card_of_ne_nil {v₀ : V} {ξ : ℕ → Bool × (V → V)} {k : ℕ}
    (hk : ∀ j < k, (seqState v₀ ξ j).2 ≠ []) : (seqUsed v₀ ξ k).card = k := by
  induction k with
  | zero => simp [seqUsed]
  | succ k ih =>
      have hk' := ih (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
      have hne := hk k (Nat.lt_succ_self k); have hnot := seqCoord_notMem_seqUsed hne
      simp only [seqUsed, seqCoord] at hnot ⊢
      cases hst : (seqState v₀ ξ k).2 with
      | nil => exact absurd hst hne
      | cons _ _ => rw [hst] at hnot; rw [Finset.card_insert_of_notMem hnot, hk']

private lemma frogAuxStep_cons_eq (v₀ : V) (vis : Finset V) (u : V) (rest : List V)
    (step : Bool × (V → V)) :
    frogAuxStep v₀ (vis, u :: rest) step =
      if step.1 = false then (vis, rest, 0)
      else let y : V := step.2 u
        if y ∈ vis then (vis, rest ++ [y], 1) else (insert y vis, rest ++ [y, y], 2) := rfl

private lemma frogAuxStep_proj_eq_seqStep (v₀ : V) {st : Finset V × List (V × ℕ × V)}
    (hst : st.2 ≠ []) (step : Bool × (V → V)) :
    (frogAuxStep v₀ (st.1, st.2.map (fun t ↦ t.2.2)) step).1 = (seqStep st step).1 ∧
      (frogAuxStep v₀ (st.1, st.2.map (fun t ↦ t.2.2)) step).2.1 =
        (seqStep st step).2.map (fun t ↦ t.2.2) := by
  rcases st with ⟨vis, q⟩
  cases q with
  | nil => exact absurd rfl hst
  | cons hd rest =>
      rcases hd with ⟨u, m, pos⟩; rw [List.map_cons, frogAuxStep_cons_eq, seqStep_cons]
      by_cases hsurv : step.1 = false
      · simp [hsurv]
      · by_cases hy : step.2 pos ∈ vis <;> simp [hsurv, hy]

private lemma frogAuxState_eq_of_seqState_ne_nil (v₀ : V) (ξ : ℕ → Bool × (V → V)) {k : ℕ}
    (hk : ∀ j < k, (seqState v₀ ξ j).2 ≠ []) :
    (k : ℕ∞) ≤ auxExtinctionTime v₀ ξ ∧
      (frogAuxState v₀ ξ k).1 = (seqState v₀ ξ k).1 ∧
      (frogAuxState v₀ ξ k).2 = (seqState v₀ ξ k).2.map (fun t ↦ t.2.2) := by
  induction k with
  | zero => exact ⟨bot_le, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨hk_le, hk1, hk2⟩ := ih (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
      have hne : (seqState v₀ ξ k).2 ≠ [] := hk k (Nat.lt_succ_self k)
      have hlen : 0 < (auxActiveQueue v₀ ξ k).length := by
        rw [auxActiveQueue_apply, hk2, List.length_map]; exact List.length_pos_iff.mpr hne
      have hpos : 0 < auxPotActive v₀ ξ k := by
        have := auxActiveQueue_length_eq_auxPotActive hk_le; omega
      have hk_lt : (k : ℕ∞) < auxExtinctionTime v₀ ξ := lt_of_le_of_ne hk_le fun heq ↦ by
        have h0 := auxPotActive_eq_zero_of_auxExtinctionTime_eq heq.symm; omega
      have hsucc_le : ((k + 1 : ℕ) : ℕ∞) ≤ auxExtinctionTime v₀ ξ := by
        cases hR : auxExtinctionTime v₀ ξ with
        | top => simp
        | coe R => rw [hR, Nat.cast_lt] at hk_lt; rw [Nat.cast_le]; omega
      have hstep := frogAuxStep_proj_eq_seqStep v₀ hne (ξ k)
      have haux_eq : frogAuxState v₀ ξ k =
          ((seqState v₀ ξ k).1, (seqState v₀ ξ k).2.map (fun t ↦ t.2.2)) := Prod.ext hk1 hk2
      exact ⟨hsucc_le, by simp only [frogAuxState_succ, haux_eq, seqState]; exact hstep.1,
        by simp only [frogAuxState_succ, haux_eq, seqState]; exact hstep.2⟩

private lemma auxExtinctionTime_eq_iff_seqState (v₀ : V) (ξ : ℕ → Bool × (V → V)) (r : ℕ) :
    auxExtinctionTime v₀ ξ = (r : ℕ∞) ↔
      (∀ j < r, (seqState v₀ ξ j).2 ≠ []) ∧ (seqState v₀ ξ r).2 = [] := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨fun h ↦ absurd h (auxExtinctionTime_ne_zero v₀ ξ),
      fun ⟨_, h0⟩ ↦ by simp [seqState] at h0⟩
  · constructor
    · intro hR
      have hne_all : ∀ k ≤ r, ∀ j < k, (seqState v₀ ξ j).2 ≠ [] := by
        intro k; induction k with
        | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero _)
        | succ k ih =>
            intro hk j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact ih (Nat.le_of_lt hk) j hlt
            · have hj_lt : (j : ℕ∞) < auxExtinctionTime v₀ ξ := by rw [hR]; exact Nat.cast_lt.mpr hk
              have hpre := frogAuxState_eq_of_seqState_ne_nil v₀ ξ (ih (Nat.le_of_lt hk))
              have hlen := auxActiveQueue_length_eq_auxPotActive hj_lt.le
              have hpos := auxPotActive_pos_of_le_auxExtinctionTime hj_lt
              rw [auxActiveQueue_apply, hpre.2.2, List.length_map] at hlen
              intro hnil; rw [hnil, List.length_nil] at hlen; omega
      have hne := hne_all r le_rfl; refine ⟨hne, ?_⟩
      have hpre := frogAuxState_eq_of_seqState_ne_nil v₀ ξ hne
      have hlen := auxActiveQueue_length_eq_auxPotActive (by rw [hR])
      rw [auxActiveQueue_apply, hpre.2.2, List.length_map,
        auxPotActive_eq_zero_of_auxExtinctionTime_eq hR] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    · rintro ⟨hne, hnil⟩; have hpre := frogAuxState_eq_of_seqState_ne_nil v₀ ξ hne
      have hlen := auxActiveQueue_length_eq_auxPotActive hpre.1
      rw [auxActiveQueue_apply, hpre.2.2, hnil, List.map_nil, List.length_nil, Int.ofNat_zero]
        at hlen
      exact le_antisymm ((auxExtinctionTime_le_coe_iff v₀ ξ r).mpr
        ⟨r, le_rfl, Nat.pos_of_ne_zero hr0, hlen.symm⟩) hpre.1

private def frogSeqState (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    ℕ → Finset V × List (V × ℕ × V)
  | 0 => ({v₀}, [(v₀, 0, v₀)])
  | k + 1 => match (frogSeqState v₀ ω k).2 with
    | [] => frogSeqState v₀ ω k | (u, m, _) :: _ => seqStep (frogSeqState v₀ ω k) (ω u m)

private lemma frogSeqState_succ_nil (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (k : ℕ)
    {vis : Finset V} (hst : frogSeqState v₀ ω k = (vis, [])) :
    frogSeqState v₀ ω (k + 1) = (vis, []) := by
  change (match (frogSeqState v₀ ω k).2 with
    | [] => frogSeqState v₀ ω k | (u, m, _) :: _ => seqStep (frogSeqState v₀ ω k) (ω u m)) = _
  rw [hst]

private lemma frogSeqState_succ_cons (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (k : ℕ)
    {vis : Finset V} {u : V} {m : ℕ} {pos : V} {rest : List (V × ℕ × V)}
    (hst : frogSeqState v₀ ω k = (vis, (u, m, pos) :: rest)) :
    frogSeqState v₀ ω (k + 1) = seqStep (vis, (u, m, pos) :: rest) (ω u m) := by
  change (match (frogSeqState v₀ ω k).2 with
    | [] => frogSeqState v₀ ω k | (u, m, _) :: _ => seqStep (frogSeqState v₀ ω k) (ω u m)) = _
  rw [hst]

private def readTrace (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (j : ℕ) : Bool × (V → V) :=
  match (frogSeqState v₀ ω j).2 with | [] => (false, fun w ↦ w) | (u, m, _) :: _ => ω u m

private lemma frogSeqState_eq_seqState_readTrace (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (k : ℕ) :
    frogSeqState v₀ ω k = seqState v₀ (readTrace v₀ ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases hst : frogSeqState v₀ ω k with ⟨vis, q⟩
      cases q with
      | nil =>
          rw [frogSeqState_succ_nil v₀ ω k hst]; simp only [seqState, ← ih, hst, seqStep_nil]
      | cons hd rest =>
          rcases hd with ⟨u, m, pos⟩
          rw [frogSeqState_succ_cons v₀ ω k hst]; simp only [seqState, ← ih, readTrace, hst]

private lemma frogSeqState_inv (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (k : ℕ) :
    (∀ w ∈ (frogSeqState v₀ ω k).1, IsFrogReachable ω v₀ w) ∧
    (∀ t ∈ (frogSeqState v₀ ω k).2,
      IsFrogReachable ω v₀ t.1 ∧ frogParticleAlive ω t.1 t.2.1 = true ∧
        frogParticlePos ω t.1 t.2.1 = t.2.2) := by
  induction k with
  | zero =>
      simp only [frogSeqState, Finset.mem_singleton, List.mem_singleton, forall_eq]
      exact ⟨IsFrogReachable.root, IsFrogReachable.root, rfl, rfl⟩
  | succ k ih =>
      rcases ih with ⟨hvis, hq⟩; rcases hst : frogSeqState v₀ ω k with ⟨vis, q⟩; rw [hst] at hvis hq
      cases q with
      | nil => rw [frogSeqState_succ_nil v₀ ω k hst]; exact ⟨hvis, hq⟩
      | cons hd rest =>
          rcases hd with ⟨u, m, pos⟩; have hhd := hq (u, m, pos) (by simp)
          rw [frogSeqState_succ_cons v₀ ω k hst, seqStep_cons]
          by_cases hsurv : (ω u m).1 = false
          · simp only [hsurv, ↓reduceIte]; exact ⟨hvis, fun t ht ↦ hq t (List.mem_cons_of_mem _ ht)⟩
          · have htrue : (ω u m).1 = true := Bool.eq_true_of_not_eq_false hsurv
            have halive' : frogParticleAlive ω u (m + 1) = true := by
              simp [frogParticleAlive_succ, hhd.2.1, htrue]
            have hpos' : frogParticlePos ω u (m + 1) = (ω u m).2 pos := by
              simp [frogParticlePos_succ, hhd.2.1, htrue, hhd.2.2]
            have hreach_y : IsFrogReachable ω v₀ ((ω u m).2 pos) :=
              .step (m + 1) hhd.1 halive' hpos'
            simp only [htrue, Bool.true_eq_false, ↓reduceIte]
            by_cases hy : (ω u m).2 pos ∈ vis
            · simp only [hy, ↓reduceIte]
              refine ⟨hvis, fun t ht ↦ (List.mem_append.mp ht).elim
                (fun h ↦ hq t (List.mem_cons_of_mem _ h)) (fun h ↦ by
                  simp only [List.mem_singleton] at h; subst h; exact ⟨hhd.1, halive', hpos'⟩)⟩
            · simp only [hy, ↓reduceIte]
              refine ⟨fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hreach_y) (hvis w),
                fun t ht ↦ (List.mem_append.mp ht).elim (fun h ↦ hq t (List.mem_cons_of_mem _ h))
                  fun h ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl | rfl
                    · exact ⟨hhd.1, halive', hpos'⟩
                    · exact ⟨hreach_y, rfl, rfl⟩⟩

private lemma frogSeqState_visited_mono (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    Monotone (fun k ↦ (frogSeqState v₀ ω k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases hst : frogSeqState v₀ ω k with ⟨vis, q⟩
  cases q with
  | nil => rw [frogSeqState_succ_nil v₀ ω k hst]
  | cons hd rest =>
      rcases hd with ⟨u, m, pos⟩; rw [frogSeqState_succ_cons v₀ ω k hst, seqStep_cons]
      by_cases h1 : (ω u m).1 = false <;> by_cases h2 : (ω u m).2 pos ∈ vis <;> simp [h1, h2]

private lemma frogSeqState_mem_queue_of_mem_visited (v₀ : V) (ω : V → ℕ → Bool × (V → V))
    (k : ℕ) {u : V} (hu : u ∈ (frogSeqState v₀ ω k).1) :
    ∃ j ≤ k, (u, 0, u) ∈ (frogSeqState v₀ ω j).2 := by
  induction k with
  | zero =>
      simp only [frogSeqState, Finset.mem_singleton] at hu; subst hu
      exact ⟨0, le_rfl, by simp [frogSeqState]⟩
  | succ k ih =>
      rcases hst : frogSeqState v₀ ω k with ⟨vis, q⟩
      have lift : u ∈ vis → ∃ j ≤ k + 1, (u, 0, u) ∈ (frogSeqState v₀ ω j).2 := fun h ↦
        let ⟨j, hjk, hj⟩ := ih (by simpa [hst] using h); ⟨j, Nat.le_succ_of_le hjk, hj⟩
      cases q with
      | nil => rw [frogSeqState_succ_nil v₀ ω k hst] at hu; exact lift hu
      | cons hd rest =>
          rcases hd with ⟨a, i, pos⟩; rw [frogSeqState_succ_cons v₀ ω k hst, seqStep_cons] at hu
          by_cases h1 : (ω a i).1 = false
          · simp only [h1, ↓reduceIte] at hu; exact lift hu
          · have htrue : (ω a i).1 = true := Bool.eq_true_of_not_eq_false h1
            by_cases h2 : (ω a i).2 pos ∈ vis
            · simp only [htrue, Bool.true_eq_false, ↓reduceIte, h2] at hu; exact lift hu
            · simp only [htrue, Bool.true_eq_false, ↓reduceIte, h2, Finset.mem_insert] at hu
              rcases hu with rfl | hu'
              · exact ⟨k + 1, le_rfl, by
                  rw [frogSeqState_succ_cons v₀ ω k hst, seqStep_cons]; simp [htrue, h2]⟩
              · exact lift hu'

private lemma frogSeqState_popped_of_mem {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {r : ℕ}
    (hr : (frogSeqState v₀ ω r).2 = []) :
    ∀ d j : ℕ, j + d = r → ∀ t ∈ (frogSeqState v₀ ω j).2,
      ∃ j' < r, j ≤ j' ∧ ∃ rest, (frogSeqState v₀ ω j').2 = t :: rest := by
  intro d; induction d with
  | zero => intro j hjr t ht; rw [← hjr, Nat.add_zero] at hr; rw [hr] at ht; simp at ht
  | succ d ih =>
      intro j hjr t ht; rcases hst : frogSeqState v₀ ω j with ⟨vis, q⟩
      cases q with
      | nil => rw [hst] at ht; simp at ht
      | cons hd rest =>
          rw [hst] at ht
          rcases List.mem_cons.mp ht with rfl | hrest
          · exact ⟨j, by omega, le_rfl, rest, by simp [hst]⟩
          · have ht_next : t ∈ (frogSeqState v₀ ω (j + 1)).2 := by
              rcases hd with ⟨u, m, pos⟩; rw [frogSeqState_succ_cons v₀ ω j hst, seqStep_cons]
              by_cases h1 : (ω u m).1 = false <;> by_cases h2 : (ω u m).2 pos ∈ vis <;>
                simp [h1, h2, hrest]
            obtain ⟨j', hj'r, _, rest', hj'eq⟩ := ih (j + 1) (by omega) t ht_next
            exact ⟨j', hj'r, by omega, rest', hj'eq⟩

private lemma frogSeqState_visited_eq_isFrogReachable {v₀ : V} {ω : V → ℕ → Bool × (V → V)}
    {r : ℕ} (hr : (frogSeqState v₀ ω r).2 = []) :
    (frogSeqState v₀ ω r).1 = {w : V | IsFrogReachable ω v₀ w} := by
  ext w; simp only [Finset.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun hw ↦ (frogSeqState_inv v₀ ω r).1 w hw, fun hw ↦ ?_⟩
  have hpop_all : ∀ u ∈ (frogSeqState v₀ ω r).1, ∀ m : ℕ, frogParticleAlive ω u m = true →
      ∃ j < r, ∃ rest, (frogSeqState v₀ ω j).2 = (u, m, frogParticlePos ω u m) :: rest := by
    intro u hu m hm; induction m with
    | zero =>
        obtain ⟨j, hjr, hjmem⟩ := frogSeqState_mem_queue_of_mem_visited v₀ ω r hu
        obtain ⟨j', hj'r, _, rest, hj'eq⟩ :=
          frogSeqState_popped_of_mem hr (r - j) j (by omega) (u, 0, u) hjmem
        exact ⟨j', hj'r, rest, by simpa using hj'eq⟩
    | succ m ih =>
        simp only [frogParticleAlive_succ, Bool.and_eq_true] at hm
        obtain ⟨j, hjr, rest, hjeq⟩ := ih hm.1
        have hst : frogSeqState v₀ ω j =
            ((frogSeqState v₀ ω j).1, (u, m, frogParticlePos ω u m) :: rest) := Prod.ext rfl hjeq
        have hmem_next : (u, m + 1, (ω u m).2 (frogParticlePos ω u m)) ∈
            (frogSeqState v₀ ω (j + 1)).2 := by
          rw [frogSeqState_succ_cons v₀ ω j hst, seqStep_cons]
          simp only [hm.2, Bool.true_eq_false, ↓reduceIte]; split_ifs <;> simp
        exact (frogSeqState_popped_of_mem hr (r - (j + 1)) (j + 1) (by omega)
          (u, m + 1, frogParticlePos ω u (m + 1))
          (by simpa [frogParticlePos_succ, hm.1, hm.2] using hmem_next)).imp
          fun j' ⟨hj'r, _, rest', hj'eq⟩ ↦ ⟨hj'r, rest', hj'eq⟩
  induction hw with
  | root => exact frogSeqState_visited_mono v₀ ω (Nat.zero_le r) (by simp [frogSeqState])
  | @step u w m hu halive hpos ih =>
      cases m with
      | zero => simp only [frogParticlePos_zero] at hpos; rwa [← hpos]
      | succ m =>
          simp only [frogParticleAlive_succ, Bool.and_eq_true] at halive
          obtain ⟨j, hjr, rest, hjeq⟩ := hpop_all u ih m halive.1
          have hst : frogSeqState v₀ ω j =
              ((frogSeqState v₀ ω j).1, (u, m, frogParticlePos ω u m) :: rest) := Prod.ext rfl hjeq
          have hmem_next : (ω u m).2 (frogParticlePos ω u m) ∈ (frogSeqState v₀ ω (j + 1)).1 := by
            rw [frogSeqState_succ_cons v₀ ω j hst, seqStep_cons]
            simp only [halive.2, Bool.true_eq_false, ↓reduceIte]; split_ifs with hy <;> simp [hy]
          rw [← hpos, show frogParticlePos ω u (m + 1) = (ω u m).2 (frogParticlePos ω u m) by
            simp [frogParticlePos_succ, halive.1, halive.2]]
          exact frogSeqState_visited_mono v₀ ω (by omega : j + 1 ≤ r) hmem_next

private lemma exists_frogSeqState_empty_of_forall_surv_false [Finite V] (v₀ : V)
    {ω : V → ℕ → Bool × (V → V)} (hω : ∀ u : V, ∃ m : ℕ, (ω u m).1 = false) :
    ∃ r : ℕ, (∀ j < r, (frogSeqState v₀ ω j).2 ≠ []) ∧ (frogSeqState v₀ ω r).2 = [] := by
  have : Fintype V := Fintype.ofFinite V; classical
  let M : V → ℕ := fun u ↦ Nat.find (hω u)
  let B : ℕ := Finset.univ.sup M
  have halive_le : ∀ u m, frogParticleAlive ω u m = true → m ≤ M u := fun u m hm ↦ by
    by_contra hgt
    have hdead : frogParticleAlive ω u (M u + 1) = false := by
      rw [frogParticleAlive_succ, Nat.find_spec (hω u), Bool.and_false]
    have htrue := frogParticleAlive_anti (by omega : M u + 1 ≤ m) hm
    rw [hdead] at htrue; cases htrue
  let K : ℕ := Fintype.card V * (B + 1) + 1
  have hex : ∃ r ≤ K, (frogSeqState v₀ ω r).2 = [] := by
    by_contra hnone; push Not at hnone
    have hne : ∀ j < K, (seqState v₀ (readTrace v₀ ω) j).2 ≠ [] := fun j hj ↦ by
      rw [← frogSeqState_eq_seqState_readTrace]; exact hnone j (Nat.le_of_lt hj)
    have hsub : seqUsed v₀ (readTrace v₀ ω) K ⊆ Finset.univ ×ˢ Finset.range (B + 1) := by
      intro um hum
      have h_occ : ∀ k : ℕ, um ∈ seqUsed v₀ (readTrace v₀ ω) k → um.2 ≤ M um.1 := fun k ↦ by
        induction k with
        | zero => simp [seqUsed]
        | succ k ih =>
            intro hmem; simp only [seqUsed] at hmem
            cases hst : (seqState v₀ (readTrace v₀ ω) k).2 with
            | nil => rw [hst] at hmem; exact ih hmem
            | cons hd _ =>
                rw [hst] at hmem
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · exact halive_le hd.1 hd.2.1 ((frogSeqState_inv v₀ ω k).2 hd (by
                    rw [frogSeqState_eq_seqState_readTrace, hst]; simp)).2.1
                · exact ih hmem'
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((h_occ K hum).trans (Finset.le_sup (Finset.mem_univ _))))⟩
    have hle_card := Finset.card_le_card hsub
    rw [seqUsed_card_of_ne_nil hne, Finset.card_product, Finset.card_univ, Finset.card_range]
      at hle_card
    omega
  exact ⟨Nat.find hex,
    fun j hj hnil ↦ Nat.find_min hex hj ⟨hj.le.trans (Nat.find_spec hex).1, hnil⟩,
    (Nat.find_spec hex).2⟩

private def extTrace (r : ℕ) (xs : Fin r → Bool × (V → V)) : ℕ → Bool × (V → V) :=
  fun j ↦ if h : j < r then xs ⟨j, h⟩ else (false, fun w ↦ w)

private def IsTerminatingTrace (v₀ : V) (r : ℕ) (xs : Fin r → Bool × (V → V)) : Prop :=
  (∀ j : Fin r, (seqState v₀ (extTrace r xs) j.1).2 ≠ []) ∧
    (seqState v₀ (extTrace r xs) r).2 = []

private lemma isTerminatingTrace_prefix_match_iff (v₀ : V) {r : ℕ}
    {xs : Fin r → Bool × (V → V)} (hxs : IsTerminatingTrace v₀ r xs)
    (ω : V → ℕ → Bool × (V → V)) :
    (∀ j : Fin r, ω (seqCoord v₀ (extTrace r xs) j.1).1
        (seqCoord v₀ (extTrace r xs) j.1).2 = xs j) ↔
      (∀ j < r, readTrace v₀ ω j = extTrace r xs j) := by
  have hprefix : ∀ k ≤ r,
      (∀ j : Fin r, j.1 < k → ω (seqCoord v₀ (extTrace r xs) j.1).1
        (seqCoord v₀ (extTrace r xs) j.1).2 = xs j) ↔
      (∀ j < k, readTrace v₀ ω j = extTrace r xs j) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk; have ih' := ih (Nat.le_of_lt hk)
        have hst_eq : (∀ j < k, readTrace v₀ ω j = extTrace r xs j) →
            frogSeqState v₀ ω k = seqState v₀ (extTrace r xs) k := fun h ↦ by
          rw [frogSeqState_eq_seqState_readTrace]; exact seqState_congr_of_lt h
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hprev := ih'.mp fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
          intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · exact hprev j hjlt
          · have hjr : j < r := hk; have hcur := h ⟨j, hjr⟩ (Nat.lt_succ_self j)
            simp only [readTrace, hst_eq hprev, seqCoord] at hcur ⊢
            cases hq : (seqState v₀ (extTrace r xs) j).2 with
            | nil => exact absurd hq (hxs.1 ⟨j, hjr⟩)
            | cons _ _ => rw [hq] at hcur; simp [extTrace, hjr, hcur]
        · have hprev := ih'.mpr fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
          intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
          · exact hprev j hjlt
          · have hjr := h j.1 (hjeq ▸ Nat.lt_succ_self k)
            simp only [readTrace, hjeq ▸ hst_eq fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
              seqCoord] at hjr ⊢
            cases hq : (seqState v₀ (extTrace r xs) j.1).2 with
            | nil => exact absurd hq (hxs.1 j)
            | cons _ _ => rw [hq] at hjr; simpa [extTrace, j.2] using hjr
  simpa only [Fin.is_lt, true_implies] using hprefix r le_rfl

private lemma isTerminatingTrace_auxExtinctionTime {v₀ : V} {r : ℕ} {xs : Fin r → Bool × (V → V)}
    (hxs : IsTerminatingTrace v₀ r xs) {ξ : ℕ → Bool × (V → V)} (hm : ∀ j : Fin r, ξ j.1 = xs j) :
    auxExtinctionTime v₀ ξ = (r : ℕ∞) ∧
      (auxVisitedSet v₀ ξ r).card = (seqState v₀ (extTrace r xs) r).1.card := by
  have hcongr : ∀ k ≤ r, seqState v₀ ξ k = seqState v₀ (extTrace r xs) k := fun k hk ↦
    seqState_congr_of_lt fun j hj ↦ by
      have hjr : j < r := lt_of_lt_of_le hj hk; simpa [extTrace, hjr] using hm ⟨j, hjr⟩
  have hne : ∀ j < r, (seqState v₀ ξ j).2 ≠ [] := fun j hj ↦
    (hcongr j hj.le).symm ▸ hxs.1 ⟨j, hj⟩
  refine ⟨(auxExtinctionTime_eq_iff_seqState v₀ ξ r).mpr ⟨hne, (hcongr r le_rfl).symm ▸ hxs.2⟩, ?_⟩
  rw [auxVisitedSet_apply, (frogAuxState_eq_of_seqState_ne_nil v₀ ξ hne).2.1, hcongr r le_rfl]

private lemma isTerminatingTrace_of_seqState_eq {v₀ : V} {r : ℕ} {ξ : ℕ → Bool × (V → V)}
    (hne : ∀ j < r, (seqState v₀ ξ j).2 ≠ []) (hnil : (seqState v₀ ξ r).2 = []) :
    let xs : Fin r → Bool × (V → V) := fun j ↦ ξ j.1
    (∀ k ≤ r, seqState v₀ (extTrace r xs) k = seqState v₀ ξ k) ∧
      IsTerminatingTrace v₀ r xs := by
  intro xs
  have hk : ∀ k ≤ r, seqState v₀ (extTrace r xs) k = seqState v₀ ξ k := fun k hk ↦
    seqState_congr_of_lt fun j hj ↦ by simp [xs, extTrace, lt_of_lt_of_le hj hk]
  exact ⟨hk, fun j ↦ (hk j.1 j.2.le).symm ▸ hne j.1 j.2, (hk r le_rfl).symm ▸ hnil⟩

/-- Pushforward distributional equality between `frogVisitedInfty v₀` under `frogWalkMeasure G p`
and `auxVisitedInfty v₀` under `frogAuxMeasure G p` for `p < 1` on any finite graph `G`. -/
theorem map_frogVisitedInfty_eq_map_auxVisitedInfty [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) :
    (frogWalkMeasure G p).map (frogVisitedInfty v₀) =
      (frogAuxMeasure G p).map (auxVisitedInfty v₀) := by
  let Pwalk := frogWalkMeasure G p; let Paux := frogAuxMeasure G p
  refine Measure.ext_of_singleton fun c ↦ ?_
  rw [Measure.map_apply (measurable_frogVisitedInfty v₀) (measurableSet_singleton c),
    Measure.map_apply (measurable_auxVisitedInfty v₀) (measurableSet_singleton c)]
  let Trace := Σ r : ℕ, {xs : Fin r → Bool × (V → V) //
    IsTerminatingTrace v₀ r xs ∧ (seqState v₀ (extTrace r xs) r).1.card = c}
  have : Countable (Bool × (V → V)) := inferInstance
  have : Countable Trace := inferInstance
  let walkCyl : Trace → Set (V → ℕ → Bool × (V → V)) := fun ⟨r, xs, _⟩ ↦
    {ω | ∀ j : Fin r, ω (seqCoord v₀ (extTrace r xs) j.1).1
      (seqCoord v₀ (extTrace r xs) j.1).2 = xs j}
  let auxCyl : Trace → Set (ℕ → Bool × (V → V)) := fun ⟨r, xs, _⟩ ↦ {ξ | ∀ j : Fin r, ξ j.1 = xs j}
  have hwalk_set : ∀ r xs h, walkCyl ⟨r, xs, h⟩ = ⋂ j : Fin r, (fun ω : V → ℕ → Bool × (V → V) ↦
      ω (seqCoord v₀ (extTrace r xs) j.1).1 (seqCoord v₀ (extTrace r xs) j.1).2) ⁻¹' {xs j} :=
    fun _ _ _ ↦ by ext ω; simp [walkCyl]
  have haux_set : ∀ r xs h, auxCyl ⟨r, xs, h⟩ =
      ⋂ j : Fin r, (fun ξ : ℕ → Bool × (V → V) ↦ ξ j.1) ⁻¹' {xs j} :=
    fun _ _ _ ↦ by ext ξ; simp [auxCyl]
  have hwalk_meas : ∀ τ : Trace, MeasurableSet (walkCyl τ) := fun ⟨r, xs, h⟩ ↦ by
    rw [hwalk_set r xs h]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_pi_apply _).comp (measurable_pi_apply _)) MeasurableSet.of_discrete
  have haux_meas : ∀ τ : Trace, MeasurableSet (auxCyl τ) := fun ⟨r, xs, h⟩ ↦ by
    rw [haux_set r xs h]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply _) MeasurableSet.of_discrete
  have hwalk_disj : Pairwise (Function.onFun Disjoint walkCyl) := by
    rintro ⟨r₁, xs₁, hxs₁, _⟩ ⟨r₂, xs₂, hxs₂, _⟩ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    have hm₁ := (isTerminatingTrace_prefix_match_iff v₀ hxs₁ ω).mp h₁
    have hm₂ := (isTerminatingTrace_prefix_match_iff v₀ hxs₂ ω).mp h₂
    have hlt_absurd : ∀ {a b} (xa : Fin a → _) (xb : Fin b → _), a < b →
        IsTerminatingTrace v₀ a xa → IsTerminatingTrace v₀ b xb →
        (∀ j < a, readTrace v₀ ω j = extTrace a xa j) →
        (∀ j < b, readTrace v₀ ω j = extTrace b xb j) → False :=
      fun xa xb hlt ha hb ma mb ↦ absurd ((seqState_congr_of_lt (v₀ := v₀) (ξ₁ := extTrace _ xa)
        (ξ₂ := extTrace _ xb) fun j hj ↦ (ma j hj).symm.trans (mb j (hj.trans hlt))) ▸ ha.2)
        (hb.1 ⟨_, hlt⟩)
    obtain rfl : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · exact absurd hlt (fun h ↦ hlt_absurd xs₁ xs₂ h hxs₁ hxs₂ hm₁ hm₂)
      · exact heq
      · exact absurd hgt (fun h ↦ hlt_absurd xs₂ xs₁ h hxs₂ hxs₁ hm₂ hm₁)
    obtain rfl : xs₁ = xs₂ := funext fun j ↦ by
      simpa [extTrace, j.2] using (hm₁ j.1 j.2).symm.trans (hm₂ j.1 j.2)
    rfl
  have haux_disj : Pairwise (Function.onFun Disjoint auxCyl) := by
    rintro ⟨r₁, xs₁, hxs₁, _⟩ ⟨r₂, xs₂, hxs₂, _⟩ hne
    refine Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne ?_
    obtain rfl : r₁ = r₂ := Nat.cast_injective
      ((isTerminatingTrace_auxExtinctionTime hxs₁ h₁).1.symm.trans
        (isTerminatingTrace_auxExtinctionTime hxs₂ h₂).1)
    obtain rfl : xs₁ = xs₂ := funext fun j ↦ (h₁ j).symm.trans (h₂ j)
    rfl
  have hterm_eq : ∀ τ : Trace, Pwalk (walkCyl τ) = Paux (auxCyl τ) := by
    rintro ⟨r, xs, hxs, hc⟩
    have hinj := seqCoord_injOn (v₀ := v₀) (ξ := extTrace r xs) fun j hj ↦ hxs.1 ⟨j, hj⟩
    rw [hwalk_set r xs ⟨hxs, hc⟩, haux_set r xs ⟨hxs, hc⟩,
      ((iIndepFun_coord_frogWalkMeasure G p).precomp hinj).meas_iInter
        (fun j ↦ ⟨{xs j}, MeasurableSet.of_discrete, rfl⟩),
      ((iIndepFun_eval_frogAuxMeasure G p).precomp (Fin.val_injective (n := r))).meas_iInter
        (fun j ↦ ⟨{xs j}, MeasurableSet.of_discrete, rfl⟩)]
    exact Finset.prod_congr rfl fun j _ ↦
      ((hasLaw_coord_frogWalkMeasure G p (seqCoord v₀ (extTrace r xs) j.1).1
          (seqCoord v₀ (extTrace r xs) j.1).2).measure_eq
          (p := fun x ↦ x = xs j) MeasurableSet.of_discrete).trans
        ((hasLaw_eval_frogAuxMeasure G p j.1).measure_eq
          (p := fun x ↦ x = xs j) MeasurableSet.of_discrete).symm
  have hwalk_ae : (frogVisitedInfty v₀ ⁻¹' {c}) =ᵐ[Pwalk] (⋃ τ : Trace, walkCyl τ) := by
    filter_upwards [ae_exists_surv_false_frogWalkMeasure G hp] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    refine ⟨fun hvc ↦ ?_, fun ⟨⟨r, xs, hxs, hc⟩, hmatch⟩ ↦ ?_⟩
    · obtain ⟨r, hr_ne, hr_nil⟩ := exists_frogSeqState_empty_of_forall_surv_false v₀ hω
      obtain ⟨hcongr_k, hxs⟩ := isTerminatingTrace_of_seqState_eq (v₀ := v₀) (r := r)
        (ξ := readTrace v₀ ω)
        (fun j hj ↦ by rw [← frogSeqState_eq_seqState_readTrace]; exact hr_ne j hj)
        (by rw [← frogSeqState_eq_seqState_readTrace]; exact hr_nil)
      have hcard : (seqState v₀ (extTrace r fun j ↦ readTrace v₀ ω j.1) r).1.card = c := by
        rw [hcongr_k r le_rfl, ← frogSeqState_eq_seqState_readTrace, ← Set.ncard_coe_finset,
          frogSeqState_visited_eq_isFrogReachable hr_nil,
          ← frogVisitedInfty_eq_ncard_isFrogReachable]
        exact hvc
      exact ⟨⟨r, _, hxs, hcard⟩, (isTerminatingTrace_prefix_match_iff v₀ hxs ω).mpr fun j hj ↦ by
        simp [extTrace, hj]⟩
    · have hst : frogSeqState v₀ ω r = seqState v₀ (extTrace r xs) r := by
        rw [frogSeqState_eq_seqState_readTrace]
        exact seqState_congr_of_lt ((isTerminatingTrace_prefix_match_iff v₀ hxs ω).mp hmatch)
      rw [frogVisitedInfty_eq_ncard_isFrogReachable,
        ← frogSeqState_visited_eq_isFrogReachable (hst ▸ hxs.2)]
      simpa [hst] using hc
  have haux_ae : (auxVisitedInfty v₀ ⁻¹' {c}) =ᵐ[Paux] (⋃ τ : Trace, auxCyl τ) := by
    filter_upwards [ae_auxExtinctionTime_lt_top_of_lt_one G v₀ hp] with ξ hR
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hR.ne
    refine ⟨fun hvc ↦ ?_, fun ⟨⟨r', xs, hxs, hc⟩, hmatch⟩ ↦ ?_⟩
    · obtain ⟨hne, hnil⟩ := (auxExtinctionTime_eq_iff_seqState v₀ ξ r).mp hr_eq.symm
      obtain ⟨hcongr_k, hxs⟩ := isTerminatingTrace_of_seqState_eq hne hnil
      have hcard : (seqState v₀ (extTrace r fun j ↦ ξ j.1) r).1.card = c := by
        rw [hcongr_k r le_rfl, ← (frogAuxState_eq_of_seqState_ne_nil v₀ ξ hne).2.1,
          ← auxVisitedSet_apply, ← auxPotVisited_eq_card_auxVisitedSet,
          ← auxVisitedInfty_eq_auxPotVisited_of_eq hr_eq.symm]
        exact hvc
      exact ⟨⟨r, _, hxs, hcard⟩, fun _ ↦ rfl⟩
    · obtain ⟨hr'_eq, hcard⟩ := isTerminatingTrace_auxExtinctionTime hxs hmatch
      rw [auxVisitedInfty_eq_auxPotVisited_of_eq hr'_eq, auxPotVisited_eq_card_auxVisitedSet, hcard]
      exact hc
  rw [measure_congr hwalk_ae, measure_congr haux_ae, measure_iUnion hwalk_disj hwalk_meas,
    measure_iUnion haux_disj haux_meas]
  exact tsum_congr hterm_eq

/-- For `p < 1` on any finite graph `G`, `frogVisitedInfty v₀` under `frogWalkMeasure G p` and
`auxVisitedInfty v₀` under `frogAuxMeasure G p` are identically distributed. -/
theorem identDistrib_frogVisitedInfty_auxVisitedInfty [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) :
    IdentDistrib (frogVisitedInfty v₀) (auxVisitedInfty v₀)
      (frogWalkMeasure G p) (frogAuxMeasure G p) where
  aemeasurable_fst := (measurable_frogVisitedInfty v₀).aemeasurable
  aemeasurable_snd := (measurable_auxVisitedInfty v₀).aemeasurable
  map_eq := map_frogVisitedInfty_eq_map_auxVisitedInfty G v₀ hp

/-- Equality of `ENNReal` event probabilities for `frogVisitedInfty v₀` and `auxVisitedInfty v₀`
on any subset `S : Set ℕ` when `p < 1`. -/
theorem measure_frogVisitedInfty_preimage_eq [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) (S : Set ℕ) :
    frogWalkMeasure G p (frogVisitedInfty v₀ ⁻¹' S) =
      frogAuxMeasure G p (auxVisitedInfty v₀ ⁻¹' S) :=
  (identDistrib_frogVisitedInfty_auxVisitedInfty G v₀ hp).measure_mem_eq MeasurableSet.of_discrete

/-- Equality of real-valued event probabilities for `frogVisitedInfty v₀` and `auxVisitedInfty v₀`
on any subset `S : Set ℕ` when `p < 1`. -/
theorem measureReal_frogVisitedInfty_preimage_eq [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) (S : Set ℕ) :
    (frogWalkMeasure G p).real (frogVisitedInfty v₀ ⁻¹' S) =
      (frogAuxMeasure G p).real (auxVisitedInfty v₀ ⁻¹' S) := by
  simp only [measureReal_def, measure_frogVisitedInfty_preimage_eq G v₀ hp S]

/-- Equality of lower-tail cumulative probabilities for `frogVisitedInfty v₀` and
`auxVisitedInfty v₀` when `p < 1`. -/
theorem measureReal_frogVisitedInfty_le_eq [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) (r : ℝ) :
    (frogWalkMeasure G p).real {ω | (frogVisitedInfty v₀ ω : ℝ) ≤ r} =
      (frogAuxMeasure G p).real {ξ | (auxVisitedInfty v₀ ξ : ℝ) ≤ r} :=
  measureReal_frogVisitedInfty_preimage_eq G v₀ hp {k : ℕ | (k : ℝ) ≤ r}

/-- Equality of upper-tail probabilities for `frogVisitedInfty v₀` and `auxVisitedInfty v₀`
when `p < 1`. -/
theorem measureReal_frogVisitedInfty_ge_eq [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V) {p : unitInterval}
    (hp : (p : ℝ) < 1) (r : ℝ) :
    (frogWalkMeasure G p).real {ω | r ≤ (frogVisitedInfty v₀ ω : ℝ)} =
      (frogAuxMeasure G p).real {ξ | r ≤ (auxVisitedInfty v₀ ξ : ℝ)} :=
  measureReal_frogVisitedInfty_preimage_eq G v₀ hp {k : ℕ | r ≤ (k : ℝ)}

end DistributionalEquivalence

end Papers.arxiv_2210_04968
