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

public import PaperLib.Probability.BranchingProcess.Extinction
public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2210_04968.AuxProcess
public import Papers.arxiv_2210_04968.EquivalenceAndChernoff
public import Papers.arxiv_2210_04968.LukasiewiczHitting

/-!
# Subcritical Branching Domination and Upper Tail Convergence ($p \le 1/2$)

This module formalizes Section 3.1 of de Carvalho and Machado
(`arXiv:2210.04968v1`), establishing the dominating binary branching process $\{X_j^+\}$ and the
subcritical convergence theorem $\lim_{n \to \infty} P(V_\infty \le f(n)) = 1$ for $p \le 1/2$ and
any sequence of finite graphs (as well as the complete-graph and $c \log n$ specializations) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_04968.subcritPlusOffspring`: pathwise dominating offspring sequence
  $X_j^+ = 2\,\mathbf{1}_{X_j \in \{1, 2\}}$.
- `Papers.arxiv_2210_04968.subcritBinaryMeasure`: at-most-binary offspring law
  $(1 - p)\delta_0 + p\delta_2$ with mean $2p$ and extinction probability $1$ for $p \le 1/2$.
- `Papers.arxiv_2210_04968.subcritPlusVisitedInfty`: extended natural-valued total visited count
  $V_\infty^+ \in \mathbb{N}\infty$ in the dominating branching process (`⊤` when $R^+ = \infty$).
- `Papers.arxiv_2210_04968.auxOffspring_le_subcritPlusOffspring`,
  `Papers.arxiv_2210_04968.auxExtinctionTime_le_walkHitTime_subcritPlusOffspring`,
  `Papers.arxiv_2210_04968.auxVisitedInfty_le_subcritPlusVisitedInfty`: unconditional pathwise
  domination $X_k \le X_k^+$, $A'_k \le A'^+_k$, $R \le R^+$, and $V_\infty \le V_\infty^+$.
- `Papers.arxiv_2210_04968.tendsto_probReal_subcritPlusVisitedInfty_le`,
  `Papers.arxiv_2210_04968.tendsto_auxVisitedInfty_le_of_le_half`,
  `Papers.arxiv_2210_04968.tendsto_frogVisitedInfty_le_of_le_half`,
  `Papers.arxiv_2210_04968.tendsto_frogVisitedInfty_completeGraph_le_of_le_half`,
  `Papers.arxiv_2210_04968.teorema_principal_part_i`: subcritical limit
  $\lim_{n \to \infty} P(V_\infty \le f(n)) = 1$ for the dominating process, the auxiliary process,
  and the synchronous frog model on arbitrary finite graph sequences and on complete graphs.

## Source correspondence

- `CovRatio-Out10.tex`:
  - Section 3.1 (, –):
    `subcritPlusOffspring`, `subcritBinaryMeasure`, `offspringMean_subcritBinaryMeasure`,
    `gwExtinctionProb_subcritBinaryMeasure_eq_one`, `subcritPlusVisitedInfty`,
    `auxExtinctionTime_le_walkHitTime_subcritPlusOffspring`,
    `auxVisitedInfty_le_subcritPlusVisitedInfty`, `tendsto_probReal_subcritPlusVisitedInfty_le`.
  - Section 1 ( part (i), graph-sequence and $c \log n$ remarks):
    `tendsto_auxVisitedInfty_le_of_le_half`, `tendsto_auxVisitedInfty_le_mul_log_of_le_half`,
    `tendsto_auxVisitedInfty_completeGraph_le_of_le_half`, `tendsto_probReal_le_of_identDistrib`,
    `tendsto_frogVisitedInfty_le_of_le_half`,
    `tendsto_frogVisitedInfty_le_mul_log_of_le_half`,
    `tendsto_frogVisitedInfty_completeGraph_le_of_le_half`, `teorema_principal_part_i`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_04968

/-! ### 1. Dominating binary offspring sequence and measure -/

section DominatingOffspring

/-- Pathwise dominating offspring variable $X_k^+ \in \{0, 2\}$ on the auxiliary step space,
taking value `2` on survival (`(ξ k).1 = true`) and `0` on death (`(ξ k).1 = false`). -/
def subcritPlusOffspring {V : Type*} (ξ : ℕ → Bool × (V → V)) (k : ℕ) : ℕ :=
  if (ξ k).1 = true then 2 else 0

/-- Pointwise evaluation of `subcritPlusOffspring`. -/
@[simp, grind =]
theorem subcritPlusOffspring_apply {V : Type*} (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    subcritPlusOffspring ξ k = if (ξ k).1 = true then 2 else 0 := rfl

/-- Upper bound `subcritPlusOffspring ξ k ≤ 2`. -/
theorem subcritPlusOffspring_le_two {V : Type*} (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    subcritPlusOffspring ξ k ≤ 2 := by
  rw [subcritPlusOffspring_apply]; split_ifs <;> omega

/-- Equivalence `subcritPlusOffspring ξ k = 0 ↔ auxOffspring v₀ ξ k = 0`. -/
theorem subcritPlusOffspring_eq_zero_iff {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    subcritPlusOffspring ξ k = 0 ↔ auxOffspring v₀ ξ k = 0 := by
  rw [subcritPlusOffspring_apply, auxOffspring_eq_zero_iff]
  cases h : (ξ k).1 <;> simp

/-- Equivalence `subcritPlusOffspring ξ k = 2 ↔ auxOffspring v₀ ξ k = 1 ∨ auxOffspring v₀ ξ k = 2`.
-/
theorem subcritPlusOffspring_eq_two_iff {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    subcritPlusOffspring ξ k = 2 ↔ auxOffspring v₀ ξ k = 1 ∨ auxOffspring v₀ ξ k = 2 := by
  rw [subcritPlusOffspring_apply]
  have hle : auxOffspring v₀ ξ k ≤ 2 := auxOffspring_le_two v₀ ξ k
  have hzero := auxOffspring_eq_zero_iff v₀ ξ k
  cases h : (ξ k).1
  · simp only [Bool.false_eq_true, ↓reduceIte, OfNat.zero_ne_ofNat, false_iff, not_or]
    have h0 : auxOffspring v₀ ξ k = 0 := hzero.mpr h
    omega
  · simp only [↓reduceIte, true_iff]
    have hne : auxOffspring v₀ ξ k ≠ 0 := fun hz ↦ by
      have hf := hzero.mp hz
      rw [h] at hf
      cases hf
    omega

/-- Pathwise offspring domination $X_k \le X_k^+$ for every auxiliary sample `ξ` and round `k`. -/
theorem auxOffspring_le_subcritPlusOffspring {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxOffspring v₀ ξ k ≤ subcritPlusOffspring ξ k := by
  rw [subcritPlusOffspring_apply]
  have hle := auxOffspring_le_two v₀ ξ k
  have hzero := auxOffspring_eq_zero_iff v₀ ξ k
  cases h : (ξ k).1
  · simp [hzero.mpr h]
  · simp [hle]

/-- Measurability of `fun ξ ↦ subcritPlusOffspring ξ k` on `ℕ → Bool × (V → V)`. -/
@[fun_prop]
theorem measurable_subcritPlusOffspring {V : Type*} [MeasurableSpace V] (k : ℕ) :
    Measurable (fun ξ : ℕ → Bool × (V → V) ↦ subcritPlusOffspring ξ k) := by
  simp_rw [subcritPlusOffspring_apply]
  exact Measurable.ite
    ((measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton true))
    measurable_const measurable_const

/-- Dominating offspring distribution $(1 - p)\delta_0 + p\delta_2$ on $\mathbb{N}$. -/
noncomputable def subcritBinaryMeasure (p : unitInterval) : Measure ℕ :=
  binaryOffspringMeasure (1 - (p : ℝ)) 0 (p : ℝ)

/-- Definitional unfolding of `subcritBinaryMeasure`. -/
theorem subcritBinaryMeasure_def (p : unitInterval) :
    subcritBinaryMeasure p = binaryOffspringMeasure (1 - (p : ℝ)) 0 (p : ℝ) := rfl

/-- `subcritBinaryMeasure p` is a probability measure on `ℕ` for every `p : unitInterval`. -/
instance isProbabilityMeasure_subcritBinaryMeasure (p : unitInterval) :
    IsProbabilityMeasure (subcritBinaryMeasure p) := by
  rw [subcritBinaryMeasure_def]
  exact isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr p.2.2) le_rfl p.2.1 (by ring)

/-- `subcritBinaryMeasure p` has finite offspring mean for every `p : unitInterval`. -/
instance hasFiniteOffspringMean_subcritBinaryMeasure (p : unitInterval) :
    HasFiniteOffspringMean (subcritBinaryMeasure p) := by
  rw [subcritBinaryMeasure_def]
  exact hasFiniteOffspringMean_binaryOffspringMeasure (sub_nonneg.mpr p.2.2) le_rfl p.2.1 (by ring)

/-- First moment of the dominating offspring law: $m(\mu^+) = 2p$. -/
@[simp, grind =]
theorem offspringMean_subcritBinaryMeasure (p : unitInterval) :
    offspringMean (subcritBinaryMeasure p) = 2 * (p : ℝ) := by
  rw [subcritBinaryMeasure_def, offspringMean_binaryOffspringMeasure (sub_nonneg.mpr p.2.2)
    le_rfl p.2.1, zero_add]

/-- Identification of `subcritBinaryMeasure p` with `bernoulliMeasure (2 : ℕ) 0 p`. -/
theorem subcritBinaryMeasure_eq_bernoulliMeasure (p : unitInterval) :
    subcritBinaryMeasure p = bernoulliMeasure (2 : ℕ) 0 p := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [subcritBinaryMeasure_def, binaryOffspringMeasure_apply, bernoulliMeasure_def]
  have hp : ENNReal.ofReal (p : ℝ) = (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
  have hσ : ENNReal.ofReal (1 - (p : ℝ)) =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
    rfl
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hp, hσ]
  · rcases eq_or_ne k 2 with rfl | hk2
    · simp [hp, hσ]
    · simp [hk0, hk2]

/-- Subcritical and critical extinction certainty: for `p ≤ 1 / 2`,
`gwExtinctionProb (subcritBinaryMeasure p) = 1`. -/
theorem gwExtinctionProb_subcritBinaryMeasure_eq_one {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) :
    gwExtinctionProb (subcritBinaryMeasure p) = 1 := by
  rcases lt_or_eq_of_le hp with hlt | heq
  · have : IsSubcriticalOffspring (subcritBinaryMeasure p) := by
      rw [subcritBinaryMeasure_def]
      exact isSubcriticalOffspring_binaryOffspringMeasure (sub_nonneg.mpr p.2.2) le_rfl p.2.1
        (by ring) (by linarith)
    exact gwExtinctionProb_eq_one_of_isSubcriticalOffspring _
  · have : IsCriticalOffspring (subcritBinaryMeasure p) := by
      rw [subcritBinaryMeasure_def]
      exact isCriticalOffspring_binaryOffspringMeasure (sub_nonneg.mpr p.2.2) le_rfl p.2.1
        (by ring) (by linarith)
    have h1 : (subcritBinaryMeasure p).real {1} < 1 := by
      rw [subcritBinaryMeasure_def, Measure.real, binaryOffspringMeasure_apply]
      simp
    exact gwExtinctionProb_eq_one_of_isCriticalOffspring _ h1

/-- Almost-sure finite extinction $R^+ < \infty$ of the dominating binary branching process when
`p ≤ 1 / 2`. -/
theorem ae_walkHitTime_lt_top_subcritBinaryMeasure {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) :
    ∀ᵐ η : ℕ → ℕ ∂Measure.infinitePi (fun _ : ℕ ↦ subcritBinaryMeasure p),
      walkHitTime 1 η < ⊤ :=
  ae_walkHitTime_lt_top_of_gwExtinctionProb_eq_one (subcritBinaryMeasure p)
    (gwExtinctionProb_subcritBinaryMeasure_eq_one hp) Nat.one_pos

/-- Marginal law of each `subcritPlusOffspring · k` under `frogAuxMeasure G p`. -/
theorem hasLaw_subcritPlusOffspring_coord {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) (k : ℕ) :
    HasLaw (fun ξ : ℕ → Bool × (V → V) ↦ subcritPlusOffspring ξ k) (subcritBinaryMeasure p)
      (frogAuxMeasure G p) where
  aemeasurable := (measurable_subcritPlusOffspring k).aemeasurable
  map_eq := by
    let g : Bool → ℕ := fun b ↦ if b = true then 2 else 0
    have hg : Measurable g := measurable_of_countable g
    have hcomp : (fun ξ : ℕ → Bool × (V → V) ↦ subcritPlusOffspring ξ k) =
        (g ∘ Prod.fst) ∘ fun ξ ↦ ξ k := rfl
    rw [hcomp, ← Measure.map_map (hg.comp measurable_fst) (measurable_pi_apply k),
      (hasLaw_eval_frogAuxMeasure G p k).map_eq,
      ← Measure.map_map hg measurable_fst, frogLocalStepMeasure_map_fst,
      map_bernoulliMeasure' true false hg p, subcritBinaryMeasure_eq_bernoulliMeasure]
    rfl

/-- Mutual independence of the dominating offspring variables `{k ↦ subcritPlusOffspring · k}`
under `frogAuxMeasure G p`. -/
theorem iIndepFun_subcritPlusOffspring {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    iIndepFun (fun k (ξ : ℕ → Bool × (V → V)) ↦ subcritPlusOffspring ξ k)
      (frogAuxMeasure G p) := by
  let step : Bool × (V → V) → ℕ := fun x ↦ if x.1 = true then 2 else 0
  have hstep : Measurable step :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const measurable_const
  exact (iIndepFun_eval_frogAuxMeasure G p).comp (fun _ ↦ step) (fun _ ↦ hstep)

/-- Joint product law of `fun ξ k ↦ subcritPlusOffspring ξ k` under `frogAuxMeasure G p`. -/
theorem hasLaw_subcritPlusOffspring {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    HasLaw (fun (ξ : ℕ → Bool × (V → V)) k ↦ subcritPlusOffspring ξ k)
      (Measure.infinitePi fun _ : ℕ ↦ subcritBinaryMeasure p) (frogAuxMeasure G p) :=
  (iIndepFun_subcritPlusOffspring G p).hasLaw_infinitePi
    (hasLaw_subcritPlusOffspring_coord G p)
    (measurable_pi_iff.mpr fun k ↦ measurable_subcritPlusOffspring k).aemeasurable

end DominatingOffspring

/-! ### 2. Pathwise comparison of active counts, extinction times, and visited counts -/

section PathwiseDomination

/-- Total number of visited individuals $V_\infty^+ = 1 + \sum_{j=0}^{R^+ - 1} \mathbf{1}_{\eta(j)
= 2} \in \mathbb{N}\infty$ in the dominating branching process, equal to `⊤` when $R^+ = \infty$. -/
def subcritPlusVisitedInfty (η : ℕ → ℕ) : ℕ∞ :=
  if walkHitTime 1 η < ⊤ then
    ((1 + ∑ j ∈ Finset.range (walkHitTime 1 η).toNat, if η j = 2 then 1 else 0 : ℕ) : ℕ∞)
  else ⊤

/-- Definitional unfolding of `subcritPlusVisitedInfty`. -/
theorem subcritPlusVisitedInfty_def (η : ℕ → ℕ) :
    subcritPlusVisitedInfty η =
      if walkHitTime 1 η < ⊤ then
        ((1 + ∑ j ∈ Finset.range (walkHitTime 1 η).toNat, if η j = 2 then 1 else 0 : ℕ) : ℕ∞)
      else ⊤ := rfl

/-- Evaluation of `subcritPlusVisitedInfty` when `walkHitFinite 1 η` holds. -/
@[grind =]
theorem subcritPlusVisitedInfty_of_walkHitFinite {η : ℕ → ℕ} (h : walkHitFinite 1 η) :
    subcritPlusVisitedInfty η =
      ((1 + ∑ j ∈ Finset.range (walkHitTime 1 η).toNat, if η j = 2 then 1 else 0 : ℕ) : ℕ∞) := by
  rw [subcritPlusVisitedInfty_def, ite_eq_left (walkHitTime_lt_top_iff.mpr h)]

/-- Evaluation of `subcritPlusVisitedInfty` when `¬ walkHitFinite 1 η`. -/
theorem subcritPlusVisitedInfty_of_not_walkHitFinite {η : ℕ → ℕ} (h : ¬ walkHitFinite 1 η) :
    subcritPlusVisitedInfty η = ⊤ := by
  rw [subcritPlusVisitedInfty_def, ite_eq_right (by rwa [walkHitTime_lt_top_iff])]

/-- Finiteness of `subcritPlusVisitedInfty η` is equivalent to `walkHitFinite 1 η`. -/
@[simp, grind =]
theorem subcritPlusVisitedInfty_lt_top_iff {η : ℕ → ℕ} :
    subcritPlusVisitedInfty η < ⊤ ↔ walkHitFinite 1 η := by
  by_cases h : walkHitFinite 1 η
  · rw [subcritPlusVisitedInfty_of_walkHitFinite h]
    exact ⟨fun _ ↦ h, fun _ ↦ ENat.natCast_lt_top _⟩
  · rw [subcritPlusVisitedInfty_of_not_walkHitFinite h]
    exact ⟨fun hlt ↦ (lt_irrefl ⊤ hlt).elim, fun h' ↦ (h h').elim⟩

/-- Product measurability of `subcritPlusVisitedInfty` on `ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_subcritPlusVisitedInfty : Measurable subcritPlusVisitedInfty := by
  have heq_fn : subcritPlusVisitedInfty = fun η : ℕ → ℕ ↦
      if walkHitTime 1 η < ⊤ then
        ((1 + ∑ j ∈ Finset.range (walkHitTime 1 η).toNat, if η j = 2 then 1 else 0 : ℕ) : ℕ∞)
      else ⊤ := funext subcritPlusVisitedInfty_def
  rw [heq_fn]
  have hsum : Measurable (fun η : ℕ → ℕ ↦
      (1 + ∑ j ∈ Finset.range (walkHitTime 1 η).toNat, if η j = 2 then 1 else 0 : ℕ)) := by
    have hprod : Measurable (fun (q : ℕ × (ℕ → ℕ)) ↦
        1 + ∑ j ∈ Finset.range q.1, if q.2 j = 2 then 1 else 0) :=
      measurable_from_prod_countable_right fun r ↦ measurable_const.add
        (Finset.measurable_sum (Finset.range r) fun j _ ↦
          Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
            measurable_const measurable_const)
    have hclock : Measurable (fun η : ℕ → ℕ ↦ (walkHitTime 1 η).toNat) :=
      (measurable_of_countable ENat.toNat).comp (measurable_walkHitTime 1)
    exact hprod.comp (hclock.prodMk measurable_id)
  have hset : MeasurableSet {η : ℕ → ℕ | walkHitTime 1 η < ⊤} := by
    have heq : {η : ℕ → ℕ | walkHitTime 1 η < ⊤} = {η : ℕ → ℕ | walkHitFinite 1 η} := by
      ext η; simp [walkHitTime_lt_top_iff]
    rw [heq]
    exact measurableSet_walkHitFinite 1
  exact Measurable.ite hset ((measurable_of_countable (Nat.cast : ℕ → ℕ∞)).comp hsum)
    measurable_const

/-- Unconditional pathwise bound $V_\infty^+ \le R^+$ in $\mathbb{N}\infty$. -/
theorem subcritPlusVisitedInfty_le_walkHitTime (η : ℕ → ℕ) :
    subcritPlusVisitedInfty η ≤ walkHitTime 1 η := by
  by_cases h : walkHitFinite 1 η
  · obtain ⟨r, hr, hr1, hr0, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite h
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hlt : (r' : ℕ∞) < walkHitTime 1 η := by
      rw [hr, Nat.cast_lt]; exact Nat.lt_succ_self r'
    have hpos : (0 : ℤ) < (1 : ℤ) + parentWalk η r' := by
      simpa only [Nat.cast_one] using pos_add_parentWalk_of_lt_walkHitTime Nat.one_pos hlt
    have hstep : (1 : ℤ) + parentWalk η (r' + 1) =
        ((1 : ℤ) + parentWalk η r') + ((η r' : ℤ) - 1) := by
      rw [parentWalk_succ]; ring
    have hr0' : (1 : ℤ) + parentWalk η (r' + 1) = 0 := by
      simpa only [Nat.cast_one] using hr0
    have hne2 : η r' ≠ 2 := by omega
    have hsum_le : ∑ j ∈ Finset.range r', (if η j = 2 then 1 else 0) ≤ r' := by
      calc
        ∑ j ∈ Finset.range r', (if η j = 2 then 1 else 0)
            ≤ ∑ _ ∈ Finset.range r', (1 : ℕ) :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
        _ = r' := by simp
    rw [subcritPlusVisitedInfty_of_walkHitFinite h, hr, ENat.toNat_natCast, Nat.cast_le,
      Finset.sum_range_succ, ite_eq_right hne2, add_zero]
    omega
  · rw [subcritPlusVisitedInfty_of_not_walkHitFinite h, walkHitTime_eq_top_iff.mpr h]

/-- Identification of `auxPotActive v₀ ξ k` with `1 + parentWalk (auxOffspring v₀ ξ) k`. -/
theorem auxPotActive_eq_one_add_parentWalk {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotActive v₀ ξ k = (1 : ℤ) + parentWalk (auxOffspring v₀ ξ) k := by
  rw [auxPotActive_apply, parentWalk_apply]

/-- Identification of `auxExtinctionTime v₀ ξ` with `walkHitTime 1 (auxOffspring v₀ ξ)`. -/
theorem auxExtinctionTime_eq_walkHitTime {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) :
    auxExtinctionTime v₀ ξ = walkHitTime 1 (auxOffspring v₀ ξ) := by
  simp only [auxExtinctionTime_def, walkHitTime_def, Nat.cast_one,
    auxPotActive_eq_one_add_parentWalk]

/-- Pathwise potentially-active comparison $A'_k \le A'^+_k$. -/
theorem auxPotActive_le_subcritPlusPotActive {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxPotActive v₀ ξ k ≤ 1 + parentWalk (subcritPlusOffspring ξ) k := by
  rw [auxPotActive_eq_one_add_parentWalk]
  exact add_le_add_right
    (parentWalk_mono_of_lt fun r _ ↦ auxOffspring_le_subcritPlusOffspring v₀ ξ r) 1

/-- Pathwise extinction-time comparison $R \le R^+$. -/
theorem auxExtinctionTime_le_walkHitTime_subcritPlusOffspring {V : Type*} [DecidableEq V]
    (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    auxExtinctionTime v₀ ξ ≤ walkHitTime 1 (subcritPlusOffspring ξ) := by
  rw [auxExtinctionTime_eq_walkHitTime]
  exact walkHitTime_mono Nat.one_pos le_rfl (auxOffspring_le_subcritPlusOffspring v₀ ξ)

/-- Pathwise effectively-active comparison $A_k \le A^+_k$. -/
theorem auxActive_le_walkActive_subcritPlusOffspring {V : Type*} [DecidableEq V] (v₀ : V)
    (ξ : ℕ → Bool × (V → V)) (k : ℕ) :
    auxActive v₀ ξ k ≤ walkActive 1 (subcritPlusOffspring ξ) k := by
  by_cases hlt : (k : ℕ∞) < auxExtinctionTime v₀ ξ
  · have hlt' : (k : ℕ∞) < walkHitTime 1 (subcritPlusOffspring ξ) :=
      lt_of_lt_of_le hlt (auxExtinctionTime_le_walkHitTime_subcritPlusOffspring v₀ ξ)
    have hcoe1 : (auxActive v₀ ξ k : ℤ) = auxPotActive v₀ ξ k := coe_auxActive_of_lt hlt
    have hcoe2 : (walkActive 1 (subcritPlusOffspring ξ) k : ℤ) =
        (1 : ℤ) + parentWalk (subcritPlusOffspring ξ) k := by
      simpa only [Nat.cast_one] using coe_walkActive_of_le_walkHitTime Nat.one_pos hlt'.le
    have hle := auxPotActive_le_subcritPlusPotActive v₀ ξ k
    omega
  · rw [auxActive_eq_zero_of_le (not_lt.mp hlt)]
    exact Nat.zero_le _

/-- Unconditional pathwise visited-count domination $V_\infty \le V_\infty^+$ in $\mathbb{N}\infty$.
-/
theorem auxVisitedInfty_le_subcritPlusVisitedInfty {V : Type*} [Finite V] [DecidableEq V]
    (v₀ : V) (ξ : ℕ → Bool × (V → V)) :
    (auxVisitedInfty v₀ ξ : ℕ∞) ≤ subcritPlusVisitedInfty (subcritPlusOffspring ξ) := by
  by_cases hfin : walkHitFinite 1 (subcritPlusOffspring ξ)
  · obtain ⟨rPlus, hrPlus, _, _, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite hfin
    have hR_le : auxExtinctionTime v₀ ξ ≤ (rPlus : ℕ∞) :=
      (auxExtinctionTime_le_walkHitTime_subcritPlusOffspring v₀ ξ).trans hrPlus.le
    have hR_lt : auxExtinctionTime v₀ ξ < ⊤ := lt_of_le_of_lt hR_le (ENat.natCast_lt_top rPlus)
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hR_lt.ne
    have hrrPlus : r ≤ rPlus := Nat.cast_le.mp (hr ▸ hR_le)
    rw [auxVisitedInfty_eq_auxPotVisited_of_eq hr.symm, auxPotVisited_apply,
      subcritPlusVisitedInfty_of_walkHitFinite hfin, hrPlus, ENat.toNat_natCast, Nat.cast_le]
    refine Nat.add_le_add_left ?_ 1
    calc
      ∑ j ∈ Finset.range r, (if auxOffspring v₀ ξ j = 2 then 1 else 0)
          ≤ ∑ j ∈ Finset.range r, (if subcritPlusOffspring ξ j = 2 then 1 else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases h2 : auxOffspring v₀ ξ j = 2
            · have htrue : (ξ j).1 = true := ((auxOffspring_eq_two_iff v₀ ξ j).mp h2).1
              simp [h2, htrue]
            · simp [h2]
      _ ≤ ∑ j ∈ Finset.range rPlus, (if subcritPlusOffspring ξ j = 2 then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hrrPlus)
  · rw [subcritPlusVisitedInfty_of_not_walkHitFinite hfin]
    exact le_top

/-- Almost-sure finiteness $V_\infty^+ < \infty$ of the dominating binary branching process when
`p ≤ 1 / 2`. -/
theorem ae_subcritPlusVisitedInfty_lt_top {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) :
    ∀ᵐ η : ℕ → ℕ ∂Measure.infinitePi (fun _ : ℕ ↦ subcritBinaryMeasure p),
      subcritPlusVisitedInfty η < ⊤ :=
  (ae_walkHitFinite_of_gwExtinctionProb_eq_one (subcritBinaryMeasure p)
    (gwExtinctionProb_subcritBinaryMeasure_eq_one hp) Nat.one_pos).mono fun _ ↦
    subcritPlusVisitedInfty_lt_top_iff.mpr

end PathwiseDomination

/-! ### 3. Uniform tail bound and convergence in probability for $p \le 1/2$ -/

section SubcriticalConvergence

/-- Uniform graph-independent CDF domination for `auxVisitedInfty`:
$P(V_\infty^+ \le M) \le P(V_\infty \le M)$. -/
theorem measureReal_subcritPlusVisitedInfty_le_auxVisitedInfty {V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (v₀ : V) (p : unitInterval) (M : ℝ) :
    (Measure.infinitePi fun _ : ℕ ↦ subcritBinaryMeasure p).real
        {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ M} ≤
      (frogAuxMeasure G p).real {ξ : ℕ → Bool × (V → V) | (auxVisitedInfty v₀ ξ : ℝ) ≤ M} := by
  let T : Set ℕ∞ := (Nat.cast : ℕ → ℕ∞) '' {v : ℕ | (v : ℝ) ≤ M}
  have hT : MeasurableSet T := MeasurableSet.of_discrete
  have hEq_pi :
      {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ M} =
        subcritPlusVisitedInfty ⁻¹' T := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, T]
    exact ⟨fun ⟨v, hv, hle⟩ ↦ ⟨v, hle, hv.symm⟩, fun ⟨v, hle, hv⟩ ↦ ⟨v, hv.symm, hle⟩⟩
  have hlaw := hasLaw_subcritPlusOffspring G p
  have hmeas_set : MeasurableSet (subcritPlusVisitedInfty ⁻¹' T) :=
    measurable_subcritPlusVisitedInfty hT
  have hlaw_eq :
      (Measure.infinitePi fun _ : ℕ ↦ subcritBinaryMeasure p).real
          (subcritPlusVisitedInfty ⁻¹' T) =
        (frogAuxMeasure G p).real
          {ξ : ℕ → Bool × (V → V) |
            ∃ v : ℕ, subcritPlusVisitedInfty (subcritPlusOffspring ξ) = (v : ℕ∞) ∧
              (v : ℝ) ≤ M} := by
    have hpre :
        {ξ : ℕ → Bool × (V → V) |
          ∃ v : ℕ, subcritPlusVisitedInfty (subcritPlusOffspring ξ) = (v : ℕ∞) ∧
            (v : ℝ) ≤ M} =
          (fun (ξ : ℕ → Bool × (V → V)) k ↦ subcritPlusOffspring ξ k) ⁻¹'
            (subcritPlusVisitedInfty ⁻¹' T) := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, T]
      exact ⟨fun ⟨v, hv, hle⟩ ↦ ⟨v, hle, hv.symm⟩, fun ⟨v, hle, hv⟩ ↦ ⟨v, hv.symm, hle⟩⟩
    rw [hpre]
    exact (hlaw.measureReal_eq hmeas_set).symm
  have hsub :
      {ξ : ℕ → Bool × (V → V) |
        ∃ v : ℕ, subcritPlusVisitedInfty (subcritPlusOffspring ξ) = (v : ℕ∞) ∧ (v : ℝ) ≤ M} ⊆
        {ξ : ℕ → Bool × (V → V) | (auxVisitedInfty v₀ ξ : ℝ) ≤ M} := by
    rintro ξ ⟨v, hv, hle⟩
    have hdom := auxVisitedInfty_le_subcritPlusVisitedInfty v₀ ξ
    rw [hv, Nat.cast_le] at hdom
    exact (Nat.cast_le.mpr hdom).trans hle
  rw [hEq_pi, hlaw_eq]
  exact measureReal_mono hsub (measure_ne_top _ _)

/-- Uniform graph-independent upper-tail domination for `auxVisitedInfty`:
$P(V_\infty > M) \le P(V_\infty^+ > M)$. -/
theorem measureReal_auxVisitedInfty_gt_le {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) (v₀ : V)
    (p : unitInterval) (M : ℝ) :
    (frogAuxMeasure G p).real {ξ : ℕ → Bool × (V → V) | M < (auxVisitedInfty v₀ ξ : ℝ)} ≤
      (Measure.infinitePi fun _ : ℕ ↦ subcritBinaryMeasure p).real
        {η : ℕ → ℕ | ∀ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) → M < (v : ℝ)} := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ subcritBinaryMeasure p
  let T : Set ℕ∞ := (Nat.cast : ℕ → ℕ∞) '' {v : ℕ | (v : ℝ) ≤ M}
  have hmeas1 : MeasurableSet {ξ : ℕ → Bool × (V → V) | (auxVisitedInfty v₀ ξ : ℝ) ≤ M} :=
    (measurable_auxVisitedInfty v₀) (MeasurableSet.of_discrete (s := {k : ℕ | (k : ℝ) ≤ M}))
  have hmeas2 : MeasurableSet
      {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ M} := by
    have hEq :
        {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ M} =
          subcritPlusVisitedInfty ⁻¹' T := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, T]
      exact ⟨fun ⟨v, hv, hle⟩ ↦ ⟨v, hle, hv.symm⟩, fun ⟨v, hle, hv⟩ ↦ ⟨v, hv.symm, hle⟩⟩
    rw [hEq]
    exact measurable_subcritPlusVisitedInfty MeasurableSet.of_discrete
  have hc1 : ({ξ : ℕ → Bool × (V → V) | (auxVisitedInfty v₀ ξ : ℝ) ≤ M})ᶜ =
      {ξ : ℕ → Bool × (V → V) | M < (auxVisitedInfty v₀ ξ : ℝ)} := by
    ext ξ; simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  have hc2 :
      ({η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ M})ᶜ =
        {η : ℕ → ℕ | ∀ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) → M < (v : ℝ)} := by
    ext η; simp only [mem_compl_iff, mem_ofPred_eq]; push Not; rfl
  have h1 : (frogAuxMeasure G p).real {ξ | M < (auxVisitedInfty v₀ ξ : ℝ)} =
      1 - (frogAuxMeasure G p).real {ξ | (auxVisitedInfty v₀ ξ : ℝ) ≤ M} := by
    rw [← hc1, probReal_compl_eq_one_sub hmeas1]
  have h2 :
      Q.real {η : ℕ → ℕ | ∀ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) → M < (v : ℝ)} =
        1 - Q.real {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ M} := by
    rw [← hc2, probReal_compl_eq_one_sub hmeas2]
  rw [h1, h2]
  exact sub_le_sub_left (measureReal_subcritPlusVisitedInfty_le_auxVisitedInfty G v₀ p M) 1

/-- Subcritical and critical upper-tail limit for the dominating branching process: for
`p ≤ 1 / 2` and `f : ℕ → ℝ` with `f n → +∞`, `P(V_\infty^+ ≤ f(n)) → 1`. -/
theorem tendsto_probReal_subcritPlusVisitedInfty_le {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ subcritBinaryMeasure p).real
        {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ f n})
      atTop (𝓝 1) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ subcritBinaryMeasure p
  let A : ℕ → Set (ℕ → ℕ) := fun K ↦ {η : ℕ → ℕ | subcritPlusVisitedInfty η ≤ (K : ℕ∞)}
  have hmono : Monotone A := fun _ _ h _ (hη : subcritPlusVisitedInfty _ ≤ _) ↦
    hη.trans (Nat.cast_le.mpr h)
  have hunion : (⋃ K : ℕ, A K) = {η : ℕ → ℕ | subcritPlusVisitedInfty η < ⊤} := by
    ext η
    simp only [mem_iUnion, mem_ofPred_eq, A]
    refine ⟨fun ⟨K, hK⟩ ↦ lt_of_le_of_lt hK (ENat.natCast_lt_top K), fun hlt ↦ ?_⟩
    obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    exact ⟨K, hK.symm.le⟩
  have hQ_fin : Q {η : ℕ → ℕ | subcritPlusVisitedInfty η < ⊤} = 1 := by
    have hc : {η : ℕ → ℕ | subcritPlusVisitedInfty η < ⊤} =
        ({η : ℕ → ℕ | ¬ subcritPlusVisitedInfty η < ⊤})ᶜ := by
      ext η; simp
    have hmeas : MeasurableSet {η : ℕ → ℕ | ¬ subcritPlusVisitedInfty η < ⊤} :=
      measurable_subcritPlusVisitedInfty (MeasurableSet.of_discrete (s := {a : ℕ∞ | ¬ a < ⊤}))
    rw [hc, prob_compl_eq_one_sub hmeas, ae_iff.mp (ae_subcritPlusVisitedInfty_lt_top hp),
      tsub_zero]
  have ht : Tendsto (fun K : ℕ ↦ Q.real (A K)) atTop (𝓝 1) := by
    have ht_enn := tendsto_measure_iUnion_atTop hmono (μ := Q)
    rw [hunion, hQ_fin] at ht_enn
    have hcont : ContinuousAt ENNReal.toReal 1 := ENNReal.continuousAt_toReal (by simp)
    simp_rw [measureReal_def]
    simpa only [Function.comp_def, ENNReal.toReal_one] using hcont.tendsto.comp ht_enn
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (sub_lt_self 1 hε)))
  have hKQ : 1 - ε < Q.real (A K) := hK K le_rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_ge_atTop (K : ℝ))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hfn : (K : ℝ) ≤ f n := hN n hn
  have hsub : A K ⊆ {η : ℕ → ℕ |
      ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ f n} := by
    intro η (hη : subcritPlusVisitedInfty η ≤ (K : ℕ∞))
    have hlt : subcritPlusVisitedInfty η < ⊤ := lt_of_le_of_lt hη (ENat.natCast_lt_top K)
    obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    have hvK : v ≤ K := Nat.cast_le.mp (hv ▸ hη)
    exact ⟨v, hv.symm, (Nat.cast_le.mpr hvK).trans hfn⟩
  have hlow : 1 - ε < Q.real
      {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ f n} :=
    hKQ.trans_le (measureReal_mono hsub (measure_ne_top Q _))
  have hhigh : Q.real
      {η : ℕ → ℕ | ∃ v : ℕ, subcritPlusVisitedInfty η = (v : ℕ∞) ∧ (v : ℝ) ≤ f n} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top Q _)).trans_eq probReal_univ
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhigh), neg_sub]
  linarith

/-- Subcritical limit for the auxiliary process on any sequence of finite rooted graphs `(G_n)`:
for `p ≤ 1 / 2` and `f n → +∞`, `lim_{n → ∞} P(V_\infty(aux) ≤ f(n)) = 1`. -/
theorem tendsto_auxVisitedInfty_le_of_le_half
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (v₀ : ∀ n, V n) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ (frogAuxMeasure (G n) p).real
        {ξ : ℕ → Bool × (V n → V n) | (auxVisitedInfty (v₀ n) ξ : ℝ) ≤ f n})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_probReal_subcritPlusVisitedInfty_le hp hf) tendsto_const_nhds
    (fun n ↦ measureReal_subcritPlusVisitedInfty_le_auxVisitedInfty (G n) (v₀ n) p (f n))
    (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ)

private lemma tendsto_mul_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c * Real.log (n : ℝ)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc

/-- Subcritical logarithmic bound for the auxiliary process on any sequence of finite rooted graphs
`(G_n)`: for `p ≤ 1 / 2` and `c > 0`, `lim_{n → ∞} P(V_\infty(aux) ≤ c log n) = 1`. -/
theorem tendsto_auxVisitedInfty_le_mul_log_of_le_half
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (v₀ : ∀ n, V n) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ (frogAuxMeasure (G n) p).real
        {ξ : ℕ → Bool × (V n → V n) |
          (auxVisitedInfty (v₀ n) ξ : ℝ) ≤ c * Real.log (n : ℝ)})
      atTop (𝓝 1) :=
  tendsto_auxVisitedInfty_le_of_le_half G v₀ hp (tendsto_mul_log_atTop hc)

/-- Complete-graph specialization of `tendsto_auxVisitedInfty_le_of_le_half` on `K_{n+1}` with
root `0 : Fin (n + 1)`. -/
theorem tendsto_auxVisitedInfty_completeGraph_le_of_le_half {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) | (auxVisitedInfty 0 ξ : ℝ) ≤ f n})
      atTop (𝓝 1) :=
  tendsto_auxVisitedInfty_le_of_le_half (V := fun n ↦ Fin (n + 1))
    (fun _ ↦ ⊤) (fun _ ↦ 0) hp hf

/-- Distributional transfer of `P(Y_n ≤ f(n)) → 1` across `IdentDistrib X_n Y_n μ_n ν_n`. -/
theorem tendsto_probReal_le_of_identDistrib
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {μ₁ : ∀ n, Measure (Ω₁ n)} {μ₂ : ∀ n, Measure (Ω₂ n)}
    {X₁ : ∀ n, Ω₁ n → ℕ} {X₂ : ∀ n, Ω₂ n → ℕ}
    (hid : ∀ n, IdentDistrib (X₁ n) (X₂ n) (μ₁ n) (μ₂ n))
    {f : ℕ → ℝ}
    (htend : Tendsto (fun n ↦ (μ₂ n).real {ξ | (X₂ n ξ : ℝ) ≤ f n}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ₁ n).real {ω | (X₁ n ω : ℝ) ≤ f n}) atTop (𝓝 1) := by
  have heq : (fun n ↦ (μ₁ n).real {ω | (X₁ n ω : ℝ) ≤ f n}) =
      fun n ↦ (μ₂ n).real {ξ | (X₂ n ξ : ℝ) ≤ f n} := by
    funext n
    let S : Set ℕ := {k : ℕ | (k : ℝ) ≤ f n}
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    have hm := (hid n).measure_mem_eq hS
    simpa only [Measure.real, S, preimage_ofPred_eq] using congrArg ENNReal.toReal hm
  rwa [heq]

/-- Subcritical limit for the synchronous frog model on any sequence of finite rooted graphs
`(G_n)`: for `p ≤ 1 / 2` and `f n → +∞`, `lim_{n → ∞} P(V_\infty ≤ f(n)) = 1`. -/
theorem tendsto_frogVisitedInfty_le_of_le_half
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (v₀ : ∀ n, V n) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ (frogWalkMeasure (G n) p).real
        {ω : V n → ℕ → Bool × (V n → V n) | (frogVisitedInfty (v₀ n) ω : ℝ) ≤ f n})
      atTop (𝓝 1) :=
  tendsto_probReal_le_of_identDistrib
    (fun n ↦ identDistrib_frogVisitedInfty_auxVisitedInfty (G n) (v₀ n) (by linarith))
    (tendsto_auxVisitedInfty_le_of_le_half G v₀ hp hf)

/-- Subcritical logarithmic remark for the synchronous frog model on any sequence of finite rooted
graphs `(G_n)`: for `p ≤ 1 / 2` and `c > 0`, `lim_{n → ∞} P(V_\infty ≤ c log n) = 1`. -/
theorem tendsto_frogVisitedInfty_le_mul_log_of_le_half
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (v₀ : ∀ n, V n) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ (frogWalkMeasure (G n) p).real
        {ω : V n → ℕ → Bool × (V n → V n) |
          (frogVisitedInfty (v₀ n) ω : ℝ) ≤ c * Real.log (n : ℝ)})
      atTop (𝓝 1) :=
  tendsto_frogVisitedInfty_le_of_le_half G v₀ hp (tendsto_mul_log_atTop hc)

/-- Complete-graph specialization on $K_{n+1}$ (`Fin (n + 1)` with root `0`):
for `p ≤ 1 / 2` and `f n → +∞`, `lim_{n → ∞} P(V_\infty(K_{n+1}) ≤ f(n)) = 1`. -/
theorem tendsto_frogVisitedInfty_completeGraph_le_of_le_half {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ (frogWalkMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ω : Fin (n + 1) → ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
          (frogVisitedInfty 0 ω : ℝ) ≤ f n})
      atTop (𝓝 1) :=
  tendsto_frogVisitedInfty_le_of_le_half (V := fun n ↦ Fin (n + 1))
    (fun _ ↦ ⊤) (fun _ ↦ 0) hp hf

/-- Subcritical and critical coverage limit on $n$-vertex complete graphs $K_n$ (`Fin n` for
`n ≥ 1`, with root `0`): for `p ≤ 1 / 2` and every function `f : ℕ → ℝ` with `f n → +∞`,
`lim_{n → ∞} P(V_\infty(K_n) ≤ f(n)) = 1`. -/
theorem teorema_principal_part_i {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦
        if hn : 0 < n then
          (frogWalkMeasure (⊤ : SimpleGraph (Fin n)) p).real
            {ω : Fin n → ℕ → Bool × (Fin n → Fin n) |
              (frogVisitedInfty ⟨0, hn⟩ ω : ℝ) ≤ f n}
        else 1)
      atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ ↦ (frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p).real
        {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
          (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ) ≤ f (m + 1)})
      atTop (𝓝 1) :=
    tendsto_frogVisitedInfty_completeGraph_le_of_le_half hp
      (hf.comp (tendsto_add_atTop_nat 1))
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ht.congr fun m ↦ ?_
  have hm : 0 < m + 1 := Nat.succ_pos m
  simp only [hm, ↓reduceDIte]
  rfl

end SubcriticalConvergence

end Papers.arxiv_2210_04968
