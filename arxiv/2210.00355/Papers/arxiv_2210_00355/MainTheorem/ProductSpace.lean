module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_00355.MarkovMixing
public import Papers.arxiv_2210_00355.Scaffolding
public import Papers.arxiv_2210_00355.TwoState

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Independence.InfinitePi

/-!
# Countable Product Space and Coordinate Two-State Chains (Step P)

This module formalizes Section 3 Step P of Richard C. Bradley's paper
*On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
(`arXiv:2210.00355`), proved under standard Lean axioms.

Given `0 < r ≤ 1` and an admissible rate function `f`, we construct the countable product
probability measure `productProb` on `ProductOmega := ℕ → (ℤ → Bool)` from the two-sided two-state
laws `twoSidedCondSLaw` with parameters `ε_j = 2 ^ a_j` and `θ_j = 2 ^ s_j` supplied by
`Scaffolding`. Deleting the Borel–Cantelli null event where infinitely many `true` bits occur at
some integer time yields the everywhere finitely supported coordinate chains `coordChain j`, which
are mutually independent and each satisfy Condition $\mathcal{S}(2^{a_j}, 2^{s_j})$ and
reversibility.

## Main declarations

- `ProductOmega`, `productProb`, `isProbabilityMeasure_productProb`,
  `nullSingletonClass_productProb`, `standardBorelSpace_productOmega`: atomless standard-Borel
  product space.
- `goodEvent`, `measurableSet_goodEvent`, `productProb_goodEvent_compl`, `ae_mem_goodEvent`:
  full-measure Borel event where every time slice has finite support.
- `coordChain`, `iIndepFun_coordChain`, `satisfiesCondS_coordChain`, `coordChain_isReversible`:
  independent two-state building-block Markov chains with everywhere finite binary support.

## Source correspondence

Corresponds to `main.tex` (Section 3 Step P, lines 1364–1416,
–).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal Function Topology

namespace Papers.arxiv_2210_00355

/-! ### 1. Canonical Product Space and Borel–Cantelli Null-Set Deletion (Step P) -/

section ProductSpace

/-- Canonical sample space `ℕ → (ℤ → Bool)` carrying countably many two-sided binary
trajectories. -/
abbrev ProductOmega : Type :=
  ℕ → (ℤ → Bool)

/-- Parameter membership `(2 : ℝ) ^ (scaffA hr0 hr1 hf j) ∈ Set.Ioc 0 (1 / 2)`. -/
lemma two_rpow_scaffA_mem_Ioc {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (j : ℕ) :
    (2 : ℝ) ^ (scaffA hr0 hr1 hf j) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
  ⟨two_rpow_scaffA_pos hr0 hr1 hf j, two_rpow_scaffA_le_half hr0 hr1 hf j⟩

/-- Countable product probability law on `ProductOmega` whose `j`-th coordinate has the two-sided
Condition $\mathcal{S}(2^{a_j}, 2^{s_j})$ law. -/
noncomputable def productProb {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) : Measure ProductOmega :=
  Measure.infinitePi fun j : ℕ ↦
    twoSidedCondSLaw (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j)
      (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j)

/-- Definitional unfolding of `productProb`. -/
lemma productProb_def {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    productProb hr0 hr1 hf = Measure.infinitePi fun j : ℕ ↦
      twoSidedCondSLaw (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j)
        (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j) := by
  rfl

/-- `productProb hr0 hr1 hf` is a probability measure on `ProductOmega`. -/
instance isProbabilityMeasure_productProb {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    IsProbabilityMeasure (productProb hr0 hr1 hf) := by
  rw [productProb_def]
  infer_instance

/-- `ProductOmega` is a standard Borel space. -/
theorem standardBorelSpace_productOmega : StandardBorelSpace ProductOmega :=
  inferInstance

/-- Every singleton trajectory has probability zero under `productProb hr0 hr1 hf`. -/
instance nullSingletonClass_productProb {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    NullSingletonClass (productProb hr0 hr1 hf) := by
  refine ⟨fun x ↦ le_antisymm ?_ bot_le⟩
  have hsub : ({x} : Set ProductOmega) ⊆ (fun y : ProductOmega ↦ y 0) ⁻¹' {x 0} := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact Set.mem_singleton (x 0)
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (x 0)),
    productProb_def, Measure.infinitePi_map_eval]
  simp

/-- Good sample paths on which every integer time `k : ℤ` has only finitely many `true` bits
across `j : ℕ`. -/
def goodEvent : Set ProductOmega :=
  {x | ∀ k : ℤ, {j : ℕ | x j k = true}.Finite}

/-- Definitional unfolding of `goodEvent`. -/
lemma goodEvent_def :
    goodEvent = {x : ProductOmega | ∀ k : ℤ, {j : ℕ | x j k = true}.Finite} := by
  rfl

/-- Membership characterization for `goodEvent`. -/
lemma mem_goodEvent_iff (x : ProductOmega) :
    x ∈ goodEvent ↔ ∀ k : ℤ, {j : ℕ | x j k = true}.Finite :=
  Iff.rfl

/-- `goodEvent` is Borel measurable in `ProductOmega`. -/
theorem measurableSet_goodEvent : MeasurableSet goodEvent := by
  have heq : goodEvent =
      ⋂ k : ℤ, ⋃ N : ℕ, ⋂ (j : ℕ) (_ : N ≤ j), {x : ProductOmega | x j k = false} := by
    ext x
    simp only [mem_goodEvent_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine forall_congr' fun k ↦ ?_
    constructor
    · intro hfin
      by_cases hne : {j : ℕ | x j k = true}.Nonempty
      · obtain ⟨M, hM⟩ := hfin.bddAbove
        refine ⟨M + 1, fun j hj ↦ ?_⟩
        by_contra hfalse
        have htrue : x j k = true := Bool.eq_true_of_not_eq_false hfalse
        have : j ≤ M := hM htrue
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, fun j _ ↦ ?_⟩
        by_contra hfalse
        have hj : j ∈ ({j : ℕ | x j k = true} : Set ℕ) := Bool.eq_true_of_not_eq_false hfalse
        rw [hne] at hj
        exact hj
    · rintro ⟨N, hN⟩
      refine (Set.finite_lt_nat N).subset fun j hj ↦ ?_
      by_contra hjN
      have hge : N ≤ j := not_lt.mp hjN
      have htrue : x j k = true := hj
      have hfalse : x j k = false := hN j hge
      simp [htrue] at hfalse
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_singleton (false : Bool)).preimage
        ((measurable_pi_apply k).comp (measurable_pi_apply j))

/-- Coordinate `true` probability under `twoSidedCondSLaw hε hθ`. -/
lemma twoSidedCondSLaw_coord_true {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    twoSidedCondSLaw hε hθ {w : ℤ → Bool | w k = true} = ENNReal.ofReal ε := by
  have hS := satisfiesCondS_twoSidedCondSLaw hε hθ
  have hm := (hS.marginal_coord k).2
  have hset : {w : ℤ → Bool | boolToReal (w k) = 1} = {w : ℤ → Bool | w k = true} := by
    ext w
    cases hw : w k <;> simp [hw]
  rw [hset] at hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top (twoSidedCondSLaw hε hθ) _),
    ← MeasureTheory.measureReal_def, hm]

/-- Coordinate `false` probability under `twoSidedCondSLaw hε hθ`. -/
lemma twoSidedCondSLaw_coord_false {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    twoSidedCondSLaw hε hθ {w : ℤ → Bool | w k = false} = ENNReal.ofReal (1 - ε) := by
  have hS := satisfiesCondS_twoSidedCondSLaw hε hθ
  have hm := (hS.marginal_coord k).1
  have hset : {w : ℤ → Bool | boolToReal (w k) = 0} = {w : ℤ → Bool | w k = false} := by
    ext w
    cases hw : w k <;> simp [hw]
  rw [hset] at hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top (twoSidedCondSLaw hε hθ) _),
    ← MeasureTheory.measureReal_def, hm]

/-- The bad set `goodEventᶜ` has probability zero under `productProb hr0 hr1 hf` (Step P(4)). -/
theorem productProb_goodEvent_compl {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    productProb hr0 hr1 hf goodEventᶜ = 0 := by
  have hcompl : goodEventᶜ =
      ⋃ k : ℤ, {x : ProductOmega | ¬ {j : ℕ | x j k = true}.Finite} := by
    ext x
    simp [goodEvent_def]
  rw [hcompl, measure_iUnion_null_iff]
  intro k
  let s : ℕ → Set ProductOmega := fun j ↦ {x : ProductOmega | x j k = true}
  have hs_meas : ∀ j, productProb hr0 hr1 hf (s j) =
      ENNReal.ofReal ((2 : ℝ) ^ (scaffA hr0 hr1 hf j)) := fun j ↦ by
    have hpre : s j = (fun x : ProductOmega ↦ x j) ⁻¹' {w : ℤ → Bool | w k = true} := rfl
    have hm : MeasurableSet ({w : ℤ → Bool | w k = true}) :=
      (measurableSet_singleton (true : Bool)).preimage (measurable_pi_apply k)
    rw [hpre, ← Measure.map_apply (measurable_pi_apply j) hm,
      productProb_def, Measure.infinitePi_map_eval, twoSidedCondSLaw_coord_true]
  have hsum : ∑' j : ℕ, productProb hr0 hr1 hf (s j) ≠ ∞ := by
    simp_rw [hs_meas]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (two_rpow_scaffA_pos hr0 hr1 hf j).le)
      (summable_two_rpow_scaffA hr0 hr1 hf)]
    exact ENNReal.ofReal_ne_top
  exact ae_iff.mp (MeasureTheory.ae_finite_setOfPred_mem hsum)

/-- Almost every sample path under `productProb hr0 hr1 hf` belongs to `goodEvent`. -/
theorem ae_mem_goodEvent {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    ∀ᵐ x ∂(productProb hr0 hr1 hf), x ∈ goodEvent :=
  ae_iff.mpr (productProb_goodEvent_compl hr0 hr1 hf)

end ProductSpace

/-! ### 2. Coordinate Two-State Chains $W^{(j)}$ (Step P(2)–(5)) -/

section CoordinateChains

/-- Coordinate two-state process `W^{(j)}_k(x)`, equal to `boolToReal (x j k)` on `goodEvent`
and `0` on the null complement `goodEventᶜ` so that every sample path has finite binary support. -/
noncomputable def coordChain (j : ℕ) (k : ℤ) (x : ProductOmega) : ℝ :=
  goodEvent.indicator (fun y ↦ boolToReal (y j k)) x

/-- Pointwise evaluation of `coordChain`. -/
lemma coordChain_apply (j : ℕ) (k : ℤ) (x : ProductOmega) :
    coordChain j k x = goodEvent.indicator (fun y ↦ boolToReal (y j k)) x := by
  rfl

/-- Evaluation of `coordChain j k x` on `goodEvent`. -/
@[simp]
lemma coordChain_of_mem {j : ℕ} {k : ℤ} {x : ProductOmega} (hx : x ∈ goodEvent) :
    coordChain j k x = boolToReal (x j k) := by
  simp [coordChain, Set.indicator_of_mem hx]

/-- Evaluation of `coordChain j k x` off `goodEvent`. -/
@[simp]
lemma coordChain_of_notMem {j : ℕ} {k : ℤ} {x : ProductOmega} (hx : x ∉ goodEvent) :
    coordChain j k x = 0 := by
  simp [coordChain, Set.indicator_of_notMem hx]

/-- `coordChain j k x` takes values exclusively in `{0, 1}`. -/
lemma coordChain_eq_zero_or_one (j : ℕ) (k : ℤ) (x : ProductOmega) :
    coordChain j k x = 0 ∨ coordChain j k x = 1 := by
  by_cases hx : x ∈ goodEvent
  · simpa [coordChain_of_mem hx] using boolToReal_eq_zero_or_one (x j k)
  · left; simp [coordChain_of_notMem hx]

/-- `coordChain j k` is Borel measurable on `ProductOmega`. -/
lemma measurable_coordChain (j : ℕ) (k : ℤ) : Measurable (coordChain j k) :=
  (measurable_boolToReal.comp ((measurable_pi_apply k).comp (measurable_pi_apply j))).indicator
    measurableSet_goodEvent

/-- Every sample path `x : ProductOmega` has finitely many nonzero terms `coordChain j k x` at
each integer time `k`. -/
theorem finite_support_coordChain (k : ℤ) (x : ProductOmega) :
    {j : ℕ | coordChain j k x ≠ 0}.Finite := by
  by_cases hx : x ∈ goodEvent
  · have hsub : {j : ℕ | coordChain j k x ≠ 0} ⊆ {j : ℕ | x j k = true} := by
      intro j hj
      by_contra hfalse
      have hbf : x j k = false := Bool.eq_false_of_not_eq_true hfalse
      apply hj
      simp [coordChain_of_mem hx, hbf]
    exact ((mem_goodEvent_iff x).mp hx k).subset hsub
  · have he : {j : ℕ | coordChain j k x ≠ 0} = ∅ := by
      ext j
      simp [coordChain_of_notMem hx]
    rw [he]
    exact Set.finite_empty

/-- `coordChain j` agrees almost everywhere under `productProb` with the raw coordinate
process `fun k x ↦ boolToReal (x j k)`. -/
theorem coordChain_ae_eq_boolToReal {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (j : ℕ) :
    (fun x k ↦ coordChain j k x) =ᵐ[productProb hr0 hr1 hf] (fun x k ↦ boolToReal (x j k)) := by
  filter_upwards [ae_mem_goodEvent hr0 hr1 hf] with x hx
  ext k
  simp [coordChain_of_mem hx]

/-- The coordinate chains `W^{(j)}` (`j : ℕ`) are mutually independent under
`productProb hr0 hr1 hf` (Step P(2)). -/
theorem iIndepFun_coordChain {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    ProbabilityTheory.iIndepFun (fun (j : ℕ) (x : ProductOmega) (k : ℤ) ↦ coordChain j k x)
      (productProb hr0 hr1 hf) := by
  have hind_raw : ProbabilityTheory.iIndepFun (fun (j : ℕ) (x : ProductOmega) ↦ x j)
      (productProb hr0 hr1 hf) := by
    rw [productProb_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun j : ℕ ↦
      twoSidedCondSLaw (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j)
        (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j))
  let φ : (ℤ → Bool) → (ℤ → ℝ) := fun w k ↦ boolToReal (w k)
  have hφ : Measurable φ :=
    Measurable.of_eval fun k ↦ measurable_boolToReal.comp (measurable_pi_apply k)
  have hind_bool : ProbabilityTheory.iIndepFun
      (fun (j : ℕ) (x : ProductOmega) (k : ℤ) ↦ boolToReal (x j k))
      (productProb hr0 hr1 hf) :=
    hind_raw.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  exact hind_bool.congr (fun j ↦ (coordChain_ae_eq_boolToReal hr0 hr1 hf j).symm)

/-- Each coordinate process `coordChain j` satisfies Condition
$\mathcal{S}(2^{a_j}, 2^{s_j})$ under `productProb hr0 hr1 hf` (Step P(2)). -/
theorem satisfiesCondS_coordChain {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (j : ℕ) :
    SatisfiesCondS (coordChain j) (productProb hr0 hr1 hf)
      ((2 : ℝ) ^ (scaffA hr0 hr1 hf j)) ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) := by
  have hε := two_rpow_scaffA_mem_Ioc hr0 hr1 hf j
  have hθ := two_rpow_scaffS_mem_Ioo hr0 hr1 hf j
  have hS_law := satisfiesCondS_twoSidedCondSLaw hε hθ
  have hmap : (productProb hr0 hr1 hf).map (fun x k ↦ coordChain j k x) =
      (twoSidedCondSLaw hε hθ).map (fun w k ↦ boolToReal (w k)) := by
    have hae : (fun x k ↦ coordChain j k x) =ᵐ[productProb hr0 hr1 hf]
        ((fun w k ↦ boolToReal (w k)) ∘ fun x : ProductOmega ↦ x j) :=
      coordChain_ae_eq_boolToReal hr0 hr1 hf j
    have hφ : Measurable (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w k)) :=
      Measurable.of_eval fun k ↦ measurable_boolToReal.comp (measurable_pi_apply k)
    rw [Measure.map_congr hae, ← Measure.map_map hφ (measurable_pi_apply j),
      productProb_def, Measure.infinitePi_map_eval]
  exact hS_law.of_map_traj_eq (fun k ↦ measurable_coordChain j k)
    (fun k x ↦ coordChain_eq_zero_or_one j k x) hmap

/-- Each coordinate process `coordChain j` is reversible under `productProb hr0 hr1 hf`
(equation `(3P4)`). -/
theorem coordChain_isReversible {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (j : ℕ) :
    IsReversible (coordChain j) (productProb hr0 hr1 hf) :=
  (satisfiesCondS_coordChain hr0 hr1 hf j).isReversible

end CoordinateChains

end Papers.arxiv_2210_00355
