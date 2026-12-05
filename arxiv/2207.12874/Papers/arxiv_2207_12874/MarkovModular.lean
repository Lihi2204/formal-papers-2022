module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.MarkovChain.LazyKernel
public import TauCeti.Probability.MarkovChain.Equilibrium

import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Markov Chain Stability and Modular Cardinality of Random Subsets

This module formalizes the Markov-chain convergence theorem (`\ref{stability-lemma}`) and the
modular subset-cardinality estimate (`\ref{markov-chain-setresult}`) from Section 2.3
("Probabilistic tools") of Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`).

## Main declarations

- `markovChain_pow_comp_tendsto_stationary`, `markovChain_tendsto_stationary`: convergence of state
  probabilities of an irreducible, aperiodic Markov chain to its invariant probability measure.
- `exists_card_uniformSubset_modEq_bounds`, `exists_card_uniformSubset_finset_modEq_bounds`:
  modular cardinality bounds `[1/(d+1), 1/(d-1)]` for uniformly random subsets via the lazy
  cycle Markov chain.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.12874v2`), Section 2.3:
- Theorem `\ref{stability-lemma}` (lines 351–353): `markovChain_tendsto_stationary`,
  `markovChain_pow_comp_tendsto_stationary`.
- Proposition `\ref{markov-chain-setresult}` (lines 337–359):
  `exists_card_uniformSubset_modEq_bounds`, `exists_card_uniformSubset_finset_modEq_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Convergence of Irreducible Aperiodic Markov Chains (`\ref{stability-lemma}`) -/

section MarkovStability

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {κ : Kernel α α} [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
  {π : Measure α} [IsProbabilityMeasure π]

/-- Pointwise convergence of the `n`-step transition laws `(κ ^ n) ∘ₘ ν` to the stationary
probability measure `π` on singletons, for an irreducible and aperiodic Markov kernel `κ`. -/
theorem markovChain_pow_comp_tendsto_stationary (hπ : κ.Invariant π) (hκ : κ.IsAperiodic)
    (ν : Measure α) [IsProbabilityMeasure ν] (j : α) :
    Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {j}) atTop (𝓝 (π.real {j})) := by
  have htv := hπ.tendsto_tvDist_pow_comp hκ ν
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htv
  simpa [Real.norm_eq_abs] using
    abs_measureReal_sub_le_tvDist (μ := (κ ^ n : Kernel α α) ∘ₘ ν) (ν := π)
      (measurableSet_singleton j)

/-- For any realization `X` of an irreducible, aperiodic Markov chain with kernel `κ`, invariant
probability `π`, and initial distribution `ν`, the marginal probabilities `P {ω | X n ω = j}`
converge to `π {j}` as `n → ∞`. -/
theorem markovChain_tendsto_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → α} {ν : Measure α} [IsProbabilityMeasure ν]
    (hX : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw ν κ) P)
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) (j : α) :
    Tendsto (fun n : ℕ ↦ P.real {ω | X n ω = j}) atTop (𝓝 (π.real {j})) := by
  have htv : Tendsto (fun n : ℕ ↦ tvDist (P.map (X n)) π) atTop (𝓝 0) :=
    hX.tendsto_tvDist_map_of_invariant hπ hκ
  have hlaw : ∀ n : ℕ, P.real {ω | X n ω = j} = (P.map (X n)).real {j} := fun n ↦ by
    have hn := hX.eval_markovChainLaw ν κ n
    rw [hn.measureReal_eq (p := fun x : α ↦ x = j) (measurableSet_singleton j)]
    simp [hn.map_eq]
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (P.map (X n)) := fun n ↦ by
    rw [(hX.eval_markovChainLaw ν κ n).map_eq]
    infer_instance
  simp_rw [hlaw]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htv
  have : IsProbabilityMeasure (P.map (X n)) := hprob n
  simpa [Real.norm_eq_abs] using
    abs_measureReal_sub_le_tvDist (μ := P.map (X n)) (ν := π) (measurableSet_singleton j)

end MarkovStability

/-! ### 2. Modular Cardinality of Random Subsets (`\ref{markov-chain-setresult}`) -/

section ModularSubsetCount

open scoped Fin.NatCast in
private def boolCountMod (n d : ℕ) [NeZero d] (x : Fin n → Bool) : Fin d :=
  (#{i : Fin n | x i = true} : Fin d)

private lemma boolCountMod_zero (d : ℕ) [NeZero d] (x : Fin 0 → Bool) :
    boolCountMod 0 d x = 0 := by
  simp [boolCountMod]

open scoped Fin.NatCast in
private lemma boolCountMod_succ (n d : ℕ) [NeZero d] (x : Fin (n + 1) → Bool) :
    boolCountMod (n + 1) d x =
      boolCountMod n d (fun j ↦ x j.succ) + (if x 0 then (1 : Fin d) else 0) := by
  have hsum : #{i : Fin (n + 1) | x i = true} =
      (if x 0 = true then 1 else 0) + #{j : Fin n | x j.succ = true} := by
    simp only [Finset.card_filter, Fin.sum_univ_succ]
  simp only [boolCountMod, hsum, Nat.cast_add]
  split_ifs with hx
  · simp [add_comm]
  · simp

private lemma map_step_uniformBool_prod {d : ℕ} [NeZero d] (ν : Measure (Fin d)) :
    ((Measure.uniformOfFinset (Finset.univ : Finset Bool)).prod ν).map
        (fun p : Bool × Fin d ↦ p.2 + (if p.1 then (1 : Fin d) else 0)) =
      (TauCeti.Probability.cycleKernel d).stdLazyKernel ∘ₘ ν := by
  refine Measure.ext_iff_singleton.mpr fun z ↦ ?_
  have hm : Measurable (fun p : Bool × Fin d ↦ p.2 + (if p.1 then (1 : Fin d) else 0)) :=
    Measurable.of_discrete
  rw [Measure.map_apply hm (measurableSet_singleton z),
    Measure.bind_apply (measurableSet_singleton z)
      (TauCeti.Probability.cycleKernel d).stdLazyKernel.aemeasurable]
  have hpre : ((fun p : Bool × Fin d ↦ p.2 + (if p.1 then (1 : Fin d) else 0)) ⁻¹' {z}) =
      {p : Bool × Fin d | p.2 + (if p.1 then (1 : Fin d) else 0) = z} := rfl
  rw [hpre, Measure.prod_apply_symm (MeasurableSet.of_discrete)]
  refine lintegral_congr fun y ↦ ?_
  have hmem : (Prod.mk · y) ⁻¹' {p : Bool × Fin d | p.2 + (if p.1 then (1 : Fin d) else 0) = z} =
      {b : Bool | y + (if b then (1 : Fin d) else 0) = z} := rfl
  rw [hmem]
  have hbool : Measure.uniformOfFinset (Finset.univ : Finset Bool)
      {b : Bool | y + (if b then (1 : Fin d) else 0) = z} =
      (if y = z then (2⁻¹ : ℝ≥0∞) else 0) + (if y + 1 = z then (2⁻¹ : ℝ≥0∞) else 0) := by
    rw [Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat,
      Finset.card_filter, Fintype.sum_bool]
    simp only [Set.mem_ofPred_eq, ↓reduceIte, Bool.false_eq_true, add_zero]
    by_cases h0 : y = z
    · subst h0
      by_cases h1 : y + 1 = y
      · simp only [h1, ↓reduceIte]
        norm_num
        rw [ENNReal.div_self (by norm_num) (by norm_num)]
        exact ENNReal.inv_two_add_inv_two.symm
      · simp [h1, one_div]
    · by_cases h1 : y + 1 = z
      · simp [h0, h1, one_div]
      · simp [h0, h1]
  rw [hbool, Kernel.stdLazyKernel_apply_singleton, TauCeti.Probability.cycleKernel_apply,
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  by_cases hyz : y = z <;> by_cases hy1z : y + 1 = z <;>
    simp [hyz, hy1z, one_div, Pi.single_apply, eq_comm]

private lemma map_boolCountMod_uniformBoolCubeMeasure (n d : ℕ) [NeZero d] :
    (uniformBoolCubeMeasure (Fin n)).map (boolCountMod n d) =
      ((TauCeti.Probability.cycleKernel d).stdLazyKernel ^ n) ∘ₘ Measure.dirac (0 : Fin d) := by
  induction n with
  | zero =>
    have hfun : boolCountMod 0 d = fun _ : Fin 0 → Bool ↦ (0 : Fin d) := by
      funext x; exact boolCountMod_zero d x
    rw [hfun, Measure.map_const, measure_univ, one_smul, pow_zero, Kernel.one_def, Measure.id_comp]
  | succ n ih =>
    let μb := Measure.uniformOfFinset (Finset.univ : Finset Bool)
    have hμb : IsProbabilityMeasure μb :=
      TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0
    have he : MeasurePreserving e (uniformBoolCubeMeasure (Fin (n + 1)))
        (μb.prod (uniformBoolCubeMeasure (Fin n))) := by
      rw [uniformBoolCubeMeasure_def, uniformBoolCubeMeasure_def]
      exact measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) 0
    have hcomp : boolCountMod (n + 1) d =
        (fun p : Bool × Fin d ↦ p.2 + (if p.1 then (1 : Fin d) else 0)) ∘
          (Prod.map id (boolCountMod n d)) ∘ e := by
      funext x
      simp only [Function.comp_apply, e]
      rw [boolCountMod_succ]
      rfl
    have h1 : (uniformBoolCubeMeasure (Fin (n + 1))).map e =
        μb.prod (uniformBoolCubeMeasure (Fin n)) := he.map_eq
    have h2 : (μb.prod (uniformBoolCubeMeasure (Fin n))).map
        (Prod.map id (boolCountMod n d)) =
        μb.prod ((uniformBoolCubeMeasure (Fin n)).map (boolCountMod n d)) := by
      rw [← Measure.map_prod_map μb (uniformBoolCubeMeasure (Fin n))
        measurable_id Measurable.of_discrete, Measure.map_id]
    rw [hcomp, ← Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp e.measurable),
      ← Measure.map_map Measurable.of_discrete e.measurable,
      h1, h2, ih, map_step_uniformBool_prod, Measure.comp_assoc]
    have hpow : (TauCeti.Probability.cycleKernel d).stdLazyKernel ∘ₖ
        ((TauCeti.Probability.cycleKernel d).stdLazyKernel ^ n) =
        (TauCeti.Probability.cycleKernel d).stdLazyKernel ^ (n + 1) := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]
    rw [hpow]

/-- For every modulus `d ≥ 2`, there exists `n₀ : ℕ` such that for any finite type `α` of
cardinality at least `n₀` and any `k < d`, a uniformly random Boolean vector `x : α → Bool` has
`#{i | x i = true} ≡ k (mod d)` with probability in `[1 / (d + 1), 1 / (d - 1)]`. -/
theorem exists_card_uniformSubset_modEq_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α], n₀ ≤ Fintype.card α →
      ∀ k : ℕ, k < d →
        (1 : ℝ) / ((d : ℝ) + 1) ≤
            (uniformBoolCubeMeasure α).real {x | #{i | x i = true} % d = k} ∧
          (uniformBoolCubeMeasure α).real {x | #{i | x i = true} % d = k} ≤
            (1 : ℝ) / ((d : ℝ) - 1) := by
  have hd_ne : NeZero d := ⟨by omega⟩
  let κ := (TauCeti.Probability.cycleKernel d).stdLazyKernel
  let π : Measure (Fin d) := uniformOn (Set.univ : Set (Fin d))
  have hπ_inv : κ.Invariant π :=
    (TauCeti.Probability.cycleKernel_invariant_uniformOn d).stdLazyKernel
  have hκ_ap : κ.IsAperiodic := Kernel.isAperiodic_stdLazyKernel _
  have hlim : ∀ j : Fin d,
      Tendsto (fun n : ℕ ↦ ((κ ^ n) ∘ₘ Measure.dirac (0 : Fin d)).real {j})
        atTop (𝓝 (π.real {j})) := fun j ↦
    markovChain_pow_comp_tendsto_stationary hπ_inv hκ_ap (Measure.dirac (0 : Fin d)) j
  have hπ_val : ∀ j : Fin d, π.real {j} = 1 / (d : ℝ) := fun j ↦ by
    simp [π, measureReal_def, uniformOn_univ]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlo : (1 : ℝ) / ((d : ℝ) + 1) < (1 : ℝ) / (d : ℝ) :=
    one_div_lt_one_div_of_lt hd_pos (lt_add_one (d : ℝ))
  have hhi : (1 : ℝ) / (d : ℝ) < (1 : ℝ) / ((d : ℝ) - 1) :=
    one_div_lt_one_div_of_lt hd_sub_pos (sub_lt_self (d : ℝ) zero_lt_one)
  have hev_all : ∀ᶠ n : ℕ in atTop, ∀ j : Fin d,
      1 / ((d : ℝ) + 1) ≤ ((κ ^ n) ∘ₘ Measure.dirac (0 : Fin d)).real {j} ∧
      ((κ ^ n) ∘ₘ Measure.dirac (0 : Fin d)).real {j} ≤ 1 / ((d : ℝ) - 1) := by
    rw [Filter.eventually_all]
    intro j
    have hmem : Set.Icc (1 / ((d : ℝ) + 1)) (1 / ((d : ℝ) - 1)) ∈ 𝓝 (π.real {j}) := by
      rw [hπ_val j]
      exact Icc_mem_nhds hlo hhi
    exact (hlim j).eventually hmem
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev_all
  refine ⟨n₀, fun {α} _ hcard k hk ↦ ?_⟩
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : α ↦ Bool) e
  have heqv : MeasurePreserving eqv (uniformBoolCubeMeasure (Fin (Fintype.card α)))
      (uniformBoolCubeMeasure α) := by
    rw [uniformBoolCubeMeasure_def, uniformBoolCubeMeasure_def]
    exact measurePreserving_piCongrLeft
      (fun _ : α ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) e
  let j : Fin d := ⟨k, hk⟩
  have hpre : eqv ⁻¹' {x : α → Bool | #{i | x i = true} % d = k} =
      boolCountMod (Fintype.card α) d ⁻¹' {j} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, boolCountMod, j]
    have hcard_eq : #{i : α | eqv y i = true} = #{m : Fin (Fintype.card α) | y m = true} := by
      rw [Finset.card_filter, Finset.card_filter]
      refine (e.sum_comp (fun i : α ↦ if eqv y i = true then 1 else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hev_m : eqv y (e m) = y m := by
        simp [eqv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      simp [hev_m]
    rw [hcard_eq]
    constructor
    · intro hmod
      ext
      simpa [Fin.val_natCast] using hmod
    · intro hfin
      have hv := congrArg Fin.val hfin
      simpa [Fin.val_natCast] using hv
  have hmeas_eq : (uniformBoolCubeMeasure α).real {x | #{i | x i = true} % d = k} =
      ((κ ^ Fintype.card α) ∘ₘ Measure.dirac (0 : Fin d)).real {j} := by
    rw [← heqv.map_eq, map_measureReal_apply eqv.measurable MeasurableSet.of_discrete,
      hpre, ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton j),
      map_boolCountMod_uniformBoolCubeMeasure]
  rw [hmeas_eq]
  exact hn₀ (Fintype.card α) hcard j

/-- Restricted `Finset` form of `exists_card_uniformSubset_modEq_bounds`: for every modulus
`d ≥ 2`, there exists `n₀ : ℕ` such that for any finite type `α`, any `S : Finset α` with
`n₀ ≤ #S`, and any `k < d`, a uniformly random Boolean vector `x : α → Bool` has
`#{i ∈ S | x i = true} ≡ k (mod d)` with probability in `[1 / (d + 1), 1 / (d - 1)]`. -/
theorem exists_card_uniformSubset_finset_modEq_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] (S : Finset α), n₀ ≤ #S →
      ∀ k : ℕ, k < d →
        (1 : ℝ) / ((d : ℝ) + 1) ≤
            (uniformBoolCubeMeasure α).real {x | #{i ∈ S | x i = true} % d = k} ∧
          (uniformBoolCubeMeasure α).real {x | #{i ∈ S | x i = true} % d = k} ≤
            (1 : ℝ) / ((d : ℝ) - 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_card_uniformSubset_modEq_bounds hd
  refine ⟨n₀, fun {α} _ S hScard k hk ↦ ?_⟩
  classical
  let proj : (α → Bool) → (S → Bool) := fun x i ↦ x i.1
  have hmp : MeasurePreserving proj (uniformBoolCubeMeasure α) (uniformBoolCubeMeasure S) := by
    rw [uniformBoolCubeMeasure_def, uniformBoolCubeMeasure_def]
    have hprobS : IsProbabilityMeasure (@Measure.pi S _ (Finset.Subtype.fintype S) _
        (fun _ : S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
      infer_instance
    have hprobSc : IsProbabilityMeasure (Measure.pi fun _ : {i : α // i ∉ S} ↦
        Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
      infer_instance
    have hfst := measurePreserving_fst (μ := @Measure.pi S _ (Finset.Subtype.fintype S) _
      (fun _ : S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)))
      (ν := Measure.pi fun _ : {i : α // i ∉ S} ↦
        Measure.uniformOfFinset (Finset.univ : Finset Bool))
    have hsplit := measurePreserving_piEquivPiSubtypeProd
      (fun _ : α ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) (· ∈ S)
    have hsplit' : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α ↦ Bool)
        (· ∈ S)) (Measure.pi fun _ : α ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
        ((@Measure.pi S _ (Finset.Subtype.fintype S) _
          (fun _ : S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).prod
          (Measure.pi fun _ : {i : α // i ∉ S} ↦
            Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
      convert hsplit
    exact hfst.comp hsplit'
  have hpre : proj ⁻¹' {y : S → Bool | #{i | y i = true} % d = k} =
      {x : α → Bool | #{i ∈ S | x i = true} % d = k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, proj]
    have hcard_eq : #{i : S | x i.1 = true} = #{i ∈ S | x i = true} := by
      rw [Finset.card_filter, Finset.card_filter,
        Finset.sum_coe_sort S (fun i ↦ if x i = true then 1 else 0)]
    rw [hcard_eq]
  have hprob : (uniformBoolCubeMeasure α).real {x | #{i ∈ S | x i = true} % d = k} =
      (uniformBoolCubeMeasure S).real {y : S → Bool | #{i | y i = true} % d = k} := by
    rw [← hpre, ← hmp.measureReal_preimage (MeasurableSet.of_discrete.nullMeasurableSet)]
  rw [hprob]
  exact hn₀ (by simpa using hScard) k hk

end ModularSubsetCount

end Papers.arxiv_2207_12874
