module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2205_04440.ModelFreeInteractions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Blankets, Minimal Markov Boundaries, and Underconditioning Bias

This module formalizes Appendix A.1 and the eight-node Bayesian network diagram of
`infoPaper_for_arxiv.tex` (Abel Jansma, *"Higher-Order Interactions and Their Duals Reveal Synergy
and Logical Dependence beyond Shannon-Information"*, `arXiv:2205.04440v2`, *Entropy* 2023):

- **Conditional probabilities and expectation reformulation**: event probabilities
  `subsetEventProb` on restricted coordinate subsets, conditional probabilities `condSubsetProb`,
  conditional Boolean expectations `condBitExpect`, ratio identities (`condBitExpect_eq_sum`,
  `condBitExpect_eq_condProb_true`, `one_sub_condBitExpect_eq_condProb_false`,
  `condBitExpect_ratio_eq`, `condSubsetProb_insert_ratio_eq_condBitExpect`), and the expectation
  reformulation `mfi_pair_eq_condBitExpect` of pairwise model-free interactions.
- **Markov blankets, minimal Markov blankets, and symmetry**: Pearl Markov blankets
  `IsMarkovBlanket`, minimal Markov blankets (Markov boundaries) `IsMinimalMarkovBlanket`, mutual
  Markov-connectedness `AreMarkovConnected`, Pearl's intersection closure
  `isMarkovBlanket_inter`, existence and uniqueness of minimal Markov blankets
  `existsUnique_minimalMarkovBlanket`, complement-pair symmetry `isMarkovBlanket_compl_pair_iff`,
  and symmetry of minimal Markov blankets `minimalMarkovBlanket_symm`.
- **Mutual Markov-connectedness of interacting variables**: estimator conditioning reduction
  `condBitExpect_eq_of_isMarkovBlanket`, vanishing of model-free interactions when any interacting
  variable lies outside a Markov blanket (`mfi_eq_zero_of_not_mem_markovBlanket`), and pairwise
  Markov-connectedness of every interacting subset (`mfi_ne_zero_imp_pairwise_markovConnected`).
- **Underconditioning bias**: conditioned model-free interactions `condMfi`, conditional pointwise
  mutual information `condPointwiseMI`, the exponential conditional-probability identity
  `condSubsetProb_eq_exp_condPointwiseMI`, and the exact underconditioning bias theorem
  `underconditioning_bias`.
- **Eight-node Bayesian network and witnesses**: explicit strictly positive Bayesian network
  `mbWitnessPMF` on `Fin 8 → Bool` realizing the Appendix A.1 network, certifying minimal Markov
  blankets
  `{1, 2}` for node `0` and `{1, 4, 5, 6}` for node `3`, non-connectedness
  `¬ AreMarkovConnected mbWitnessPMF 0 3`, and vanishing interaction `mfi mbWitnessPMF {0, 3} = 0`,
  together with witnesses for non-strictly-positive asymmetry and singleton vs. subset Markov
  blankets.

## Main declarations

- `Papers.«arxiv-2205.04440».subsetEventProb`, `Papers.«arxiv-2205.04440».subsetEventProb_def`,
  `Papers.«arxiv-2205.04440».condSubsetProb`, `Papers.«arxiv-2205.04440».condSubsetProb_def`,
  `Papers.«arxiv-2205.04440».condBitExpect`, `Papers.«arxiv-2205.04440».condBitExpect_def`,
  `Papers.«arxiv-2205.04440».condBitExpect_eq_sum`,
  `Papers.«arxiv-2205.04440».condBitExpect_eq_condProb_true`,
  `Papers.«arxiv-2205.04440».one_sub_condBitExpect_eq_condProb_false`,
  `Papers.«arxiv-2205.04440».condBitExpect_ratio_eq`,
  `Papers.«arxiv-2205.04440».condSubsetProb_insert_ratio_eq_condBitExpect`,
  `Papers.«arxiv-2205.04440».mfi_pair_eq_condBitExpect`,
  `Papers.«arxiv-2205.04440».IsMarkovBlanket`, `Papers.«arxiv-2205.04440».isMarkovBlanket_def`,
  `Papers.«arxiv-2205.04440».IsMinimalMarkovBlanket`,
  `Papers.«arxiv-2205.04440».isMinimalMarkovBlanket_def`,
  `Papers.«arxiv-2205.04440».AreMarkovConnected`,
  `Papers.«arxiv-2205.04440».areMarkovConnected_def`,
  `Papers.«arxiv-2205.04440».isMarkovBlanket_inter`,
  `Papers.«arxiv-2205.04440».existsUnique_minimalMarkovBlanket`,
  `Papers.«arxiv-2205.04440».isMarkovBlanket_compl_pair_iff`,
  `Papers.«arxiv-2205.04440».minimalMarkovBlanket_symm`,
  `Papers.«arxiv-2205.04440».condBitExpect_eq_of_isMarkovBlanket`,
  `Papers.«arxiv-2205.04440».mfi_eq_zero_of_not_mem_markovBlanket`,
  `Papers.«arxiv-2205.04440».mfi_ne_zero_imp_pairwise_markovConnected`,
  `Papers.«arxiv-2205.04440».condMfi`, `Papers.«arxiv-2205.04440».condMfi_def`,
  `Papers.«arxiv-2205.04440».condPointwiseMI`, `Papers.«arxiv-2205.04440».condPointwiseMI_def`,
  `Papers.«arxiv-2205.04440».condSubsetProb_eq_exp_condPointwiseMI`,
  `Papers.«arxiv-2205.04440».condMfi_compl_eq_mfi`,
  `Papers.«arxiv-2205.04440».underconditioning_bias`, `Papers.«arxiv-2205.04440».bitProb`,
  `Papers.«arxiv-2205.04440».bitProb_def`, `Papers.«arxiv-2205.04440».mbWeight`,
  `Papers.«arxiv-2205.04440».mbWeight_def`, `Papers.«arxiv-2205.04440».mbWitnessPMF`,
  `Papers.«arxiv-2205.04440».mbWitnessPMF_apply_toReal`,
  `Papers.«arxiv-2205.04440».mbWitnessPMF_pos`,
  `Papers.«arxiv-2205.04440».isMinimalMarkovBlanket_mbWitnessPMF_zero`,
  `Papers.«arxiv-2205.04440».isMinimalMarkovBlanket_mbWitnessPMF_three`,
  `Papers.«arxiv-2205.04440».not_areMarkovConnected_mbWitnessPMF_zero_three`,
  `Papers.«arxiv-2205.04440».mfi_mbWitnessPMF_zero_three`,
  `Papers.«arxiv-2205.04440».nonpos_nonunique_minimalMarkovBlanket_witness`,
  `Papers.«arxiv-2205.04440».noisyXor_pairwiseBlanket_mfi_witness`.

## Source correspondence

In `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`, *Entropy* 2023):
- Appendix A.1 (expectation reformulation): `subsetEventProb`,
  `condSubsetProb`, `condBitExpect`, `condBitExpect_eq_sum`, `condBitExpect_eq_condProb_true`,
  `one_sub_condBitExpect_eq_condProb_false`, `condBitExpect_ratio_eq`,
  `condSubsetProb_insert_ratio_eq_condBitExpect`, `mfi_pair_eq_condBitExpect`.
- Appendix A.1 (Proposition 1): `IsMarkovBlanket`, `IsMinimalMarkovBlanket`,
  `AreMarkovConnected`, `isMarkovBlanket_inter`, `existsUnique_minimalMarkovBlanket`,
  `isMarkovBlanket_compl_pair_iff`, `minimalMarkovBlanket_symm`.
- Appendix A.1 (Theorem 2): `condBitExpect_eq_of_isMarkovBlanket`,
  `mfi_eq_zero_of_not_mem_markovBlanket`, `mfi_ne_zero_imp_pairwise_markovConnected`.
- Appendix A.1 (Proposition 2, underconditioning bias): `condMfi`, `condPointwiseMI`,
  `condSubsetProb_eq_exp_condPointwiseMI`, `condMfi_compl_eq_mfi`, `underconditioning_bias`.
- Appendix A.1 (eight-node DAG with edges `2 → 0 → 1 → 3 → 5 ← 6`, `2 → 4 → 3`, `4 → 6 → 7` in
  0-based `Fin 8` indexing corresponding to $X_1, \ldots, X_8$): `mbWitnessPMF`,
  `mbWitnessPMF_pos`, `isMinimalMarkovBlanket_mbWitnessPMF_zero`,
  `isMinimalMarkovBlanket_mbWitnessPMF_three`, `not_areMarkovConnected_mbWitnessPMF_zero_three`,
  `mfi_mbWitnessPMF_zero_three`.

## Formalization notes

1. **Strict positivity in Proposition 1 and Theorem 2 (`infoPaper_for_arxiv.tex`, Appendix A.1,
   `arXiv:2205.04440v2`)**: Both statements omit strict positivity ($p(x) > 0$ for all $x$).
   Without it, conditional probabilities can have zero denominators, Pearl's intersection property
   fails, minimal Markov blankets need not be unique or symmetric, and variables outside a minimal
   Markov blanket can have nonzero MFI. Positive theorems here include `∀ x, 0 < (p x).toReal`,
   and `nonpos_nonunique_minimalMarkovBlanket_witness` exhibits a degenerate distribution on
   `Fin 3 → Bool` where `{1}` and `{2}` are both minimal Markov blankets of `0`, `{2}` is the
   unique minimal Markov blanket of `1`, and `0` has no minimum Markov blanket.
2. **Subset vs. singleton conditional independence (`infoPaper_for_arxiv.tex`, Appendix A.1,
   `arXiv:2205.04440v2`)**: Appendix A.1 introduces $\mathrm{MB}_{X_i}$ via pairwise independence
   $X_i \indep X_k \mid \mathrm{MB}_{X_i}$ ($k \neq i$), while identifying it with d-separation
   and Pearl's Markov blanket and applying full subset independence in Proposition 1 and Theorem 2.
   Even under strict positivity, singleton independence alone does not imply Pearl's intersection
   property or Theorem 2: `noisyXor_pairwiseBlanket_mfi_witness` gives a strictly positive noisy
   XOR distribution on `Fin 3 → Bool` where every pair is unconditionally independent ($\emptyset$
   satisfies the singleton condition), yet `mfi p {0, 1, 2} = 4 * Real.log (1 / 3) ≠ 0`.
   `IsMarkovBlanket` formalizes Pearl's subset condition, with `IsMarkovBlanket.pairwise` derived.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset

namespace Papers.arxiv_2205_04440

/-! ### 1. Conditional Probabilities and Expectation Reformulation -/

section ConditionalExpectation

/-- Event probability `P(X_S = x_S)` obtained by summing `(p y).toReal` over all configurations
`y : ι → α` agreeing with `x` on the finite coordinate subset `S`. -/
def subsetEventProb {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (p : PMF (ι → α)) (S : Finset ι) (x : ι → α) : ℝ :=
  ∑ y : ι → α, if ∀ i ∈ S, y i = x i then (p y).toReal else 0

/-- Definitional unfolding of `subsetEventProb`. -/
theorem subsetEventProb_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (S : Finset ι) (x : ι → α) :
    subsetEventProb p S x =
      ∑ y : ι → α, if ∀ i ∈ S, y i = x i then (p y).toReal else 0 := rfl

/-- Subset event probabilities are nonnegative. -/
theorem subsetEventProb_nonneg {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (S : Finset ι) (x : ι → α) :
    0 ≤ subsetEventProb p S x := by
  rw [subsetEventProb_def]
  exact Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Subset event probabilities are strictly positive whenever `p` is strictly positive everywhere.
-/
theorem subsetEventProb_pos {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) (S : Finset ι) (x : ι → α) :
    0 < subsetEventProb p S x := by
  rw [subsetEventProb_def]
  refine (hp x).trans_le ?_
  simpa using Finset.single_le_sum (f := fun y : ι → α ↦
    if ∀ i ∈ S, y i = x i then (p y).toReal else 0)
    (fun y _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (Finset.mem_univ x)

/-- Subset event probability on the empty subset equals `1`. -/
@[simp, grind =]
theorem subsetEventProb_empty {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (x : ι → α) : subsetEventProb p ∅ x = 1 := by
  rw [subsetEventProb_def]; simp [p.sum_toReal_eq_one]

/-- Subset event probability on `Finset.univ` equals `(p x).toReal`. -/
@[simp, grind =]
theorem subsetEventProb_univ {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (x : ι → α) :
    subsetEventProb p Finset.univ x = (p x).toReal := by
  rw [subsetEventProb_def, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; exact ite_eq_right fun h ↦ hy (funext fun i ↦ h i (Finset.mem_univ i))
  · simp

/-- Antitonicity of `subsetEventProb` under coordinate subset inclusion. -/
theorem subsetEventProb_mono {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) {S T : Finset ι} (hST : S ⊆ T) (x : ι → α) :
    subsetEventProb p T x ≤ subsetEventProb p S x := by
  rw [subsetEventProb_def, subsetEventProb_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hT : ∀ i ∈ T, y i = x i
  · rw [ite_eq_left hT, ite_eq_left fun i hi ↦ hT i (hST hi)]
  · rw [ite_eq_right hT]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Congruence of `subsetEventProb p S` for configurations agreeing on `S`. -/
theorem subsetEventProb_congr {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) {S : Finset ι} {x y : ι → α}
    (hxy : ∀ i ∈ S, x i = y i) : subsetEventProb p S x = subsetEventProb p S y := by
  rw [subsetEventProb_def, subsetEventProb_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have heq : (∀ i ∈ S, z i = x i) ↔ (∀ i ∈ S, z i = y i) :=
    forall₂_congr fun i hi ↦ by rw [hxy i hi]
  by_cases hx : ∀ i ∈ S, z i = x i
  · rw [ite_eq_left hx, ite_eq_left (heq.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt heq.mpr hx)]

/-- Updating a coordinate outside `S` leaves `subsetEventProb p S` unchanged. -/
@[simp]
theorem subsetEventProb_update_of_notMem {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (p : PMF (ι → α)) {S : Finset ι} {i : ι} (hi : i ∉ S)
    (x : ι → α) (a : α) :
    subsetEventProb p S (Function.update x i a) = subsetEventProb p S x :=
  subsetEventProb_congr p fun m hm ↦ Function.update_of_ne (fun (h : m = i) ↦ hi (h ▸ hm)) a x

/-- Marginalization over a fresh coordinate `i ∉ S`: summing `subsetEventProb p (insert i S)` over
all values `a : α` at `i` recovers `subsetEventProb p S`. -/
theorem sum_subsetEventProb_insert {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → α) :
    ∑ a : α, subsetEventProb p (insert i S) (Function.update x i a) = subsetEventProb p S x := by
  simp_rw [subsetEventProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyS : ∀ m ∈ S, y m = x m
  · rw [ite_eq_left hyS, Finset.sum_eq_single (y i)]
    · refine ite_eq_left fun m hm ↦ ?_
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · simp
      · rw [Function.update_of_ne (fun (h : m = i) ↦ hi (h ▸ hmS)), hyS m hmS]
    · intro a _ hay
      exact ite_eq_right fun h ↦ hay (by
        have := h i (Finset.mem_insert_self i S); simpa using this.symm)
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · rw [ite_eq_right hyS]
    refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hyS fun m hmS ↦ ?_
    have hm := h m (Finset.mem_insert_of_mem hmS)
    rwa [Function.update_of_ne (fun (heq : m = i) ↦ hi (heq ▸ hmS))] at hm

/-- Binary specialization of `sum_subsetEventProb_insert`. -/
theorem subsetEventProb_insert_bool {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → Bool) :
    subsetEventProb p (insert i S) (Function.update x i true) +
        subsetEventProb p (insert i S) (Function.update x i false) =
      subsetEventProb p S x := by
  simpa [Fintype.sum_bool, add_comm] using sum_subsetEventProb_insert p hi x

/-- Event probability on `Finset.univ.erase i` equals the sum of
`(p (Function.update x i a)).toReal` over all `a : α`. -/
theorem subsetEventProb_erase_univ {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) (x : ι → α) :
    subsetEventProb p (Finset.univ.erase i) x = ∑ a : α, (p (Function.update x i a)).toReal := by
  rw [← sum_subsetEventProb_insert p (Finset.notMem_erase i Finset.univ) x,
    Finset.insert_erase (Finset.mem_univ i)]
  exact Finset.sum_congr rfl fun a _ ↦ subsetEventProb_univ p (Function.update x i a)

/-- Binary specialization of `subsetEventProb_erase_univ`. -/
theorem subsetEventProb_erase_univ_bool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (i : ι) (x : ι → Bool) :
    subsetEventProb p (Finset.univ.erase i) x =
      (p (Function.update x i true)).toReal + (p (Function.update x i false)).toReal := by
  simpa [Fintype.sum_bool, add_comm] using subsetEventProb_erase_univ p i x

/-- Conditional probability `P(X_S = x_S | X_C = x_C) = P(X_{S ∪ C} = x_{S ∪ C}) / P(X_C = x_C)`
for finite coordinate subsets `S` and `C`. -/
def condSubsetProb {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (p : PMF (ι → α)) (S C : Finset ι) (x : ι → α) : ℝ :=
  subsetEventProb p (S ∪ C) x / subsetEventProb p C x

/-- Definitional unfolding of `condSubsetProb`. -/
theorem condSubsetProb_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (S C : Finset ι) (x : ι → α) :
    condSubsetProb p S C x = subsetEventProb p (S ∪ C) x / subsetEventProb p C x := rfl

/-- Conditional subset probabilities are nonnegative. -/
theorem condSubsetProb_nonneg {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (S C : Finset ι) (x : ι → α) :
    0 ≤ condSubsetProb p S C x :=
  div_nonneg (subsetEventProb_nonneg p (S ∪ C) x) (subsetEventProb_nonneg p C x)

/-- Conditional subset probabilities are strictly positive whenever `p` is strictly positive. -/
theorem condSubsetProb_pos {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) (S C : Finset ι) (x : ι → α) :
    0 < condSubsetProb p S C x :=
  div_pos (subsetEventProb_pos hp (S ∪ C) x) (subsetEventProb_pos hp C x)

/-- Conditioning on `C` with empty target subset yields `1` whenever `0 < subsetEventProb p C x`.
-/
@[simp]
theorem condSubsetProb_empty {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) {C : Finset ι} {x : ι → α}
    (hC : 0 < subsetEventProb p C x) : condSubsetProb p ∅ C x = 1 := by
  rw [condSubsetProb_def, Finset.empty_union, div_self hC.ne']

/-- Congruence of `condSubsetProb p S C` for configurations agreeing on `S ∪ C`. -/
theorem condSubsetProb_congr {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) {S C : Finset ι} {x y : ι → α}
    (hxy : ∀ i ∈ S ∪ C, x i = y i) : condSubsetProb p S C x = condSubsetProb p S C y := by
  rw [condSubsetProb_def, condSubsetProb_def, subsetEventProb_congr p hxy,
    subsetEventProb_congr p fun i hi ↦ hxy i (Finset.mem_union_right S hi)]

/-- Updating a coordinate outside `S ∪ C` leaves `condSubsetProb p S C` unchanged. -/
@[simp]
theorem condSubsetProb_update_of_notMem {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (p : PMF (ι → α)) {S C : Finset ι} {i : ι}
    (hiS : i ∉ S) (hiC : i ∉ C) (x : ι → α) (a : α) :
    condSubsetProb p S C (Function.update x i a) = condSubsetProb p S C x := by
  rw [condSubsetProb_def, condSubsetProb_def,
    subsetEventProb_update_of_notMem p (Finset.notMem_union.mpr ⟨hiS, hiC⟩),
    subsetEventProb_update_of_notMem p hiC]

/-- Chain rule for conditional subset probabilities:
`P(X_{S ∪ T} | X_C) = P(X_S | X_{T ∪ C}) * P(X_T | X_C)`. -/
theorem condSubsetProb_chain {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (S T C : Finset ι) (x : ι → α)
    (hTC : 0 < subsetEventProb p (T ∪ C) x) :
    condSubsetProb p (S ∪ T) C x = condSubsetProb p S (T ∪ C) x * condSubsetProb p T C x := by
  rw [condSubsetProb_def, condSubsetProb_def, condSubsetProb_def, Finset.union_assoc,
    div_mul_div_cancel₀ hTC.ne']

/-- Conditional singleton probabilities sum to `1` over all values of the conditioned variable. -/
theorem sum_condSubsetProb_singleton {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) {C : Finset ι} {i : ι} (hi : i ∉ C) (x : ι → α)
    (hC : 0 < subsetEventProb p C x) :
    ∑ a : α, condSubsetProb p {i} C (Function.update x i a) = 1 := by
  simp_rw [condSubsetProb_def, Finset.singleton_union, subsetEventProb_update_of_notMem p hi]
  rw [← Finset.sum_div, sum_subsetEventProb_insert p hi x, div_self hC.ne']

/-- Conditional probability of a singleton `{i}` given all remaining variables `Finset.univ.erase i`
on Boolean configurations. -/
theorem condSubsetProb_singleton_erase_univ_bool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (i : ι) (x : ι → Bool) :
    condSubsetProb p {i} (Finset.univ.erase i) x =
      (p x).toReal /
        ((p (Function.update x i true)).toReal + (p (Function.update x i false)).toReal) := by
  rw [condSubsetProb_def, Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i),
    subsetEventProb_univ, subsetEventProb_erase_univ_bool]

/-- Conditional expectation `E[X_i | X_C = x_C]` of a binary random variable `X_i : (ι → Bool) → ℝ`
taking `1` on `true` and `0` on `false`. -/
def condBitExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (i : ι) (C : Finset ι) (x : ι → Bool) : ℝ :=
  condSubsetProb p {i} C (Function.update x i true)

/-- Definitional unfolding of `condBitExpect`. -/
theorem condBitExpect_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (i : ι) (C : Finset ι) (x : ι → Bool) :
    condBitExpect p i C x = condSubsetProb p {i} C (Function.update x i true) := rfl

/-- Expectation sum characterization of `condBitExpect`. -/
theorem condBitExpect_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (i : ι) (C : Finset ι) (x : ι → Bool) :
    condBitExpect p i C x =
      ∑ b : Bool, (if b then (1 : ℝ) else 0) * condSubsetProb p {i} C (Function.update x i b) := by
  rw [Fintype.sum_bool]; simp [condBitExpect_def]

/-- Conditional expectation equals the conditional probability of `X_i = true`. -/
@[simp, grind =]
theorem condBitExpect_eq_condProb_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (i : ι) (C : Finset ι) (x : ι → Bool) :
    condBitExpect p i C x = condSubsetProb p {i} C (Function.update x i true) := rfl

/-- Complement conditional expectation identity:
`1 - E[X_i | X_C = x_C] = P(X_i = false | X_C = x_C)` when `i ∉ C` and `p` is strictly positive.
-/
theorem one_sub_condBitExpect_eq_condProb_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ y, 0 < (p y).toReal) {C : Finset ι} {i : ι} (hi : i ∉ C)
    (x : ι → Bool) :
    1 - condBitExpect p i C x = condSubsetProb p {i} C (Function.update x i false) := by
  have hsum := sum_condSubsetProb_singleton p hi x (subsetEventProb_pos hp C x)
  rw [Fintype.sum_bool, add_comm, ← condBitExpect_def] at hsum; linarith

/-- Strict positivity of `condBitExpect p i C x` under strict positivity of `p`. -/
theorem condBitExpect_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (hp : ∀ y, 0 < (p y).toReal) (i : ι) (C : Finset ι) (x : ι → Bool) :
    0 < condBitExpect p i C x :=
  condSubsetProb_pos hp {i} C (Function.update x i true)

/-- Strict positivity of `1 - condBitExpect p i C x` for `i ∉ C` under strict positivity of `p`. -/
theorem one_sub_condBitExpect_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (hp : ∀ y, 0 < (p y).toReal) {C : Finset ι} {i : ι} (hi : i ∉ C) (x : ι → Bool) :
    0 < 1 - condBitExpect p i C x := by
  rw [one_sub_condBitExpect_eq_condProb_false p hp hi x]
  exact condSubsetProb_pos hp {i} C (Function.update x i false)

/-- Conditional probability odds ratio expressed via conditional expectation:
`P(X_i = 1 | C) / P(X_i = 0 | C) = E[X_i | C] / (1 - E[X_i | C])`. -/
theorem condBitExpect_ratio_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (hp : ∀ y, 0 < (p y).toReal) {C : Finset ι} {i : ι} (hi : i ∉ C) (x : ι → Bool) :
    condSubsetProb p {i} C (Function.update x i true) /
        condSubsetProb p {i} C (Function.update x i false) =
      condBitExpect p i C x / (1 - condBitExpect p i C x) := by
  rw [one_sub_condBitExpect_eq_condProb_false p hp hi x, condBitExpect_def]

/-- Joint-to-conditional probability ratio reformulation:
`P(X_i = 1, X_S | X_C) / P(X_i = 0, X_S | X_C) = E[X_i | X_{S ∪ C}] / (1 - E[X_i | X_{S ∪ C}])`
for `i ∉ S` and `i ∉ C`. -/
theorem condSubsetProb_insert_ratio_eq_condBitExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ y, 0 < (p y).toReal) {S C : Finset ι} {i : ι}
    (hiS : i ∉ S) (hiC : i ∉ C) (x : ι → Bool) :
    condSubsetProb p (insert i S) C (Function.update x i true) /
        condSubsetProb p (insert i S) C (Function.update x i false) =
      condBitExpect p i (S ∪ C) x / (1 - condBitExpect p i (S ∪ C) x) := by
  have hiSC : i ∉ S ∪ C := Finset.notMem_union.mpr ⟨hiS, hiC⟩
  rw [← condBitExpect_ratio_eq p hp hiSC x]
  have hCpos : 0 < subsetEventProb p C x := subsetEventProb_pos hp C x
  have hSCpos : 0 < subsetEventProb p (S ∪ C) x := subsetEventProb_pos hp (S ∪ C) x
  have hunion : insert i S ∪ C = {i} ∪ (S ∪ C) := by
    ext m; simp [Finset.mem_insert, Finset.mem_union]
  simp_rw [condSubsetProb_def, subsetEventProb_update_of_notMem p hiC,
    subsetEventProb_update_of_notMem p hiSC, hunion]
  field_simp [hCpos.ne', hSCpos.ne']

private lemma condSubsetProb_erase_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ y, 0 < (p y).toReal) (i : ι) (x : ι → Bool) :
    condSubsetProb p {i} (Finset.univ.erase i) (Function.update x i true) /
        condSubsetProb p {i} (Finset.univ.erase i) (Function.update x i false) =
      (p (Function.update x i true)).toReal / (p (Function.update x i false)).toReal := by
  have hiC : i ∉ Finset.univ.erase i := Finset.notMem_erase i Finset.univ
  have hins : ({i} : Finset ι) ∪ Finset.univ.erase i = Finset.univ := by
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i)]
  have hpos : 0 < subsetEventProb p (Finset.univ.erase i) x :=
    subsetEventProb_pos hp (Finset.univ.erase i) x
  simp_rw [condSubsetProb_def, hins, subsetEventProb_univ,
    subsetEventProb_update_of_notMem p hiC]
  exact div_div_div_cancel_right₀ hpos.ne' _ _

/-- **Expectation reformulation of the 2-point model-free interaction**: for distinct `i, j` and a
strictly positive distribution `p : PMF (ι → Bool)`, `mfi p {i, j}` equals the log-odds ratio of the
conditional expectations `E[X_i | X_j = 1, X_rest = 0]` and `E[X_i | X_j = 0, X_rest = 0]`. -/
theorem mfi_pair_eq_condBitExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ x, 0 < (p x).toReal) {i j : ι} (hij : i ≠ j) :
    let C : Finset ι := Finset.univ.erase i
    let x₁ : ι → Bool := Function.update (fun _ ↦ false) j true
    let x₀ : ι → Bool := fun _ ↦ false
    mfi p {i, j} =
      Real.log
        ((condBitExpect p i C x₁ / condBitExpect p i C x₀) *
          ((1 - condBitExpect p i C x₀) / (1 - condBitExpect p i C x₁))) := by
  intro C x₁ x₀
  have hiC : i ∉ C := Finset.notMem_erase i Finset.univ
  have hratio :
      (condBitExpect p i C x₁ / condBitExpect p i C x₀) *
          ((1 - condBitExpect p i C x₀) / (1 - condBitExpect p i C x₁)) =
        (condBitExpect p i C x₁ / (1 - condBitExpect p i C x₁)) /
          (condBitExpect p i C x₀ / (1 - condBitExpect p i C x₀)) := by
    field_simp [(condBitExpect_pos p hp i C x₁).ne', (condBitExpect_pos p hp i C x₀).ne',
      (one_sub_condBitExpect_pos p hp hiC x₁).ne', (one_sub_condBitExpect_pos p hp hiC x₀).ne']
  rw [hratio, ← condBitExpect_ratio_eq p hp hiC x₁, ← condBitExpect_ratio_eq p hp hiC x₀,
    condSubsetProb_erase_ratio p hp i x₁, condSubsetProb_erase_ratio p hp i x₀]
  have hx11 : Function.update x₁ i true = fun m ↦ decide (m = i ∨ m = j) := by
    ext m; rcases eq_or_ne m i with rfl | hmi <;> rcases eq_or_ne m j with rfl | hmj <;>
      first | exact absurd rfl hij | simp [x₁, *]
  have hx01 : Function.update x₁ i false = fun m ↦ decide (m = j) := by
    ext m; rcases eq_or_ne m i with rfl | hmi <;> rcases eq_or_ne m j with rfl | hmj <;>
      first | exact absurd rfl hij | simp [x₁, *]
  have hx10 : Function.update x₀ i true = fun m ↦ decide (m = i) := by
    ext m; rcases eq_or_ne m i with rfl | hmi <;> simp [x₀, *]
  have hx00 : Function.update x₀ i false = fun _ ↦ false := by ext m; simp [x₀]
  rw [hx11, hx01, hx10, hx00, mfi_pair p hij (hp _) (hp _) (hp _) (hp _)]
  congr 1; field_simp [(hp _).ne']

end ConditionalExpectation

/-! ### 2. Markov Blankets, Minimal Markov Blankets, and Symmetry -/

section MarkovBlankets

/-- A subset `B : Finset ι` is a (Pearl) **Markov blanket** of variable `i : ι` under `p` if
`i ∉ B` and `X_i` is conditionally independent of every disjoint subset `S` of remaining variables
given `X_B`: `P(X_{insert i S} | X_B) = P(X_i | X_B) * P(X_S | X_B)`. -/
def IsMarkovBlanket {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (p : PMF (ι → α)) (i : ι) (B : Finset ι) : Prop :=
  i ∉ B ∧ ∀ S : Finset ι, i ∉ S → Disjoint S B → ∀ x : ι → α,
    condSubsetProb p (insert i S) B x = condSubsetProb p {i} B x * condSubsetProb p S B x

/-- Definitional unfolding of `IsMarkovBlanket`. -/
theorem isMarkovBlanket_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) (B : Finset ι) :
    IsMarkovBlanket p i B =
      (i ∉ B ∧ ∀ S : Finset ι, i ∉ S → Disjoint S B → ∀ x : ι → α,
        condSubsetProb p (insert i S) B x = condSubsetProb p {i} B x * condSubsetProb p S B x) :=
  rfl

/-- Characterization of `IsMarkovBlanket`. -/
@[simp, grind =]
theorem isMarkovBlanket_iff {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) (B : Finset ι) :
    IsMarkovBlanket p i B ↔
      i ∉ B ∧ ∀ S : Finset ι, i ∉ S → Disjoint S B → ∀ x : ι → α,
        condSubsetProb p (insert i S) B x = condSubsetProb p {i} B x * condSubsetProb p S B x :=
  Iff.rfl

/-- Any Markov blanket of `i` excludes `i`. -/
theorem IsMarkovBlanket.notMem {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} {i : ι} {B : Finset ι} (hB : IsMarkovBlanket p i B) :
    i ∉ B := hB.1

/-- Singleton specialization of `IsMarkovBlanket`: for every `k ≠ i` with `k ∉ B`, `X_i` and `X_k`
are conditionally independent given `X_B`. -/
theorem IsMarkovBlanket.pairwise {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} {i : ι} {B : Finset ι} (hB : IsMarkovBlanket p i B)
    {k : ι} (hki : k ≠ i) (hkB : k ∉ B) (x : ι → α) :
    condSubsetProb p {i, k} B x = condSubsetProb p {i} B x * condSubsetProb p {k} B x :=
  hB.2 {k} (Finset.notMem_singleton.mpr hki.symm) (Finset.disjoint_singleton_left.mpr hkB) x

private lemma condSubsetProb_insert_empty {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) (Y : Finset ι) (x : ι → α) :
    condSubsetProb p (insert i (∅ : Finset ι)) Y x =
      condSubsetProb p {i} Y x * condSubsetProb p ∅ Y x := by
  have hins : insert i (∅ : Finset ι) = {i} := rfl
  rw [hins]
  by_cases h0 : subsetEventProb p Y x = 0
  · have hnum0 : subsetEventProb p ({i} ∪ Y) x = 0 :=
      le_antisymm ((subsetEventProb_mono p Finset.subset_union_right x).trans_eq h0)
        (subsetEventProb_nonneg p _ x)
    rw [condSubsetProb_def, hnum0, zero_div, zero_mul]
  · rw [condSubsetProb_empty p (lt_of_le_of_ne (subsetEventProb_nonneg p Y x) (Ne.symm h0)),
      mul_one]

/-- The full complement `Finset.univ.erase i` is always a Markov blanket of `i`. -/
theorem isMarkovBlanket_erase_univ {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) :
    IsMarkovBlanket p i (Finset.univ.erase i) := by
  refine ⟨Finset.notMem_erase i Finset.univ, fun S hiS hdisj x ↦ ?_⟩
  have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦
    Finset.disjoint_left.mp hdisj hm (Finset.mem_erase.mpr ⟨fun (h : m = i) ↦ hiS (h ▸ hm),
      Finset.mem_univ m⟩)
  subst hS; exact condSubsetProb_insert_empty p i (Finset.univ.erase i) x

private lemma sum_insert_sum_erase_univ {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (f : (ι → α) → ℝ) {i : ι} {T : Finset ι} (hiT : i ∉ T) (x : ι → α) :
    (∑ y : ι → α, if ∀ m ∈ insert i T, y m = x m then
      ∑ z : ι → α, if ∀ m ∈ Finset.univ.erase i, z m = y m then f z else 0 else 0) =
    ∑ z : ι → α, if ∀ m ∈ T, z m = x m then f z else 0 := by
  have hrewrite :
      (∑ y : ι → α, if ∀ m ∈ insert i T, y m = x m then
        ∑ z : ι → α, if ∀ m ∈ Finset.univ.erase i, z m = y m then f z else 0 else 0) =
      ∑ y : ι → α, ∑ z : ι → α,
        if (∀ m ∈ insert i T, y m = x m) ∧ (∀ m ∈ Finset.univ.erase i, z m = y m)
        then f z else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∀ m ∈ insert i T, y m = x m
    · rw [ite_eq_left hy]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : ∀ m ∈ Finset.univ.erase i, z m = y m
      · rw [ite_eq_left hz, ite_eq_left ⟨hy, hz⟩]
      · rw [ite_eq_right hz, ite_eq_right fun h ↦ hz h.2]
    · rw [ite_eq_right hy]
      exact (Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hy h.1).symm
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let y₀ : ι → α := Function.update z i (x i)
  by_cases hzT : ∀ m ∈ T, z m = x m
  · rw [ite_eq_left hzT, Finset.sum_eq_single y₀]
    · refine ite_eq_left ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · rcases Finset.mem_insert.mp hm with rfl | hmT
        · simp [y₀]
        · dsimp only [y₀]; rw [Function.update_of_ne (fun (h : m = i) ↦ hiT (h ▸ hmT)), hzT m hmT]
      · dsimp only [y₀]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    · intro y _ hyy₀; refine ite_eq_right fun ⟨h1, h2⟩ ↦ hyy₀ (funext fun m ↦ ?_)
      rcases eq_or_ne m i with hmi | hmi
      · simp [y₀, hmi, h1 i (Finset.mem_insert_self i T)]
      · dsimp only [y₀]; rw [Function.update_of_ne hmi]
        exact (h2 m (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩)).symm
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · rw [ite_eq_right hzT]
    exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hzT fun m hmT ↦
      (h2 m (Finset.mem_erase.mpr ⟨fun h ↦ hiT (h.symm ▸ hmT), Finset.mem_univ m⟩)).trans
        (h1 m (Finset.mem_insert_of_mem hmT))

private lemma subsetEventProb_insert_eq_mul_of_cond_const {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype α] [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal)
    {i : ι} {T : Finset ι} (hiT : i ∉ T) (x : ι → α) (c : ℝ)
    (hc : ∀ y : ι → α, (∀ m ∈ insert i T, y m = x m) →
      condSubsetProb p {i} (Finset.univ.erase i) y = c) :
    subsetEventProb p (insert i T) x = c * subsetEventProb p T x := by
  rw [subsetEventProb_def]
  have hterm :
      (∑ y : ι → α, if ∀ m ∈ insert i T, y m = x m then (p y).toReal else 0) =
        c * ∑ y : ι → α, if ∀ m ∈ insert i T, y m = x m then
          subsetEventProb p (Finset.univ.erase i) y else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∀ m ∈ insert i T, y m = x m
    · rw [ite_eq_left hy, ite_eq_left hy]
      have hcond := hc y hy
      rw [condSubsetProb_def, Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i),
        subsetEventProb_univ] at hcond
      have hUpos : 0 < subsetEventProb p (Finset.univ.erase i) y :=
        subsetEventProb_pos hp (Finset.univ.erase i) y
      field_simp [hUpos.ne'] at hcond; linarith
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
  rw [hterm]; simp_rw [subsetEventProb_def]
  rw [sum_insert_sum_erase_univ (fun z ↦ (p z).toReal) hiT x]

/-- Under strict positivity of `p`, `B` is a Markov blanket of `i` iff `i ∉ B` and the full
conditional probability `P(X_i | X_{-i})` depends only on coordinates in `insert i B`. -/
theorem isMarkovBlanket_iff_dependsOn {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) (i : ι) (B : Finset ι) :
    IsMarkovBlanket p i B ↔
      i ∉ B ∧ ∀ x y : ι → α, (∀ m ∈ insert i B, x m = y m) →
        condSubsetProb p {i} (Finset.univ.erase i) x =
          condSubsetProb p {i} (Finset.univ.erase i) y := by
  refine ⟨fun ⟨hiB, hMB⟩ ↦ ?_, fun ⟨hiB, hdep⟩ ↦ ⟨hiB, fun S hiS hdisj x ↦ ?_⟩⟩
  · refine ⟨hiB, fun x y hxy ↦ ?_⟩
    have hfull : ∀ z : ι → α,
        condSubsetProb p {i} (Finset.univ.erase i) z = condSubsetProb p {i} B z := by
      intro z
      let S : Finset ι := Finset.univ.erase i \ B
      have hiS : i ∉ S := fun h ↦ Finset.notMem_erase i Finset.univ (Finset.mem_sdiff.mp h).1
      have hSB : S ∪ B = Finset.univ.erase i := by
        ext m; simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ]
        by_cases hmB : m ∈ B
        · exact ⟨fun _ ↦ ⟨fun h ↦ hiB (h.symm ▸ hmB), trivial⟩, fun _ ↦ Or.inr hmB⟩
        · simp [hmB]
      have hiSB : insert i S ∪ B = Finset.univ := by
        rw [Finset.insert_union, hSB, Finset.insert_erase (Finset.mem_univ i)]
      have hspec := hMB S hiS Finset.sdiff_disjoint z
      rw [condSubsetProb_def, condSubsetProb_def, condSubsetProb_def, hiSB, hSB,
        subsetEventProb_univ] at hspec
      rw [condSubsetProb_def, Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i),
        subsetEventProb_univ, condSubsetProb_def]
      field_simp [(subsetEventProb_pos hp B z).ne',
        (subsetEventProb_pos hp (Finset.univ.erase i) z).ne'] at hspec ⊢
      linarith
    rw [hfull x, hfull y]
    exact condSubsetProb_congr p fun m hm ↦ by rw [Finset.singleton_union] at hm; exact hxy m hm
  · have hiSB : i ∉ S ∪ B := Finset.notMem_union.mpr ⟨hiS, hiB⟩
    have hB := subsetEventProb_insert_eq_mul_of_cond_const hp hiB x _ fun y hy ↦ hdep y x hy
    have hSB := subsetEventProb_insert_eq_mul_of_cond_const hp hiSB x _ fun y hy ↦
      hdep y x fun m hm ↦ hy m (Finset.insert_subset_insert i Finset.subset_union_right hm)
    rw [condSubsetProb_def, condSubsetProb_def, condSubsetProb_def, Finset.insert_union, hSB,
      Finset.singleton_union, hB]
    field_simp [(subsetEventProb_pos hp B x).ne']

/-- Under strict positivity of `p`, `B` is a Markov blanket of `i` iff `i ∉ B` and
`P(X_i | X_{-i}) = P(X_i | X_B)` everywhere. -/
theorem isMarkovBlanket_iff_condSubsetProb_erase {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal)
    (i : ι) (B : Finset ι) :
    IsMarkovBlanket p i B ↔
      i ∉ B ∧ ∀ x : ι → α,
        condSubsetProb p {i} (Finset.univ.erase i) x = condSubsetProb p {i} B x := by
  rw [isMarkovBlanket_iff_dependsOn hp i B]
  refine and_congr_right fun hiB ↦ ⟨fun hdep x ↦ ?_, fun heq x y hxy ↦ ?_⟩
  · have hB := subsetEventProb_insert_eq_mul_of_cond_const hp hiB x _ fun y hy ↦ hdep y x hy
    have heq : condSubsetProb p {i} B x =
        subsetEventProb p (insert i B) x / subsetEventProb p B x := by
      rw [condSubsetProb_def, Finset.singleton_union]
    rw [heq, hB, mul_div_cancel_right₀ _ (subsetEventProb_pos hp B x).ne']
  · rw [heq x, heq y]
    exact condSubsetProb_congr p fun m hm ↦ by rw [Finset.singleton_union] at hm; exact hxy m hm

/-- Enlarging a Markov blanket while excluding `i` preserves `IsMarkovBlanket`. -/
theorem isMarkovBlanket_mono {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) {i : ι} {B C : Finset ι}
    (hB : IsMarkovBlanket p i B) (hBC : B ⊆ C) (hiC : i ∉ C) : IsMarkovBlanket p i C := by
  rw [isMarkovBlanket_iff_dependsOn hp i C]
  exact ⟨hiC, fun x y hxy ↦
    ((isMarkovBlanket_iff_dependsOn hp i B).mp hB).2 x y
      fun m hm ↦ hxy m (Finset.insert_subset_insert i hBC hm)⟩

/-- **Pearl's intersection property**: for a strictly positive joint distribution `p`, if `B₁` and
`B₂` are both Markov blankets of `i`, then `B₁ ∩ B₂` is also a Markov blanket of `i`. -/
theorem isMarkovBlanket_inter {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) {i : ι}
    {B₁ B₂ : Finset ι} (hB₁ : IsMarkovBlanket p i B₁) (hB₂ : IsMarkovBlanket p i B₂) :
    IsMarkovBlanket p i (B₁ ∩ B₂) := by
  obtain ⟨hi₁, hdep₁⟩ := (isMarkovBlanket_iff_dependsOn hp i B₁).mp hB₁
  obtain ⟨_, hdep₂⟩ := (isMarkovBlanket_iff_dependsOn hp i B₂).mp hB₂
  rw [isMarkovBlanket_iff_dependsOn hp i (B₁ ∩ B₂)]
  refine ⟨fun h ↦ hi₁ (Finset.mem_inter.mp h).1, fun x y hxy ↦ ?_⟩
  let z : ι → α := fun m ↦ if m ∈ insert i B₁ then x m else y m
  have hxz : ∀ m ∈ insert i B₁, x m = z m := fun m hm ↦ (ite_eq_left hm).symm
  have hyz : ∀ m ∈ insert i B₂, z m = y m := by
    intro m hm₂; dsimp only [z]
    by_cases hm₁ : m ∈ insert i B₁
    · rw [ite_eq_left hm₁]; apply hxy
      rcases Finset.mem_insert.mp hm₁ with hmi | hmB₁
      · rw [hmi]; exact Finset.mem_insert_self i (B₁ ∩ B₂)
      · rcases Finset.mem_insert.mp hm₂ with hmi | hmB₂
        · rw [hmi]; exact Finset.mem_insert_self i (B₁ ∩ B₂)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hmB₁, hmB₂⟩)
    · exact ite_eq_right hm₁
  exact (hdep₁ x z hxz).trans (hdep₂ z y hyz)

/-- A subset `M : Finset ι` is a **minimal Markov blanket** (Markov boundary) of `i : ι` under `p`
if `M` is a Markov blanket of `i` and `M ⊆ B` for every Markov blanket `B` of `i`. -/
def IsMinimalMarkovBlanket {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (p : PMF (ι → α)) (i : ι) (M : Finset ι) : Prop :=
  IsMarkovBlanket p i M ∧ ∀ B : Finset ι, IsMarkovBlanket p i B → M ⊆ B

/-- Definitional unfolding of `IsMinimalMarkovBlanket`. -/
theorem isMinimalMarkovBlanket_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) (M : Finset ι) :
    IsMinimalMarkovBlanket p i M =
      (IsMarkovBlanket p i M ∧ ∀ B : Finset ι, IsMarkovBlanket p i B → M ⊆ B) := rfl

/-- Characterization of `IsMinimalMarkovBlanket`. -/
@[simp, grind =]
theorem isMinimalMarkovBlanket_iff {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) (M : Finset ι) :
    IsMinimalMarkovBlanket p i M ↔
      IsMarkovBlanket p i M ∧ ∀ B : Finset ι, IsMarkovBlanket p i B → M ⊆ B := Iff.rfl

/-- Uniqueness of minimal Markov blankets. -/
theorem IsMinimalMarkovBlanket.unique {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} {i : ι} {M₁ M₂ : Finset ι}
    (h₁ : IsMinimalMarkovBlanket p i M₁) (h₂ : IsMinimalMarkovBlanket p i M₂) : M₁ = M₂ :=
  Finset.Subset.antisymm (h₁.2 M₂ h₂.1) (h₂.2 M₁ h₁.1)

/-- **Existence and uniqueness of the minimal Markov blanket** (Pearl boundary): for every
strictly positive joint distribution `p : PMF (ι → α)` and variable `i : ι`, there exists a unique
minimal Markov blanket of `i`. -/
theorem existsUnique_minimalMarkovBlanket {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (hp : ∀ y, 0 < (p y).toReal) (i : ι) :
    ∃! M : Finset ι, IsMinimalMarkovBlanket p i M := by
  classical
  let blankets : Finset (Finset ι) := Finset.univ.filter fun B ↦ IsMarkovBlanket p i B
  have hne : blankets.Nonempty :=
    ⟨Finset.univ.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMarkovBlanket_erase_univ p i⟩⟩
  let M : Finset ι := blankets.inf' hne id
  have hMB : IsMarkovBlanket p i M :=
    Finset.inf'_induction hne id (fun _ h₁ _ h₂ ↦ isMarkovBlanket_inter hp h₁ h₂)
      fun _ hB ↦ (Finset.mem_filter.mp hB).2
  have hmin : ∀ B : Finset ι, IsMarkovBlanket p i B → M ⊆ B := fun B hB ↦
    Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)
  exact ⟨M, ⟨hMB, hmin⟩, fun _ hM' ↦ hM'.unique ⟨hMB, hmin⟩⟩

/-- Two variables `i` and `j` are **Markov-connected** under `p` if each lies in the minimal
Markov blanket of the other. -/
def AreMarkovConnected {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (p : PMF (ι → α)) (i j : ι) : Prop :=
  ∃ M_i M_j, IsMinimalMarkovBlanket p i M_i ∧ IsMinimalMarkovBlanket p j M_j ∧ j ∈ M_i ∧ i ∈ M_j

/-- Definitional unfolding of `AreMarkovConnected`. -/
theorem areMarkovConnected_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i j : ι) :
    AreMarkovConnected p i j =
      (∃ M_i M_j, IsMinimalMarkovBlanket p i M_i ∧ IsMinimalMarkovBlanket p j M_j ∧
        j ∈ M_i ∧ i ∈ M_j) := rfl

/-- Characterization of `AreMarkovConnected`. -/
@[simp, grind =]
theorem areMarkovConnected_iff {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i j : ι) :
    AreMarkovConnected p i j ↔
      ∃ M_i M_j, IsMinimalMarkovBlanket p i M_i ∧ IsMinimalMarkovBlanket p j M_j ∧
        j ∈ M_i ∧ i ∈ M_j := Iff.rfl

/-- Symmetry of `AreMarkovConnected`. -/
@[symm]
theorem AreMarkovConnected.symm {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} {i j : ι} (h : AreMarkovConnected p i j) :
    AreMarkovConnected p j i := by
  obtain ⟨M_i, M_j, hMi, hMj, hj, hi⟩ := h; exact ⟨M_j, M_i, hMj, hMi, hi, hj⟩

private lemma isMarkovBlanket_compl_pair_imp {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {p : PMF (ι → α)} {i j : ι} (hij : i ≠ j)
    (h : IsMarkovBlanket p i (Finset.univ \ {i, j})) :
    IsMarkovBlanket p j (Finset.univ \ {i, j}) := by
  let Y : Finset ι := Finset.univ \ {i, j}
  have hjY : j ∉ Y := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 (by simp)
  refine ⟨hjY, fun S hjS hdisj x ↦ ?_⟩
  have hsub : S ⊆ {i} := fun m hmS ↦ by
    have hm_pair : m ∈ ({i, j} : Finset ι) := by
      by_contra hnot
      exact Finset.disjoint_left.mp hdisj hmS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hnot⟩)
    rcases Finset.mem_insert.mp hm_pair with rfl | hmj
    · exact Finset.mem_singleton_self m
    · exact False.elim (hjS (Finset.mem_singleton.mp hmj ▸ hmS))
  rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
  · exact condSubsetProb_insert_empty p j Y x
  · have hspec := h.2 {j} (Finset.notMem_singleton.mpr hij)
      (Finset.disjoint_singleton_left.mpr hjY) x
    have hpair : insert j ({i} : Finset ι) = insert i ({j} : Finset ι) := by
      ext m; simp [Finset.mem_insert, or_comm]
    rw [hpair, hspec, mul_comm]

/-- Complement-pair symmetry of Markov blankets: for distinct `i` and `j`, `Finset.univ \ {i, j}`
is a Markov blanket of `i` if and only if it is a Markov blanket of `j`. -/
theorem isMarkovBlanket_compl_pair_iff {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) {i j : ι} (hij : i ≠ j) :
    IsMarkovBlanket p i (Finset.univ \ {i, j}) ↔ IsMarkovBlanket p j (Finset.univ \ {i, j}) := by
  have hcomm : ({i, j} : Finset ι) = {j, i} := Finset.pair_comm i j
  refine ⟨isMarkovBlanket_compl_pair_imp hij, fun h ↦ ?_⟩
  rw [hcomm] at h ⊢; exact isMarkovBlanket_compl_pair_imp hij.symm h

private lemma notMem_minimalMarkovBlanket_symm {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) {i j : ι}
    (hij : i ≠ j) {M_i M_j : Finset ι} (hMi : IsMinimalMarkovBlanket p i M_i)
    (hMj : IsMinimalMarkovBlanket p j M_j) (hjMi : j ∉ M_i) : i ∉ M_j := by
  let Y : Finset ι := Finset.univ \ {i, j}
  have hiY : i ∉ Y := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp)
  have hsub : M_i ⊆ Y := fun m hm ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun hmem ↦ by
    rcases Finset.mem_insert.mp hmem with rfl | hmj
    · exact hMi.1.notMem hm
    · exact hjMi (Finset.mem_singleton.mp hmj ▸ hm)⟩
  have hMB_j : IsMarkovBlanket p j Y :=
    (isMarkovBlanket_compl_pair_iff p hij).mp (isMarkovBlanket_mono hp hMi.1 hsub hiY)
  exact fun hiMj ↦ hiY (hMj.2 Y hMB_j hiMj)

/-- **Symmetry of minimal Markov blankets**: under a strictly positive joint distribution `p`, for
distinct variables `i ≠ j` with minimal Markov blankets `M_i` and `M_j`, `j ∈ M_i ↔ i ∈ M_j`. -/
theorem minimalMarkovBlanket_symm {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) {i j : ι} (hij : i ≠ j)
    {M_i M_j : Finset ι} (hMi : IsMinimalMarkovBlanket p i M_i)
    (hMj : IsMinimalMarkovBlanket p j M_j) : j ∈ M_i ↔ i ∈ M_j := by
  rw [← not_iff_not]
  exact ⟨notMem_minimalMarkovBlanket_symm hp hij hMi hMj,
    notMem_minimalMarkovBlanket_symm hp hij.symm hMj hMi⟩

end MarkovBlankets

/-! ### 3. Mutual Markov-Connectedness of Interacting Variables -/

section MarkovConnectedInteractions

/-- **Markov blanket conditioning reduction**: if `B` is a Markov blanket of `i` under a strictly
positive distribution `p`, then conditioning `X_i` on any superset `C ⊇ B` (`i ∉ C`) yields the same
conditional expectation as conditioning on `B` alone. -/
theorem condBitExpect_eq_of_isMarkovBlanket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ x, 0 < (p x).toReal) {i : ι} {B C : Finset ι}
    (hB : IsMarkovBlanket p i B) (hBC : B ⊆ C) (hiC : i ∉ C) (x : ι → Bool) :
    condBitExpect p i C x = condBitExpect p i B x := by
  have hC : IsMarkovBlanket p i C := isMarkovBlanket_mono hp hB hBC hiC
  have h1 := ((isMarkovBlanket_iff_condSubsetProb_erase hp i B).mp hB).2 (Function.update x i true)
  have h2 := ((isMarkovBlanket_iff_condSubsetProb_erase hp i C).mp hC).2 (Function.update x i true)
  rw [condBitExpect_def, condBitExpect_def, ← h1, ← h2]

private lemma iterBoolDeriv_const_zero {ι : Type*} [DecidableEq ι] (τ : Finset ι) :
    iterBoolDeriv τ (0 : (ι → Bool) → ℝ) = 0 := by
  induction τ using Finset.induction_on with
  | empty => exact iterBoolDeriv_empty 0
  | insert i τ hi ih => rw [iterBoolDeriv_insert hi, ih]; exact boolDeriv_const i 0

private lemma iterBoolDeriv_insert_right {ι : Type*} [DecidableEq ι] {i : ι} {τ : Finset ι}
    (hi : i ∉ τ) (f : (ι → Bool) → ℝ) :
    iterBoolDeriv (insert i τ) f = iterBoolDeriv τ (boolDeriv i f) := by
  induction τ using Finset.induction_on with
  | empty =>
    have hsing : insert i (∅ : Finset ι) = {i} := rfl
    rw [hsing, iterBoolDeriv_singleton, iterBoolDeriv_empty]
  | insert k τ hk ih =>
    have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self k τ)
    rw [Finset.insert_comm i k τ, iterBoolDeriv_insert (by simp [hk, hik.symm]),
      ih (fun h ↦ hi (Finset.mem_insert_of_mem h)), iterBoolDeriv_insert hk]

/-- **Vanishing of non-blanket interactions**: if `p : PMF (ι → Bool)` is strictly positive and
some variable `j ∈ S` (`j ≠ i`) lies outside a Markov blanket `B` of `i ∈ S`, then `mfi p S = 0`.
-/
theorem mfi_eq_zero_of_not_mem_markovBlanket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ x, 0 < (p x).toReal) {S B : Finset ι} {i : ι}
    (hiS : i ∈ S) (hB : IsMarkovBlanket p i B) (hex : ∃ j ∈ S, j ≠ i ∧ j ∉ B) :
    mfi p S = 0 := by
  obtain ⟨j, hjS, hji, hjB⟩ := hex
  let T : Finset ι := (S.erase i).erase j
  have hj_ins : j ∉ insert i T := by simp [hji, T]
  have hiT : i ∉ T := fun h ↦ Finset.notMem_erase i S (Finset.mem_erase.mp h).2
  have hS : S = insert j (insert i T) := by
    ext m; simp only [T, Finset.mem_insert, Finset.mem_erase]
    by_cases hmj : m = j <;> by_cases hmi : m = i <;> simp [hmj, hmi, hjS, hiS]
  rw [mfi_def, outcomeInteraction_def, hS, iterBoolDeriv_insert_right hj_ins,
    iterBoolDeriv_insert_right hiT]
  have hderiv_i : ∀ x : ι → Bool,
      boolDeriv i (fun y ↦ Real.log (p y).toReal) x =
        Real.log (condSubsetProb p {i} B (Function.update x i true) /
          condSubsetProb p {i} B (Function.update x i false)) := by
    intro x; have hU := ((isMarkovBlanket_iff_condSubsetProb_erase hp i B).mp hB).2
    rw [boolDeriv_apply, ← hU (Function.update x i true), ← hU (Function.update x i false),
      condSubsetProb_erase_ratio p hp i x, Real.log_div (hp _).ne' (hp _).ne']
  have hderiv_j : boolDeriv j (boolDeriv i (fun y ↦ Real.log (p y).toReal)) = 0 := by
    ext x; rw [boolDeriv_apply, hderiv_i, hderiv_i]
    have hj_not : j ∉ ({i} ∪ B : Finset ι) := by
      rw [Finset.singleton_union, Finset.mem_insert]; push Not; exact ⟨hji, hjB⟩
    have hcong : ∀ b : Bool,
        condSubsetProb p {i} B (Function.update (Function.update x j true) i b) =
          condSubsetProb p {i} B (Function.update (Function.update x j false) i b) := fun b ↦
      condSubsetProb_congr p fun m hm ↦ by
        rcases eq_or_ne m i with rfl | hmi
        · simp
        · simp [Function.update_of_ne hmi,
            Function.update_of_ne (fun (h : m = j) ↦ hj_not (h ▸ hm))]
    rw [hcong true, hcong false, sub_self]; rfl
  rw [boolDeriv_comm i j, hderiv_j, iterBoolDeriv_const_zero]; rfl

/-- **Only mutually Markov-connected variables interact**: if `p : PMF (ι → Bool)` is strictly
positive and `mfi p S ≠ 0`, then every pair of distinct variables `i, j ∈ S` is Markov-connected.
-/
theorem mfi_ne_zero_imp_pairwise_markovConnected {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ x, 0 < (p x).toReal) {S : Finset ι} (hmfi : mfi p S ≠ 0) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → AreMarkovConnected p i j := by
  intro i hiS j hjS hij
  obtain ⟨M_i, hMi, _⟩ := existsUnique_minimalMarkovBlanket p hp i
  obtain ⟨M_j, hMj, _⟩ := existsUnique_minimalMarkovBlanket p hp j
  have hjMi : j ∈ M_i := by
    by_contra hj_not
    exact hmfi (mfi_eq_zero_of_not_mem_markovBlanket p hp hiS hMi.1 ⟨j, hjS, hij.symm, hj_not⟩)
  exact ⟨M_i, M_j, hMi, hMj, hjMi, (minimalMarkovBlanket_symm hp hij hMi hMj).mp hjMi⟩

end MarkovConnectedInteractions

/-! ### 4. Underconditioning Bias -/

section UnderconditioningBias

/-- Conditioned model-free interaction `I_{X | C}` of a binary variable subset `X` conditioned on
setting `C` to `false`, obtained by applying `iterBoolDeriv X` to `log P(X = x_X | X_C = 0)`. -/
def condMfi {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (X C : Finset ι) : ℝ :=
  iterBoolDeriv X
    (fun x ↦ Real.log (condSubsetProb p X C (fun m ↦ if m ∈ X then x m else false)))
    (fun _ ↦ false)

/-- Definitional unfolding of `condMfi`. -/
theorem condMfi_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (X C : Finset ι) :
    condMfi p X C =
      iterBoolDeriv X
        (fun x ↦ Real.log (condSubsetProb p X C (fun m ↦ if m ∈ X then x m else false)))
        (fun _ ↦ false) := rfl

/-- Conditional pointwise mutual information `pmi(X = x_X, Y = x_Y | Z = x_Z)` between variable
subsets `X` and `Y` given `Z`. -/
def condPointwiseMI {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (p : PMF (ι → α)) (X Y Z : Finset ι) (x : ι → α) : ℝ :=
  Real.log
    (condSubsetProb p (X ∪ Y) Z x / (condSubsetProb p X Z x * condSubsetProb p Y Z x))

/-- Definitional unfolding of `condPointwiseMI`. -/
theorem condPointwiseMI_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (X Y Z : Finset ι) (x : ι → α) :
    condPointwiseMI p X Y Z x =
      Real.log
        (condSubsetProb p (X ∪ Y) Z x / (condSubsetProb p X Z x * condSubsetProb p Y Z x)) := rfl

/-- Exponential conditional-probability identity:
`P(X | Y, Z) = exp(pmi(X, Y | Z)) * P(X | Z)` under strict positivity of `p`. -/
theorem condSubsetProb_eq_exp_condPointwiseMI {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (p : PMF (ι → α)) (hp : ∀ y, 0 < (p y).toReal)
    (X Y Z : Finset ι) (x : ι → α) :
    condSubsetProb p X (Y ∪ Z) x =
      Real.exp (condPointwiseMI p X Y Z x) * condSubsetProb p X Z x := by
  have harg_pos :
      0 < condSubsetProb p (X ∪ Y) Z x / (condSubsetProb p X Z x * condSubsetProb p Y Z x) :=
    div_pos (condSubsetProb_pos hp (X ∪ Y) Z x)
      (mul_pos (condSubsetProb_pos hp X Z x) (condSubsetProb_pos hp Y Z x))
  rw [condPointwiseMI_def, Real.exp_log harg_pos, condSubsetProb_def, condSubsetProb_def,
    condSubsetProb_def, condSubsetProb_def, Finset.union_assoc]
  field_simp [(subsetEventProb_pos hp Z x).ne', (subsetEventProb_pos hp (Y ∪ Z) x).ne',
    (subsetEventProb_pos hp (X ∪ Z) x).ne']

/-- When `X` is nonempty and conditioned on its full complement `Finset.univ \ X`, `condMfi`
coincides with the unconditioned interaction `mfi p X`. -/
theorem condMfi_compl_eq_mfi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ x, 0 < (p x).toReal) {X : Finset ι} (hX : X.Nonempty) :
    condMfi p X (Finset.univ \ X) = mfi p X := by
  let C : Finset ι := Finset.univ \ X
  let c : ℝ := subsetEventProb p C (fun _ ↦ false)
  have hc_pos : 0 < c := subsetEventProb_pos hp C (fun _ ↦ false)
  have hfn :
      (fun x : ι → Bool ↦
          Real.log (condSubsetProb p X C (fun m ↦ if m ∈ X then x m else false))) =
        (fun x : ι → Bool ↦ Real.log (p (fun m ↦ if m ∈ X then x m else false)).toReal) -
          (fun _ : ι → Bool ↦ Real.log c) := by
    ext x; let x_X : ι → Bool := fun m ↦ if m ∈ X then x m else false
    have hunion : X ∪ C = Finset.univ := by ext m; simp [C]
    have hdenom : subsetEventProb p C x_X = c :=
      subsetEventProb_congr p fun m hm ↦ by simp [x_X, (Finset.mem_sdiff.mp hm).2]
    rw [Pi.sub_apply, condSubsetProb_def, hunion, subsetEventProb_univ, hdenom,
      Real.log_div (hp _).ne' hc_pos.ne']
  rw [condMfi_def, hfn, iterBoolDeriv_sub]
  obtain ⟨i, hiX⟩ := hX
  have hconst0 : iterBoolDeriv X (fun _ : ι → Bool ↦ Real.log c) (fun _ ↦ false) = 0 := by
    rw [← Finset.insert_erase hiX, iterBoolDeriv_insert_right (Finset.notMem_erase i X),
      boolDeriv_const, iterBoolDeriv_const_zero]; rfl
  change (iterBoolDeriv X
      (fun x ↦ Real.log (p fun m ↦ if m ∈ X then x m else false).toReal) (fun _ ↦ false)) -
    (iterBoolDeriv X (fun _ ↦ Real.log c) (fun _ ↦ false)) = mfi p X
  rw [hconst0, sub_zero, mfi_def, outcomeInteraction_def,
    iterBoolDeriv_eq_sum, iterBoolDeriv_eq_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have harg :
      (fun m : ι ↦ if m ∈ X then (if m ∈ η then true else if m ∈ X then false else false)
        else false) =
      fun m : ι ↦ if m ∈ η then true else if m ∈ X then false else false := by
    ext m; by_cases hmX : m ∈ X
    · simp [hmX]
    · have hmη : m ∉ η := fun h ↦ hmX (Finset.mem_powerset.mp hη h); simp [hmX, hmη]
  rw [harg]

/-- **Underconditioning bias**: for pairwise disjoint variable subsets `X`, `Y`, `Z` and a
strictly positive joint distribution `p`, omitting `Y` from the conditioning set shifts `condMfi`
by the iterated Boolean derivative over `X` of `condPointwiseMI p X Y Z` evaluated at
`Y = 0, Z = 0`. -/
theorem underconditioning_bias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (hp : ∀ x, 0 < (p x).toReal)
    (X Y Z : Finset ι) (_hXY : Disjoint X Y) (_hXZ : Disjoint X Z) (_hYZ : Disjoint Y Z) :
    condMfi p X (Y ∪ Z) - condMfi p X Z =
      iterBoolDeriv X
        (fun x ↦ condPointwiseMI p X Y Z (fun m ↦ if m ∈ X then x m else false))
        (fun _ ↦ false) := by
  have hlog :
      (fun x : ι → Bool ↦
          Real.log (condSubsetProb p X (Y ∪ Z) (fun m ↦ if m ∈ X then x m else false))) -
        (fun x : ι → Bool ↦
          Real.log (condSubsetProb p X Z (fun m ↦ if m ∈ X then x m else false))) =
      fun x : ι → Bool ↦ condPointwiseMI p X Y Z (fun m ↦ if m ∈ X then x m else false) := by
    ext x; let x_X : ι → Bool := fun m ↦ if m ∈ X then x m else false
    rw [Pi.sub_apply, condSubsetProb_eq_exp_condPointwiseMI p hp X Y Z x_X,
      Real.log_mul (Real.exp_pos _).ne' (condSubsetProb_pos hp X Z x_X).ne', Real.log_exp]; ring
  rw [condMfi_def, condMfi_def, ← Pi.sub_apply, ← iterBoolDeriv_sub, hlog]

end UnderconditioningBias

/-! ### 5. Eight-Node Bayesian Network Witness and Errata Witnesses -/

section Witnesses

/-- Binary conditional probability kernel returning `3/4` when `b = cond` and `1/4` otherwise. -/
def bitProb (cond b : Bool) : ℝ :=
  if cond then (if b then 3 / 4 else 1 / 4) else (if b then 1 / 4 else 3 / 4)

/-- Definitional unfolding of `bitProb`. -/
theorem bitProb_def (cond b : Bool) :
    bitProb cond b =
      if cond then (if b then 3 / 4 else 1 / 4) else (if b then 1 / 4 else 3 / 4) := rfl

private lemma bitProb_pos (cond b : Bool) : 0 < bitProb cond b := by
  cases cond <;> cases b <;> norm_num [bitProb_def]

private lemma sum_bitProb (cond : Bool) : ∑ b : Bool, bitProb cond b = 1 := by
  rw [Fintype.sum_bool]; cases cond <;> norm_num [bitProb_def]

private def fin3BoolEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv x := funext fun i ↦ by fin_cases i <;> rfl

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ x : Fin 3 → Bool, f x) = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, f ![b0, b1, b2] := by
  rw [← fin3BoolEquiv.sum_comp f]; simp only [Fintype.sum_prod_type]; rfl

private def fin8BoolEquiv :
    (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) ≃ (Fin 8 → Bool) where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7)
  left_inv := by rintro ⟨_, _, _, _, _, _, _, _⟩; rfl
  right_inv x := funext fun i ↦ by fin_cases i <;> rfl

private lemma sum_fin8_bool (f : (Fin 8 → Bool) → ℝ) :
    (∑ x : Fin 8 → Bool, f x) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool,
        ∑ b6 : Bool, ∑ b7 : Bool, f ![b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [← fin8BoolEquiv.sum_comp f]; simp only [Fintype.sum_prod_type]; rfl

/-- Unnormalized Bayesian network joint weight for the 8-node DAG `2 → 0 → 1 → 3 → 5 ← 6`,
`2 → 4 → 3`, `4 → 6 → 7`. -/
def mbWeight (x : Fin 8 → Bool) : ℝ :=
  (1 / 2 : ℝ) * bitProb (x 2) (x 0) * bitProb (x 0) (x 1) * bitProb (x 2) (x 4) *
    bitProb (x 1 && x 4) (x 3) * bitProb (x 4) (x 6) * bitProb (x 3 && x 6) (x 5) *
    bitProb (x 6) (x 7)

/-- Definitional unfolding of `mbWeight`. -/
theorem mbWeight_def (x : Fin 8 → Bool) :
    mbWeight x =
      (1 / 2 : ℝ) * bitProb (x 2) (x 0) * bitProb (x 0) (x 1) * bitProb (x 2) (x 4) *
        bitProb (x 1 && x 4) (x 3) * bitProb (x 4) (x 6) * bitProb (x 3 && x 6) (x 5) *
        bitProb (x 6) (x 7) := rfl

private lemma mbWeight_pos (x : Fin 8 → Bool) : 0 < mbWeight x := by
  rw [mbWeight_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (bitProb_pos _ _)) (bitProb_pos _ _)) (bitProb_pos _ _)) (bitProb_pos _ _))
    (bitProb_pos _ _)) (bitProb_pos _ _)) (bitProb_pos _ _)

private lemma sum_mul_bitProb (c : ℝ) (cond : Bool) : (∑ b : Bool, c * bitProb cond b) = c := by
  rw [← Finset.mul_sum, sum_bitProb, mul_one]

private lemma mbWeight_tuple (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    mbWeight ![b0, b1, b2, b3, b4, b5, b6, b7] =
      (1 / 2 : ℝ) * bitProb b2 b0 * bitProb b0 b1 * bitProb b2 b4 *
        bitProb (b1 && b4) b3 * bitProb b4 b6 * bitProb (b3 && b6) b5 * bitProb b6 b7 := rfl

private lemma sum_mbWeight_eq_one : ∑ x : Fin 8 → Bool, mbWeight x = 1 := by
  rw [sum_fin8_bool]; simp_rw [mbWeight_tuple, sum_mul_bitProb]
  simp only [Fintype.sum_bool]; norm_num [bitProb_def]

/-- Explicit strictly positive 8-node Bayesian network distribution on `Fin 8 → Bool` realizing
the causal DAG `2 → 0 → 1 → 3 → 5 ← 6`, `2 → 4 → 3`, `4 → 6 → 7` (corresponding to
$X_1, \ldots, X_8$ in `Tikz/MB.tex`). -/
def mbWitnessPMF : PMF (Fin 8 → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (mbWeight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (mbWeight_pos x).le), sum_mbWeight_eq_one,
      ENNReal.ofReal_one])

/-- Real-valued probability mass evaluation of `mbWitnessPMF`. -/
@[simp, grind =]
theorem mbWitnessPMF_apply_toReal (x : Fin 8 → Bool) : (mbWitnessPMF x).toReal = mbWeight x := by
  dsimp only [mbWitnessPMF]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (mbWeight_pos x).le]

/-- Strict positivity of `mbWitnessPMF` across all 256 Boolean configurations. -/
theorem mbWitnessPMF_pos (x : Fin 8 → Bool) : 0 < (mbWitnessPMF x).toReal := by
  rw [mbWitnessPMF_apply_toReal]; exact mbWeight_pos x

private lemma condSubsetProb_mbWitness_zero (x : Fin 8 → Bool) :
    condSubsetProb mbWitnessPMF {0} (Finset.univ.erase 0) x =
      (bitProb (x 2) (x 0) * bitProb (x 0) (x 1)) /
        (bitProb (x 2) true * bitProb true (x 1) + bitProb (x 2) false * bitProb false (x 1)) := by
  rw [condSubsetProb_singleton_erase_univ_bool, mbWitnessPMF_apply_toReal,
    mbWitnessPMF_apply_toReal, mbWitnessPMF_apply_toReal]
  let rest : ℝ := (1 / 2 : ℝ) * bitProb (x 2) (x 4) * bitProb (x 1 && x 4) (x 3) *
    bitProb (x 4) (x 6) * bitProb (x 3 && x 6) (x 5) * bitProb (x 6) (x 7)
  have hrest : 0 < rest :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (bitProb_pos _ _))
      (bitProb_pos _ _)) (bitProb_pos _ _)) (bitProb_pos _ _)) (bitProb_pos _ _)
  have hform : ∀ b : Bool,
      mbWeight (Function.update x 0 b) = rest * (bitProb (x 2) b * bitProb b (x 1)) := fun b ↦ by
    simp only [mbWeight_def, rest, Function.update_apply]; norm_num; ring
  have hx : mbWeight x = rest * (bitProb (x 2) (x 0) * bitProb (x 0) (x 1)) := by
    simpa [Function.update_eq_self] using hform (x 0)
  rw [hx, hform true, hform false, ← mul_add, mul_div_mul_left _ _ hrest.ne']

private lemma condSubsetProb_mbWitness_three (x : Fin 8 → Bool) :
    condSubsetProb mbWitnessPMF {3} (Finset.univ.erase 3) x =
      (bitProb (x 1 && x 4) (x 3) * bitProb (x 3 && x 6) (x 5)) /
        (bitProb (x 1 && x 4) true * bitProb (true && x 6) (x 5) +
          bitProb (x 1 && x 4) false * bitProb (false && x 6) (x 5)) := by
  rw [condSubsetProb_singleton_erase_univ_bool, mbWitnessPMF_apply_toReal,
    mbWitnessPMF_apply_toReal, mbWitnessPMF_apply_toReal]
  let rest : ℝ := (1 / 2 : ℝ) * bitProb (x 2) (x 0) * bitProb (x 0) (x 1) *
    bitProb (x 2) (x 4) * bitProb (x 4) (x 6) * bitProb (x 6) (x 7)
  have hrest : 0 < rest :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (bitProb_pos _ _))
      (bitProb_pos _ _)) (bitProb_pos _ _)) (bitProb_pos _ _)) (bitProb_pos _ _)
  have hform : ∀ b : Bool, mbWeight (Function.update x 3 b) =
      rest * (bitProb (x 1 && x 4) b * bitProb (b && x 6) (x 5)) := fun b ↦ by
    simp only [mbWeight_def, rest, Function.update_apply]; norm_num; ring
  have hx : mbWeight x = rest * (bitProb (x 1 && x 4) (x 3) * bitProb (x 3 && x 6) (x 5)) := by
    simpa [Function.update_eq_self] using hform (x 3)
  rw [hx, hform true, hform false, ← mul_add, mul_div_mul_left _ _ hrest.ne']

private lemma notMem_blanket_of_cond_erase_ne {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {p : PMF (ι → α)} (hp : ∀ y, 0 < (p y).toReal) {i m : ι}
    (hmi : m ≠ i) (x : ι → α) (a b : α)
    (hne : condSubsetProb p {i} (Finset.univ.erase i) (Function.update x m a) ≠
      condSubsetProb p {i} (Finset.univ.erase i) (Function.update x m b))
    {B : Finset ι} (hB : IsMarkovBlanket p i B) : m ∈ B := by
  by_contra hmB
  have hsub : B ⊆ Finset.univ \ {i, m} := fun k hk ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hkm ↦ by
      rcases Finset.mem_insert.mp hkm with rfl | hkm'
      · exact hB.notMem hk
      · exact hmB (Finset.mem_singleton.mp hkm' ▸ hk)⟩
  have hdep := ((isMarkovBlanket_iff_dependsOn hp i _).mp
    (isMarkovBlanket_mono hp hB hsub (by simp))).2
  apply hne; refine hdep _ _ fun k hk ↦ ?_
  have hkm : k ≠ m := by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hmi.symm
    · exact fun h ↦ (Finset.mem_sdiff.mp hk').2 (by simp [h])
  rw [Function.update_of_ne hkm, Function.update_of_ne hkm]

/-- Minimal Markov blanket of node `0` ($X_1$) in `mbWitnessPMF` is `{1, 2}` ($\{X_2, X_3\}$). -/
theorem isMinimalMarkovBlanket_mbWitnessPMF_zero :
    IsMinimalMarkovBlanket mbWitnessPMF 0 {1, 2} := by
  refine ⟨(isMarkovBlanket_iff_dependsOn mbWitnessPMF_pos 0 {1, 2}).mpr ⟨by decide, ?_⟩,
    fun B hB m hm ↦ ?_⟩
  · intro x y hxy
    rw [condSubsetProb_mbWitness_zero x, condSubsetProb_mbWitness_zero y,
      hxy 0 (by decide), hxy 1 (by decide), hxy 2 (by decide)]
  · have hchk : ∀ m : Fin 8, (m = 1 ∨ m = 2) → m ∈ B := by
      rintro m (rfl | rfl) <;>
        exact notMem_blanket_of_cond_erase_ne mbWitnessPMF_pos (by decide)
          (fun _ ↦ true) true false (by
            rw [condSubsetProb_mbWitness_zero, condSubsetProb_mbWitness_zero]
            norm_num [bitProb_def]) hB
    exact hchk m (by simpa [Finset.mem_insert, Finset.mem_singleton] using hm)

/-- Minimal Markov blanket of node `3` ($X_4$) in `mbWitnessPMF` is `{1, 4, 5, 6}`
($\{X_2, X_5, X_6, X_7\}$). -/
theorem isMinimalMarkovBlanket_mbWitnessPMF_three :
    IsMinimalMarkovBlanket mbWitnessPMF 3 {1, 4, 5, 6} := by
  refine ⟨(isMarkovBlanket_iff_dependsOn mbWitnessPMF_pos 3 {1, 4, 5, 6}).mpr
    ⟨by decide, ?_⟩, fun B hB m hm ↦ ?_⟩
  · intro x y hxy
    rw [condSubsetProb_mbWitness_three x, condSubsetProb_mbWitness_three y,
      hxy 3 (by decide), hxy 1 (by decide), hxy 4 (by decide), hxy 5 (by decide),
      hxy 6 (by decide)]
  · have hchk : ∀ m : Fin 8, (m = 1 ∨ m = 4 ∨ m = 5 ∨ m = 6) → m ∈ B := by
      rintro m (rfl | rfl | rfl | rfl)
      · exact notMem_blanket_of_cond_erase_ne mbWitnessPMF_pos (by decide)
          (fun k ↦ decide (k = 3 ∨ k = 4)) true false (by
            rw [condSubsetProb_mbWitness_three, condSubsetProb_mbWitness_three]
            norm_num [bitProb_def]) hB
      · exact notMem_blanket_of_cond_erase_ne mbWitnessPMF_pos (by decide)
          (fun k ↦ decide (k = 3 ∨ k = 1)) true false (by
            rw [condSubsetProb_mbWitness_three, condSubsetProb_mbWitness_three]
            norm_num [bitProb_def]) hB
      · exact notMem_blanket_of_cond_erase_ne mbWitnessPMF_pos (by decide)
          (fun k ↦ decide (k = 3 ∨ k = 6)) true false (by
            rw [condSubsetProb_mbWitness_three, condSubsetProb_mbWitness_three]
            norm_num [bitProb_def]) hB
      · exact notMem_blanket_of_cond_erase_ne mbWitnessPMF_pos (by decide)
          (fun k ↦ decide (k = 3 ∨ k = 5)) true false (by
            rw [condSubsetProb_mbWitness_three, condSubsetProb_mbWitness_three]
            norm_num [bitProb_def]) hB
    exact hchk m (by simpa [Finset.mem_insert, Finset.mem_singleton] using hm)

/-- Nodes `0` ($X_1$) and `3` ($X_4$) are not Markov-connected in `mbWitnessPMF`. -/
theorem not_areMarkovConnected_mbWitnessPMF_zero_three :
    ¬ AreMarkovConnected mbWitnessPMF 0 3 := by
  rintro ⟨M₀, M₃, hM₀, _, h3M₀, _⟩
  rw [hM₀.unique isMinimalMarkovBlanket_mbWitnessPMF_zero] at h3M₀; exact absurd h3M₀ (by decide)

/-- The pairwise model-free interaction between nodes `0` ($X_1$) and `3` ($X_4$) vanishes in
`mbWitnessPMF`. -/
theorem mfi_mbWitnessPMF_zero_three : mfi mbWitnessPMF {0, 3} = 0 :=
  mfi_eq_zero_of_not_mem_markovBlanket mbWitnessPMF mbWitnessPMF_pos
    (by decide : (0 : Fin 8) ∈ ({0, 3} : Finset (Fin 8)))
    isMinimalMarkovBlanket_mbWitnessPMF_zero.1 ⟨3, by decide, by decide, by decide⟩

private def fin3Sum (f : Bool → Bool → Bool → ℝ) : ℝ :=
  f true true true + f true true false + f true false true + f true false false +
    f false true true + f false true false + f false false true + f false false false

private lemma sum_fin3_eq (f : (Fin 3 → Bool) → ℝ) :
    (∑ x : Fin 3 → Bool, f x) = fin3Sum fun a0 a1 a2 ↦ f ![a0, a1, a2] := by
  rw [sum_fin3_bool]; simp only [Fintype.sum_bool, fin3Sum]; ring

private lemma fin3_eq_vec (x : Fin 3 → Bool) : x = ![x 0, x 1, x 2] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma fin3_ind_vec (P : Fin 3 → Prop) [DecidablePred P] (b0 b1 b2 : Bool)
    (h0 : decide (P 0) = b0 := by decide) (h1 : decide (P 1) = b1 := by decide)
    (h2 : decide (P 2) = b2 := by decide) :
    (fun m : Fin 3 ↦ decide (P m)) = ![b0, b1, b2] := by
  subst h0 h1 h2; ext m; fin_cases m <;> rfl

private def maskEventSum (w : (Fin 3 → Bool) → ℝ) (m0 m1 m2 b0 b1 b2 : Bool) : ℝ :=
  fin3Sum fun a0 a1 a2 ↦
    if ((!m0 || (a0 == b0)) && (!m1 || (a1 == b1)) && (!m2 || (a2 == b2))) = true
    then w ![a0, a1, a2] else 0

private lemma subsetEventProb_fin3_eq (p : PMF (Fin 3 → Bool)) (w : (Fin 3 → Bool) → ℝ)
    (hp : ∀ x, (p x).toReal = w x) (S : Finset (Fin 3)) (m0 m1 m2 : Bool)
    (h0 : decide ((0 : Fin 3) ∈ S) = m0 := by decide)
    (h1 : decide ((1 : Fin 3) ∈ S) = m1 := by decide)
    (h2 : decide ((2 : Fin 3) ∈ S) = m2 := by decide) (b0 b1 b2 : Bool) :
    subsetEventProb p S ![b0, b1, b2] = maskEventSum w m0 m1 m2 b0 b1 b2 := by
  rw [subsetEventProb_def, sum_fin3_eq]; subst h0 h1 h2
  congr 1; funext a0; funext a1; funext a2
  have hiff : (∀ i ∈ S, (![a0, a1, a2] : Fin 3 → Bool) i = (![b0, b1, b2] : Fin 3 → Bool) i) ↔
      ((!decide ((0 : Fin 3) ∈ S) || (a0 == b0)) &&
        (!decide ((1 : Fin 3) ∈ S) || (a1 == b1)) &&
        (!decide ((2 : Fin 3) ∈ S) || (a2 == b2))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_iff_eq, or_iff_not_imp_left, not_not]
    exact ⟨fun h ↦ ⟨⟨fun h0 ↦ h 0 h0, fun h1 ↦ h 1 h1⟩, fun h2 ↦ h 2 h2⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ i hi ↦ by fin_cases i <;> [exact h0 hi; exact h1 hi; exact h2 hi]⟩
  rw [hp]
  by_cases h : ∀ i ∈ S, (![a0, a1, a2] : Fin 3 → Bool) i = (![b0, b1, b2] : Fin 3 → Bool) i
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

private lemma condSubsetProb_fin3_eq (p : PMF (Fin 3 → Bool)) (w : (Fin 3 → Bool) → ℝ)
    (hp : ∀ x, (p x).toReal = w x) (S C : Finset (Fin 3)) (s0 s1 s2 c0 c1 c2 : Bool)
    (hs0 : decide ((0 : Fin 3) ∈ S ∪ C) = s0 := by decide)
    (hs1 : decide ((1 : Fin 3) ∈ S ∪ C) = s1 := by decide)
    (hs2 : decide ((2 : Fin 3) ∈ S ∪ C) = s2 := by decide)
    (hc0 : decide ((0 : Fin 3) ∈ C) = c0 := by decide)
    (hc1 : decide ((1 : Fin 3) ∈ C) = c1 := by decide)
    (hc2 : decide ((2 : Fin 3) ∈ C) = c2 := by decide) (b0 b1 b2 : Bool) :
    condSubsetProb p S C ![b0, b1, b2] =
      maskEventSum w s0 s1 s2 b0 b1 b2 / maskEventSum w c0 c1 c2 b0 b1 b2 := by
  rw [condSubsetProb_def, subsetEventProb_fin3_eq p w hp (S ∪ C) s0 s1 s2 hs0 hs1 hs2,
    subsetEventProb_fin3_eq p w hp C c0 c1 c2 hc0 hc1 hc2]

private lemma isMarkovBlanket_fin3_singleton (p : PMF (Fin 3 → Bool)) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpos : ∀ b0 b1 b2 : Bool, 0 < subsetEventProb p {j} ![b0, b1, b2])
    (hpair : ∀ b0 b1 b2 : Bool, condSubsetProb p {i, k} {j} ![b0, b1, b2] =
      condSubsetProb p {i} {j} ![b0, b1, b2] * condSubsetProb p {k} {j} ![b0, b1, b2]) :
    IsMarkovBlanket p i {j} := by
  refine ⟨Finset.notMem_singleton.mpr hij, fun S hiS hdisj x ↦ ?_⟩
  have hsub : S ⊆ {k} := fun m hm ↦ by
    fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
  · have hins : insert i (∅ : Finset (Fin 3)) = {i} := rfl
    rw [hins, condSubsetProb_empty p (by rw [fin3_eq_vec x]; exact hpos (x 0) (x 1) (x 2)), mul_one]
  · rw [fin3_eq_vec x]; exact hpair (x 0) (x 1) (x 2)

private def fin3PMF (w : (Fin 3 → Bool) → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x : Fin 3 → Bool, w x = 1) : PMF (Fin 3 → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw_nn x), hw_sum, ENNReal.ofReal_one])

private lemma fin3PMF_toReal (w : (Fin 3 → Bool) → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x : Fin 3 → Bool, w x = 1) (x : Fin 3 → Bool) :
    (fin3PMF w hw_nn hw_sum x).toReal = w x := by
  dsimp only [fin3PMF]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn x)]

/-- Non-positivity counterexample to minimal Markov blanket uniqueness: on `Fin 3 → Bool`, the
degenerate distribution setting `X₁ = X₂` almost surely has both `{1}` and `{2}` as minimal Markov
blankets of `0` (so `0` has no unique minimum Markov blanket), while `{2}` is the unique minimal
Markov blanket of `1`. -/
theorem nonpos_nonunique_minimalMarkovBlanket_witness :
    ∃ p : PMF (Fin 3 → Bool),
      IsMarkovBlanket p 0 {1} ∧ IsMarkovBlanket p 0 {2} ∧ ¬ IsMarkovBlanket p 0 ∅ ∧
      (¬ ∃ M, IsMinimalMarkovBlanket p 0 M) ∧ IsMinimalMarkovBlanket p 1 {2} := by
  let w : (Fin 3 → Bool) → ℝ := fun x ↦
    if x 1 == x 2 then (1 / 2 : ℝ) * bitProb (x 1) (x 0) else 0
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ by
    dsimp only [w]
    split_ifs <;> [exact mul_nonneg (by norm_num) (bitProb_pos _ _).le; exact le_rfl]
  have hw_sum : ∑ x : Fin 3 → Bool, w x = 1 := by
    rw [sum_fin3_eq]; simp only [fin3Sum]; norm_num [w, bitProb_def]
  let p := fin3PMF w hw_nn hw_sum
  have hp_val : ∀ x : Fin 3 → Bool, (p x).toReal = w x := fin3PMF_toReal w hw_nn hw_sum
  have hMB01 : IsMarkovBlanket p 0 {1} :=
    isMarkovBlanket_fin3_singleton p 0 1 2 (by decide) (by decide) (by decide)
      (fun b0 b1 b2 ↦ by
        rw [subsetEventProb_fin3_eq p w hp_val {1} false true false]
        simp only [maskEventSum, fin3Sum]; cases b1 <;> norm_num [w, bitProb_def])
      (fun b0 b1 b2 ↦ by
        rw [condSubsetProb_fin3_eq p w hp_val {0, 2} {1} true true true false true false,
          condSubsetProb_fin3_eq p w hp_val {0} {1} true true false false true false,
          condSubsetProb_fin3_eq p w hp_val {2} {1} false true true false true false]
        simp only [maskEventSum, fin3Sum]
        cases b0 <;> cases b1 <;> cases b2 <;> norm_num [w, bitProb_def])
  have hMB02 : IsMarkovBlanket p 0 {2} :=
    isMarkovBlanket_fin3_singleton p 0 2 1 (by decide) (by decide) (by decide)
      (fun b0 b1 b2 ↦ by
        rw [subsetEventProb_fin3_eq p w hp_val {2} false false true]
        simp only [maskEventSum, fin3Sum]; cases b2 <;> norm_num [w, bitProb_def])
      (fun b0 b1 b2 ↦ by
        rw [condSubsetProb_fin3_eq p w hp_val {0, 1} {2} true true true false false true,
          condSubsetProb_fin3_eq p w hp_val {0} {2} true false true false false true,
          condSubsetProb_fin3_eq p w hp_val {1} {2} false true true false false true]
        simp only [maskEventSum, fin3Sum]
        cases b0 <;> cases b1 <;> cases b2 <;> norm_num [w, bitProb_def])
  have hnMB0 : ¬ IsMarkovBlanket p 0 ∅ := by
    intro h
    have hspec := h.2 {1} (by decide) (Finset.disjoint_empty_right _) ![true, true, true]
    have hins : insert (0 : Fin 3) ({1} : Finset (Fin 3)) = {0, 1} := rfl
    rw [hins, condSubsetProb_fin3_eq p w hp_val {0, 1} ∅ true true false false false false,
      condSubsetProb_fin3_eq p w hp_val {0} ∅ true false false false false false,
      condSubsetProb_fin3_eq p w hp_val {1} ∅ false true false false false false] at hspec
    simp only [maskEventSum, fin3Sum] at hspec; norm_num [w, bitProb_def] at hspec
  have hnoMin0 : ¬ ∃ M, IsMinimalMarkovBlanket p 0 M := by
    rintro ⟨M, hM⟩
    have hMe : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ absurd
      ((Finset.mem_singleton.mp (hM.2 {1} hMB01 hm)).symm.trans
        (Finset.mem_singleton.mp (hM.2 {2} hMB02 hm))) (by decide)
    exact hnMB0 (hMe ▸ hM.1)
  have hMB12 : IsMarkovBlanket p 1 {2} :=
    isMarkovBlanket_fin3_singleton p 1 2 0 (by decide) (by decide) (by decide)
      (fun b0 b1 b2 ↦ by
        rw [subsetEventProb_fin3_eq p w hp_val {2} false false true]
        simp only [maskEventSum, fin3Sum]; cases b2 <;> norm_num [w, bitProb_def])
      (fun b0 b1 b2 ↦ by
        rw [condSubsetProb_fin3_eq p w hp_val {1, 0} {2} true true true false false true,
          condSubsetProb_fin3_eq p w hp_val {1} {2} false true true false false true,
          condSubsetProb_fin3_eq p w hp_val {0} {2} true false true false false true]
        simp only [maskEventSum, fin3Sum]
        cases b0 <;> cases b1 <;> cases b2 <;> norm_num [w, bitProb_def])
  have hMin12 : IsMinimalMarkovBlanket p 1 {2} := by
    refine ⟨hMB12, fun B hB m hm ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp hm
    by_contra hmB
    have hsub : B ⊆ {0} := fun k hk ↦ by
      fin_cases k <;> [exact Finset.mem_singleton_self 0; exact absurd hk hB.notMem;
        exact absurd hk hmB]
    have hins : insert (1 : Fin 3) ({2} : Finset (Fin 3)) = {1, 2} := rfl
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · have hspec := hB.2 {2} (by decide) (Finset.disjoint_empty_right _) ![true, true, true]
      rw [hins, condSubsetProb_fin3_eq p w hp_val {1, 2} ∅ false true true false false false,
        condSubsetProb_fin3_eq p w hp_val {1} ∅ false true false false false false,
        condSubsetProb_fin3_eq p w hp_val {2} ∅ false false true false false false] at hspec
      simp only [maskEventSum, fin3Sum] at hspec; norm_num [w, bitProb_def] at hspec
    · have hspec := hB.2 {2} (by decide) (by decide) ![true, false, false]
      rw [hins, condSubsetProb_fin3_eq p w hp_val {1, 2} {0} true true true true false false,
        condSubsetProb_fin3_eq p w hp_val {1} {0} true true false true false false,
        condSubsetProb_fin3_eq p w hp_val {2} {0} true false true true false false] at hspec
      simp only [maskEventSum, fin3Sum] at hspec; norm_num [w, bitProb_def] at hspec
  exact ⟨p, hMB01, hMB02, hnMB0, hnoMin0, hMin12⟩

/-- Erratum witness 2 (singleton vs. subset Markov blanket condition): on `Fin 3 → Bool`, the
strictly positive noisy XOR distribution satisfies pairwise independence
`P(X_i, X_k) = P(X_i) P(X_k)` for all `i ≠ k`, yet `mfi p {0, 1, 2} = 4 * Real.log (1 / 3) ≠ 0`.
-/
theorem noisyXor_pairwiseBlanket_mfi_witness :
    ∃ p : PMF (Fin 3 → Bool),
      (∀ x, 0 < (p x).toReal) ∧
      (∀ i k : Fin 3, i ≠ k → ∀ x : Fin 3 → Bool,
        condSubsetProb p {i, k} ∅ x = condSubsetProb p {i} ∅ x * condSubsetProb p {k} ∅ x) ∧
      mfi p {0, 1, 2} = 4 * Real.log (1 / 3) ∧ mfi p {0, 1, 2} ≠ 0 := by
  let w : (Fin 3 → Bool) → ℝ := fun x ↦ (1 / 4 : ℝ) * bitProb (xor (x 0) (x 1)) (x 2)
  have hw_pos : ∀ x, 0 < w x := fun x ↦ mul_pos (by norm_num) (bitProb_pos _ _)
  have hw_sum : ∑ x : Fin 3 → Bool, w x = 1 := by
    rw [sum_fin3_eq]; simp only [fin3Sum]; norm_num [w, bitProb_def]
  let p := fin3PMF w (fun x ↦ (hw_pos x).le) hw_sum
  have hp_val : ∀ x : Fin 3 → Bool, (p x).toReal = w x :=
    fin3PMF_toReal w (fun x ↦ (hw_pos x).le) hw_sum
  have hp_pos : ∀ x, 0 < (p x).toReal := fun x ↦ by rw [hp_val]; exact hw_pos x
  have h01 : ∀ b0 b1 b2 : Bool, condSubsetProb p {0, 1} ∅ ![b0, b1, b2] =
      condSubsetProb p {0} ∅ ![b0, b1, b2] * condSubsetProb p {1} ∅ ![b0, b1, b2] := by
    intro b0 b1 b2
    rw [condSubsetProb_fin3_eq p w hp_val {0, 1} ∅ true true false false false false,
      condSubsetProb_fin3_eq p w hp_val {0} ∅ true false false false false false,
      condSubsetProb_fin3_eq p w hp_val {1} ∅ false true false false false false]
    simp only [maskEventSum, fin3Sum]
    cases b0 <;> cases b1 <;> cases b2 <;> norm_num [w, bitProb_def]
  have h02 : ∀ b0 b1 b2 : Bool, condSubsetProb p {0, 2} ∅ ![b0, b1, b2] =
      condSubsetProb p {0} ∅ ![b0, b1, b2] * condSubsetProb p {2} ∅ ![b0, b1, b2] := by
    intro b0 b1 b2
    rw [condSubsetProb_fin3_eq p w hp_val {0, 2} ∅ true false true false false false,
      condSubsetProb_fin3_eq p w hp_val {0} ∅ true false false false false false,
      condSubsetProb_fin3_eq p w hp_val {2} ∅ false false true false false false]
    simp only [maskEventSum, fin3Sum]
    cases b0 <;> cases b1 <;> cases b2 <;> norm_num [w, bitProb_def]
  have h12 : ∀ b0 b1 b2 : Bool, condSubsetProb p {1, 2} ∅ ![b0, b1, b2] =
      condSubsetProb p {1} ∅ ![b0, b1, b2] * condSubsetProb p {2} ∅ ![b0, b1, b2] := by
    intro b0 b1 b2
    rw [condSubsetProb_fin3_eq p w hp_val {1, 2} ∅ false true true false false false,
      condSubsetProb_fin3_eq p w hp_val {1} ∅ false true false false false false,
      condSubsetProb_fin3_eq p w hp_val {2} ∅ false false true false false false]
    simp only [maskEventSum, fin3Sum]
    cases b0 <;> cases b1 <;> cases b2 <;> norm_num [w, bitProb_def]
  have hpair : ∀ i k : Fin 3, i ≠ k → ∀ x : Fin 3 → Bool,
      condSubsetProb p {i, k} ∅ x = condSubsetProb p {i} ∅ x * condSubsetProb p {k} ∅ x := by
    intro i k hik x; rw [fin3_eq_vec x]
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact h01 (x 0) (x 1) (x 2)
    · exact h02 (x 0) (x 1) (x 2)
    · rw [Finset.pair_comm, mul_comm]; exact h01 (x 0) (x 1) (x 2)
    · exact absurd rfl hik
    · exact h12 (x 0) (x 1) (x 2)
    · rw [Finset.pair_comm, mul_comm]; exact h02 (x 0) (x 1) (x 2)
    · rw [Finset.pair_comm, mul_comm]; exact h12 (x 0) (x 1) (x 2)
    · exact absurd rfl hik
  have hmfi : mfi p {0, 1, 2} = 4 * Real.log (1 / 3) := by
    rw [mfi_triple p (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2) (hp_pos _) (hp_pos _) (hp_pos _) (hp_pos _)
      (hp_pos _) (hp_pos _) (hp_pos _) (hp_pos _)]
    simp only [hp_val]
    have hconst : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by
      ext m; fin_cases m <;> rfl
    rw [fin3_ind_vec _ true true true, fin3_ind_vec _ true false false,
      fin3_ind_vec _ false true false, fin3_ind_vec _ false false true, hconst,
      fin3_ind_vec _ false true true, fin3_ind_vec _ true false true,
      fin3_ind_vec _ true true false]
    have hpow : (w ![true, true, true] * w ![true, false, false] * w ![false, true, false] *
        w ![false, false, true]) / (w ![false, false, false] * w ![false, true, true] *
        w ![true, false, true] * w ![true, true, false]) = (1 / 3 : ℝ) ^ 4 := by
      norm_num [w, bitProb_def]
    rw [hpow, Real.log_pow]; norm_num
  exact ⟨p, hp_pos, hpair, hmfi, by
    rw [hmfi]
    exact mul_ne_zero (by norm_num) (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))⟩

end Witnesses

end Papers.arxiv_2205_04440
