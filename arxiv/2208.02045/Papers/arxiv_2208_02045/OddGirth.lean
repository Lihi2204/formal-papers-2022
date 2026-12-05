module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02045.Defs
public import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.DenseGraphLimits.CycleCommonality
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GirthRamseyTheory.MinimalCycleRigidity
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Perturbation Expansion and Odd Girth Obstructions for Common Pairs

This module formalizes the kernel perturbation expansion framework and odd-girth obstruction
theorems from Section 3 of Natalie Behague, Natasha Morrison, and Jonathan A. Noel,
*Common Pairs of Graphs* (`arXiv:2208.02045`), together with their corollaries from Section 1.

## Main declarations

- `Papers.arxiv_2208_02045.kernelHomDensity_const_add_eq`,
  `Papers.arxiv_2208_02045.homDensity_eq_sum_kernelHomDensity_sub_const`: subgraph expansion of
  a constant-shifted symmetric kernel and its graphon specialization (`lem:expansion`).
- `Papers.arxiv_2208_02045.isCommonPair_iff_forall_expansionExpr_nonneg`: characterization of
  `(p₁, p₂)`-commonality via nonnegativity of `expansionExpr` on kernels bounded between `-p₁`
  and `p₂` (`lem:expansionLem`).
- `Papers.arxiv_2208_02045.kernelHomDensity_scaleDown_eq`: scaling law for `U.scaleDown δ` in
  terms of the number of non-isolated vertices `v(F) - i(F)` (`lem:scaleDown`).
- `Papers.arxiv_2208_02045.kernelHomDensity_eq_mul_of_degree_eq_one_paper`: deletion of a
  degree-one vertex in a `d`-regular kernel (`lem:dregular`).
- `Papers.arxiv_2208_02045.odd_girth_necessary_of_isCommonPair`: necessary condition on the
  girth and shortest-cycle count ratio for `(p₁, p₂)`-commonality when `g(H₂)` is odd (`th:Girth`).
- `Papers.arxiv_2208_02045.commonPair_cycleGraph_odd_iff`: `(C_k, C_k)` is `(p, 1 - p)`-common
  for odd `k ≥ 3` if and only if `p = 1 / 2` (`cor:Girth`).
- `Papers.arxiv_2208_02045.eq_div_add_one_of_isCommonPair_odd_girth`: uniqueness formula for `p`
  when both graphs in a `(p, 1 - p)`-common pair have odd girth (`cor:specificP`).

## Source correspondence

- `common1.tex:904-915` -> `kernelHomDensity_const_add_eq`,
  `homDensity_eq_sum_kernelHomDensity_sub_const`.
- `common1.tex:919-934` ->
  `isCommonPair_iff_forall_expansionExpr_nonneg`.
- `common1.tex:946-959` -> `kernelHomDensity_scaleDown_eq`.
- `common1.tex:975-986` ->
  `kernelHomDensity_eq_mul_of_degree_eq_one_paper`.
- `common1.tex:814-815, 990-1008` ->
  `odd_girth_necessary_of_isCommonPair`.
- `common1.tex:820-823` -> `commonPair_cycleGraph_odd_iff`.
- `common1.tex:1012-1022` ->
  `eq_div_add_one_of_isCommonPair_odd_girth`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_02045

open Finset MeasureTheory Set SimpleGraph
open TauCeti.DenseGraphLimits

open scoped unitInterval

section PerturbationExpansion

/-- Expansion of `kernelHomDensity H W` around a constant shift `p` via the perturbation kernel
`U = W - p` (`lem:expansion`). -/
theorem kernelHomDensity_const_add_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : SymmKernel Ω μ) (p : ℝ) :
    kernelHomDensity H W =
      ∑ E ∈ H.edgeFinset.powerset,
        p ^ (H.edgeFinset.card - E.card) *
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
            (W - SymmKernel.const μ p) := by
  have hW : W = SymmKernel.const μ p + (W - SymmKernel.const μ p) :=
    (add_sub_cancel _ _).symm
  nth_rw 1 [hW]
  exact DenseGraphLimits.kernelHomDensity_const_add H p (W - SymmKernel.const μ p)

/-- Graphon specialization of `lem:expansion`: `homDensity H W` expanded around `p`. -/
theorem homDensity_eq_sum_kernelHomDensity_sub_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon Ω μ) (p : ℝ) :
    homDensity H W =
      ∑ E ∈ H.edgeFinset.powerset,
        p ^ (H.edgeFinset.card - E.card) *
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
            (W.toSymmKernel - SymmKernel.const μ p) := by
  rw [← kernelHomDensity_toSymmKernel]
  exact kernelHomDensity_const_add_eq H W.toSymmKernel p

private lemma card_edgeFinset_pos_of_ne_bot {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H ≠ ⊥) :
    0 < H.edgeFinset.card :=
  Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hH)

private lemma powerset_filter_card_eq_one {α : Type*} [DecidableEq α] (s : Finset α) :
    s.powerset.filter (fun E ↦ E.card = 1) = s.image (fun a ↦ ({a} : Finset α)) := by
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.card_eq_one]
  constructor
  · rintro ⟨hsub, a, rfl⟩
    exact ⟨a, hsub (Finset.mem_singleton_self a), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Finset.singleton_subset_iff.mpr ha, a, rfl⟩

private lemma sum_powerset_filter_le_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {p : ℝ} (hp : p ≠ 0) (hH : H ≠ ⊥)
    (K : SymmKernel I (volume : Measure I)) :
    (∑ E ∈ H.edgeFinset.powerset.filter (fun E ↦ E.card ≤ 1),
      p ^ (H.edgeFinset.card - E.card) *
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
          ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1))) =
      p / (H.edgeFinset.card : ℝ) + K.meanDegree := by
  classical
  have hepos : 0 < H.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hH
  have heR : (H.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hepos.ne'
  have hp_pow : p ^ (H.edgeFinset.card - 1) ≠ 0 := pow_ne_zero _ hp
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (H.edgeFinset.powerset.filter fun E ↦ E.card ≤ 1) (fun E ↦ E.card = 0)
    (fun E ↦ p ^ (H.edgeFinset.card - E.card) *
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
        ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)))
  have hf0 : (H.edgeFinset.powerset.filter fun E ↦ E.card ≤ 1).filter (fun E ↦ E.card = 0) =
      {∅} := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ Finset.empty_subset _, by simp [h]⟩, h⟩⟩
  have hf1 : (H.edgeFinset.powerset.filter fun E ↦ E.card ≤ 1).filter (fun E ↦ ¬ E.card = 0) =
      H.edgeFinset.image (fun e ↦ ({e} : Finset (Sym2 V))) := by
    rw [Finset.filter_filter, ← powerset_filter_card_eq_one H.edgeFinset]
    congr 1
    ext E
    omega
  rw [hf0, hf1, Finset.sum_singleton] at hsplit
  have hterm0 : p ^ (H.edgeFinset.card - (∅ : Finset (Sym2 V)).card) *
      kernelHomDensity (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))) K /
        ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)) =
      p / (H.edgeFinset.card : ℝ) := by
    simp only [Finset.card_empty, Nat.sub_zero, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty,
      kernelHomDensity_bot, mul_one]
    have hpow : p ^ H.edgeFinset.card = p ^ (H.edgeFinset.card - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hepos]
    rw [hpow]
    field_simp [heR, hp_pow]
  have hterm1 : (∑ E ∈ H.edgeFinset.image (fun e ↦ ({e} : Finset (Sym2 V))),
      p ^ (H.edgeFinset.card - E.card) *
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
          ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1))) =
      K.meanDegree := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective (α := Sym2 V) h)]
    have hcongr : ∑ e ∈ H.edgeFinset,
        p ^ (H.edgeFinset.card - ({e} : Finset (Sym2 V)).card) *
          kernelHomDensity (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 V)) : Set (Sym2 V))) K /
            ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)) =
        ∑ _e ∈ H.edgeFinset, K.meanDegree / (H.edgeFinset.card : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hndiag : ¬ e.IsDiag :=
        SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp he)
      rw [Finset.card_singleton, Finset.coe_singleton,
        DenseGraphLimits.kernelHomDensity_fromEdgeSet_singleton hndiag K]
      field_simp [heR, hp_pow]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    field_simp [heR]
  rw [← hsplit, hterm0, hterm1]

private lemma homDensity_div_eq_add_sum_ge_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {p : ℝ} (hp : p ≠ 0) (hH : H ≠ ⊥)
    (W : Graphon I (volume : Measure I)) (K : SymmKernel I (volume : Measure I))
    (hW : W.toSymmKernel = SymmKernel.const volume p + K) :
    homDensity H W / ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)) =
      p / (H.edgeFinset.card : ℝ) + K.meanDegree +
        ∑ E ∈ H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
            ((H.edgeFinset.card : ℝ) * p ^ (E.card - 1)) := by
  classical
  have h1 : homDensity H W =
      ∑ E ∈ H.edgeFinset.powerset,
        p ^ (H.edgeFinset.card - E.card) *
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K := by
    rw [← kernelHomDensity_toSymmKernel, hW]
    exact DenseGraphLimits.kernelHomDensity_const_add H p K
  rw [h1, Finset.sum_div]
  have hsplit := Finset.sum_filter_add_sum_filter_not H.edgeFinset.powerset
    (fun E ↦ E.card ≤ 1)
    (fun E ↦ p ^ (H.edgeFinset.card - E.card) *
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
        ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)))
  have hnot : H.edgeFinset.powerset.filter (fun E ↦ ¬ E.card ≤ 1) =
      H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card) := by
    congr 1
    ext E
    omega
  rw [← hsplit, hnot, sum_powerset_filter_le_one H hp hH K]
  congr 1
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hE
  have hcard_le : E.card ≤ H.edgeFinset.card := Finset.card_le_card hE.1
  have hpow : p ^ (H.edgeFinset.card - 1) =
      p ^ (H.edgeFinset.card - E.card) * p ^ (E.card - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hne : p ^ (H.edgeFinset.card - E.card) ≠ 0 := pow_ne_zero _ hp
  rw [hpow]
  field_simp [hne]

private lemma graphon_add_symmKernel_mem01 {p₁ p₂ : ℝ} (hsum : p₁ + p₂ = 1)
    {U : SymmKernel I (volume : Measure I)}
    (hU : ∀ x y : I, -p₁ ≤ U x y ∧ U x y ≤ p₂) (x y : I) :
    (SymmKernel.const (volume : Measure I) p₁ + U) x y ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [SymmKernel.coe_add, Pi.add_apply, SymmKernel.const_apply]
  exact ⟨by linarith [(hU x y).1], by linarith [(hU x y).2, hsum]⟩

private lemma homDensity_add_compl_div_eq_expansionExpr
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1)
    (hH₁ : H₁ ≠ ⊥) (hH₂ : H₂ ≠ ⊥)
    (W : Graphon I (volume : Measure I)) (U : SymmKernel I (volume : Measure I))
    (hW : W.toSymmKernel = SymmKernel.const (volume : Measure I) p₁ + U) :
    homDensity H₁ W / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
      homDensity H₂ W.compl / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)) =
      (p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ)) +
        expansionExpr H₁ H₂ p₁ p₂ U := by
  classical
  have hWc : W.compl.toSymmKernel = SymmKernel.const (volume : Measure I) p₂ + (-U) := by
    ext x y
    have hxy := congr_fun (DFunLike.congr_fun hW x) y
    simp only [Graphon.coe_toSymmKernel, SymmKernel.coe_add, Pi.add_apply,
      SymmKernel.const_apply] at hxy
    simp only [Graphon.coe_toSymmKernel, Graphon.compl_apply, SymmKernel.coe_add,
      SymmKernel.coe_neg, Pi.add_apply, Pi.neg_apply, SymmKernel.const_apply]
    linarith [hxy, hsum]
  have h1 := homDensity_div_eq_add_sum_ge_two H₁ hp₁.ne' hH₁ W U hW
  have h2 := homDensity_div_eq_add_sum_ge_two H₂ hp₂.ne' hH₂ W.compl (-U) hWc
  rw [SymmKernel.meanDegree_neg] at h2
  have hneg : (∑ E ∈ H₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂))) (-U) /
        ((H₂.edgeFinset.card : ℝ) * p₂ ^ (E.card - 1))) =
      ∑ E ∈ H₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
        (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂))) U /
          ((H₂.edgeFinset.card : ℝ) * p₂ ^ (E.card - 1)) := by
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hsub : E ⊆ H₂.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
    rw [kernelHomDensity_neg, DenseGraphLimits.edgeFinset_fromEdgeSet_of_subset hsub]
  rw [h1, h2, hneg, expansionExpr_def]
  ring

/-- Characterization of `(p₁, p₂)`-commonality via nonnegativity of `expansionExpr` over all
symmetric kernels `U` satisfying `-p₁ ≤ U x y ≤ p₂` (`lem:expansionLem`). -/
theorem isCommonPair_iff_forall_expansionExpr_nonneg
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1)
    (hH₁ : H₁ ≠ ⊥) (hH₂ : H₂ ≠ ⊥) :
    IsCommonPair H₁ H₂ p₁ p₂ ↔
      ∀ U : SymmKernel I (volume : Measure I),
        (∀ x y : I, -p₁ ≤ U x y ∧ U x y ≤ p₂) → 0 ≤ expansionExpr H₁ H₂ p₁ p₂ U := by
  rw [isCommonPair_iff_compl]
  constructor
  · rintro ⟨-, -, -, -, -, hW⟩ U hU
    let W : Graphon I (volume : Measure I) :=
      ⟨SymmKernel.const (volume : Measure I) p₁ + U, graphon_add_symmKernel_mem01 hsum hU⟩
    have hW_eq : W.toSymmKernel = SymmKernel.const (volume : Measure I) p₁ + U := rfl
    have hle := hW W
    rw [homDensity_add_compl_div_eq_expansionExpr H₁ H₂ hp₁ hp₂ hsum hH₁ hH₂ W U hW_eq] at hle
    linarith
  · intro hU
    refine ⟨hp₁, hp₂, hsum, hH₁, hH₂, fun W ↦ ?_⟩
    let U : SymmKernel I (volume : Measure I) :=
      W.toSymmKernel - SymmKernel.const (volume : Measure I) p₁
    have hU_bdd : ∀ x y : I, -p₁ ≤ U x y ∧ U x y ≤ p₂ := fun x y ↦ by
      simp only [U, SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
        SymmKernel.const_apply]
      exact ⟨by linarith [W.nonneg x y], by linarith [W.le_one x y, hsum]⟩
    have hW_eq : W.toSymmKernel = SymmKernel.const (volume : Measure I) p₁ + U :=
      (add_sub_cancel _ _).symm
    rw [homDensity_add_compl_div_eq_expansionExpr H₁ H₂ hp₁ hp₂ hsum hH₁ hH₂ W U hW_eq]
    linarith [hU U hU_bdd]

end PerturbationExpansion

section ScalingAndRegularity

/-- Dilation scaling formula `t(F, U^δ) = δ^(v(F) - i(F)) * t(F, U)` (`lem:scaleDown`). -/
theorem kernelHomDensity_scaleDown_eq {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U : SymmKernel I (volume : Measure I)) (δ : I) :
    kernelHomDensity F (U.scaleDown δ) =
      (δ : ℝ) ^ (Fintype.card V - {v : V | ∀ u, ¬ F.Adj v u}.ncard) *
        kernelHomDensity F U := by
  classical
  have hcompl : {v : V | ∀ u, ¬ F.Adj v u} = F.supportᶜ := by
    ext v
    simp [SimpleGraph.mem_support]
  have hsum : F.support.ncard + F.supportᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl F.support, Nat.card_eq_fintype_card]
  have hsupp : Fintype.card F.support = F.support.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcard : Fintype.card F.support = Fintype.card V - {v : V | ∀ u, ¬ F.Adj v u}.ncard := by
    rw [hcompl]
    omega
  rw [← hcard]
  exact DenseGraphLimits.kernelHomDensity_scaleDown F U δ

/-- Degree-one vertex elimination in a `d`-regular kernel (`lem:dregular`). -/
theorem kernelHomDensity_eq_mul_of_degree_eq_one_paper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {K : SymmKernel Ω μ} {d : ℝ}
    (hK : K.IsRegularOf d) {w : V} (hw : F.degree w = 1) :
    kernelHomDensity F K = d * kernelHomDensity (F.induce ({w}ᶜ : Set V)) K :=
  DenseGraphLimits.kernelHomDensity_eq_mul_of_degree_eq_one F hK hw

end ScalingAndRegularity

section OddGirthObstructions

private lemma cycleCount_pos_of_egirth_eq {V : Type*} [Fintype V]
    {H : SimpleGraph V} {k : ℕ} (hg : H.egirth = k) :
    0 < H.cycleCount k := by
  have hnot : ¬ H.IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top]
    simp [hg]
  obtain ⟨a, w, hw, hwg⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot
  have hlen : w.length = k := Nat.cast_injective (hwg.symm.trans hg)
  rw [SimpleGraph.cycleCount_def, Finset.card_pos]
  refine ⟨SimpleCycle.ofWalk w hw, ?_⟩
  rw [SimpleGraph.mem_cyclesOfLength, SimpleCycle.length_ofWalk, hlen]

private lemma cycleCount_eq_zero_of_lt_egirth {V : Type*} [Fintype V]
    {H : SimpleGraph V} {k : ℕ} (hlt : (k : ℕ∞) < H.egirth) :
    H.cycleCount k = 0 := by
  rw [SimpleGraph.cycleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro γ hγ
  obtain ⟨a, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleGraph.mem_cyclesOfLength, SimpleCycle.length_ofWalk] at hγ
  have hle : H.egirth ≤ k := hγ ▸ hw.egirth_le_length
  exact not_lt_of_ge hle hlt

private lemma card_nonAcyclicEdgeSubsets_eq_cycleCount {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℕ∞) ≤ H.egirth) :
    (H.nonAcyclicEdgeSubsets k).card = H.cycleCount k := by
  classical
  rw [SimpleGraph.nonAcyclicEdgeSubsets_eq_image_cyclesOfLength H hk3 hk,
    Finset.card_image_of_injective _ (fun _ _ h ↦ SimpleCycle.ext h),
    SimpleGraph.cycleCount_def]

private lemma nonAcyclicEdgeSubsets_subset_powerset_ge_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℕ∞) ≤ H.egirth) :
    H.nonAcyclicEdgeSubsets k ⊆ H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card) := by
  intro E hE
  rw [SimpleGraph.mem_nonAcyclicEdgeSubsets] at hE
  have hcard : E.card = k :=
    (SimpleGraph.iso_cycleGraph_of_card_support_le_egirth hk3 hk hE.1 hE.2.1 hE.2.2).1
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨hE.1, ?_⟩
  omega

private lemma card_support_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    Fintype.card (SimpleGraph.cycleGraph k).support = k := by
  have : NeZero k := ⟨by omega⟩
  have huniv : (SimpleGraph.cycleGraph k).support = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun i ↦ ?_
    exact ⟨i + 1, TauCeti.cycleGraph_adj_add_one hk i⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, huniv, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma kernelHomDensity_fromEdgeSet_nonAcyclic {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k)
    (hk : (k : ℕ∞) ≤ H.egirth) {E : Finset (Sym2 V)} (hE : E ∈ H.nonAcyclicEdgeSubsets k)
    {q : ℝ} (δ : I) :
    E.card = k ∧
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) =
        -(q ^ k * (δ : ℝ) ^ k) := by
  classical
  rw [SimpleGraph.mem_nonAcyclicEdgeSubsets] at hE
  obtain ⟨hEcard, -, ⟨φ⟩⟩ :=
    SimpleGraph.iso_cycleGraph_of_card_support_le_egirth hk3 hk hE.1 hE.2.1 hE.2.2
  refine ⟨hEcard, ?_⟩
  let B := DenseGraphLimits.halfIntervalAlternatingKernel
  let U : SymmKernel I (volume : Measure I) := q • B.scaleDown δ
  let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have h1 : kernelHomDensity F U = kernelHomDensity (SimpleGraph.cycleGraph k) U := by
    rw [← DenseGraphLimits.kernelHomDensity_induce_support F U]
    exact kernelHomDensity_eq_of_iso φ.symm U
  rw [h1]
  have hU : kernelHomDensity (SimpleGraph.cycleGraph k) U =
      q ^ (SimpleGraph.cycleGraph k).edgeFinset.card *
        ((δ : ℝ) ^ Fintype.card (SimpleGraph.cycleGraph k).support *
          kernelHomDensity (SimpleGraph.cycleGraph k) B) := by
    dsimp only [U]
    rw [kernelHomDensity_smul, DenseGraphLimits.kernelHomDensity_scaleDown]
  rw [hU, SimpleGraph.card_edgeFinset_cycleGraph hk3, card_support_cycleGraph hk3,
    DenseGraphLimits.kernelHomDensity_cycleGraph_halfIntervalAlternatingKernel hk3,
    hk_odd.neg_one_pow]
  ring

private lemma abs_kernelHomDensity_fromEdgeSet_le_of_notMem
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} {E : Finset (Sym2 V)} (hE : E ∈ H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card))
    (hnot : E ∉ H.nonAcyclicEdgeSubsets k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : I) :
    |kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
      (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ)| ≤
      (δ : ℝ) ^ (k + 1) := by
  classical
  rw [Finset.mem_filter, Finset.mem_powerset] at hE
  let B := DenseGraphLimits.halfIntervalAlternatingKernel
  let U : SymmKernel I (volume : Measure I) := q • B.scaleDown δ
  let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  by_cases hacyc : F.IsAcyclic
  · have hFbot : F ≠ ⊥ := by
      intro hbot
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
      have hndiag : ¬ e.IsDiag :=
        SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hE.1 he))
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.IsDiag] using hndiag
        have hadj : F.Adj a b := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨he, hab⟩
        rw [hbot] at hadj
        exact hadj
    have hUreg : U.IsRegularOf 0 := by
      simpa [U, mul_zero] using
        (DenseGraphLimits.isRegularOf_zero_halfIntervalAlternatingKernel.scaleDown δ).smul q
    have hz : kernelHomDensity F U = 0 :=
      DenseGraphLimits.kernelHomDensity_eq_zero_of_isRegularOf_zero_of_isAcyclic hUreg hacyc hFbot
    rw [hz, abs_zero]
    exact pow_nonneg δ.2.1 _
  · have hlt : k < F.support.ncard := by
      by_contra! hle
      exact hnot ((SimpleGraph.mem_nonAcyclicEdgeSubsets H k E).mpr ⟨hE.1, hle, hacyc⟩)
    have hval : kernelHomDensity F U =
        q ^ F.edgeFinset.card *
          ((δ : ℝ) ^ F.support.ncard * kernelHomDensity F B) := by
      dsimp only [U]
      rw [kernelHomDensity_smul, DenseGraphLimits.kernelHomDensity_scaleDown,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      convert rfl
    rw [hval, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _),
      abs_of_nonneg (pow_nonneg δ.2.1 _)]
    have hq_le : q ^ F.edgeFinset.card ≤ 1 := pow_le_one₀ hq0 hq1
    have hB_le : |kernelHomDensity F B| ≤ 1 :=
      DenseGraphLimits.abs_kernelHomDensity_le_one F
        DenseGraphLimits.abs_halfIntervalAlternatingKernel_le_one
    have hδ_le : (δ : ℝ) ^ F.support.ncard ≤ (δ : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one δ.2.1 δ.2.2 hlt
    calc q ^ F.edgeFinset.card * ((δ : ℝ) ^ F.support.ncard * |kernelHomDensity F B|)
        ≤ 1 * ((δ : ℝ) ^ (k + 1) * 1) :=
          mul_le_mul hq_le (mul_le_mul hδ_le hB_le (abs_nonneg _) (pow_nonneg δ.2.1 _))
            (mul_nonneg (pow_nonneg δ.2.1 _) (abs_nonneg _)) zero_le_one
      _ = (δ : ℝ) ^ (k + 1) := by ring

private lemma sum_left_expansion_le {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k)
    (hk₁ : (k : ℕ∞) ≤ G₁.egirth) {q₁ q : ℝ} (hq₁ : 0 < q₁) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hG₁ : G₁ ≠ ⊥) (δ : I) :
    (∑ E ∈ G₁.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₁)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1))) ≤
      -(G₁.cycleCount k : ℝ) * (q ^ k * (δ : ℝ) ^ k) /
          ((G₁.edgeFinset.card : ℝ) * q₁ ^ (k - 1)) +
        (δ : ℝ) ^ (k + 1) *
          ∑ E ∈ (G₁.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)) \
              G₁.nonAcyclicEdgeSubsets k,
            1 / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1)) := by
  classical
  let S₁ := G₁.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)
  let N₁ := G₁.nonAcyclicEdgeSubsets k
  have hsub : N₁ ⊆ S₁ := nonAcyclicEdgeSubsets_subset_powerset_ge_two G₁ hk3 hk₁
  rw [← Finset.sum_sdiff hsub, add_comm]
  have hepos : 0 < G₁.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hG₁
  have hN₁ : (∑ E ∈ N₁,
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₁)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1))) =
      -(G₁.cycleCount k : ℝ) * (q ^ k * (δ : ℝ) ^ k) /
        ((G₁.edgeFinset.card : ℝ) * q₁ ^ (k - 1)) := by
    have hcongr : ∑ E ∈ N₁,
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₁)))
          (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
          ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1)) =
        ∑ _E ∈ N₁, -(q ^ k * (δ : ℝ) ^ k) / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (k - 1)) := by
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      obtain ⟨hEc, hdens⟩ := kernelHomDensity_fromEdgeSet_nonAcyclic hk3 hk_odd hk₁ hE δ
      rw [hEc, hdens]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      card_nonAcyclicEdgeSubsets_eq_cycleCount G₁ hk3 hk₁]
    ring
  have hrest : (∑ E ∈ S₁ \ N₁,
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₁)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1))) ≤
      (δ : ℝ) ^ (k + 1) * ∑ E ∈ S₁ \ N₁,
        1 / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun E hE ↦ ?_
    rw [Finset.mem_sdiff] at hE
    have hden : 0 < (G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1) := by positivity
    have habs := abs_kernelHomDensity_fromEdgeSet_le_of_notMem hE.1 hE.2 hq0 hq1 δ
    have hle := (abs_le.mp habs).2
    calc kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₁)))
          (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
          ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1))
        ≤ (δ : ℝ) ^ (k + 1) / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1)) :=
          div_le_div_of_nonneg_right hle hden.le
      _ = (δ : ℝ) ^ (k + 1) * (1 / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1))) := by
          ring
  rw [hN₁]
  exact add_le_add_right hrest _

private lemma sum_right_expansion_le {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k)
    (hk₂ : (k : ℕ∞) ≤ G₂.egirth) {q₂ q : ℝ} (hq₂ : 0 < q₂) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hG₂ : G₂ ≠ ⊥) (δ : I) :
    (∑ E ∈ G₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
      (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1))) ≤
      (G₂.cycleCount k : ℝ) * (q ^ k * (δ : ℝ) ^ k) /
          ((G₂.edgeFinset.card : ℝ) * q₂ ^ (k - 1)) +
        (δ : ℝ) ^ (k + 1) *
          ∑ E ∈ (G₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)) \
              G₂.nonAcyclicEdgeSubsets k,
            1 / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1)) := by
  classical
  let S₂ := G₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)
  let N₂ := G₂.nonAcyclicEdgeSubsets k
  have hsub : N₂ ⊆ S₂ := nonAcyclicEdgeSubsets_subset_powerset_ge_two G₂ hk3 hk₂
  rw [← Finset.sum_sdiff hsub, add_comm]
  have hepos : 0 < G₂.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hG₂
  have hN₂ : (∑ E ∈ N₂,
      (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1))) =
      (G₂.cycleCount k : ℝ) * (q ^ k * (δ : ℝ) ^ k) /
        ((G₂.edgeFinset.card : ℝ) * q₂ ^ (k - 1)) := by
    have hcongr : ∑ E ∈ N₂,
        (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂)))
          (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
          ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1)) =
        ∑ _E ∈ N₂, (q ^ k * (δ : ℝ) ^ k) / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (k - 1)) := by
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      obtain ⟨hEc, hdens⟩ := kernelHomDensity_fromEdgeSet_nonAcyclic hk3 hk_odd hk₂ hE δ
      rw [hEc, hdens, hk_odd.neg_one_pow]
      ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      card_nonAcyclicEdgeSubsets_eq_cycleCount G₂ hk3 hk₂]
    ring
  have hrest : (∑ E ∈ S₂ \ N₂,
      (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1))) ≤
      (δ : ℝ) ^ (k + 1) * ∑ E ∈ S₂ \ N₂,
        1 / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun E hE ↦ ?_
    rw [Finset.mem_sdiff] at hE
    have hden : 0 < (G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1) := by positivity
    have habs := abs_kernelHomDensity_fromEdgeSet_le_of_notMem hE.1 hE.2 hq0 hq1 δ
    have hmul : |(-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ)| ≤
        (δ : ℝ) ^ (k + 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact habs
    calc (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂)))
          (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
          ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1))
        ≤ (δ : ℝ) ^ (k + 1) / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1)) :=
          div_le_div_of_nonneg_right (abs_le.mp hmul).2 hden.le
      _ = (δ : ℝ) ^ (k + 1) * (1 / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1))) := by
          ring
  rw [hN₂]
  exact add_le_add_right hrest _

private lemma false_of_isCommonPair_of_odd_egirth_lt
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {q₁ q₂ : ℝ}
    (hcomm : IsCommonPair G₁ G₂ q₁ q₂)
    {k : ℕ} (hk_odd : Odd k) (hg₁ : G₁.egirth = k) (hg₂ : (k : ℕ∞) ≤ G₂.egirth)
    (hgt : (G₂.cycleCount k : ℝ) / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (k - 1)) <
      (G₁.cycleCount k : ℝ) / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (k - 1))) : False := by
  classical
  have hq₁ : 0 < q₁ := hcomm.pos_left
  have hq₂ : 0 < q₂ := hcomm.pos_right
  have hsum : q₁ + q₂ = 1 := hcomm.add_eq_one
  have hG₁ : G₁ ≠ ⊥ := hcomm.ne_bot_left
  have hG₂ : G₂ ≠ ⊥ := hcomm.ne_bot_right
  have hk3 : 3 ≤ k := by
    have h3 : (3 : ℕ∞) ≤ G₁.egirth := SimpleGraph.three_le_egirth
    rw [hg₁] at h3
    exact Nat.cast_le.mp h3
  have hk₁ : (k : ℕ∞) ≤ G₁.egirth := by rw [hg₁]
  let q : ℝ := min q₁ q₂
  have hq_pos : 0 < q := lt_min hq₁ hq₂
  have hq_le1 : q ≤ 1 := by
    have hq₁_le : q₁ ≤ 1 := by linarith
    exact (min_le_left _ _).trans hq₁_le
  let D : ℝ := q ^ k *
    ((G₁.cycleCount k : ℝ) / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (k - 1)) -
      (G₂.cycleCount k : ℝ) / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (k - 1)))
  have hD : 0 < D := mul_pos (pow_pos hq_pos k) (sub_pos.mpr hgt)
  let M : ℝ :=
    (∑ E ∈ (G₁.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)) \
        G₁.nonAcyclicEdgeSubsets k,
      1 / ((G₁.edgeFinset.card : ℝ) * q₁ ^ (E.card - 1))) +
    ∑ E ∈ (G₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)) \
        G₂.nonAcyclicEdgeSubsets k,
      1 / ((G₂.edgeFinset.card : ℝ) * q₂ ^ (E.card - 1))
  have hM : 0 ≤ M := by
    refine add_nonneg (Finset.sum_nonneg fun E _ ↦ ?_) (Finset.sum_nonneg fun E _ ↦ ?_) <;>
      positivity
  let δ₀ : ℝ := min (1 / 2) (D / (2 * (M + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hD (by positivity))
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let δ : I := ⟨δ₀, hδ₀_pos.le, hδ₀_le1⟩
  let U : SymmKernel I (volume : Measure I) :=
    q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ
  have hU_bdd : ∀ x y : I, -q₁ ≤ U x y ∧ U x y ≤ q₂ := fun x y ↦ by
    have hB : |DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ x y| ≤ 1 :=
      SymmKernel.abs_scaleDown_le zero_le_one
        DenseGraphLimits.abs_halfIntervalAlternatingKernel_le_one δ x y
    have hUabs : |U x y| ≤ q := by
      change |q * DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ x y| ≤ q
      rw [abs_mul, abs_of_nonneg hq_pos.le]
      exact (mul_le_of_le_one_right hq_pos.le hB)
    have hq_le_q1 : q ≤ q₁ := min_le_left _ _
    have hq_le_q2 : q ≤ q₂ := min_le_right _ _
    exact ⟨by linarith [(abs_le.mp hUabs).1], by linarith [(abs_le.mp hUabs).2]⟩
  have hexp_nonneg : 0 ≤ expansionExpr G₁ G₂ q₁ q₂ U :=
    (isCommonPair_iff_forall_expansionExpr_nonneg G₁ G₂ hq₁ hq₂ hsum hG₁ hG₂).mp hcomm U hU_bdd
  have hL := sum_left_expansion_le G₁ hk3 hk_odd hk₁ hq₁ hq_pos.le hq_le1 hG₁ δ
  have hR := sum_right_expansion_le G₂ hk3 hk_odd hg₂ hq₂ hq_pos.le hq_le1 hG₂ δ
  have hexp_le : expansionExpr G₁ G₂ q₁ q₂ U ≤
      (δ : ℝ) ^ k * (M * (δ : ℝ) - D) := by
    rw [expansionExpr_def]
    have hcomb := add_le_add hL hR
    refine hcomb.trans_eq ?_
    dsimp only [D, M]
    rw [pow_succ']
    ring
  have hMδ : M * (δ : ℝ) < D := by
    have hδ_le : (δ : ℝ) ≤ D / (2 * (M + 1)) := min_le_right _ _
    have h1 : M * (δ : ℝ) ≤ M * (D / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hδ_le hM
    have h2 : M * (D / (2 * (M + 1))) < D := by
      have hM1 : (0 : ℝ) < M + 1 := by linarith
      calc M * (D / (2 * (M + 1)))
          < (M + 1) * (D / (2 * (M + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hD (by positivity))
        _ = D / 2 := by field_simp [hM1.ne']
        _ < D := by linarith
    exact h1.trans_lt h2
  have hneg : (δ : ℝ) ^ k * (M * (δ : ℝ) - D) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hδ₀_pos k) (sub_neg.mpr hMδ)
  linarith

/-- Necessary condition on odd girth and shortest-cycle counts for `(p₁, p₂)`-commonality
(`th:Girth`). -/
theorem odd_girth_necessary_of_isCommonPair
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {p₁ p₂ : ℝ}
    (hcomm : IsCommonPair H₁ H₂ p₁ p₂) (hodd : H₂.egirth ≠ ⊤ ∧ Odd H₂.girth) :
    H₁.egirth < H₂.egirth ∨
      (H₁.egirth = H₂.egirth ∧ ∃ k : ℕ, H₁.egirth = k ∧
        (H₁.cycleCount k : ℝ) / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (k - 1)) =
          (H₂.cycleCount k : ℝ) / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (k - 1))) := by
  have hnot2 : ¬ H₂.IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top]
    exact hodd.1
  have heg2 : H₂.egirth = H₂.girth := SimpleGraph.egirth_eq_coe_girth_of_not_isAcyclic hnot2
  rcases lt_trichotomy H₁.egirth H₂.egirth with hlt | heq | hgt
  · exact Or.inl hlt
  · right
    refine ⟨heq, H₂.girth, heq.trans heg2, ?_⟩
    rcases lt_trichotomy
        ((H₂.cycleCount H₂.girth : ℝ) / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.girth - 1)))
        ((H₁.cycleCount H₂.girth : ℝ) / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₂.girth - 1))) with
        hgtR | heqR | hltR
    · exact False.elim (false_of_isCommonPair_of_odd_egirth_lt hcomm hodd.2 (heq.trans heg2)
        (by rw [heg2]) hgtR)
    · exact heqR.symm
    · exact False.elim (false_of_isCommonPair_of_odd_egirth_lt
        ((isCommonPair_symm _ _ _ _).mp hcomm) hodd.2 heg2 (by rw [heq, heg2]) hltR)
  · exfalso
    have hlt_le : (H₂.girth : ℕ∞) ≤ H₁.egirth := by
      rw [← heg2]
      exact hgt.le
    have hc1 : H₁.cycleCount H₂.girth = 0 :=
      cycleCount_eq_zero_of_lt_egirth (by rwa [← heg2])
    have hc2 : 0 < H₂.cycleCount H₂.girth := cycleCount_pos_of_egirth_eq heg2
    have he2 : 0 < H₂.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hcomm.ne_bot_right
    have hp2 : 0 < p₂ := hcomm.pos_right
    have hgtR : (H₁.cycleCount H₂.girth : ℝ) /
        ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₂.girth - 1)) <
        (H₂.cycleCount H₂.girth : ℝ) /
          ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.girth - 1)) := by
      rw [hc1, Nat.cast_zero, zero_div]
      positivity
    exact false_of_isCommonPair_of_odd_egirth_lt ((isCommonPair_symm _ _ _ _).mp hcomm) hodd.2
      heg2 hlt_le hgtR

/-- For odd `k ≥ 3`, `(C_k, C_k)` is `(p, 1 - p)`-common if and only if `p = 1 / 2`
(`cor:Girth`). -/
theorem commonPair_cycleGraph_odd_iff {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (p : ℝ) :
    IsCommonPair (SimpleGraph.cycleGraph k) (SimpleGraph.cycleGraph k) p (1 - p) ↔
      p = 1 / 2 := by
  have he_card : (SimpleGraph.cycleGraph k).edgeFinset.card = k :=
    SimpleGraph.card_edgeFinset_cycleGraph hk
  have hne_bot : SimpleGraph.cycleGraph k ≠ ⊥ := by
    intro hbot
    have h0 : (SimpleGraph.cycleGraph k).edgeFinset = ∅ :=
      SimpleGraph.edgeFinset_eq_empty.mpr hbot
    rw [h0, Finset.card_empty] at he_card
    omega
  constructor
  · intro hcomm
    have heg : (SimpleGraph.cycleGraph k).egirth = k :=
      SimpleGraph.egirth_cycleGraph_of_three_le hk
    have hgr : (SimpleGraph.cycleGraph k).girth = k :=
      SimpleGraph.girth_cycleGraph_of_three_le hk
    have hodd' : (SimpleGraph.cycleGraph k).egirth ≠ ⊤ ∧
        Odd (SimpleGraph.cycleGraph k).girth := by
      rw [heg, hgr]
      exact ⟨ENat.natCast_ne_top k, hodd⟩
    have hnec := odd_girth_necessary_of_isCommonPair (SimpleGraph.cycleGraph k)
      (SimpleGraph.cycleGraph k) hcomm hodd'
    rcases hnec with hlt | ⟨-, m, hm, hrat⟩
    · exact False.elim ((lt_irrefl _) hlt)
    · have hmk : m = k := Nat.cast_injective (hm.symm.trans heg)
      subst hmk
      have hcpos : 0 < (SimpleGraph.cycleGraph m).cycleCount m :=
        cycleCount_pos_of_egirth_eq heg
      have hc_ne : ((SimpleGraph.cycleGraph m).cycleCount m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hcpos.ne'
      have he_ne : ((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) ≠ 0 := by
        rw [he_card]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hp0 : 0 < p := hcomm.pos_left
      have h1p0 : 0 < 1 - p := hcomm.pos_right
      have hden1 : ((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) * p ^ (m - 1) ≠ 0 := by
        positivity
      have hden2 : ((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) * (1 - p) ^ (m - 1) ≠ 0 := by
        positivity
      rw [div_eq_div_iff hden1 hden2] at hrat
      have hpow : p ^ (m - 1) = (1 - p) ^ (m - 1) := by
        have hmul : ((SimpleGraph.cycleGraph m).cycleCount m : ℝ) *
            ((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) * (1 - p) ^ (m - 1) =
            ((SimpleGraph.cycleGraph m).cycleCount m : ℝ) *
              ((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) * p ^ (m - 1) := by
          calc ((SimpleGraph.cycleGraph m).cycleCount m : ℝ) *
                ((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) * (1 - p) ^ (m - 1)
              = ((SimpleGraph.cycleGraph m).cycleCount m : ℝ) *
                  (((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) * (1 - p) ^ (m - 1)) := by
                ring
            _ = ((SimpleGraph.cycleGraph m).cycleCount m : ℝ) *
                  (((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) * p ^ (m - 1)) := hrat
            _ = _ := by ring
        have hcoef : ((SimpleGraph.cycleGraph m).cycleCount m : ℝ) *
            ((SimpleGraph.cycleGraph m).edgeFinset.card : ℝ) ≠ 0 := mul_ne_zero hc_ne he_ne
        exact (mul_left_cancel₀ hcoef hmul).symm
      have hm1 : m - 1 ≠ 0 := by omega
      have hp1p : p = 1 - p :=
        (pow_left_inj₀ hp0.le h1p0.le hm1).mp hpow
      linarith
  · rintro rfl
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, isCommonPair_half_self_iff_isCommon _ hne_bot]
    exact SimpleGraph.isCommon_cycleGraph hk

/-- Uniqueness of the weight `p` when both graphs in a `(p, 1 - p)`-common pair have odd girth
(`cor:specificP`). -/
theorem eq_div_add_one_of_isCommonPair_odd_girth
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hodd₁ : H₁.egirth ≠ ⊤ ∧ Odd H₁.girth) (hodd₂ : H₂.egirth ≠ ⊤ ∧ Odd H₂.girth)
    {k : ℕ} (hk : k = H₁.girth) {p : ℝ} (hp : IsCommonPair H₁ H₂ p (1 - p)) :
    H₂.girth = k ∧
      p = 1 / ((((H₂.cycleCount k : ℝ) * (H₁.edgeFinset.card : ℝ)) /
        ((H₁.cycleCount k : ℝ) * (H₂.edgeFinset.card : ℝ))) ^ ((1 : ℝ) / ((k : ℝ) - 1)) + 1) := by
  have hnot1 : ¬ H₁.IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top]
    exact hodd₁.1
  have hnot2 : ¬ H₂.IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top]
    exact hodd₂.1
  have heg1 : H₁.egirth = H₁.girth := SimpleGraph.egirth_eq_coe_girth_of_not_isAcyclic hnot1
  have heg2 : H₂.egirth = H₂.girth := SimpleGraph.egirth_eq_coe_girth_of_not_isAcyclic hnot2
  have h1 := odd_girth_necessary_of_isCommonPair H₁ H₂ hp hodd₂
  have h2 := odd_girth_necessary_of_isCommonPair H₂ H₁ ((isCommonPair_symm _ _ _ _).mp hp) hodd₁
  have heq_eg : H₁.egirth = H₂.egirth := by
    rcases h1 with hlt1 | ⟨heq1, -⟩
    · rcases h2 with hlt2 | ⟨heq2, -⟩
      · exact False.elim (lt_asymm hlt1 hlt2)
      · exact False.elim (hlt1.ne heq2.symm)
    · exact heq1
  have hk_eq2 : H₂.girth = k := by
    rw [hk]
    exact Nat.cast_injective (heg2.symm.trans (heq_eg.symm.trans heg1))
  refine ⟨hk_eq2, ?_⟩
  rcases h1 with hlt1 | ⟨-, m, hm, hrat⟩
  · exact False.elim (hlt1.ne heq_eg)
  · have hmk : m = k := by
      rw [hk]
      exact Nat.cast_injective (hm.symm.trans heg1)
    subst hmk
    have hm3 : 3 ≤ m := by
      rw [hk]
      exact SimpleGraph.three_le_girth hnot1
    have hc1 : 0 < H₁.cycleCount m :=
      cycleCount_pos_of_egirth_eq (by rw [heg1, ← hk])
    have hc2 : 0 < H₂.cycleCount m :=
      cycleCount_pos_of_egirth_eq (by rw [heg2, hk_eq2])
    have he1 : 0 < H₁.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hp.ne_bot_left
    have he2 : 0 < H₂.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hp.ne_bot_right
    have hp0 : 0 < p := hp.pos_left
    have h1p0 : 0 < 1 - p := hp.pos_right
    have hden1 : (H₁.edgeFinset.card : ℝ) * p ^ (m - 1) ≠ 0 := by positivity
    have hden2 : (H₂.edgeFinset.card : ℝ) * (1 - p) ^ (m - 1) ≠ 0 := by positivity
    rw [div_eq_div_iff hden1 hden2] at hrat
    have hpow_eq : ((1 - p) / p) ^ (m - 1) =
        ((H₂.cycleCount m : ℝ) * (H₁.edgeFinset.card : ℝ)) /
          ((H₁.cycleCount m : ℝ) * (H₂.edgeFinset.card : ℝ)) := by
      rw [div_pow]
      have hne_p : p ^ (m - 1) ≠ 0 := pow_ne_zero _ hp0.ne'
      have hne_c1 : (H₁.cycleCount m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc1.ne'
      have hne_e2 : (H₂.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he2.ne'
      rw [div_eq_div_iff hne_p (mul_ne_zero hne_c1 hne_e2)]
      calc (1 - p) ^ (m - 1) * ((H₁.cycleCount m : ℝ) * (H₂.edgeFinset.card : ℝ))
          = (H₁.cycleCount m : ℝ) * ((H₂.edgeFinset.card : ℝ) * (1 - p) ^ (m - 1)) := by ring
        _ = (H₂.cycleCount m : ℝ) * ((H₁.edgeFinset.card : ℝ) * p ^ (m - 1)) := hrat
        _ = _ := by ring
    have hx0 : 0 ≤ (1 - p) / p := div_nonneg h1p0.le hp0.le
    have hm1_cast : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < m - 1 := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hα : ((((H₂.cycleCount m : ℝ) * (H₁.edgeFinset.card : ℝ)) /
        ((H₁.cycleCount m : ℝ) * (H₂.edgeFinset.card : ℝ))) ^ ((1 : ℝ) / ((m : ℝ) - 1))) =
        (1 - p) / p := by
      rw [← hpow_eq, hm1_cast, one_div, ← Real.rpow_natCast ((1 - p) / p) (m - 1)]
      exact Real.rpow_rpow_inv hx0 hm1_ne
    rw [hα]
    field_simp [hp0.ne']
    ring

end OddGirthObstructions

end Papers.arxiv_2208_02045
