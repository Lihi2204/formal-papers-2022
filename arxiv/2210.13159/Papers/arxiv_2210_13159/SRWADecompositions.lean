module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_13159.SRWARuntime

/-!
# SRWA Expected Runtime Decompositions (Sound Fixed-`L` Identities)

Expected runtime random variables `ER_L`, conditional probability/expectation notation, total
expectation and chain-rule factorizations in Sections 4.2 and Appendix A.1 under fixed `L`.

## Main declarations

- `srwaER`, `srwaERUniform`, `srwaERCond`, `probL`, `probLCond`, `ERL`, `ERLCond`,
  `erL_eq_sum_init`, `erLCond_alpha_eq_tsum_firstSel_add_neverSel`, `infCase_eq_tsum_prob_mul`,
  `expression_eq_cond_prob_mul_prod`, `srwaERCond_firstSel_walkAt_flipAt`,
  `finiteCase_fixedL_recursion`.

## Source correspondence

`main.tex`: `\label{def:ERLEingefuehrt}`, `\label{not:ERLmitZusatz}`,
`\label{not:PLmitZusatz}`, `\label{eq:FirstApplicationOfLTE}`,
`\label{eq:SplittingERAlphaWithLTE}`, `\label{lem:StepOneLemma}`,
`\label{eq:ResultOfExpressionCalElone}`, `\label{prop:StatetheProp}`.

## Formalization notes

See `Papers/arxiv-2210.13159/README.md` (`## Formalization Notes` and `## Refuted Key Results`),
`Papers/arxiv-2210.13159/SRWADisproofsInfinite.lean`, and
`Papers/arxiv-2210.13159/SRWADisproofsFinite.lean`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section DecompositionTheorems

variable {n : ℕ}

/-- Expected runtime (`ℝ≥0∞`) of SRWA on `G` started from initial assignment `α`. -/
def srwaER (G : CNFFormula n) (hG : SatisfiableCNF G) (α : Fin n → Bool) : ℝ≥0∞ :=
  ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG α)
lemma srwaER_def (G : CNFFormula n) (hG : SatisfiableCNF G) (α : Fin n → Bool) :
    srwaER G hG α = ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG α) := by rw [srwaER]
@[simp] lemma srwaER_apply (G : CNFFormula n) (hG : SatisfiableCNF G) (α : Fin n → Bool) :
    srwaER G hG α = ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG α) := by rw [srwaER_def]

lemma srwaER_eq_zero_of_evalCNF_true (G : CNFFormula n) (hG : SatisfiableCNF G)
    {α : Fin n → Bool} (hsat : evalCNF G α = true) : srwaER G hG α = 0 := by
  rw [srwaER_apply, srwaPathLaw_of_evalCNF_true G hG hsat, lintegral_dirac]
  exact (srwaFlipsReal_eq_coe
    (srwaFlips_eq_zero_of_evalCNF_true (ω := fun _ ↦ ⟨α, none⟩) hsat)).trans Nat.cast_zero

/-- Expected runtime (`ℝ≥0∞`) of SRWA on `G` from a uniformly random initial assignment. -/
def srwaERUniform (G : CNFFormula n) (hG : SatisfiableCNF G) : ℝ≥0∞ :=
  ∫⁻ ω, srwaFlipsReal G ω ∂(srwaUniformPathLaw G hG)
lemma srwaERUniform_def (G : CNFFormula n) (hG : SatisfiableCNF G) :
    srwaERUniform G hG = ∫⁻ ω, srwaFlipsReal G ω ∂(srwaUniformPathLaw G hG) := by
  rw [srwaERUniform]
@[simp] lemma srwaERUniform_apply (G : CNFFormula n) (hG : SatisfiableCNF G) :
    srwaERUniform G hG = ∫⁻ ω, srwaFlipsReal G ω ∂(srwaUniformPathLaw G hG) := by
  rw [srwaERUniform_def]

/-- Conditional expected runtime (`ℝ≥0∞`) of SRWA on `G` given event `E`. -/
def srwaERCond (G : CNFFormula n) (hG : SatisfiableCNF G) (E : Set (ℕ → SRWAState n)) :
    ℝ≥0∞ :=
  ∫⁻ ω, srwaFlipsReal G ω ∂((srwaUniformPathLaw G hG)[|E])
lemma srwaERCond_def (G : CNFFormula n) (hG : SatisfiableCNF G) (E : Set (ℕ → SRWAState n)) :
    srwaERCond G hG E = ∫⁻ ω, srwaFlipsReal G ω ∂((srwaUniformPathLaw G hG)[|E]) := by
  rw [srwaERCond]
@[simp] lemma srwaERCond_apply (G : CNFFormula n) (hG : SatisfiableCNF G)
    (E : Set (ℕ → SRWAState n)) :
    srwaERCond G hG E = ∫⁻ ω, srwaFlipsReal G ω ∂((srwaUniformPathLaw G hG)[|E]) := by
  rw [srwaERCond_def]

lemma srwaERCond_initEvent (G : CNFFormula n) (hG : SatisfiableCNF G) (α : Fin n → Bool) :
    srwaERCond G hG (initEvent α) = srwaER G hG α := by
  rw [srwaERCond_apply, srwaUniformPathLaw_cond_initEvent, srwaER_apply]

/-- Random probability `P_L(E)` under SRWA on `F ∪ Lrv ω`. -/
def probL (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (E : CNFFormula n → Set (ℕ → SRWAState n))
    (ω : Ω) : ℝ≥0∞ :=
  srwaUniformPathLaw (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) (E (Lrv ω))
lemma probL_def (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (E : CNFFormula n → Set (ℕ → SRWAState n)) :
    probL F hF Lrv hEnt E = fun ω ↦ srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) (E (Lrv ω)) := by
  ext ω; rw [probL]
@[simp] lemma probL_apply (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω))
    (E : CNFFormula n → Set (ℕ → SRWAState n)) (ω : Ω) :
    probL F hF Lrv hEnt E ω = srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) (E (Lrv ω)) := by
  rw [probL_def]

/-- Random conditional probability `P_L(E | B)` under SRWA on `F ∪ Lrv ω`. -/
def probLCond (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (E B : CNFFormula n → Set (ℕ → SRWAState n))
    (ω : Ω) : ℝ≥0∞ :=
  (srwaUniformPathLaw (F ∪ Lrv ω)
    (satisfiableCNF_union_of_entailsSet hF (hEnt ω)))[E (Lrv ω) | B (Lrv ω)]
lemma probLCond_def (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω))
    (E B : CNFFormula n → Set (ℕ → SRWAState n)) :
    probLCond F hF Lrv hEnt E B = fun ω ↦ (srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω)))[E (Lrv ω) | B (Lrv ω)] := by
  ext ω; rw [probLCond]
@[simp] lemma probLCond_apply (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω))
    (E B : CNFFormula n → Set (ℕ → SRWAState n)) (ω : Ω) :
    probLCond F hF Lrv hEnt E B ω = (srwaUniformPathLaw (F ∪ Lrv ω)
      (satisfiableCNF_union_of_entailsSet hF (hEnt ω)))[E (Lrv ω) | B (Lrv ω)] := by
  rw [probLCond_def]

/-- Random expected runtime `ER_L` on `F ∪ Lrv ω` (`def:ERLEingefuehrt`). -/
def ERL (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (ω : Ω) : ℝ≥0∞ :=
  srwaERUniform (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
lemma ERL_def (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) : ERL F hF Lrv hEnt = fun ω ↦
      srwaERUniform (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) := by
  ext ω; rw [ERL]
@[simp] lemma ERL_apply (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (ω : Ω) :
    ERL F hF Lrv hEnt ω =
      srwaERUniform (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) := by
  rw [ERL_def]

/-- Conditional expected runtime `ER_L(E)` on `F ∪ Lrv ω` (`not:ERLmitZusatz`). -/
def ERLCond (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (E : CNFFormula n → Set (ℕ → SRWAState n))
    (ω : Ω) : ℝ≥0∞ :=
  srwaERCond (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) (E (Lrv ω))
lemma ERLCond_def (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*} (Lrv : Ω → CNFFormula n)
    (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (E : CNFFormula n → Set (ℕ → SRWAState n)) :
    ERLCond F hF Lrv hEnt E = fun ω ↦
      srwaERCond (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) (E (Lrv ω)) := by
  ext ω; rw [ERLCond]
@[simp] lemma ERLCond_apply (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω))
    (E : CNFFormula n → Set (ℕ → SRWAState n)) (ω : Ω) :
    ERLCond F hF Lrv hEnt E ω =
      srwaERCond (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω)) (E (Lrv ω)) := by
  rw [ERLCond_def]

/-- First application of the law of total expectation over `initEvent`
(`eq:FirstApplicationOfLTE`). -/
theorem erL_eq_sum_init (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (ω : Ω) :
    ERL F hF Lrv hEnt ω = ∑ α : Fin n → Bool,
      probL F hF Lrv hEnt (fun _ ↦ initEvent α) ω *
        ERLCond F hF Lrv hEnt (fun _ ↦ initEvent α) ω := by
  rw [ERL_apply, srwaERUniform_apply, law_of_total_expectation_ennreal_fintype
    (srwaFlipsReal (F ∪ Lrv ω)) measurableSet_initEvent pairwise_disjoint_initEvent
    iUnion_initEvent]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [probL_apply, ERLCond_apply, srwaERCond_apply, mul_comm]

private lemma tsum_option_ennreal {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' o : Option α, f o = f none + ∑' c : α, f (some c) := by
  rw [tsum_eq_add_tsum_ite none]; congr 1
  rw [← (Option.some_injective α).tsum_eq (f := fun o ↦ @ite ℝ≥0∞ (o = none)
    (Classical.propDecidable _) 0 (f o)) fun o ho ↦ by
      cases o with | none => simp at ho | some c => exact ⟨c, rfl⟩]
  exact tsum_congr fun c ↦ by simp

/-- Splitting `ER_L(A(α))` into `FirstSel` and `NeverSel` (`eq:SplittingERAlphaWithLTE`). -/
theorem erLCond_alpha_eq_tsum_firstSel_add_neverSel (F : CNFFormula n) (hF : SatisfiableCNF F)
    {Ω : Type*} (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω))
    (α : Fin n → Bool) (ω : Ω) :
    ERLCond F hF Lrv hEnt (fun _ ↦ initEvent α) ω =
      (∑' c : ℕ,
          probLCond F hF Lrv hEnt (fun L ↦ firstSelEvent L c) (fun _ ↦ initEvent α) ω *
            ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ firstSelEvent L c) ω) +
        probLCond F hF Lrv hEnt (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent α) ω *
          ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ neverSelEvent L) ω := by
  set L := Lrv ω; let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ω)
  let B : Option ℕ → Set (ℕ → SRWAState n) := fun o ↦
    Option.elim o (neverSelEvent L) (firstSelEvent L)
  have hBm : ∀ o, MeasurableSet (B o) := fun o ↦ by
    cases o with
    | none => exact measurableSet_neverSelEvent L
    | some c => exact measurableSet_firstSelEvent L c
  rw [ERLCond_apply, srwaERCond_apply, cond_law_of_total_expectation_ennreal
    (srwaFlipsReal (F ∪ L)) (measurableSet_initEvent α) hBm
    (pairwise_disjoint_firstSelEvent_neverSelEvent L) (iUnion_firstSelEvent_union_neverSelEvent L),
    tsum_option_ennreal, add_comm]
  simp only [B, Option.elim_none, Option.elim_some, probLCond_apply, ERLCond_apply,
    srwaERCond_apply]
  congr 1
  · exact tsum_congr fun c ↦ mul_comm _ _
  · exact mul_comm _ _

private lemma srwaPathLaw_neverSel_mul_er_eq_tsum (G : CNFFormula n) (hG : SatisfiableCNF G)
    (L : CNFFormula n) (α : Fin n → Bool) :
    let μ := srwaPathLaw G hG α
    μ (neverSelEvent L) * ∫⁻ ω, srwaFlipsReal G ω ∂(μ[|neverSelEvent L]) =
      ∑' i : ℕ, μ (neverSelEvent L) *
        (μ[|neverSelEvent L]) {ω | srwaFlips G ω = (i : ℕ∞)} * (i : ℝ≥0∞) := by
  intro μ
  let B : Option ℕ → Set (ℕ → SRWAState n) := fun o ↦
    Option.elim o {ω | srwaFlips G ω = ⊤} (fun i ↦ {ω | srwaFlips G ω = (i : ℕ∞)})
  have hBm : ∀ o, MeasurableSet (B o) := fun o ↦ by
    cases o with
    | none => exact measurableSet_srwaFlips_eq_top G
    | some i => exact measurableSet_srwaFlips_eq_coe G i
  have hBd : Pairwise (Disjoint on B) := fun o₁ o₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    cases o₁ <;> cases o₂ <;> simp_all [B]
  have hBu : (⋃ o : Option ℕ, B o) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases hfl : srwaFlips G ω with
    | top => exact ⟨none, hfl⟩
    | coe i => exact ⟨some i, hfl⟩
  rw [cond_law_of_total_expectation_ennreal (srwaFlipsReal G)
    (measurableSet_neverSelEvent L) hBm hBd hBu, ← ENNReal.tsum_mul_left, tsum_option_ennreal]
  have hnone : μ (neverSelEvent L) *
      ((∫⁻ ω, srwaFlipsReal G ω ∂(μ[|neverSelEvent L ∩ B none])) *
        (μ[|neverSelEvent L]) (B none)) = 0 := by
    have hmul0 : μ (neverSelEvent L) * (μ[|neverSelEvent L]) (B none) = 0 := by
      rw [mul_comm, cond_mul_eq_inter (measurableSet_neverSelEvent L)]
      exact le_antisymm ((measure_mono Set.inter_subset_right).trans
        (le_of_eq (srwaPathLaw_flips_eq_top_eq_zero G hG α))) zero_le
    rw [← mul_assoc, mul_right_comm (μ _), hmul0, zero_mul]
  rw [hnone, zero_add]
  refine tsum_congr fun i ↦ ?_
  by_cases hpos : μ (neverSelEvent L ∩ B (some i)) = 0
  · have hmul0 : μ (neverSelEvent L) * (μ[|neverSelEvent L]) (B (some i)) = 0 := by
      rw [mul_comm, cond_mul_eq_inter (measurableSet_neverSelEvent L), hpos]
    have hmul0' :
        μ (neverSelEvent L) * (μ[|neverSelEvent L]) {ω | srwaFlips G ω = (i : ℕ∞)} = 0 := hmul0
    rw [← mul_assoc, mul_right_comm (μ _), hmul0, zero_mul, hmul0', zero_mul]
  · have : IsProbabilityMeasure (μ[|neverSelEvent L ∩ B (some i)]) :=
      cond_isProbabilityMeasure hpos
    have hae : ∀ᵐ ω ∂(μ[|neverSelEvent L ∩ B (some i)]), srwaFlipsReal G ω = (i : ℝ≥0∞) := by
      filter_upwards [ae_cond_mem ((measurableSet_neverSelEvent L).inter (hBm (some i)))] with ω hω
      exact srwaFlipsReal_eq_coe hω.2
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    simp only [B, Option.elim_some]; ring

/-- Step 1 reduction of `InfCase` to probabilities (`lem:StepOneLemma`). -/
theorem infCase_eq_tsum_prob_mul (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α : Fin n → Bool) (ω : Ω) :
    probLCond F hF Lrv hEnt (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent α) ω *
      ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ neverSelEvent L) ω =
    ∑' i : ℕ,
      probLCond F hF Lrv hEnt (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent α) ω *
        probLCond F hF Lrv hEnt (fun L ↦ {p | srwaFlips (F ∪ L) p = (i : ℕ∞)})
          (fun L ↦ initEvent α ∩ neverSelEvent L) ω * (i : ℝ≥0∞) := by
  set L := Lrv ω; let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ω)
  have h1 := srwaPathLaw_neverSel_mul_er_eq_tsum (F ∪ L) hFL L α
  have hU : (srwaUniformPathLaw (F ∪ L) hFL)[|initEvent α ∩ neverSelEvent L] =
      (srwaPathLaw (F ∪ L) hFL α)[|neverSelEvent L] := by
    rw [← cond_cond_eq_cond_inter (measurableSet_initEvent α) (measurableSet_neverSelEvent L),
      srwaUniformPathLaw_cond_initEvent]
  simp only [probLCond_apply, ERLCond_apply, srwaERCond_apply]
  change (srwaUniformPathLaw (F ∪ L) hFL)[neverSelEvent L | initEvent α] *
      ∫⁻ p, srwaFlipsReal (F ∪ L) p
        ∂((srwaUniformPathLaw (F ∪ L) hFL)[|initEvent α ∩ neverSelEvent L]) =
    ∑' i : ℕ, (srwaUniformPathLaw (F ∪ L) hFL)[neverSelEvent L | initEvent α] *
      ((srwaUniformPathLaw (F ∪ L) hFL)[{p | srwaFlips (F ∪ L) p = (i : ℕ∞)} |
        initEvent α ∩ neverSelEvent L]) * (i : ℝ≥0∞)
  rw [srwaUniformPathLaw_cond_initEvent, hU]; exact h1

/-- Step 2 chain-rule factorization of `Expression`
(`eq:ResultOfExpressionCalElone`/`CalEltwo`). -/
theorem expression_eq_cond_prob_mul_prod (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α : Fin n → Bool) (i : ℕ)
    (ω : Ω) :
    probLCond F hF Lrv hEnt (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent α) ω *
      probLCond F hF Lrv hEnt (fun L ↦ {p | srwaFlips (F ∪ L) p = (i : ℕ∞)})
        (fun L ↦ initEvent α ∩ neverSelEvent L) ω =
    probLCond F hF Lrv hEnt (fun L ↦ {p | srwaFlips (F ∪ L) p = (i : ℕ∞)})
      (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 i, {p | selInd L j p = 0}) ω *
    ∏ k ∈ Finset.Icc 1 i,
      probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L k p = 0})
        (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}) ω := by
  set L := Lrv ω; let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ω)
  let μ := srwaPathLaw (F ∪ L) hFL α
  have hIcc : ∀ m : ℕ, (⋂ j ∈ Finset.Icc 1 m, {p : ℕ → SRWAState n | selInd L j p = 0}) =
      ⋂ k ∈ Finset.range m, {p | selInd L (k + 1) p = 0} := fun m ↦ by
    ext p; simp only [Set.mem_iInter, Finset.mem_Icc, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h k hk ↦ h (k + 1) ⟨Nat.succ_pos k, hk⟩,
      fun h j ⟨hj1, hjm⟩ ↦ Nat.sub_add_cancel hj1 ▸ h (j - 1) (by omega)⟩
  have hmIcc : ∀ m : ℕ,
      MeasurableSet (⋂ j ∈ Finset.Icc 1 m, {p : ℕ → SRWAState n | selInd L j p = 0}) :=
    fun m ↦ Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_selInd_eq L j 0
  have hU1 : (srwaUniformPathLaw (F ∪ L) hFL)[|initEvent α ∩ neverSelEvent L] =
      μ[|neverSelEvent L] := by
    rw [← cond_cond_eq_cond_inter (measurableSet_initEvent α) (measurableSet_neverSelEvent L),
      srwaUniformPathLaw_cond_initEvent]
  have hU2 : ∀ m : ℕ, (srwaUniformPathLaw (F ∪ L) hFL)[|initEvent α ∩
        ⋂ j ∈ Finset.Icc 1 m, {p : ℕ → SRWAState n | selInd L j p = 0}] =
      μ[|⋂ j ∈ Finset.Icc 1 m, {p : ℕ → SRWAState n | selInd L j p = 0}] := fun m ↦ by
    rw [← cond_cond_eq_cond_inter (measurableSet_initEvent α) (hmIcc m),
      srwaUniformPathLaw_cond_initEvent]
  simp only [probLCond_apply]
  change (srwaUniformPathLaw (F ∪ L) hFL)[neverSelEvent L | initEvent α] *
      ((srwaUniformPathLaw (F ∪ L) hFL)[{p | srwaFlips (F ∪ L) p = (i : ℕ∞)} |
        initEvent α ∩ neverSelEvent L]) = _
  rw [srwaUniformPathLaw_cond_initEvent, hU1]
  have hR : ∀ S, (srwaUniformPathLaw (F ∪ L) hFL)[S | initEvent α ∩
        ⋂ j ∈ Finset.Icc 1 i, {p | selInd L j p = 0}] =
      μ[S | ⋂ j ∈ Finset.Icc 1 i, {p | selInd L j p = 0}] := fun S ↦ by rw [hU2 i]
  have hR2 : ∀ k ∈ Finset.Icc 1 i,
      (srwaUniformPathLaw (F ∪ L) hFL)[{p | selInd L k p = 0} |
        initEvent α ∩ ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}] =
      μ[{p | selInd L k p = 0} | ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}] :=
    fun k _ ↦ by rw [hU2 (k - 1)]
  rw [hR, Finset.prod_congr rfl hR2]
  change μ (neverSelEvent L) * (μ[|neverSelEvent L]) {p | srwaFlips (F ∪ L) p = (i : ℕ∞)} = _
  rw [mul_comm, cond_mul_eq_inter (measurableSet_neverSelEvent L),
    measure_congr (ae_srwa_neverSel_inter_flips_eq hFL α i),
    ← cond_mul_eq_inter (hmIcc i) _ μ]; congr 1
  rw [hIcc i, measure_iInter_range_eq_prod _ (fun k ↦ measurableSet_selInd_eq L (k + 1) 0) i]
  refine Finset.prod_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
    fun k _ ↦ by rw [← hIcc k]; rfl

private def finiteCaseCyl (L : CNFFormula n) (c : ℕ) (β : Fin n → Bool) (x : Fin n) :
    Set (Fin (c + 2) → SRWAState n) :=
  {w | (∃ K ∈ L, (w (Fin.last (c + 1))).chosen = some K) ∧
    (∀ j : Fin (c + 2), 1 ≤ j.1 → j.1 ≤ c → ¬∃ K ∈ L, (w j).chosen = some K) ∧
    (w (Fin.castSucc (Fin.last c))).assign = β ∧
    (w (Fin.last (c + 1))).assign = flipVar β x}

private lemma prefixProj_finiteCaseCyl (L : CNFFormula n) (c : ℕ) (β : Fin n → Bool) (x : Fin n) :
    TauCeti.Probability.prefixProj (SRWAState n) (c + 2) ⁻¹' finiteCaseCyl L c β x =
      firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x := by
  ext ω; simp only [Set.mem_preimage, TauCeti.Probability.prefixProj_apply, finiteCaseCyl,
    Set.mem_inter_iff, mem_firstSelEvent_iff, mem_walkAtEvent_iff, mem_flipAtEvent_iff,
    selInd_apply, Set.mem_ofPred_eq, Fin.val_last, Fin.val_castSucc]
  constructor
  · rintro ⟨hc1, hj, hβ, hx⟩
    refine ⟨⟨⟨ite_eq_left_iff.mpr fun nh ↦ (nh hc1).elim, fun j hjm ↦ ?_⟩, hβ⟩, hβ, hx⟩
    have hjm' := Finset.mem_Icc.mp hjm
    exact ite_eq_right_iff.mpr fun hh ↦ (hj ⟨j, by omega⟩ hjm'.1 hjm'.2 hh).elim
  · rintro ⟨⟨⟨hc1, hj⟩, hβ⟩, _, hx⟩
    refine ⟨?_, fun j hj1 hjc ↦ ?_, hβ, hx⟩
    · by_contra h; simp [h] at hc1
    · have hjm := hj j.1 (Finset.mem_Icc.mpr ⟨hj1, hjc⟩)
      by_contra h; simp [h] at hjm

private lemma setLIntegral_firstSel_walkAt_flipAt (F L : CNFFormula n)
    (hFL : SatisfiableCNF (F ∪ L)) (α β : Fin n → Bool) (c : ℕ) (x : Fin n) :
    let E := firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x
    ∫⁻ ω in E, srwaFlipsReal (F ∪ L) ω ∂(srwaPathLaw (F ∪ L) hFL α) =
      srwaPathLaw (F ∪ L) hFL α E * ((c + 1 : ℝ≥0∞) + srwaER (F ∪ L) hFL (flipVar β x)) := by
  intro E
  let μ := srwaPathLaw (F ∪ L) hFL α
  have hmE : MeasurableSet E := ((measurableSet_firstSelEvent L c).inter
    (measurableSet_walkAtEvent c β)).inter (measurableSet_flipAtEvent c β x)
  have hae : ∀ᵐ ω ∂(μ.restrict E), srwaFlipsReal (F ∪ L) ω =
      (c + 1 : ℝ≥0∞) + assignFlips (F ∪ L) (fun t ↦ (shiftN (SRWAState n) (c + 1) ω t).assign) := by
    rw [ae_restrict_iff' hmE]; dsimp only [μ]; rw [srwaPathLaw_def]
    filter_upwards [ae_srwa_evalCNF_true_absorbing hFL (srwaInitLaw α)] with ω hω hmem
    have hlt : ∀ j < c + 1, evalCNF (F ∪ L) (ω j).assign = false := fun j hj ↦ by
      by_contra htf
      have hsat : evalCNF (F ∪ L) (ω j).assign = true := Bool.eq_true_of_not_eq_false htf
      have hwc := hω j (c + 1) hj hsat
      have hsel := (mem_firstSelEvent_iff.mp hmem.1.1).1
      rw [selInd_apply, hwc] at hsel; simp at hsel
    rw [srwaFlipsReal_shiftN hlt, srwaFlipsReal_eq_assignFlips, assignPath_def,
      Nat.cast_add, Nat.cast_one]
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
    Measure.restrict_apply_univ, mul_add]
  congr 1
  · exact mul_comm _ _
  · dsimp only [E, μ]; rw [← prefixProj_finiteCaseCyl L c β x, srwaPathLaw_def, srwaInitLaw_def,
      markovChainLaw_dirac_setLIntegral_prefixProj_shiftN (srwaKernel (F ∪ L) hFL)
        SRWAState.assign measurable_from_top (fun _ _ h ↦ srwaKernel_congr_assign _ _ h)
        (c + 1) ⟨α, none⟩ ⟨flipVar β x, none⟩ (flipVar β x) rfl
        (A := finiteCaseCyl L c β x) (Set.to_countable _).measurableSet
        (fun _ hw ↦ hw.2.2.2) (measurable_assignFlips _)]
    congr 1
    rw [show (fun ω ↦ assignFlips (F ∪ L) fun t ↦ (ω t).assign) = srwaFlipsReal (F ∪ L) from
      funext fun ω ↦ by rw [srwaFlipsReal_eq_assignFlips, assignPath_def]]
    rw [srwaER_apply, srwaPathLaw_def, srwaInitLaw_def]

/-- Recursive conditional expected runtime at step `c + 1` (`eq:FallBackToERBetaPrime`). -/
theorem srwaERCond_firstSel_walkAt_flipAt (F L : CNFFormula n) (hFL : SatisfiableCNF (F ∪ L))
    (α β : Fin n → Bool) (c : ℕ) (x : Fin n)
    (hpos : srwaPathLaw (F ∪ L) hFL α
      (firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x) ≠ 0) :
    ∫⁻ ω, srwaFlipsReal (F ∪ L) ω
        ∂((srwaPathLaw (F ∪ L) hFL α)[|firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x]) =
      (c + 1 : ℝ≥0∞) + srwaER (F ∪ L) hFL (flipVar β x) := by
  let E := firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x
  have hmul : srwaPathLaw (F ∪ L) hFL α E *
      ∫⁻ ω, srwaFlipsReal (F ∪ L) ω ∂((srwaPathLaw (F ∪ L) hFL α)[|E]) =
      srwaPathLaw (F ∪ L) hFL α E * ((c + 1 : ℝ≥0∞) + srwaER (F ∪ L) hFL (flipVar β x)) := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), one_mul]
    exact setLIntegral_firstSel_walkAt_flipAt F L hFL α β c x
  exact (ENNReal.mul_right_inj hpos (measure_ne_top _ _)).mp hmul

/-- Fixed-`L` finite-case decomposition theorem (`prop:StatetheProp`). -/
theorem finiteCase_fixedL_recursion (F : CNFFormula n) (hF : SatisfiableCNF F) {Ω : Type*}
    (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α : Fin n → Bool) (ω : Ω) :
    (∑' c : ℕ, probLCond F hF Lrv hEnt (fun L ↦ firstSelEvent L c) (fun _ ↦ initEvent α) ω *
        ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ firstSelEvent L c) ω) =
      ∑' c : ℕ, ∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF (Lrv ω) β = false),
        probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent c β)
          (fun L ↦ initEvent α ∩ firstSelEvent L c) ω *
        probLCond F hF Lrv hEnt (fun L ↦ firstSelEvent L c) (fun _ ↦ initEvent α) ω *
        ∑ x ∈ (unsatClauses (Lrv ω) β).biUnion clauseVars,
          probLCond F hF Lrv hEnt (fun _ ↦ flipAtEvent c β x)
            (fun L ↦ initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β) ω *
          ((c + 1 : ℝ≥0∞) + ERLCond F hF Lrv hEnt (fun _ ↦ initEvent (flipVar β x)) ω) := by
  set L := Lrv ω; let hFL := satisfiableCNF_union_of_entailsSet hF (hEnt ω)
  let μ := srwaPathLaw (F ∪ L) hFL α
  refine tsum_congr fun c ↦ ?_
  have hc_lhs : probLCond F hF Lrv hEnt (fun L ↦ firstSelEvent L c) (fun _ ↦ initEvent α) ω *
      ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ firstSelEvent L c) ω =
      ∑ β : Fin n → Bool, μ (firstSelEvent L c) *
        ((μ[|firstSelEvent L c]) (walkAtEvent c β) *
          ∫⁻ p, srwaFlipsReal (F ∪ L) p ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β])) := by
    simp only [probLCond_apply, ERLCond_apply, srwaERCond_apply]
    rw [← cond_cond_eq_cond_inter (measurableSet_initEvent α) (measurableSet_firstSelEvent L c),
      srwaUniformPathLaw_cond_initEvent,
      cond_law_of_total_expectation_ennreal_fintype (srwaFlipsReal (F ∪ L))
        (measurableSet_firstSelEvent L c) (measurableSet_walkAtEvent c)
        (pairwise_disjoint_walkAtEvent c) (iUnion_walkAtEvent c),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [mul_comm (∫⁻ _, _ ∂_)]
  rw [hc_lhs, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun β ↦ evalCNF L β = false))]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    let B : Option (Fin n) → Set (ℕ → SRWAState n) := fun o ↦
      Option.elim o (⋃ x : Fin n, flipAtEvent c β x)ᶜ (flipAtEvent c β)
    have hBm : ∀ o, MeasurableSet (B o) := fun o ↦ by
      cases o with
      | none => exact (MeasurableSet.iUnion (measurableSet_flipAtEvent c β)).compl
      | some x => exact measurableSet_flipAtEvent c β x
    have hBd : Pairwise (Disjoint on B) := fun o₁ o₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro p h1 h2
      rcases o₁ with _ | x₁ <;> rcases o₂ with _ | x₂
      · exact (hne rfl).elim
      · exact h1 (Set.mem_iUnion.mpr ⟨x₂, h2⟩)
      · exact h2 (Set.mem_iUnion.mpr ⟨x₁, h1⟩)
      · exact hne (congrArg some (eq_of_flipVar_eq
          ((mem_flipAtEvent_iff.mp h1).2.symm.trans (mem_flipAtEvent_iff.mp h2).2)))
    have hBu : (⋃ o : Option (Fin n), B o) = Set.univ := by
      ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hex : ∃ x : Fin n, p ∈ flipAtEvent c β x
      · rcases hex with ⟨x, hx⟩; exact ⟨some x, hx⟩
      · exact ⟨none, fun h ↦ hex (Set.mem_iUnion.mp h)⟩
    have hsup : ∀ᵐ p ∂μ, p ∈ firstSelEvent L c ∩ walkAtEvent c β →
        ∃ x ∈ (unsatClauses L β).biUnion clauseVars, p ∈ flipAtEvent c β x := by
      rw [show μ = TauCeti.Probability.markovChainLaw (srwaInitLaw α) (srwaKernel (F ∪ L) hFL)
        from srwaPathLaw_def _ _ _]
      filter_upwards [ae_srwa_step_support hFL (srwaInitLaw α)] with p hp ⟨hfs, hwa⟩
      have hsel := (mem_firstSelEvent_iff.mp hfs).1; rw [selInd_apply] at hsel
      have hex : ∃ K ∈ L, (p (c + 1)).chosen = some K := by by_contra h; simp [h] at hsel
      rcases hex with ⟨K, hKL, hch⟩
      have hstep := hp c
      split_ifs at hstep with hsat
      · rw [hstep] at hch; cases hch
      · rcases hstep with ⟨K', hK', u, hu, heq⟩
        have hKK' : K' = K := Option.some.inj ((congrArg SRWAState.chosen heq).symm.trans hch)
        have hKuns : K ∈ unsatClauses L β := mem_unsatClauses_iff.mpr ⟨hKL,
          (mem_walkAtEvent_iff.mp hwa) ▸ (hKK' ▸ (mem_unsatClauses_iff.mp hK').2)⟩
        exact ⟨u.var, Finset.mem_biUnion.mpr ⟨K, hKuns, mem_clauseVars_iff.mpr ⟨u, hKK' ▸ hu, rfl⟩⟩,
          mem_flipAtEvent_iff.mpr ⟨mem_walkAtEvent_iff.mp hwa,
            (congrArg SRWAState.assign heq).trans (by rw [mem_walkAtEvent_iff.mp hwa])⟩⟩
    have hnone0 : μ (firstSelEvent L c ∩ walkAtEvent c β ∩ B none) = 0 := by
      refine measure_mono_null (fun p ⟨h1, h2⟩ ↦ ?_) (ae_iff.mp hsup)
      intro hf; rcases hf h1 with ⟨x, _, hx⟩; exact h2 (Set.mem_iUnion.mpr ⟨x, hx⟩)
    have hx0 : ∀ x ∉ (unsatClauses L β).biUnion clauseVars,
        μ (firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x) = 0 := fun x hx ↦ by
      refine measure_mono_null (fun p ⟨h1, h2⟩ ↦ ?_) (ae_iff.mp hsup)
      intro hf; rcases hf h1 with ⟨y, hy, hyflip⟩
      have heqx : y = x := eq_of_flipVar_eq
        ((mem_flipAtEvent_iff.mp hyflip).2.symm.trans (mem_flipAtEvent_iff.mp h2).2)
      exact hx (heqx ▸ hy)
    rw [cond_law_of_total_expectation_ennreal (srwaFlipsReal (F ∪ L))
      ((measurableSet_firstSelEvent L c).inter (measurableSet_walkAtEvent c β)) hBm hBd hBu,
      tsum_fintype, Fintype.sum_option, Finset.mul_sum]
    have hterm_eq : ∀ o : Option (Fin n),
        μ (firstSelEvent L c) * ((μ[|firstSelEvent L c]) (walkAtEvent c β) *
          ((∫⁻ p, srwaFlipsReal (F ∪ L) p ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β ∩ B o])) *
            (μ[|firstSelEvent L c ∩ walkAtEvent c β]) (B o))) =
          ∫⁻ p in firstSelEvent L c ∩ walkAtEvent c β ∩ B o,
            srwaFlipsReal (F ∪ L) p ∂μ := fun o ↦ by
      have hm1 := measurableSet_firstSelEvent L c
      have hm2 := hm1.inter (measurableSet_walkAtEvent c β)
      have hprob : μ (firstSelEvent L c) * ((μ[|firstSelEvent L c]) (walkAtEvent c β) *
            (μ[|firstSelEvent L c ∩ walkAtEvent c β]) (B o)) =
          μ (firstSelEvent L c ∩ walkAtEvent c β ∩ B o) := by
        rw [← mul_assoc, mul_comm (μ _), cond_mul_eq_inter hm1, mul_comm (μ _),
          cond_mul_eq_inter hm2]
      by_cases hpos : μ (firstSelEvent L c ∩ walkAtEvent c β ∩ B o) = 0
      · have h0 : μ (firstSelEvent L c ∩ walkAtEvent c β ∩ B o) = 0 := hpos
        rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
        calc μ (firstSelEvent L c) * ((μ[|firstSelEvent L c]) (walkAtEvent c β) *
              ((∫⁻ p, srwaFlipsReal (F ∪ L) p ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β ∩ B o])) *
                (μ[|firstSelEvent L c ∩ walkAtEvent c β]) (B o)))
            = (∫⁻ p, srwaFlipsReal (F ∪ L) p ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β ∩ B o])) *
                (μ (firstSelEvent L c) * ((μ[|firstSelEvent L c]) (walkAtEvent c β) *
                  (μ[|firstSelEvent L c ∩ walkAtEvent c β]) (B o))) := by ring
          _ = _ := by rw [hprob, h0, mul_zero]
      · have hcond : (∫⁻ p, srwaFlipsReal (F ∪ L) p
              ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β ∩ B o])) *
            μ (firstSelEvent L c ∩ walkAtEvent c β ∩ B o) =
            ∫⁻ p in firstSelEvent L c ∩ walkAtEvent c β ∩ B o, srwaFlipsReal (F ∪ L) p ∂μ := by
          rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, mul_right_comm,
            ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]
        calc μ (firstSelEvent L c) * ((μ[|firstSelEvent L c]) (walkAtEvent c β) *
              ((∫⁻ p, srwaFlipsReal (F ∪ L) p ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β ∩ B o])) *
                (μ[|firstSelEvent L c ∩ walkAtEvent c β]) (B o)))
            = (∫⁻ p, srwaFlipsReal (F ∪ L) p ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β ∩ B o])) *
                (μ (firstSelEvent L c) * ((μ[|firstSelEvent L c]) (walkAtEvent c β) *
                  (μ[|firstSelEvent L c ∩ walkAtEvent c β]) (B o))) := by ring
          _ = _ := by rw [hprob, hcond]
    rw [mul_add, mul_add, hterm_eq none, Measure.restrict_eq_zero.mpr hnone0,
      lintegral_zero_measure, zero_add, Finset.mul_sum, Finset.mul_sum]
    have hsum_eq : (∑ x : Fin n, μ (firstSelEvent L c) *
        ((μ[|firstSelEvent L c]) (walkAtEvent c β) * ((∫⁻ p, srwaFlipsReal (F ∪ L) p
            ∂(μ[|firstSelEvent L c ∩ walkAtEvent c β ∩ B (some x)])) *
          (μ[|firstSelEvent L c ∩ walkAtEvent c β]) (B (some x))))) =
        ∑ x ∈ (unsatClauses L β).biUnion clauseVars,
          μ (firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x) *
            ((c + 1 : ℝ≥0∞) + srwaER (F ∪ L) hFL (flipVar β x)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ((unsatClauses L β).biUnion clauseVars))]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hterm_eq (some x)]; exact setLIntegral_firstSel_walkAt_flipAt F L hFL α β c x
      · intro x _ hx; rw [hterm_eq (some x)]
        change ∫⁻ p in firstSelEvent L c ∩ walkAtEvent c β ∩ flipAtEvent c β x, _ ∂μ = 0
        rw [Measure.restrict_eq_zero.mpr (hx0 x hx), lintegral_zero_measure]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [probLCond_apply, ERLCond_apply, srwaERCond_apply]
    have hm1 := measurableSet_firstSelEvent L c
    have hm2 := hm1.inter (measurableSet_walkAtEvent c β)
    have hU1 : (srwaUniformPathLaw (F ∪ L) hFL)[|initEvent α ∩ firstSelEvent L c] =
        μ[|firstSelEvent L c] := by
      rw [← cond_cond_eq_cond_inter (measurableSet_initEvent α) hm1,
        srwaUniformPathLaw_cond_initEvent]
    have hU2 : (srwaUniformPathLaw (F ∪ L) hFL)[|
          initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β] =
        μ[|firstSelEvent L c ∩ walkAtEvent c β] := by
      rw [inter_assoc, ← cond_cond_eq_cond_inter (measurableSet_initEvent α) hm2,
        srwaUniformPathLaw_cond_initEvent]
    change _ =
      ((srwaUniformPathLaw (F ∪ L) hFL)[walkAtEvent c β | initEvent α ∩ firstSelEvent L c] *
          (srwaUniformPathLaw (F ∪ L) hFL)[firstSelEvent L c | initEvent α]) *
        ((srwaUniformPathLaw (F ∪ L) hFL)[flipAtEvent c β x |
            initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β] *
          ((c + 1 : ℝ≥0∞) + ∫⁻ p, srwaFlipsReal (F ∪ L) p
            ∂((srwaUniformPathLaw (F ∪ L) hFL)[|initEvent (flipVar β x)])))
    rw [hU1, hU2, srwaUniformPathLaw_cond_initEvent, srwaUniformPathLaw_cond_initEvent]
    dsimp only [μ]
    rw [cond_mul_eq_inter hm1, ← mul_assoc,
      mul_comm (srwaPathLaw (F ∪ L) hFL α (firstSelEvent L c ∩ walkAtEvent c β)),
      cond_mul_eq_inter hm2, srwaER_apply]
  · intro β _ hβ
    have hβt : evalCNF L β = true := by
      by_contra hbf; exact hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hbf⟩)
    have h0 := srwaPathLaw_firstSel_inter_walkAt_eq_zero_of_evalCNF_L_true hFL α β c hβt
    have hm1 := measurableSet_firstSelEvent L c
    rw [← mul_assoc, mul_comm (μ _), cond_mul_eq_inter hm1]
    change μ (firstSelEvent L c ∩ walkAtEvent c β) * _ = 0
    rw [h0, zero_mul]

end DecompositionTheorems

end Papers.arxiv_2210_13159
