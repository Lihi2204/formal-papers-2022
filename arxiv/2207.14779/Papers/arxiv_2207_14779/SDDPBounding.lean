module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v2),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2207_14779.SDDPSubproblems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired SDDP Benders/Farkas Cuts, `S-LB`/`S-UB` Bounding, and Metrics

This module formalizes the repaired SDDP Benders optimality cuts and Farkas feasibility cuts,
multi-cut master problem `\eqref{SDDP-master}`, `S-LB`/`S-UB` bounds and exactness, and the
evaluation metrics of Castro, Bodur, and Song (`arXiv:2207.14779v2`, Sections 3.1.2–3.1.3, 5.2,
and 5.4) under standard Lean axioms, building on `Papers.arxiv_2207_14779.SDDPSubproblems`.

## Main declarations

* `Papers.arxiv_2207_14779.IsSDDPSubproblemDualFeasible`,
  `Papers.arxiv_2207_14779.repairedSDDPCut`,
  `Papers.arxiv_2207_14779.IsSDDPSubproblemFarkasRay`,
  `Papers.arxiv_2207_14779.MSILP.repairedSDDPCut_le_sddpSubproblemVal`,
  `Papers.arxiv_2207_14779.MSILP.exists_tight_repairedSDDPCut_of_primalOptimal`,
  `Papers.arxiv_2207_14779.MSILP.sddpSubproblemVal_eq_top_iff_exists_farkas`,
  `Papers.arxiv_2207_14779.MSILP.sddpSubproblemVal_le_aggParentCostToGo`,
  `Papers.arxiv_2207_14779.MSILP.isSDDPSubproblemCut_repairedSDDPCut`,
  `Papers.arxiv_2207_14779.MSILP.sddpSubproblem_farkas_cut_le_zero`: repaired SDDP Benders
  optimality cuts and Farkas feasibility cuts across all policy-graph parents.
* `Papers.arxiv_2207_14779.MSILP.sddpMasterVal`,
  `Papers.arxiv_2207_14779.MSILP.sddpUpperBoundVal`,
  `Papers.arxiv_2207_14779.MSILP.sddpMasterValReal_eq_bendersMasterLowerBound`,
  `Papers.arxiv_2207_14779.MSILP.sddpMasterVal_le_aggRootVal`,
  `Papers.arxiv_2207_14779.MSILP.sddpMasterVal_eq_aggRootVal_of_tight`: multi-cut master
  `\eqref{SDDP-master}`, `S-LB`/`S-UB` sandwich, and exactness.
* `Papers.arxiv_2207_14779.gainOverHN`,
  `Papers.arxiv_2207_14779.relativeOptimalityGap_le_of_sddpLowerBound`: `% Gain over HN`
  monotonicity chain and optimality-gap overestimation via `S-LB`.

## Source correspondence

* `\label{sec:sddp}`, `\label{sec:sddp_lb}`
  (`sec-methodology.tex`, `arXiv:2207.14779v2`), and `\label{sec:experiments-policy}`,
  `\label{sec:experiments-approx}` (`sec-experiments.tex`, `arXiv:2207.14779v2`).

## Formalization Notes

* `sec-methodology.tex` lines 142–144 (`arXiv:2207.14779v2`) omit $-D_{\sigma'}^\top
  \pi^{\eqref{eq:sub_allvars}}$ on $\zeta_{\phi(n')}$ and child-cut $\beta$ dual terms in the
  displayed SDDP Benders cut (`repairedSDDPCut`, `MSILP.isSDDPSubproblemCut_repairedSDDPCut`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

private theorem sInf_le_upperAdd_upperSum_of_cuts {ι : Type*} {s : Finset ι}
    {f : ι → EReal} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 < p i) {L : ι → Set ℝ}
    (hL : ∀ i ∈ s, ∀ r ∈ L i, (r : EReal) ≤ f i) (c : ℝ) {v : EReal}
    (hstep : ∀ θ : ι → ℝ, (∀ i ∈ s, ∀ r ∈ L i, r ≤ θ i) →
      v ≤ ((c + ∑ i ∈ s, p i * θ i : ℝ) : EReal)) :
    v ≤ upperAdd (c : EReal) (upperSum s fun i ↦ (p i : EReal) * f i) := by
  classical
  by_cases htop : upperSum s (fun i ↦ (p i : EReal) * f i) = ⊤
  · rw [htop, upperAdd_top_right]; exact le_top
  · have hfT : ∀ i ∈ s, f i ≠ ⊤ := fun i hi hf ↦ htop <| upperSum_eq_top_iff.mpr
      ⟨i, hi, by rw [hf, EReal.mul_top_of_pos (EReal.coe_pos.mpr (hp i hi))]⟩
    have hsat : ∀ (θ : ι → ℝ), (∀ i ∈ s, f i ≠ ⊥ → (f i).toReal ≤ θ i) →
        ∀ i ∈ s, ∀ r ∈ L i, r ≤ θ i := fun θ hθ i hi r hr ↦ by
      by_cases hbi : f i = ⊥
      · exact False.elim (not_le_of_gt (EReal.bot_lt_coe r) (hbi ▸ hL i hi r hr))
      · obtain ⟨q, hq⟩ := EReal.canLift.prf _ ⟨hfT i hi, hbi⟩
        have hrq : r ≤ q := EReal.coe_le_coe_iff.mp (hq ▸ hL i hi r hr)
        exact hrq.trans (by simpa [← hq] using hθ i hi hbi)
    by_cases hbot : ∃ i ∈ s, f i = ⊥
    · obtain ⟨i₀, hi₀, hf₀⟩ := hbot
      have hsb : upperSum s (fun i ↦ (p i : EReal) * f i) = ⊥ := by
        rw [upperSum_of_forall_ne_top fun i hi ↦ by
            induction hfi : f i using EReal.rec with
            | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (hp i hi))]; exact bot_ne_top
            | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
            | top => exact (hfT i hi hfi).elim,
          ← Finset.add_sum_erase _ _ hi₀, hf₀,
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (hp i₀ hi₀))]
        exact EReal.bot_add _
      rw [hsb, upperAdd_coe_left, EReal.add_bot, le_bot_iff]
      by_contra hv; rcases eq_or_ne v ⊤ with rfl | hvT
      · exact EReal.coe_ne_top _ (top_le_iff.mp
          (hstep (fun i ↦ (f i).toReal) (hsat _ fun _ _ _ ↦ le_rfl)))
      · obtain ⟨vr, hvr⟩ := EReal.canLift.prf _ ⟨hvT, hv⟩
        let rest := ∑ i ∈ s.erase i₀, p i * (f i).toReal
        let θ : ι → ℝ := fun i ↦ if i = i₀ then (vr - 1 - c - rest) / p i₀ else (f i).toReal
        have hle := hstep θ (hsat θ fun i _ hbi ↦ by
          have hne : i ≠ i₀ := fun h ↦ hbi (h ▸ hf₀); simp [θ, hne])
        rw [← hvr, EReal.coe_le_coe_iff, ← Finset.add_sum_erase _ _ hi₀] at hle
        have hsum_er : ∑ i ∈ s.erase i₀, p i * θ i = rest :=
          Finset.sum_congr rfl fun i hi ↦ by simp [θ, (Finset.mem_erase.mp hi).1]
        have hM : p i₀ * θ i₀ = vr - 1 - c - rest := by
          simp only [θ, ↓reduceIte]; exact mul_div_cancel₀ _ (hp i₀ hi₀).ne'
        linarith
    · push Not at hbot
      have hθ : ∀ i ∈ s, ((f i).toReal : EReal) = f i := fun i hi ↦ by
        obtain ⟨q, hq⟩ := EReal.canLift.prf _ ⟨hfT i hi, hbot i hi⟩; simp [← hq]
      have hle := hstep (fun i ↦ (f i).toReal) (hsat _ fun _ _ _ ↦ le_rfl)
      have hsum : upperSum s (fun i ↦ (p i : EReal) * f i) =
          ((∑ i ∈ s, p i * (f i).toReal : ℝ) : EReal) := by
        rw [← upperSum_coe]
        exact upperSum_congr rfl fun i hi ↦ by rw [EReal.coe_mul, hθ i hi]
      rwa [hsum, upperAdd_coe]

/-! ### 1. Repaired SDDP Benders Optimality Cuts and Farkas Feasibility Cuts -/

section RepairedCutsNoFintype

variable {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
  (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
  {CutIdx : SDDPSubproblemKey M agg → Type*}
  (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ)

private abbrev SDDPColIdx (k r : ℕ) (n' : N) : Type :=
  Fin k ⊕ Fin r ⊕ ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n'))

private abbrev SDDPRowIdx (n' : N) : Type _ :=
  Fin (P.mX n') ⊕ Fin (P.mAll n') ⊕
    (Σ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')), CutIdx σ''.1)

private noncomputable def sddpDelta {α : Type*} (a b : α) : ℝ :=
  @ite ℝ (a = b) (Classical.propDecidable _) 1 0

private theorem sddpDelta_self {α : Type*} (a : α) : sddpDelta a a = 1 :=
  @ite_eq_left_iff _ (a = a) (Classical.propDecidable _) 1 0 |>.mpr fun h ↦ (h rfl).elim

private theorem sddpDelta_ne {α : Type*} {a b : α} (h : a ≠ b) : sddpDelta a b = 0 :=
  @ite_eq_right_iff _ (a = b) (Classical.propDecidable _) 1 0 |>.mpr fun hab ↦ (h hab).elim

private noncomputable def sddpLPMatrix (n' : N) :
    Matrix (SDDPRowIdx M P agg (CutIdx := CutIdx) n') (SDDPColIdx M agg k r n') ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl i, .inl j => P.J n' i j
    | .inl _, .inr _ => 0
    | .inr (.inl i), .inl j => P.C n' i j
    | .inr (.inl i), .inr (.inl j) => P.E n' i j
    | .inr (.inl _), .inr (.inr _) => 0
    | .inr (.inr ⟨σ'', idx⟩), .inl j => -(cuts σ''.1 idx).α j
    | .inr (.inr _), .inr (.inl _) => 0
    | .inr (.inr ⟨σ'', _⟩), .inr (.inr τ) => sddpDelta σ'' τ

private def sddpLPRHS (n' : N) (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ)
    (ζPar : agg.VarIdx → Fin ℓ → ℝ) : SDDPRowIdx M P agg (CutIdx := CutIdx) n' → ℝ
  | .inl i => (P.F n' *ᵥ xPar + P.f n') i
  | .inr (.inl i) => (P.A n' *ᵥ xPar + P.B n' *ᵥ zPar + P.b n' - P.D n' *ᵥ ζPar (agg.phi n')) i
  | .inr (.inr ⟨σ'', idx⟩) => (cuts σ''.1 idx).βPar ⬝ᵥ ζPar (agg.phi n') +
      (∑ i : agg.VarIdx, (cuts σ''.1 idx).βFull i ⬝ᵥ ζPar i) + (cuts σ''.1 idx).γ

private noncomputable def sddpLPCost (n' : N) : SDDPColIdx M agg k r n' → ℝ
  | .inl j => P.d n' j
  | .inr (.inl j) => P.h n' j
  | .inr (.inr σ'') => sddpTransProb M agg (sddpSubproblemKey M agg n') σ''.1

private def sddpLPPack (n' : N) (xSub : Fin k → ℝ) (ySub : Fin r → ℝ)
    (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')) → ℝ) :
    SDDPColIdx M agg k r n' → ℝ := Sum.elim xSub (Sum.elim ySub θChild)

private theorem sddpLP_cost_dot (n' : N) (xSub : Fin k → ℝ) (ySub : Fin r → ℝ)
    (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')) → ℝ) :
    sddpLPCost M P agg n' ⬝ᵥ sddpLPPack M agg n' xSub ySub θChild =
      P.sddpSubproblemObj M agg n' xSub ySub θChild := by
  simp only [dotProduct, Fintype.sum_sum_type, sddpLPCost, sddpLPPack, Sum.elim_inl, Sum.elim_inr,
    MSILP.sddpSubproblemObj_apply, MSILP.nodeContCost_def, add_assoc]

private theorem sddpLP_primalFeas_iff (n' : N) (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ)
    (ζPar : agg.VarIdx → Fin ℓ → ℝ) (xSub : Fin k → ℝ) (ySub : Fin r → ℝ)
    (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')) → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (sddpLPMatrix M P agg cuts n')
        (sddpLPRHS M P agg cuts n' xPar zPar ζPar) (sddpLPPack M agg n' xSub ySub θChild) ↔
      P.IsSDDPSubproblemFeasible M agg cuts n' xPar zPar ζPar xSub ySub ζPar θChild := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, P.isSDDPSubproblemFeasible_def]
  have hmv : ∀ row, (sddpLPMatrix M P agg cuts n' *ᵥ sddpLPPack M agg n' xSub ySub θChild) row =
      match row with
      | .inl i => (P.J n' *ᵥ xSub) i
      | .inr (.inl i) => (P.C n' *ᵥ xSub + P.E n' *ᵥ ySub) i
      | .inr (.inr ⟨σ'', idx⟩) => -((cuts σ''.1 idx).α ⬝ᵥ xSub) + θChild σ'' := by
    intro row; rcases row with i | i | ⟨σ'', idx⟩
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sddpLPMatrix, Matrix.of_apply,
        sddpLPPack, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sddpLPMatrix, Matrix.of_apply,
        sddpLPPack, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sddpLPMatrix, Matrix.of_apply,
        sddpLPPack, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, zero_mul,
        Finset.sum_const_zero, zero_add]
      congr 1; rw [Finset.sum_eq_single σ'']
      · rw [sddpDelta_self, one_mul]
      · intro τ _ hne; rw [sddpDelta_ne (Ne.symm hne), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro h
    refine ⟨fun i ↦ by simpa only [hmv, sddpLPRHS] using h (.inl i), rfl, fun i ↦ ?_,
      fun σ'' idx ↦ ?_⟩
    · have hi := h (.inr (.inl i)); rw [hmv] at hi
      simp only [sddpLPRHS, Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
    · have hc := h (.inr (.inr ⟨σ'', idx⟩)); rw [hmv] at hc
      simp only [sddpLPRHS, SDDPCut.eval_apply] at hc ⊢; linarith
  · rintro ⟨hX, _, hAll, hCuts⟩ row; rw [hmv]
    rcases row with i | i | ⟨σ'', idx⟩
    · exact hX i
    · have hi := hAll i; simp only [sddpLPRHS, Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
    · have hc := hCuts σ'' idx; simp only [sddpLPRHS, SDDPCut.eval_apply] at hc ⊢; linarith

end RepairedCutsNoFintype

section RepairedCuts

variable {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
  (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
  {CutIdx : SDDPSubproblemKey M agg → Type*} [∀ σ', Fintype (CutIdx σ')]
  (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ)

/-- Dual feasibility of `(πX, πAll, ηCut)` for the local-copy SDDP subproblem LP at `n'`. -/
def IsSDDPSubproblemDualFeasible (n' : N) (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) : Prop :=
  0 ≤ πX ∧ 0 ≤ πAll ∧ (∀ σ'' i, 0 ≤ ηCut σ'' i) ∧
    (P.J n')ᵀ *ᵥ πX + (P.C n')ᵀ *ᵥ πAll -
      ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).α = P.d n' ∧
    (P.E n')ᵀ *ᵥ πAll = P.h n' ∧
    ∀ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i =
      sddpTransProb M agg (sddpSubproblemKey M agg n') σ''.1

theorem isSDDPSubproblemDualFeasible_iff (n' : N) (πX : Fin (P.mX n') → ℝ)
    (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) :
    IsSDDPSubproblemDualFeasible M P agg cuts n' πX πAll ηCut ↔
      0 ≤ πX ∧ 0 ≤ πAll ∧ (∀ σ'' i, 0 ≤ ηCut σ'' i) ∧
        (P.J n')ᵀ *ᵥ πX + (P.C n')ᵀ *ᵥ πAll -
          ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).α = P.d n' ∧
        (P.E n')ᵀ *ᵥ πAll = P.h n' ∧
        ∀ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i =
          sddpTransProb M agg (sddpSubproblemKey M agg n') σ''.1 := Iff.rfl

/-- Repaired SDDP Benders optimality cut retaining the complete dual subgradient across
`(xPar, zPar, ζ)` (`\eqref{eq:sddp_cut}`). -/
noncomputable def repairedSDDPCut (n' : N) (πX : Fin (P.mX n') → ℝ)
    (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) : SDDPCut agg k ℓ :=
  { α := (P.F n')ᵀ *ᵥ πX + (P.A n')ᵀ *ᵥ πAll
    βPar := (P.B n')ᵀ *ᵥ πAll
    βFull := fun idx ↦
      (@ite (Fin ℓ → ℝ) (idx = agg.phi n') (Classical.propDecidable _)
        (-((P.D n')ᵀ *ᵥ πAll) +
          ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βPar)
        0) + ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βFull idx
    γ := πX ⬝ᵥ P.f n' + πAll ⬝ᵥ P.b n' + ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i * (cuts σ''.1 i).γ }

theorem repairedSDDPCut_def (n' : N) (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) :
    repairedSDDPCut M P agg cuts n' πX πAll ηCut =
      { α := (P.F n')ᵀ *ᵥ πX + (P.A n')ᵀ *ᵥ πAll
        βPar := (P.B n')ᵀ *ᵥ πAll
        βFull := fun idx ↦
          (@ite (Fin ℓ → ℝ) (idx = agg.phi n') (Classical.propDecidable _)
            (-((P.D n')ᵀ *ᵥ πAll) +
              ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βPar)
            0) + ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βFull idx
        γ := πX ⬝ᵥ P.f n' + πAll ⬝ᵥ P.b n' +
          ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i * (cuts σ''.1 i).γ } := by rfl

@[simp]
theorem repairedSDDPCut_α (n' : N) (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) :
    (repairedSDDPCut M P agg cuts n' πX πAll ηCut).α =
      (P.F n')ᵀ *ᵥ πX + (P.A n')ᵀ *ᵥ πAll := by rfl

@[simp]
theorem repairedSDDPCut_βPar (n' : N) (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) :
    (repairedSDDPCut M P agg cuts n' πX πAll ηCut).βPar = (P.B n')ᵀ *ᵥ πAll := by rfl

@[simp]
theorem repairedSDDPCut_βFull (n' : N) (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) (idx : agg.VarIdx) :
    (repairedSDDPCut M P agg cuts n' πX πAll ηCut).βFull idx =
      (@ite (Fin ℓ → ℝ) (idx = agg.phi n') (Classical.propDecidable _)
        (-((P.D n')ᵀ *ᵥ πAll) +
          ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βPar)
        0) + ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βFull idx := by rfl

@[simp]
theorem repairedSDDPCut_γ (n' : N) (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) :
    (repairedSDDPCut M P agg cuts n' πX πAll ηCut).γ =
      πX ⬝ᵥ P.f n' + πAll ⬝ᵥ P.b n' +
        ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i * (cuts σ''.1 i).γ := by rfl

private theorem transpose_mulVec_dot {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (u : Fin a → ℝ) (x : Fin b → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ u := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

theorem repairedSDDPCut_eval (n' : N) (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζ : agg.VarIdx → Fin ℓ → ℝ) :
    (repairedSDDPCut M P agg cuts n' πX πAll ηCut).eval xPar zPar ζ =
      (P.F n' *ᵥ xPar + P.f n') ⬝ᵥ πX +
      (P.A n' *ᵥ xPar + P.B n' *ᵥ zPar + P.b n' - P.D n' *ᵥ ζ (agg.phi n')) ⬝ᵥ πAll +
      ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i *
        ((cuts σ''.1 i).βPar ⬝ᵥ ζ (agg.phi n') +
          (∑ idx : agg.VarIdx, (cuts σ''.1 i).βFull idx ⬝ᵥ ζ idx) + (cuts σ''.1 i).γ) := by
  classical
  rw [SDDPCut.eval_apply, repairedSDDPCut_α, repairedSDDPCut_βPar, repairedSDDPCut_γ]
  simp only [repairedSDDPCut_βFull]
  have hite : ∑ idx : agg.VarIdx,
      (@ite (Fin ℓ → ℝ) (idx = agg.phi n') (Classical.propDecidable _)
        (-((P.D n')ᵀ *ᵥ πAll) +
          ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βPar)
        0) ⬝ᵥ ζ idx =
      (-((P.D n')ᵀ *ᵥ πAll) + ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βPar) ⬝ᵥ
        ζ (agg.phi n') := by
    rw [Finset.sum_eq_single (agg.phi n')]
    · simp
    · intro idx _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfull : ∑ idx : agg.VarIdx,
      (∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βFull idx) ⬝ᵥ ζ idx =
      ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i *
        ∑ idx : agg.VarIdx, (cuts σ''.1 i).βFull idx ⬝ᵥ ζ idx := by
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hpar : (∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βPar) ⬝ᵥ ζ (agg.phi n') =
      ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i * ((cuts σ''.1 i).βPar ⬝ᵥ ζ (agg.phi n')) := by
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsplit : ∑ idx : agg.VarIdx,
      ((@ite (Fin ℓ → ℝ) (idx = agg.phi n') (Classical.propDecidable _)
        (-((P.D n')ᵀ *ᵥ πAll) +
          ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βPar)
        0) +
        ∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i • (cuts σ''.1 i).βFull idx) ⬝ᵥ ζ idx =
      (-((P.D n')ᵀ *ᵥ πAll)) ⬝ᵥ ζ (agg.phi n') +
      (∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i * ((cuts σ''.1 i).βPar ⬝ᵥ ζ (agg.phi n'))) +
      (∑ σ'', ∑ i : CutIdx σ''.1, ηCut σ'' i *
        ∑ idx : agg.VarIdx, (cuts σ''.1 i).βFull idx ⬝ᵥ ζ idx) := by
    simp only [add_dotProduct, Finset.sum_add_distrib, hite, hfull, hpar]
  rw [hsplit]
  simp only [add_dotProduct, sub_dotProduct, neg_dotProduct, transpose_mulVec_dot,
    dotProduct_comm πX (P.f n'), dotProduct_comm πAll (P.b n'), mul_add, Finset.sum_add_distrib]
  ring

/-- Dual Farkas ray `(wX, wAll, wCut)` certifying infeasibility of the SDDP subproblem LP. -/
def IsSDDPSubproblemFarkasRay (n' : N) (wX : Fin (P.mX n') → ℝ) (wAll : Fin (P.mAll n') → ℝ)
    (wCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) : Prop :=
  0 ≤ wX ∧ 0 ≤ wAll ∧ (∀ σ'' i, 0 ≤ wCut σ'' i) ∧
    (P.J n')ᵀ *ᵥ wX + (P.C n')ᵀ *ᵥ wAll -
      ∑ σ'', ∑ i : CutIdx σ''.1, wCut σ'' i • (cuts σ''.1 i).α = 0 ∧
    (P.E n')ᵀ *ᵥ wAll = 0 ∧ ∀ σ'', ∑ i : CutIdx σ''.1, wCut σ'' i = 0

theorem isSDDPSubproblemFarkasRay_iff (n' : N) (wX : Fin (P.mX n') → ℝ)
    (wAll : Fin (P.mAll n') → ℝ)
    (wCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ) :
    IsSDDPSubproblemFarkasRay M P agg cuts n' wX wAll wCut ↔
      0 ≤ wX ∧ 0 ≤ wAll ∧ (∀ σ'' i, 0 ≤ wCut σ'' i) ∧
        (P.J n')ᵀ *ᵥ wX + (P.C n')ᵀ *ᵥ wAll -
          ∑ σ'', ∑ i : CutIdx σ''.1, wCut σ'' i • (cuts σ''.1 i).α = 0 ∧
        (P.E n')ᵀ *ᵥ wAll = 0 ∧ ∀ σ'', ∑ i : CutIdx σ''.1, wCut σ'' i = 0 := Iff.rfl

private theorem sddpLP_transpose_mulVec (n' : N)
    (y : SDDPRowIdx M P agg (CutIdx := CutIdx) n' → ℝ) :
    (∀ j, ((sddpLPMatrix M P agg cuts n')ᵀ *ᵥ y) (.inl j) =
      ((P.J n')ᵀ *ᵥ (fun i ↦ y (.inl i)) + (P.C n')ᵀ *ᵥ (fun i ↦ y (.inr (.inl i))) -
        ∑ σ'', ∑ idx : CutIdx σ''.1, y (.inr (.inr ⟨σ'', idx⟩)) • (cuts σ''.1 idx).α) j) ∧
    (∀ j, ((sddpLPMatrix M P agg cuts n')ᵀ *ᵥ y) (.inr (.inl j)) =
      ((P.E n')ᵀ *ᵥ (fun i ↦ y (.inr (.inl i)))) j) ∧
    (∀ σ'', ((sddpLPMatrix M P agg cuts n')ᵀ *ᵥ y) (.inr (.inr σ'')) =
      ∑ idx : CutIdx σ''.1, y (.inr (.inr ⟨σ'', idx⟩))) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun σ'' ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma, sddpLPMatrix, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg, mul_comm, add_assoc]
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      sddpLPMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma, sddpLPMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single σ'']
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [sddpDelta_self, one_mul]
    · intro τ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by rw [sddpDelta_ne hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sddpLP_rhs_dot (n' : N) (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ)
    (ζPar : agg.VarIdx → Fin ℓ → ℝ) (y : SDDPRowIdx M P agg (CutIdx := CutIdx) n' → ℝ) :
    sddpLPRHS M P agg cuts n' xPar zPar ζPar ⬝ᵥ y =
      (repairedSDDPCut M P agg cuts n' (fun i ↦ y (.inl i)) (fun i ↦ y (.inr (.inl i)))
        (fun σ'' idx ↦ y (.inr (.inr ⟨σ'', idx⟩)))).eval xPar zPar ζPar := by
  rw [repairedSDDPCut_eval]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, sddpLPRHS, mul_comm, add_assoc]

/-- Weak-duality lower bound of `repairedSDDPCut` against `sddpSubproblemVal`. -/
theorem MSILP.repairedSDDPCut_le_sddpSubproblemVal (n' : N)
    {πX : Fin (P.mX n') → ℝ} {πAll : Fin (P.mAll n') → ℝ}
    {ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ}
    (hDual : IsSDDPSubproblemDualFeasible M P agg cuts n' πX πAll ηCut)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζ : agg.VarIdx → Fin ℓ → ℝ) :
    ((repairedSDDPCut M P agg cuts n' πX πAll ηCut).eval xPar zPar ζ : EReal) ≤
      P.sddpSubproblemVal M agg cuts n' xPar zPar ζ := by
  obtain ⟨hπX, hπAll, hη, hd, hh, hprob⟩ := (isSDDPSubproblemDualFeasible_iff M P agg cuts n'
    πX πAll ηCut).mp hDual
  let y : SDDPRowIdx M P agg (CutIdx := CutIdx) n' → ℝ :=
    Sum.elim πX (Sum.elim πAll (fun p ↦ ηCut p.1 p.2))
  have hyDual : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (sddpLPMatrix M P agg cuts n') (sddpLPCost M P agg n') y := by
    rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
    obtain ⟨hJ, hE, hT⟩ := sddpLP_transpose_mulVec M P agg cuts n' y
    refine ⟨funext fun col ↦ ?_, fun row ↦ ?_⟩
    · rcases col with j | j | σ''
      · rw [hJ j]; exact congrFun hd j
      · rw [hE j]; exact congrFun hh j
      · rw [hT σ'']; exact hprob σ''
    · rcases row with i | i | ⟨σ'', idx⟩
      exacts [hπX i, hπAll i, hη σ'' idx]
  rw [P.sddpSubproblemVal_def]; refine le_sInf ?_
  rintro _ ⟨_, ⟨xSub, ySub, ζSub, θChild, hfeas, rfl⟩, rfl⟩
  have hζ : ζSub = ζ := (P.isSDDPSubproblemFeasible_def M agg _ _ _ _ _ _ _ _ _).mp hfeas |>.2.1
  rw [hζ] at hfeas
  have hwd := LinearProgramming.unrestrictedIneq_weak_duality
    ((sddpLP_primalFeas_iff M P agg cuts n' xPar zPar ζ xSub ySub θChild).mpr hfeas) hyDual
  rw [sddpLP_rhs_dot, sddpLP_cost_dot] at hwd; exact EReal.coe_le_coe_iff.mpr hwd

/-- Existence of a dual-feasible `repairedSDDPCut` tight at any primal-optimal solution of the
local-copy SDDP subproblem LP. -/
theorem MSILP.exists_tight_repairedSDDPCut_of_primalOptimal (n' : N)
    {xPar : Fin k → ℝ} {zPar : Fin ℓ → ℝ} {ζPar : agg.VarIdx → Fin ℓ → ℝ}
    {xHat : Fin k → ℝ} {yHat : Fin r → ℝ}
    {θHat : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')) → ℝ}
    (hFeas : P.IsSDDPSubproblemFeasible M agg cuts n' xPar zPar ζPar xHat yHat ζPar θHat)
    (hOpt : ∀ xSub ySub ζSub θChild,
      P.IsSDDPSubproblemFeasible M agg cuts n' xPar zPar ζPar xSub ySub ζSub θChild →
        P.sddpSubproblemObj M agg n' xHat yHat θHat ≤
          P.sddpSubproblemObj M agg n' xSub ySub θChild) :
    ∃ (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
      (ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
        CutIdx σ''.1 → ℝ),
      IsSDDPSubproblemDualFeasible M P agg cuts n' πX πAll ηCut ∧
      ((repairedSDDPCut M P agg cuts n' πX πAll ηCut).eval xPar zPar ζPar : EReal) =
        P.sddpSubproblemVal M agg cuts n' xPar zPar ζPar := by
  have hpOpt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (sddpLPMatrix M P agg cuts n')
      (sddpLPRHS M P agg cuts n' xPar zPar ζPar) (sddpLPCost M P agg n')
      (sddpLPPack M agg n' xHat yHat θHat) := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff]
    refine ⟨(sddpLP_primalFeas_iff M P agg cuts n' xPar zPar ζPar xHat yHat θHat).mpr hFeas,
      fun u hu ↦ ?_⟩
    have huP : u = sddpLPPack M agg n' (fun j ↦ u (.inl j)) (fun j ↦ u (.inr (.inl j)))
        (fun σ'' ↦ u (.inr (.inr σ''))) := by ext col; rcases col with j | j | σ'' <;> rfl
    rw [huP] at hu ⊢; rw [sddpLP_cost_dot, sddpLP_cost_dot]
    exact hOpt _ _ ζPar _ ((sddpLP_primalFeas_iff M P agg cuts n' xPar zPar ζPar _ _ _).mp hu)
  obtain ⟨y, hyOpt, hyEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal hpOpt
  obtain ⟨hAt, hyn⟩ :=
    LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mp hyOpt.isUnrestrictedIneqDualFeasible
  obtain ⟨hJ, hE, hT⟩ := sddpLP_transpose_mulVec M P agg cuts n' y
  have hDual : IsSDDPSubproblemDualFeasible M P agg cuts n' (fun i ↦ y (.inl i))
      (fun i ↦ y (.inr (.inl i))) (fun σ'' idx ↦ y (.inr (.inr ⟨σ'', idx⟩))) :=
    ⟨fun i ↦ hyn (.inl i), fun i ↦ hyn (.inr (.inl i)),
      fun σ'' idx ↦ hyn (.inr (.inr ⟨σ'', idx⟩)),
      funext fun j ↦ (hJ j).symm.trans (congrFun hAt (.inl j)),
      funext fun j ↦ (hE j).symm.trans (congrFun hAt (.inr (.inl j))),
      fun σ'' ↦ (hT σ'').symm.trans (congrFun hAt (.inr (.inr σ'')))⟩
  refine ⟨_, _, _, hDual, le_antisymm
    (P.repairedSDDPCut_le_sddpSubproblemVal M agg cuts n' hDual xPar zPar ζPar) ?_⟩
  rw [sddpLP_rhs_dot, sddpLP_cost_dot] at hyEq
  rw [P.sddpSubproblemVal_def, hyEq]; exact sInf_le ⟨_, ⟨xHat, yHat, ζPar, θHat, hFeas, rfl⟩, rfl⟩

/-- Farkas feasibility cut characterization for the local-copy SDDP subproblem LP via
`Matrix.exists_mulVec_le_iff_not_exists_dual`. -/
theorem MSILP.sddpSubproblemVal_eq_top_iff_exists_farkas (n' : N)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζPar : agg.VarIdx → Fin ℓ → ℝ) :
    P.sddpSubproblemVal M agg cuts n' xPar zPar ζPar = ⊤ ↔
      ∃ (wX : Fin (P.mX n') → ℝ) (wAll : Fin (P.mAll n') → ℝ)
        (wCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
          CutIdx σ''.1 → ℝ),
        IsSDDPSubproblemFarkasRay M P agg cuts n' wX wAll wCut ∧
        0 < (repairedSDDPCut M P agg cuts n' wX wAll wCut).eval xPar zPar ζPar := by
  have htop : P.sddpSubproblemVal M agg cuts n' xPar zPar ζPar = ⊤ ↔
      ¬ ∃ u : SDDPColIdx M agg k r n' → ℝ,
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible (sddpLPMatrix M P agg cuts n')
          (sddpLPRHS M P agg cuts n' xPar zPar ζPar) u := by
    refine ⟨fun hT ⟨u, hu⟩ ↦ ?_, fun hno ↦ ?_⟩
    · let xS : Fin k → ℝ := fun j ↦ u (.inl j)
      let yS : Fin r → ℝ := fun j ↦ u (.inr (.inl j))
      let θS : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')) → ℝ :=
        fun σ'' ↦ u (.inr (.inr σ''))
      have huP : u = sddpLPPack M agg n' xS yS θS := by
        ext col; rcases col with j | j | σ'' <;> rfl
      rw [huP] at hu
      have hle : P.sddpSubproblemVal M agg cuts n' xPar zPar ζPar ≤
          (P.sddpSubproblemObj M agg n' xS yS θS : EReal) := by
        rw [P.sddpSubproblemVal_def]
        exact sInf_le ⟨_, ⟨xS, yS, ζPar, θS,
          (sddpLP_primalFeas_iff M P agg cuts n' xPar zPar ζPar xS yS θS).mp hu, rfl⟩, rfl⟩
      rw [hT] at hle; exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    · rw [P.sddpSubproblemVal_def]
      have hemp : { val : ℝ | ∃ xSub ySub ζSub θChild,
          P.IsSDDPSubproblemFeasible M agg cuts n' xPar zPar ζPar xSub ySub ζSub θChild ∧
          val = P.sddpSubproblemObj M agg n' xSub ySub θChild } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨xSub, ySub, ζSub, θChild, hf, _⟩ ↦ by
          have hζ := (P.isSDDPSubproblemFeasible_def M agg _ _ _ _ _ _ _ _ _).mp hf |>.2.1
          rw [hζ] at hf
          exact hno ⟨_, (sddpLP_primalFeas_iff M P agg cuts n' xPar zPar ζPar _ _ _).mpr hf⟩
      rw [hemp, Set.image_empty, sInf_empty]
  have hprim : (∃ u : SDDPColIdx M agg k r n' → ℝ,
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible (sddpLPMatrix M P agg cuts n')
          (sddpLPRHS M P agg cuts n' xPar zPar ζPar) u) ↔
      (∃ u : SDDPColIdx M agg k r n' → ℝ,
        (-sddpLPMatrix M P agg cuts n') *ᵥ u ≤ -sddpLPRHS M P agg cuts n' xPar zPar ζPar) :=
    exists_congr fun u ↦ by
      rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, Pi.le_def]
      exact forall_congr' fun row ↦ by
        simp only [Matrix.neg_mulVec, Pi.neg_apply]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [htop, hprim, Matrix.exists_mulVec_le_iff_not_exists_dual, not_not]
  constructor
  · rintro ⟨w, hw0, hAw, hwlt⟩
    rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_zero] at hAw
    rw [dotProduct_neg, dotProduct_comm, neg_lt_zero, sddpLP_rhs_dot] at hwlt
    obtain ⟨hJ, hE, hT⟩ := sddpLP_transpose_mulVec M P agg cuts n' w
    exact ⟨fun i ↦ w (.inl i), fun i ↦ w (.inr (.inl i)),
      fun σ'' idx ↦ w (.inr (.inr ⟨σ'', idx⟩)),
      ⟨fun i ↦ hw0 (.inl i), fun i ↦ hw0 (.inr (.inl i)),
        fun σ'' idx ↦ hw0 (.inr (.inr ⟨σ'', idx⟩)),
        funext fun j ↦ (hJ j).symm.trans (congrFun hAw (.inl j)),
        funext fun j ↦ (hE j).symm.trans (congrFun hAw (.inr (.inl j))),
        fun σ'' ↦ (hT σ'').symm.trans (congrFun hAw (.inr (.inr σ'')))⟩, hwlt⟩
  · rintro ⟨wX, wAll, wCut, ⟨hX, hAll, hC, hJ0, hE0, hT0⟩, hpos⟩
    let w : SDDPRowIdx M P agg (CutIdx := CutIdx) n' → ℝ :=
      Sum.elim wX (Sum.elim wAll (fun p ↦ wCut p.1 p.2))
    obtain ⟨hJ, hE, hT⟩ := sddpLP_transpose_mulVec M P agg cuts n' w
    refine ⟨w, fun row ↦ by rcases row with i | i | ⟨σ'', idx⟩; exacts [hX i, hAll i, hC σ'' idx],
      ?_, ?_⟩
    · rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_zero]
      ext col; rcases col with j | j | σ''
      · rw [hJ j]; exact congrFun hJ0 j
      · rw [hE j]; exact congrFun hE0 j
      · rw [hT σ'']; exact hT0 σ''
    · rw [dotProduct_neg, dotProduct_comm, neg_lt_zero, sddpLP_rhs_dot]; exact hpos

end RepairedCuts

namespace MSILP

/-- Outer-approximation lower bound: whenever all child cuts satisfy `IsSDDPSubproblemCut`,
`sddpSubproblemVal` globally underestimates `aggParentCostToGo`. -/
theorem sddpSubproblemVal_le_aggParentCostToGo {N : Type*} [Fintype N] [DecidableEq N]
    {s k r ℓ : ℕ} (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ)
    (agg : StageAggregation M.tree) {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (hPG : IsPolicyGraphConsistent M agg) {n : N}
    (hValid : ∀ σ' ∈ sddpChildSubproblems M agg (sddpSubproblemKey M agg n),
      ∀ i : CutIdx σ', P.IsSDDPSubproblemCut M agg σ' (cuts σ' i))
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζPar : agg.VarIdx → Fin ℓ → ℝ) :
    P.sddpSubproblemVal M agg cuts n xPar zPar ζPar ≤
      P.aggParentCostToGo agg n xPar zPar ζPar := by
  classical
  rw [P.aggParentCostToGo_bellman]
  refine le_sInf ?_; rintro _ ⟨xNode, yNode, hcont, rfl⟩
  have hch_ex : ∀ σ' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)),
      ∃ c ∈ M.tree.children n, sddpSubproblemKey M agg c = σ'.1 := fun σ' ↦ by
    obtain ⟨m, hm, c', hc', hkc'⟩ := mem_sddpChildSubproblems_iff.mp σ'.2
    obtain ⟨c, hc, hkc, _⟩ := hPG m n c' (mem_sddpSubproblemNodes_iff.mp hm) hc'
    exact ⟨c, hc, hkc.trans hkc'⟩
  let L (c : N) : Set ℝ := { r : ℝ | ∃ i : CutIdx (sddpSubproblemKey M agg c),
    r = (cuts (sddpSubproblemKey M agg c) i).eval xNode (ζPar (agg.phi n)) ζPar }
  refine sInf_le_upperAdd_upperSum_of_cuts (fun c _ ↦ M.tree.transProb_pos n c) (L := L)
    (fun c hc _ ⟨i, hr⟩ ↦ hr ▸ (P.isSDDPSubproblemCut_iff M agg).mp
      (hValid (sddpSubproblemKey M agg c)
        (mem_sddpChildSubproblems_iff.mpr ⟨n, mem_sddpSubproblemNodes_iff.mpr rfl, c, hc, rfl⟩)
        i)
      c (mem_sddpSubproblemNodes_iff.mpr rfl) xNode (ζPar (agg.phi n)) ζPar)
    (P.nodeContCost n xNode yNode) fun θNode hθNode ↦ ?_
  let θSub : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ :=
    fun σ' ↦ θNode (hch_ex σ').choose
  have hcast : ∀ {σ₁ σ₂ : SDDPSubproblemKey M agg}, σ₁ = σ₂ → ∀ j : CutIdx σ₂,
      ∃ j' : CutIdx σ₁, cuts σ₁ j' = cuts σ₂ j := by rintro _ _ rfl j; exact ⟨j, rfl⟩
  have hfeas : P.IsSDDPSubproblemFeasible M agg cuts n xPar zPar ζPar xNode yNode ζPar θSub := by
    rw [P.isSDDPSubproblemFeasible_iff_nodeContFeasible]
    refine ⟨rfl, hcont, fun σ' i ↦ ?_⟩
    obtain ⟨hc, hkc⟩ := (hch_ex σ').choose_spec
    obtain ⟨j', hj'⟩ := hcast hkc i
    exact hθNode _ hc _ ⟨j', by rw [hj']⟩
  have hsum : ∑ σ' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)),
        sddpTransProb M agg (sddpSubproblemKey M agg n) σ'.1 * θSub σ' =
      ∑ c ∈ M.tree.children n, M.tree.transProb n c * θNode c := by
    refine Finset.sum_bij (fun σ' _ ↦ (hch_ex σ').choose)
      (fun σ' _ ↦ (hch_ex σ').choose_spec.1)
      (fun σ₁ _ σ₂ _ heq ↦ Subtype.ext ((hch_ex σ₁).choose_spec.2.symm.trans
        (heq ▸ (hch_ex σ₂).choose_spec.2)))
      (fun c hc ↦ ⟨⟨sddpSubproblemKey M agg c, mem_sddpChildSubproblems_iff.mpr
          ⟨n, mem_sddpSubproblemNodes_iff.mpr rfl, c, hc, rfl⟩⟩, Finset.mem_univ _,
        M.mcState_injOn_children n (hch_ex _).choose_spec.1 hc
          (sddpSubproblemKey_eq_iff.mp (hch_ex _).choose_spec.2).2.1⟩) fun σ' _ ↦ ?_
    obtain ⟨hc, hkc⟩ := (hch_ex σ').choose_spec
    exact congrArg (· * θNode (hch_ex σ').choose)
      ((congrArg (sddpTransProb M agg (sddpSubproblemKey M agg n)) hkc.symm).trans
        (sddpTransProb_eq_transProb M agg hc))
  rw [P.sddpSubproblemVal_def]
  exact sInf_le ⟨_, ⟨xNode, yNode, ζPar, θSub, hfeas, rfl⟩,
    by rw [P.sddpSubproblemObj_apply, hsum]⟩

/-- Universal validity of `repairedSDDPCut` across ALL nodes in `sddpSubproblemNodes M agg σ'` and
hence across every policy-graph parent (e.g., Example 3 / Figure 3 where a cut from `trajLDD` is
valid for both `trajLD` and `trajLL`). -/
theorem isSDDPSubproblemCut_repairedSDDPCut {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
    (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
    {CutIdx : SDDPSubproblemKey M agg → Type*} [∀ σ', Fintype (CutIdx σ')]
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (hM : IsMarkovStageData M P)
    (hPG : IsPolicyGraphConsistent M agg) {n' : N} (hn' : n' ≠ M.tree.root)
    (hValid : ∀ σ'' ∈ sddpChildSubproblems M agg (sddpSubproblemKey M agg n'),
      ∀ i : CutIdx σ'', P.IsSDDPSubproblemCut M agg σ'' (cuts σ'' i))
    {πX : Fin (P.mX n') → ℝ} {πAll : Fin (P.mAll n') → ℝ}
    {ηCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ}
    (hDual : IsSDDPSubproblemDualFeasible M P agg cuts n' πX πAll ηCut) :
    P.IsSDDPSubproblemCut M agg (sddpSubproblemKey M agg n')
      (repairedSDDPCut M P agg cuts n' πX πAll ηCut) := by
  rw [P.isSDDPSubproblemCut_iff]; intro n'' hn'' xPar zPar ζ
  have hkey := mem_sddpSubproblemNodes_iff.mp hn''
  have hn''ne : n'' ≠ M.tree.root := fun hr ↦ hn' <| M.tree.stage_eq_zero_iff.mp <|
    (sddpSubproblemKey_eq_iff.mp hkey).1.symm.trans (hr ▸ M.tree.stage_root)
  calc ((repairedSDDPCut M P agg cuts n' πX πAll ηCut).eval xPar zPar ζ : EReal)
      ≤ P.sddpSubproblemVal M agg cuts n' xPar zPar ζ :=
        P.repairedSDDPCut_le_sddpSubproblemVal M agg cuts n' hDual xPar zPar ζ
    _ ≤ P.aggParentCostToGo agg n' xPar zPar ζ :=
        P.sddpSubproblemVal_le_aggParentCostToGo M agg cuts hPG hValid xPar zPar ζ
    _ = P.aggParentCostToGo agg n'' xPar zPar ζ :=
        P.aggParentCostToGo_eq_of_sddpSubproblemKey_eq hM hPG hn' hn''ne hkey.symm xPar zPar ζ

/-- Universal validity of Farkas feasibility cuts across all policy-graph parents. -/
theorem sddpSubproblem_farkas_cut_le_zero {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
    (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
    {CutIdx : SDDPSubproblemKey M agg → Type*} [∀ σ', Fintype (CutIdx σ')]
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (hM : IsMarkovStageData M P)
    (hPG : IsPolicyGraphConsistent M agg) {n' : N} (hn' : n' ≠ M.tree.root)
    (hValid : ∀ σ'' ∈ sddpChildSubproblems M agg (sddpSubproblemKey M agg n'),
      ∀ i : CutIdx σ'', P.IsSDDPSubproblemCut M agg σ'' (cuts σ'' i))
    {wX : Fin (P.mX n') → ℝ} {wAll : Fin (P.mAll n') → ℝ}
    {wCut : ∀ σ'' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n')),
      CutIdx σ''.1 → ℝ}
    (hRay : IsSDDPSubproblemFarkasRay M P agg cuts n' wX wAll wCut)
    {n'' : N} (hn'' : n'' ∈ sddpSubproblemNodes M agg (sddpSubproblemKey M agg n'))
    {xPar : Fin k → ℝ} {zPar : Fin ℓ → ℝ} {ζ : agg.VarIdx → Fin ℓ → ℝ}
    (hFeas : P.aggParentCostToGo agg n'' xPar zPar ζ ≠ ⊤) :
    (repairedSDDPCut M P agg cuts n' wX wAll wCut).eval xPar zPar ζ ≤ 0 := by
  by_contra hlt; push Not at hlt
  have htop := (P.sddpSubproblemVal_eq_top_iff_exists_farkas M agg cuts n' xPar zPar ζ).mpr
    ⟨wX, wAll, wCut, hRay, hlt⟩
  have hkey := mem_sddpSubproblemNodes_iff.mp hn''
  have hn''ne : n'' ≠ M.tree.root := fun hr ↦ hn' <| M.tree.stage_eq_zero_iff.mp <|
    (sddpSubproblemKey_eq_iff.mp hkey).1.symm.trans (hr ▸ M.tree.stage_root)
  have hle : P.sddpSubproblemVal M agg cuts n' xPar zPar ζ ≤
      P.aggParentCostToGo agg n'' xPar zPar ζ := by
    rw [P.aggParentCostToGo_eq_of_sddpSubproblemKey_eq hM hPG hn''ne hn' hkey]
    exact P.sddpSubproblemVal_le_aggParentCostToGo M agg cuts hPG hValid xPar zPar ζ
  rw [htop] at hle; exact hFeas (top_le_iff.mp hle)

/-! ### 2. Multi-Cut SDDP Master Problem, `S-LB`/`S-UB` Bounds, Exactness, and Metrics -/

section MasterAndBounds

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
  (P : MSILP N T k r ℓ) (agg : StageAggregation T)

/-- First-stage objective cost of `\eqref{SDDP-master}`. -/
def sddpFirstStageCost (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) : ℝ :=
  (∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n)))) +
    P.nodeContCost T.root xRoot yRoot

@[simp, grind =]
theorem sddpFirstStageCost_apply (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.sddpFirstStageCost agg xRoot yRoot zA =
      (∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n)))) +
        P.nodeContCost T.root xRoot yRoot := by rfl

/-- Feasibility of `(xRoot, yRoot, zA, θ)` in `\eqref{SDDP-master}`. -/
def SDDPMasterFeasible {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ)
    (θ : ↥(T.children T.root) → ℝ) : Prop :=
  P.IsAggFirstStageFeasible agg xRoot yRoot zA ∧
    ∀ (n' : ↥(T.children T.root)) (i : MasterCutIdx n'.1),
      (masterCuts n' i).eval xRoot (intVecToReal (zA (agg.phi T.root)))
        (fun idx ↦ intVecToReal (zA idx)) ≤ θ n'

theorem sddpMasterFeasible_iff {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ)
    (θ : ↥(T.children T.root) → ℝ) :
    P.SDDPMasterFeasible agg masterCuts xRoot yRoot zA θ ↔
      P.IsAggFirstStageFeasible agg xRoot yRoot zA ∧
        ∀ (n' : ↥(T.children T.root)) (i : MasterCutIdx n'.1),
          (masterCuts n' i).eval xRoot (intVecToReal (zA (agg.phi T.root)))
            (fun idx ↦ intVecToReal (zA idx)) ≤ θ n' := by rfl

/-- Objective value of `\eqref{SDDP-master}`. -/
noncomputable def sddpMasterObj (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) (θ : ↥(T.children T.root) → ℝ) : ℝ :=
  P.sddpFirstStageCost agg xRoot yRoot zA +
    ∑ n' : ↥(T.children T.root), T.transProb T.root n'.1 * θ n'

theorem sddpMasterObj_def (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) (θ : ↥(T.children T.root) → ℝ) :
    P.sddpMasterObj agg xRoot yRoot zA θ =
      P.sddpFirstStageCost agg xRoot yRoot zA +
        ∑ n' : ↥(T.children T.root), T.transProb T.root n'.1 * θ n' := by rfl

/-- Extended-real optimal value $\bar{Q}_{\mathsf{r}}$ (`S-LB`) of `\eqref{SDDP-master}`. -/
noncomputable def sddpMasterVal {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ) : EReal :=
  sInf (Real.toEReal '' { val : ℝ |
    ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ)
      (θ : ↥(T.children T.root) → ℝ),
      P.SDDPMasterFeasible agg masterCuts xRoot yRoot zA θ ∧
      val = P.sddpMasterObj agg xRoot yRoot zA θ })

theorem sddpMasterVal_def {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ) :
    P.sddpMasterVal agg masterCuts =
      sInf (Real.toEReal '' { val : ℝ |
        ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ)
          (θ : ↥(T.children T.root) → ℝ),
          P.SDDPMasterFeasible agg masterCuts xRoot yRoot zA θ ∧
          val = P.sddpMasterObj agg xRoot yRoot zA θ }) := by rfl

/-- Real-valued optimal value of `\eqref{SDDP-master}` for bridging to
`Optimization.bendersMasterLowerBound`. -/
noncomputable def sddpMasterValReal {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ) : ℝ :=
  sInf { val : ℝ | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ)
    (θ : ↥(T.children T.root) → ℝ),
    P.SDDPMasterFeasible agg masterCuts xRoot yRoot zA θ ∧
    val = P.sddpMasterObj agg xRoot yRoot zA θ }

theorem sddpMasterValReal_def {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ) :
    P.sddpMasterValReal agg masterCuts =
      sInf { val : ℝ | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ)
        (θ : ↥(T.children T.root) → ℝ),
        P.SDDPMasterFeasible agg masterCuts xRoot yRoot zA θ ∧
        val = P.sddpMasterObj agg xRoot yRoot zA θ } := by rfl

/-- Weighted sum of root-child cuts bridging `\eqref{SDDP-master}` to
`Optimization.bendersMasterLowerBound`. -/
noncomputable def sddpMasterWeightedCut {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (sel : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1)
    (w : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ)) : ℝ :=
  ∑ n' : ↥(T.children T.root), T.transProb T.root n'.1 *
    (masterCuts n' (sel n')).eval w.1 (intVecToReal (w.2.2 (agg.phi T.root)))
      (fun idx ↦ intVecToReal (w.2.2 idx))

@[simp]
theorem sddpMasterWeightedCut_apply {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (sel : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1)
    (w : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ)) :
    sddpMasterWeightedCut agg masterCuts sel w =
      ∑ n' : ↥(T.children T.root), T.transProb T.root n'.1 *
        (masterCuts n' (sel n')).eval w.1 (intVecToReal (w.2.2 (agg.phi T.root)))
          (fun idx ↦ intVecToReal (w.2.2 idx)) := by rfl

/-- Bridge equating `sddpMasterValReal` with `Optimization.bendersMasterLowerBound`. -/
theorem sddpMasterValReal_eq_bendersMasterLowerBound {MasterCutIdx : N → Type*}
    [∀ n', Finite (MasterCutIdx n')] [∀ n', Nonempty (MasterCutIdx n')]
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (hNe : ∃ xR yR zA, P.IsAggFirstStageFeasible agg xR yR zA)
    (hBdd : BddBelow { z : ℝ | ∃ (w : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ))
      (α : ℝ), Optimization.BendersMasterFeasible
        { w : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ) |
          P.IsAggFirstStageFeasible agg w.1 w.2.1 w.2.2 }
        (sddpMasterWeightedCut agg masterCuts) w α ∧
      z = P.sddpFirstStageCost agg w.1 w.2.1 w.2.2 + α }) :
    P.sddpMasterValReal agg masterCuts =
      Optimization.bendersMasterLowerBound
        { w : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ) |
          P.IsAggFirstStageFeasible agg w.1 w.2.1 w.2.2 }
        (fun w ↦ P.sddpFirstStageCost agg w.1 w.2.1 w.2.2)
        (sddpMasterWeightedCut agg masterCuts) := by
  let _ := fun n' ↦ Fintype.ofFinite (MasterCutIdx n')
  rw [sddpMasterValReal_def, Optimization.bendersMasterLowerBound_apply]
  have hmax : ∀ (xR : Fin k → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
      ∃ sel : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1,
        ∀ (n' : ↥(T.children T.root)) (i : MasterCutIdx n'.1),
          (masterCuts n' i).eval xR (intVecToReal (zA (agg.phi T.root)))
            (fun idx ↦ intVecToReal (zA idx)) ≤
          (masterCuts n' (sel n')).eval xR (intVecToReal (zA (agg.phi T.root)))
            (fun idx ↦ intVecToReal (zA idx)) := fun xR zA ↦ by
    have h1 : ∀ n' : ↥(T.children T.root), ∃ i₀ : MasterCutIdx n'.1, ∀ i : MasterCutIdx n'.1,
        (masterCuts n' i).eval xR (intVecToReal (zA (agg.phi T.root)))
          (fun idx ↦ intVecToReal (zA idx)) ≤
        (masterCuts n' i₀).eval xR (intVecToReal (zA (agg.phi T.root)))
          (fun idx ↦ intVecToReal (zA idx)) := fun n' ↦ by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i : MasterCutIdx n'.1 ↦ (masterCuts n' i).eval xR
          (intVecToReal (zA (agg.phi T.root))) (fun idx ↦ intVecToReal (zA idx)))
        Finset.univ_nonempty
      exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    choose sel hsel using h1; exact ⟨sel, hsel⟩
  obtain ⟨x₀, y₀, z₀, hfs₀⟩ := hNe; obtain ⟨sel₀, hsel₀⟩ := hmax x₀ z₀
  let θ₀ : ↥(T.children T.root) → ℝ := fun n' ↦ (masterCuts n' (sel₀ n')).eval x₀
    (intVecToReal (z₀ (agg.phi T.root))) (fun idx ↦ intVecToReal (z₀ idx))
  have hSub : { val : ℝ | ∃ xR yR zA θ, P.SDDPMasterFeasible agg masterCuts xR yR zA θ ∧
        val = P.sddpMasterObj agg xR yR zA θ } ⊆
      { z : ℝ | ∃ (w : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ)) (α : ℝ),
        Optimization.BendersMasterFeasible
          { w : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ) |
            P.IsAggFirstStageFeasible agg w.1 w.2.1 w.2.2 }
          (sddpMasterWeightedCut agg masterCuts) w α ∧
        z = P.sddpFirstStageCost agg w.1 w.2.1 w.2.2 + α } := by
    rintro _ ⟨xR, yR, zA, θ, hfe, rfl⟩
    obtain ⟨hfs, hθ⟩ := (P.sddpMasterFeasible_iff agg masterCuts xR yR zA θ).mp hfe
    exact ⟨(xR, yR, zA), ∑ n' : ↥(T.children T.root), T.transProb T.root n'.1 * θ n',
      Optimization.bendersMasterFeasible_iff.mpr ⟨hfs, fun sel ↦ Finset.sum_le_sum fun n' _ ↦
        mul_le_mul_of_nonneg_left (hθ n' (sel n')) (T.transProb_pos T.root n'.1).le⟩, rfl⟩
  refine le_antisymm (le_csInf ⟨_, hSub ⟨x₀, y₀, z₀, θ₀,
      (P.sddpMasterFeasible_iff agg masterCuts x₀ y₀ z₀ θ₀).mpr ⟨hfs₀, hsel₀⟩, rfl⟩⟩ ?_)
    (csInf_le_csInf hBdd ⟨_, x₀, y₀, z₀, θ₀,
      (P.sddpMasterFeasible_iff agg masterCuts x₀ y₀ z₀ θ₀).mpr ⟨hfs₀, hsel₀⟩, rfl⟩ hSub)
  rintro _ ⟨⟨xR, yR, zA⟩, α, hf, rfl⟩
  obtain ⟨hfs, hAll⟩ := Optimization.bendersMasterFeasible_iff.mp hf
  obtain ⟨sel, hsel⟩ := hmax xR zA
  have h1 := hAll sel; rw [sddpMasterWeightedCut_apply] at h1
  exact le_trans (csInf_le (hBdd.mono hSub) ⟨xR, yR, zA, fun n' ↦ (masterCuts n' (sel n')).eval xR
    (intVecToReal (zA (agg.phi T.root))) (fun idx ↦ intVecToReal (zA idx)),
    (P.sddpMasterFeasible_iff agg masterCuts xR yR zA _).mpr ⟨hfs, hsel⟩, rfl⟩)
    (by rw [P.sddpMasterObj_def]; linarith)

/-- `S-LB` lower-bound theorem (`sec-methodology.tex`, Section 3.1.3): for any valid master cut
family (regardless of tolerance $\varepsilon \ge 0$, sample size $K$, or finite round limit),
$\bar{Q}_{\mathsf{r}} \le Q^A_{\mathsf{r}}$. -/
theorem sddpMasterVal_le_aggRootVal {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (hValid : ∀ (n' : ↥(T.children T.root)) (i : MasterCutIdx n'.1)
      (xRoot : Fin k → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
      ((masterCuts n' i).eval xRoot (intVecToReal (zA (agg.phi T.root)))
        (fun idx ↦ intVecToReal (zA idx)) : EReal) ≤
        P.aggCostToGo agg n'.1 xRoot (fun idx ↦ intVecToReal (zA idx))) :
    P.sddpMasterVal agg masterCuts ≤ P.aggRootVal agg := by
  rw [P.aggRootVal_def]
  refine le_sInf ?_; rintro _ ⟨xRoot, yRoot, zA, hfs, rfl⟩
  rw [← upperSum_attach (s := T.children T.root)]
  let L (n' : ↥(T.children T.root)) : Set ℝ := { r : ℝ | ∃ i : MasterCutIdx n'.1,
    r = (masterCuts n' i).eval xRoot (intVecToReal (zA (agg.phi T.root)))
      (fun idx ↦ intVecToReal (zA idx)) }
  refine sInf_le_upperAdd_upperSum_of_cuts (fun n' _ ↦ T.transProb_pos T.root n'.1) (L := L)
    (fun n' _ _ ⟨i, hr⟩ ↦ hr ▸ hValid n' i xRoot zA)
    (P.sddpFirstStageCost agg xRoot yRoot zA) fun θ hθ ↦ ?_
  have hfeas : P.SDDPMasterFeasible agg masterCuts xRoot yRoot zA θ :=
    (P.sddpMasterFeasible_iff agg masterCuts xRoot yRoot zA θ).mpr
      ⟨hfs, fun n' i ↦ hθ n' (Finset.mem_attach _ n') _ ⟨i, rfl⟩⟩
  rw [P.sddpMasterVal_def]
  exact sInf_le ⟨_, ⟨xRoot, yRoot, zA, θ, hfeas, rfl⟩,
    by rw [P.sddpMasterObj_def, ← Finset.univ_eq_attach]⟩

/-- Monotonicity of `sddpMasterVal` as additional cuts are added to the master pools. -/
theorem sddpMasterVal_mono_cuts {CutIdx₁ CutIdx₂ : N → Type*}
    (cuts₁ : ∀ n' : ↥(T.children T.root), CutIdx₁ n'.1 → SDDPCut agg k ℓ)
    (cuts₂ : ∀ n' : ↥(T.children T.root), CutIdx₂ n'.1 → SDDPCut agg k ℓ)
    (φ : ∀ n' : ↥(T.children T.root), CutIdx₁ n'.1 → CutIdx₂ n'.1)
    (hSub : ∀ n' i, cuts₂ n' (φ n' i) = cuts₁ n' i) :
    P.sddpMasterVal agg cuts₁ ≤ P.sddpMasterVal agg cuts₂ := by
  rw [P.sddpMasterVal_def, P.sddpMasterVal_def]; refine sInf_le_sInf ?_
  rintro _ ⟨_, ⟨xR, yR, zA, θ, hfe, rfl⟩, rfl⟩
  obtain ⟨hfs, hθ⟩ := (P.sddpMasterFeasible_iff agg cuts₂ xR yR zA θ).mp hfe
  exact ⟨_, ⟨xR, yR, zA, θ, (P.sddpMasterFeasible_iff agg cuts₁ xR yR zA θ).mpr
    ⟨hfs, fun n' i ↦ by rw [← hSub n' i]; exact hθ n' (φ n' i)⟩, rfl⟩, rfl⟩

/-- Exact evaluation (`S-UB`, Section 5.4) of a first-stage candidate `(xRoot, yRoot, zA)`. -/
noncomputable def sddpUpperBoundVal (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) : EReal :=
  upperAdd (P.sddpFirstStageCost agg xRoot yRoot zA : EReal)
    (upperSum (T.children T.root) (fun n ↦
      (T.transProb T.root n : EReal) *
        P.aggCostToGo agg n xRoot (fun idx ↦ intVecToReal (zA idx))))

theorem sddpUpperBoundVal_def (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.sddpUpperBoundVal agg xRoot yRoot zA =
      upperAdd (P.sddpFirstStageCost agg xRoot yRoot zA : EReal)
        (upperSum (T.children T.root) (fun n ↦
          (T.transProb T.root n : EReal) *
            P.aggCostToGo agg n xRoot (fun idx ↦ intVecToReal (zA idx)))) := by rfl

/-- `S-UB` upper-bound theorem: $Q^A_{\mathsf{r}} \le \mathrm{S\text{-}UB}(x_{\mathsf{r}},
y_{\mathsf{r}}, z^A)$ for every first-stage feasible candidate. -/
theorem aggRootVal_le_sddpUpperBoundVal {xRoot : Fin k → ℝ} {yRoot : Fin r → ℝ}
    {zA : agg.VarIdx → Fin ℓ → ℤ} (hfs : P.IsAggFirstStageFeasible agg xRoot yRoot zA) :
    P.aggRootVal agg ≤ P.sddpUpperBoundVal agg xRoot yRoot zA := by
  rw [P.aggRootVal_def, P.sddpUpperBoundVal_def]; exact sInf_le ⟨xRoot, yRoot, zA, hfs, rfl⟩

/-- Two-sided `S-LB` / `S-UB` sandwich: $\bar{Q}_{\mathsf{r}} \le Q^A_{\mathsf{r}} \le
\mathrm{S\text{-}UB}(x_{\mathsf{r}}, y_{\mathsf{r}}, z^A)$. -/
theorem sddp_lower_le_aggRootVal_le_upper {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (hValid : ∀ (n' : ↥(T.children T.root)) (i : MasterCutIdx n'.1)
      (xRoot : Fin k → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
      ((masterCuts n' i).eval xRoot (intVecToReal (zA (agg.phi T.root)))
        (fun idx ↦ intVecToReal (zA idx)) : EReal) ≤
        P.aggCostToGo agg n'.1 xRoot (fun idx ↦ intVecToReal (zA idx)))
    {xRoot : Fin k → ℝ} {yRoot : Fin r → ℝ} {zA : agg.VarIdx → Fin ℓ → ℤ}
    (hfs : P.IsAggFirstStageFeasible agg xRoot yRoot zA) :
    P.sddpMasterVal agg masterCuts ≤ P.aggRootVal agg ∧
      P.aggRootVal agg ≤ P.sddpUpperBoundVal agg xRoot yRoot zA :=
  ⟨P.sddpMasterVal_le_aggRootVal agg masterCuts hValid, P.aggRootVal_le_sddpUpperBoundVal agg hfs⟩

/-- Exactness (`exact = true`, Section 3.1.2): a master-optimal candidate with zero cut violation
across all root children proves $\bar{Q}_{\mathsf{r}} = Q^A_{\mathsf{r}} =
\mathrm{S\text{-}UB}(x_{\mathsf{r}}, y_{\mathsf{r}}, z^A)$. -/
theorem sddpMasterVal_eq_aggRootVal_of_tight {MasterCutIdx : N → Type*}
    (masterCuts : ∀ n' : ↥(T.children T.root), MasterCutIdx n'.1 → SDDPCut agg k ℓ)
    (hValid : ∀ (n' : ↥(T.children T.root)) (i : MasterCutIdx n'.1)
      (xRoot : Fin k → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
      ((masterCuts n' i).eval xRoot (intVecToReal (zA (agg.phi T.root)))
        (fun idx ↦ intVecToReal (zA idx)) : EReal) ≤
        P.aggCostToGo agg n'.1 xRoot (fun idx ↦ intVecToReal (zA idx)))
    {xRoot : Fin k → ℝ} {yRoot : Fin r → ℝ} {zA : agg.VarIdx → Fin ℓ → ℤ}
    {θ : ↥(T.children T.root) → ℝ}
    (hFeas : P.SDDPMasterFeasible agg masterCuts xRoot yRoot zA θ)
    (hOpt : (P.sddpMasterObj agg xRoot yRoot zA θ : EReal) = P.sddpMasterVal agg masterCuts)
    (hTight : ∀ n' : ↥(T.children T.root),
      (θ n' : EReal) = P.aggCostToGo agg n'.1 xRoot (fun idx ↦ intVecToReal (zA idx))) :
    P.sddpMasterVal agg masterCuts = P.aggRootVal agg ∧
      P.aggRootVal agg = P.sddpUpperBoundVal agg xRoot yRoot zA := by
  have hUB : P.sddpUpperBoundVal agg xRoot yRoot zA =
      (P.sddpMasterObj agg xRoot yRoot zA θ : EReal) := by
    rw [P.sddpUpperBoundVal_def, P.sddpMasterObj_def, ← upperSum_attach (s := T.children T.root),
      ← Finset.univ_eq_attach]
    have hsum : upperSum (Finset.univ : Finset ↥(T.children T.root))
        (fun n' ↦ (T.transProb T.root n'.1 : EReal) *
          P.aggCostToGo agg n'.1 xRoot (fun idx ↦ intVecToReal (zA idx))) =
        ((∑ n' : ↥(T.children T.root), T.transProb T.root n'.1 * θ n' : ℝ) : EReal) := by
      rw [← upperSum_coe]
      exact upperSum_congr rfl fun n' _ ↦ by rw [← hTight n', EReal.coe_mul]
    rw [hsum, upperAdd_coe]
  obtain ⟨hfs, _⟩ := (P.sddpMasterFeasible_iff agg masterCuts xRoot yRoot zA θ).mp hFeas
  obtain ⟨hLB, hleUB⟩ := P.sddp_lower_le_aggRootVal_le_upper agg masterCuts hValid hfs
  rw [hUB, hOpt] at hleUB
  exact ⟨le_antisymm hLB hleUB, (le_antisymm hLB hleUB).symm.trans (hOpt.symm.trans hUB.symm)⟩

end MasterAndBounds

end MSILP

/-- Section 5.2 relative gap closed over `HN`:
$(Obj_{\mathrm{HN}} - Obj_i) / (Obj_{\mathrm{HN}} - Obj_{\mathrm{FH}})$. -/
noncomputable def gainOverHN (hnVal fhVal val : ℝ) : ℝ := (hnVal - val) / (hnVal - fhVal)

@[simp, grind =]
theorem gainOverHN_apply (hnVal fhVal val : ℝ) :
    gainOverHN hnVal fhVal val = (hnVal - val) / (hnVal - fhVal) := by rfl

/-- `gainOverHN` evaluates to $0$ at `hnVal`. -/
theorem gainOverHN_hn_eq_zero (hnVal fhVal : ℝ) : gainOverHN hnVal fhVal hnVal = 0 := by
  simp [gainOverHN_apply]

/-- `gainOverHN` evaluates to $1$ at `fhVal` whenever `fhVal < hnVal`. -/
theorem gainOverHN_fh_eq_one {hnVal fhVal : ℝ} (h : fhVal < hnVal) :
    gainOverHN hnVal fhVal fhVal = 1 := div_self (sub_pos.mpr h).ne'

/-- Monotonicity chain for Section 5.2 `% Gain over HN` across `MA`, `PM`, and `MM`. -/
theorem gainOverHN_chain {hnVal maVal pmVal mmVal fhVal : ℝ}
    (hStrict : fhVal < hnVal) (hFhMm : fhVal ≤ mmVal) (hMmPm : mmVal ≤ pmVal)
    (hPmMa : pmVal ≤ maVal) (hMaHn : maVal ≤ hnVal) :
    0 ≤ gainOverHN hnVal fhVal maVal ∧
      gainOverHN hnVal fhVal maVal ≤ gainOverHN hnVal fhVal pmVal ∧
      gainOverHN hnVal fhVal pmVal ≤ gainOverHN hnVal fhVal mmVal ∧
      gainOverHN hnVal fhVal mmVal ≤ 1 := by
  have hden : 0 < hnVal - fhVal := sub_pos.mpr hStrict
  refine ⟨div_nonneg (sub_nonneg.mpr hMaHn) hden.le,
    div_le_div_of_nonneg_right (by linarith) hden.le,
    div_le_div_of_nonneg_right (by linarith) hden.le, ?_⟩
  rw [gainOverHN_apply, div_le_one hden]; linarith

/-- Sections 3.1.3 and 5.4 optimality-gap overestimation via `S-LB`: when $0 < \mathrm{S\text{-}LB}
\le z^* \le \mathrm{UB}$, both `Optimization.relativeOptimalityGap` and $(UB - \cdot)/\cdot$
overestimate the true gap when evaluated at `S-LB`. -/
theorem relativeOptimalityGap_le_of_sddpLowerBound {sLb zStar ub : ℝ}
    (hsLb : 0 < sLb) (hLb : sLb ≤ zStar) (hUb : zStar ≤ ub) :
    Optimization.relativeOptimalityGap ub zStar ≤ Optimization.relativeOptimalityGap ub sLb ∧
      (ub - zStar) / zStar ≤ (ub - sLb) / sLb := by
  have hzPos : 0 < zStar := lt_of_lt_of_le hsLb hLb
  have hubPos : 0 < ub := lt_of_lt_of_le hzPos hUb
  refine ⟨?_, by rw [div_le_div_iff₀ hzPos hsLb]; nlinarith⟩
  rw [Optimization.relativeOptimalityGap_apply, Optimization.relativeOptimalityGap_apply]
  exact div_le_div_of_nonneg_right (by linarith) hubPos.le

end Papers.arxiv_2207_14779
