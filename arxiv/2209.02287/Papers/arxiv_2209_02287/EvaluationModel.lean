module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v1),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02287.ComparativeInstrumentality
import Mathlib.Tactic.NormNum

/-!
# Agentive Modal Models, Union-Failure Bound, and Branching-Time Evaluation Model

Formalizes indexed agent independence, a multi-agent non-vacuity witness model, genuine finite
$\mathcal{L}_{\mathsf{TLAE}}$-models witnessing the elementary, volitional, and forbearance
agentive modals together with indeterministic action outcomes, the universal union-failure lower
bound on success ratios, threshold-monotonicity for worst instruments, and the complete
branching-time evaluation model comparing competing instruments $\Gamma$ and $\Delta$ across
witness and goodness thresholds from `arXiv:2209.02287v1` under standard Lean axioms.

## Main declarations

- `QuasiFrame.IsTLAEFrame.pA5_fin`, `multiAgentSampleModel`,
  `multiAgentSampleModel_isTLAEModel`, `multiAgentSampleModel_nonvacuous`: indexed formulation of
  agent independence `p(A5)` over `Fin (n + 1)` distinct agents and a five-world two-agent
  $\mathcal{L}_{\mathsf{TLAE}}$-model witnessing non-empty actual, expected, and unexpected
  successors together with simultaneous independent actions.
- `VWWorld`, `vwModel`, `vwModel_isTLAEModel`, `vwModel_satisfies_agentive_modals`: three-state
  $\mathcal{L}_{\mathsf{TLAE}}$-model jointly witnessing `Formula.produce`, `Formula.destroy`,
  `Formula.suppress`, `Formula.preserve`, `Formula.couldDestroy`, `Formula.forbear`, and
  `Formula.forbearProduce`.
- `ParcelWorld`, `parcelModel`, `parcelModel_isTLAEModel`,
  `parcelModel_indeterministic_produce`: six-state indeterministic
  $\mathcal{L}_{\mathsf{TLAE}}$-model where $\Delta$ produces $\varphi$ at $w_0$ with actual
  successor $w_2$ satisfying $\varphi \land \psi$ while admitting multiple $\Delta$-outcomes and
  failing to guarantee the side-goal $\psi$ at $w_1$.
- `QuasiModel.failIndices_union_subset`,
  `QuasiModel.IsTLAEModel.two_thirds_le_successRatio_union`,
  `no_model_delta_mem_worstInstr_two_and_not_worstInstr_three`: universal bounds on failure
  witnesses of union actions and preservation of worst-instrument status from witness threshold
  $2$ to witness threshold $3$.
- `Fig4Act`, `Fig4World`, `fig4Model`, `fig4Model_isTLAEModel`,
  `fig4Model_satisfies_figure4_labels`, `fig4Model_evaluation_at_w6`: explicit twelve-state
  $\mathcal{L}_{\mathsf{TLAE}}$-model verifying all state annotations of Figure 4 and evaluating
  $\Gamma$ and $\Delta$ across witness thresholds $2$ and $3$ and goodness threshold $3 / 4$ at
  state $w_6$.

## Source correspondence

- `Resubmission2022.tex` Section 3.3 (, `p(A5)`):
  `QuasiFrame.IsTLAEFrame.pA5_fin`, `multiAgentSampleModel`,
  `multiAgentSampleModel_isTLAEModel`, `multiAgentSampleModel_nonvacuous`.
- `Resubmission2022.tex` Section 2.1 and Section 3.4 (,
  `d4`–`d10`, –): `VWWorld`, `vwModel`,
  `vwModel_satisfies_agentive_modals`, `ParcelWorld`, `parcelModel`,
  `parcelModel_indeterministic_produce`.
- `Resubmission2022.tex` Section 5.2 (, lines 1478–1547), Section 5.2.1
  (line 1627), and Section 5.2.2 (lines 1706–1709): `QuasiModel.failIndices_union_subset`,
  `QuasiModel.IsTLAEModel.two_thirds_le_successRatio_union`,
  `no_model_delta_mem_worstInstr_two_and_not_worstInstr_three`, `fig4Model`,
  `fig4Model_satisfies_figure4_labels`, and `fig4Model_evaluation_at_w6`.

## Formalization Notes

- `Resubmission2022.tex` Section 5.2.1, line 1627 (`arXiv:2209.02287v1`): the prose asserts both
  $\Delta \in \mathit{Worst}^{w_6}_{\alpha}(\varphi, 2)$ and
  $\Delta \notin \mathit{Worst}^{w_6}_{\alpha}(\varphi, 3)$ while
  $\Delta \in \mathit{Instr}^{w_6}_{\alpha}(\varphi, 3)$, and proposes
  $\Theta = \Delta \cup \Gamma$ as a witness with $\mathit{Succ}^{w_6}_{\alpha}(\varphi, \Delta) >
  \mathit{Succ}^{w_6}_{\alpha}(\varphi, \Delta \cup \Gamma)$. By
  `no_model_delta_mem_worstInstr_two_and_not_worstInstr_three`, in every quasi-model any action in
  $\mathit{Instr}^{w}_{\alpha}(\varphi, 3) \cap \mathit{Worst}^{w}_{\alpha}(\varphi, 2)$ also
  belongs to $\mathit{Worst}^{w}_{\alpha}(\varphi, 3)$; moreover, by
  `QuasiModel.IsTLAEModel.two_thirds_le_successRatio_union`, whenever $\Gamma$ has zero failures
  and $\Delta$ has at most one failure, any $\Delta \cup \Gamma \in
  \mathit{Instr}^{w}_{\alpha}(\varphi, 3)$ satisfies
  $\mathit{Succ}^{w}_{\alpha}(\varphi, \Delta \cup \Gamma) \ge 2 / 3$. In `fig4Model`,
  $\Delta \notin \mathit{Worst}^{w_6}_{\alpha}(\varphi, 3)$ holds sharply via the complementary
  action $\Theta = \overline{\Gamma}$, which lies in $\mathit{Instr}^{w_6}_{\alpha}(\varphi, 3)$
  with success ratio $1 / 3 < 2 / 3$ (`fig4Model_delta_not_mem_worstInstr_three`), and
  consequently $\Delta \notin \mathit{Worst}^{w_6}_{\alpha}(\varphi, 2)$ over the full action
  algebra (`fig4Model_delta_not_mem_worstInstr_two`), while $\Gamma$ is strictly better than
  $\Delta$ at threshold $2$ (`fig4Model_strictBetterInstrThreshold_two_gamma_delta`).
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-- Indexed formulation of agent independence `p(A5)` over `Fin (n + 1)` distinct agents. -/
theorem QuasiFrame.IsTLAEFrame.pA5_fin {Act : Type u} {Agent : Type v} {W : Type w}
    {F : QuasiFrame Act Agent W} (hF : F.IsTLAEFrame) (w : W) (n : ℕ)
    (α : Fin (n + 1) → Agent) (hinj : Function.Injective α) (Δ : Fin (n + 1) → ActionType Act)
    (hall : ∀ i : Fin (n + 1), ∃ u, F.relBox w u ∧ u ∈ F.actTypeSet (α i) (Δ i)) :
    ∃ v, F.relBox w v ∧ ∀ i : Fin (n + 1), v ∈ F.actTypeSet (α i) (Δ i) := by
  let l : List (Agent × ActionType Act) := (List.finRange (n + 1)).map fun i ↦ (α i, Δ i)
  have hne : l ≠ [] := by simp [l]
  have hnodup : (l.map Prod.fst).Nodup := by
    have hmap : l.map Prod.fst = (List.finRange (n + 1)).map α := by
      simp [l, Function.comp_def]
    rw [hmap]
    exact (List.nodup_finRange (n + 1)).map hinj
  have hall' : ∀ p ∈ l, ∃ u, F.relBox w u ∧ u ∈ F.actTypeSet p.1 p.2 := by
    rintro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact hall i
  obtain ⟨v, hwv, hv⟩ := hF.pA5 w l hne hnodup hall'
  exact ⟨v, hwv, fun i ↦ hv (α i, Δ i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩

private theorem pA5_of_subsingleton {Act : Type u} {Agent : Type v} {W : Type w}
    [Subsingleton Agent] (F : QuasiFrame Act Agent W) :
    ∀ (w : W) (l : List (Agent × ActionType Act)), l ≠ [] → (l.map Prod.fst).Nodup →
      (∀ p ∈ l, ∃ u, F.relBox w u ∧ u ∈ F.actTypeSet p.1 p.2) →
      ∃ v, F.relBox w v ∧ ∀ p ∈ l, v ∈ F.actTypeSet p.1 p.2 := by
  intro w l hne hnodup hall
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons p₁ rest =>
    cases rest with
    | nil =>
      obtain ⟨v, hwv, hv⟩ := hall p₁ List.mem_cons_self
      exact ⟨v, hwv, fun q hq ↦ by rcases List.mem_singleton.mp hq with rfl; exact hv⟩
    | cons p₂ tail =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup
      exact False.elim (hnodup.1 (Or.inl (Subsingleton.elim p₁.1 p₂.1)))

/-! ## Multi-Agent Non-Vacuity Witness Model -/

section MultiAgentNonVacuity

/-- Concrete five-world two-agent $\mathcal{L}_{\mathsf{TLAE}}$-model with root `none` and four
successor states `some (b₀, b₁)` recording independent Boolean action outcomes for agents $0$ and
$1$, actual successor `some (true, true)`, and expected successor `some (true, true)`. -/
def multiAgentSampleModel : QuasiModel Unit (Fin 2) (Option (Bool × Bool)) where
  actSet α _ := {w | ∃ b₀ b₁, w = some (b₀, b₁) ∧ (if α = 0 then b₀ else b₁) = true}
  expSet _ := {some (true, true)}
  relBox u v := u = none ∧ ∃ p, v = some p
  relActBox u v := u = none ∧ v = some (true, true)
  relPastBox v u := u = none ∧ ∃ p, v = some p
  relHist := Relation.TransGen fun v u ↦ u = none ∧ ∃ p, v = some p
  val k := if k = 0 then {some (true, true), some (true, false)} else ∅

private theorem multiAgent_actTypeSet_zero_congr (b₀ b₁ b₁' : Bool) (Δ : ActionType Unit) :
    some (b₀, b₁) ∈ multiAgentSampleModel.actTypeSet 0 Δ ↔
      some (b₀, b₁') ∈ multiAgentSampleModel.actTypeSet 0 Δ := by
  induction Δ with
  | atom _ => cases b₁ <;> cases b₁' <;> simp [multiAgentSampleModel]
  | compl Δ ih => simp [ih]
  | union Δ Γ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem multiAgent_actTypeSet_one_congr (b₀ b₀' b₁ : Bool) (Δ : ActionType Unit) :
    some (b₀, b₁) ∈ multiAgentSampleModel.actTypeSet 1 Δ ↔
      some (b₀', b₁) ∈ multiAgentSampleModel.actTypeSet 1 Δ := by
  induction Δ with
  | atom _ => cases b₀ <;> cases b₀' <;> simp [multiAgentSampleModel]
  | compl Δ ih => simp [ih]
  | union Δ Γ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem fin2_eq_zero_or_one (α : Fin 2) : α = 0 ∨ α = 1 := by
  rcases α with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem multiAgent_not_relHist_none (z : Option (Bool × Bool)) :
    ¬ multiAgentSampleModel.relHist none z := by
  intro h
  induction h with
  | single h1 => exact absurd h1.2 (by simp)
  | tail _ _ ih => exact ih

/-- The five-world two-agent model `multiAgentSampleModel` is a valid
$\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem multiAgentSampleModel_isTLAEModel : multiAgentSampleModel.IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ Iff.rfl, ?_, fun _ _ ↦ Iff.rfl, ?_⟩
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, ⟨(true, true), rfl⟩⟩
  · intro w l hne hnodup hall
    cases l with
    | nil => exact False.elim (hne rfl)
    | cons p₁ rest =>
      cases rest with
      | nil =>
        obtain ⟨v, hwv, hv⟩ := hall p₁ List.mem_cons_self
        exact ⟨v, hwv, fun q hq ↦ by rcases List.mem_singleton.mp hq with rfl; exact hv⟩
      | cons p₂ tail =>
        cases tail with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_false_eq_true] at hnodup
          obtain ⟨u₁, ⟨hw, q₁, rfl⟩, hu₁⟩ := hall p₁ (by simp)
          obtain ⟨u₂, ⟨_, q₂, rfl⟩, hu₂⟩ := hall p₂ (by simp)
          rcases fin2_eq_zero_or_one p₁.1 with hp₁ | hp₁ <;>
            rcases fin2_eq_zero_or_one p₂.1 with hp₂ | hp₂
          · exact False.elim (hnodup.1 (hp₁.trans hp₂.symm))
          · refine ⟨some (q₁.1, q₂.2), ⟨hw, ⟨(q₁.1, q₂.2), rfl⟩⟩, fun q hq ↦ ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with hq | hq
            · rw [hq]
              rw [hp₁] at hu₁ ⊢
              exact (multiAgent_actTypeSet_zero_congr q₁.1 q₁.2 q₂.2 p₁.2).mp hu₁
            · rw [hq]
              rw [hp₂] at hu₂ ⊢
              exact (multiAgent_actTypeSet_one_congr q₂.1 q₁.1 q₂.2 p₂.2).mp hu₂
          · refine ⟨some (q₂.1, q₁.2), ⟨hw, ⟨(q₂.1, q₁.2), rfl⟩⟩, fun q hq ↦ ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with hq | hq
            · rw [hq]
              rw [hp₁] at hu₁ ⊢
              exact (multiAgent_actTypeSet_one_congr q₁.1 q₂.1 q₁.2 p₁.2).mp hu₁
            · rw [hq]
              rw [hp₂] at hu₂ ⊢
              exact (multiAgent_actTypeSet_zero_congr q₂.1 q₂.2 q₁.2 p₂.2).mp hu₂
          · exact False.elim (hnodup.1 (hp₁.trans hp₂.symm))
        | cons p₃ _ =>
          simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
          rcases fin2_eq_zero_or_one p₁.1 with h1 | h1 <;>
            rcases fin2_eq_zero_or_one p₂.1 with h2 | h2 <;>
            rcases fin2_eq_zero_or_one p₃.1 with h3 | h3
          all_goals simp_all
  · rintro w α ⟨v, ⟨hw, _⟩, _⟩
    exact ⟨some (false, false), ⟨hw, ⟨(false, false), rfl⟩⟩, by simp [multiAgentSampleModel]⟩
  · rintro _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · intro w
    cases w with
    | none => exact Or.inl multiAgent_not_relHist_none
    | some p =>
      exact Or.inr ⟨none, Relation.TransGen.single ⟨rfl, ⟨p, rfl⟩⟩, multiAgent_not_relHist_none⟩

/-- Non-vacuity witness for `multiAgentSampleModel`: it is a valid
$\mathcal{L}_{\mathsf{TLAE}}$-model with a non-empty actual successor, both expected and
unexpected $R_{\Box}$-successors for every agent, and simultaneous execution of independent
actions by agents $0$ and $1$. -/
theorem multiAgentSampleModel_nonvacuous :
    multiAgentSampleModel.IsTLAEModel ∧
      multiAgentSampleModel.relActBox none (some (true, true)) ∧
      (∀ α : Fin 2,
        (∃ v, multiAgentSampleModel.relBox none v ∧ v ∈ multiAgentSampleModel.expSet α) ∧
        (∃ u, multiAgentSampleModel.relBox none u ∧ u ∉ multiAgentSampleModel.expSet α)) ∧
      (multiAgentSampleModel.relBox none (some (true, false)) ∧
        some (true, false) ∈ multiAgentSampleModel.actTypeSet 0 (.atom ()) ∧
        some (true, false) ∈ multiAgentSampleModel.actTypeSet 1 (.compl (.atom ()))) := by
  refine ⟨multiAgentSampleModel_isTLAEModel, ⟨rfl, rfl⟩, fun _ ↦ ⟨?_, ?_⟩,
    ⟨rfl, ⟨(true, false), rfl⟩⟩, by simp [multiAgentSampleModel], by simp [multiAgentSampleModel]⟩
  · exact ⟨some (true, true), ⟨rfl, ⟨(true, true), rfl⟩⟩, by simp [multiAgentSampleModel]⟩
  · exact ⟨some (false, false), ⟨rfl, ⟨(false, false), rfl⟩⟩, by simp [multiAgentSampleModel]⟩

end MultiAgentNonVacuity

/-! ## Agentive Modal Models and Indeterministic Action Outcomes -/

section AgentiveModalModels

/-- States of the three-moment branching transition model for elementary, volitional, and
forbearance agentive modals. -/
inductive VWWorld : Type
  | w0 | w1 | w2
  deriving DecidableEq, Repr

private def vwParent : VWWorld → Option VWWorld
  | .w0 => none
  | .w1 | .w2 => some .w0

/-- Three-moment $\mathcal{L}_{\mathsf{TLAE}}$-model with initial state `w0`, actual successor
`w1` (marked by atomic action `true`), and alternative successor `w2` (marked by atomic action
`false`). -/
def vwModel : QuasiModel Bool Unit VWWorld where
  actSet _ b := if b then {.w1} else {.w2}
  expSet _ := ∅
  relBox u v := vwParent v = some u
  relActBox u v := u = .w0 ∧ v = .w1
  relPastBox v u := vwParent v = some u
  relHist := Relation.TransGen fun v u ↦ vwParent v = some u
  val k := match k with
    | 0 => {.w1}
    | 1 => {.w0, .w2}
    | 2 => {.w2}
    | 3 => {.w0, .w1}
    | _ => ∅

private theorem vw_not_relHist_w0 (z : VWWorld) : ¬ vwModel.relHist .w0 z := by
  intro h; induction h with | single h1 => nomatch h1 | tail _ _ ih => exact ih

/-- The three-moment transition model `vwModel` is a valid $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem vwModel_isTLAEModel : vwModel.IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine ⟨?_, ?_, pA5_of_subsingleton _, ?_, fun _ _ ↦ Iff.rfl,
    fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv), fun _ _ ↦ Iff.rfl, ?_⟩
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro _ _ ⟨rfl, rfl⟩; rfl
  · rintro _ _ ⟨_, _, h⟩; cases h
  · intro w; cases w with
    | w0 => exact Or.inl vw_not_relHist_w0
    | w1 | w2 => exact Or.inr ⟨.w0, .single rfl, vw_not_relHist_w0⟩

/-- At initial state `w0` of `vwModel`, all seven elementary, volitional, and forbearance agentive
modals (`produce`, `destroy`, `suppress`, `preserve`, `couldDestroy`, `forbear`, and
`forbearProduce`) are satisfiable in a single $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem vwModel_satisfies_agentive_modals :
    vwModel.IsTLAEModel ∧
      vwModel.Satisfies .w0 (.produce () (.atom true) (.var 0)) ∧
      vwModel.Satisfies .w0 (.destroy () (.atom true) (.var 1)) ∧
      vwModel.Satisfies .w0 (.suppress () (.atom true) (.var 2)) ∧
      vwModel.Satisfies .w0 (.preserve () (.atom true) (.var 3)) ∧
      vwModel.Satisfies .w0 (.couldDestroy () (.atom false) (.var 3)) ∧
      vwModel.Satisfies .w0 (.forbear () (.atom false)) ∧
      vwModel.Satisfies .w0 (.forbearProduce () (.atom false) (.var 1)) := by
  refine ⟨vwModel_isTLAEModel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Formula.produce_def, Formula.will_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg, QuasiModel.satisfies_var,
      QuasiModel.satisfies_would_iff, QuasiModel.satisfies_actDia,
      QuasiModel.satisfies_translateAct_iff, QuasiModel.satisfies_dia]
    exact ⟨by simp [vwModel], ⟨fun v hv hvact ↦ by
        cases v <;> cases hv <;> simp [vwModel] at hvact ⊢,
      .w1, ⟨rfl, rfl⟩, by simp [vwModel]⟩, .w2, rfl, by simp [vwModel]⟩
  · rw [Formula.destroy_def, Formula.will_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg, QuasiModel.satisfies_var,
      QuasiModel.satisfies_would_iff, QuasiModel.satisfies_actDia,
      QuasiModel.satisfies_translateAct_iff, QuasiModel.satisfies_dia]
    exact ⟨by simp [vwModel], ⟨fun v hv hvact ↦ by
        cases v <;> cases hv <;> simp [vwModel] at hvact ⊢,
      .w1, ⟨rfl, rfl⟩, by simp [vwModel]⟩, .w2, rfl, by simp [vwModel]⟩
  · rw [Formula.suppress_def, Formula.will_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg, QuasiModel.satisfies_var,
      QuasiModel.satisfies_would_iff, QuasiModel.satisfies_actDia,
      QuasiModel.satisfies_translateAct_iff, QuasiModel.satisfies_dia]
    exact ⟨by simp [vwModel], ⟨fun v hv hvact ↦ by
        cases v <;> cases hv <;> simp [vwModel] at hvact ⊢,
      .w1, ⟨rfl, rfl⟩, by simp [vwModel]⟩, .w2, rfl, by simp [vwModel]⟩
  · rw [Formula.preserve_def, Formula.will_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg, QuasiModel.satisfies_var,
      QuasiModel.satisfies_would_iff, QuasiModel.satisfies_actDia,
      QuasiModel.satisfies_translateAct_iff, QuasiModel.satisfies_dia]
    exact ⟨by simp [vwModel], ⟨fun v hv hvact ↦ by
        cases v <;> cases hv <;> simp [vwModel] at hvact ⊢,
      .w1, ⟨rfl, rfl⟩, by simp [vwModel]⟩, .w2, rfl, by simp [vwModel]⟩
  · rw [Formula.couldDestroy_def, Formula.could_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg, QuasiModel.satisfies_var,
      QuasiModel.satisfies_would_iff, QuasiModel.satisfies_dia,
      QuasiModel.satisfies_translateAct_iff]
    exact ⟨by simp [vwModel], ⟨fun v hv hvact ↦ by
        cases v <;> cases hv <;> simp [vwModel] at hvact ⊢,
      .w2, rfl, by simp [vwModel]⟩, .w1, rfl, by simp [vwModel]⟩
  · rw [Formula.forbear_def, Formula.could_def, Formula.will_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_would_iff,
      QuasiModel.satisfies_top, QuasiModel.satisfies_dia, QuasiModel.satisfies_actDia,
      QuasiModel.satisfies_translateAct_iff]
    exact ⟨⟨fun _ _ _ ↦ trivial, .w2, rfl, by simp [vwModel]⟩,
      ⟨fun _ _ _ ↦ trivial, .w1, ⟨rfl, rfl⟩, by simp [vwModel]⟩⟩
  · rw [Formula.forbearProduce_def, Formula.could_def, Formula.will_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg, QuasiModel.satisfies_var,
      QuasiModel.satisfies_would_iff, QuasiModel.satisfies_top, QuasiModel.satisfies_dia,
      QuasiModel.satisfies_actDia, QuasiModel.satisfies_translateAct_iff]
    exact ⟨by simp [vwModel], ⟨fun v hv hvact ↦ by
        cases v <;> cases hv <;> simp [vwModel] at hvact ⊢,
      .w2, rfl, by simp [vwModel]⟩, ⟨⟨fun _ _ _ ↦ trivial, .w1, ⟨rfl, rfl⟩, by simp [vwModel]⟩,
      .w1, rfl, by simp [vwModel]⟩⟩

/-- States of the six-moment indeterministic parcel-opening tree model. -/
inductive ParcelWorld : Type
  | w0 | w1 | w2 | w3 | w4 | w5
  deriving DecidableEq, Repr

private def parcelParent : ParcelWorld → Option ParcelWorld
  | .w0 => none
  | _ => some .w0

/-- Six-moment $\mathcal{L}_{\mathsf{TLAE}}$-model of indeterministic action where performing
$\Delta$ at `w0` leads to `{w1, w2, w3}` with actual outcome `w2`, variable $0$ represents the
goal $\phi$, and variable $1$ represents the side-condition $\psi$. -/
def parcelModel : QuasiModel Unit Unit ParcelWorld where
  actSet _ _ := {.w1, .w2, .w3}
  expSet _ := ∅
  relBox u v := parcelParent v = some u
  relActBox u v := u = .w0 ∧ v = .w2
  relPastBox v u := parcelParent v = some u
  relHist := Relation.TransGen fun v u ↦ parcelParent v = some u
  val k := match k with
    | 0 => {.w1, .w2, .w3, .w5}
    | 1 => {.w0, .w2, .w3, .w4}
    | _ => ∅

private theorem parcel_not_relHist_w0 (z : ParcelWorld) : ¬ parcelModel.relHist .w0 z := by
  intro h; induction h with | single h1 => nomatch h1 | tail _ _ ih => exact ih

/-- The indeterministic parcel-opening model `parcelModel` is a valid
$\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem parcelModel_isTLAEModel : parcelModel.IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine ⟨?_, ?_, pA5_of_subsingleton _, ?_, fun _ _ ↦ Iff.rfl,
    fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv), fun _ _ ↦ Iff.rfl, ?_⟩
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro _ _ ⟨rfl, rfl⟩; rfl
  · rintro _ _ ⟨_, _, h⟩; cases h
  · intro w; cases w with
    | w0 => exact Or.inl parcel_not_relHist_w0
    | w1 | w2 | w3 | w4 | w5 => exact Or.inr ⟨.w0, .single rfl, parcel_not_relHist_w0⟩

/-- In `parcelModel`, $\Delta$ produces $\phi$ at `w0` with actual future `w2` satisfying
$\phi \land \psi$, while $\Delta$ is genuinely indeterministic (`w1` and `w2` are distinct
$\Delta$-outcomes) and fails to guarantee the side-goal $\psi$ at `w1`. -/
theorem parcelModel_indeterministic_produce :
    parcelModel.IsTLAEModel ∧
      parcelModel.Satisfies .w0 (.produce () (.atom ()) (.var 0)) ∧
      (∃ u v, u ≠ v ∧ parcelModel.relBox .w0 u ∧ parcelModel.relBox .w0 v ∧
        u ∈ parcelModel.actTypeSet () (.atom ()) ∧
        v ∈ parcelModel.actTypeSet () (.atom ())) ∧
      parcelModel.Satisfies .w2 (.and (.var 0) (.var 1)) ∧
      ¬ parcelModel.Satisfies .w0 (.would () (.atom ()) (.var 1)) := by
  refine ⟨parcelModel_isTLAEModel, ?_, ⟨.w1, .w2, by decide, rfl, rfl,
    by simp [parcelModel], by simp [parcelModel]⟩, ?_, ?_⟩
  · rw [Formula.produce_def, Formula.will_def]
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg, QuasiModel.satisfies_var,
      QuasiModel.satisfies_would_iff, QuasiModel.satisfies_actDia,
      QuasiModel.satisfies_translateAct_iff, QuasiModel.satisfies_dia]
    exact ⟨by simp [parcelModel], ⟨fun v hv hvact ↦ by
        cases v <;> cases hv <;> simp [parcelModel] at hvact ⊢,
      .w2, ⟨rfl, rfl⟩, by simp [parcelModel]⟩, .w4, rfl, by simp [parcelModel]⟩
  · simp [parcelModel]
  · rw [QuasiModel.satisfies_would_iff]; intro h
    have hw1 := h .w1 rfl (by simp [parcelModel])
    simp [parcelModel] at hw1

end AgentiveModalModels

/-! ## Union-Failure Bound and Complete Branching-Time Evaluation Model -/

section UnionFailureAndEvaluationModel

section UnionFailureBound

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Every failure witness index of a union action $\Delta \cup \Gamma$ is a failure witness index
of $\Delta$ or of $\Gamma$. -/
theorem QuasiModel.failIndices_union_subset (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.failIndices w α φ (Δ.union Γ) ⊆ M.failIndices w α φ Δ ∪ M.failIndices w α φ Γ := by
  intro i hi
  rcases (M.satisfies_pastDiaIter_iff w i _).mp
      ((M.mem_failIndices_iff w α φ (Δ.union Γ) i).mp hi) with ⟨v, hv, hvsat⟩
  simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
    QuasiFrame.actTypeSet_union, Set.mem_union, QuasiModel.satisfies_neg,
    QuasiModel.satisfies_pastDia, QuasiModel.satisfies_expWould_iff] at hvsat
  rcases hvsat with ⟨hvΔ | hvΓ, hvnotφ, u, hvu, huexp⟩
  · refine Set.mem_union_left _ ((M.mem_failIndices_iff w α φ Δ i).mpr
      ((M.satisfies_pastDiaIter_iff w i _).mpr ⟨v, hv, ?_⟩))
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
      QuasiModel.satisfies_neg, QuasiModel.satisfies_pastDia, QuasiModel.satisfies_expWould_iff]
    exact ⟨hvΔ, hvnotφ, u, hvu, fun z huz hzΔ hzexp ↦ huexp z huz (Or.inl hzΔ) hzexp⟩
  · refine Set.mem_union_right _ ((M.mem_failIndices_iff w α φ Γ i).mpr
      ((M.satisfies_pastDiaIter_iff w i _).mpr ⟨v, hv, ?_⟩))
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
      QuasiModel.satisfies_neg, QuasiModel.satisfies_pastDia, QuasiModel.satisfies_expWould_iff]
    exact ⟨hvΓ, hvnotφ, u, hvu, fun z huz hzΓ hzexp ↦ huexp z huz (Or.inr hzΓ) hzexp⟩

/-- In any $\mathcal{L}_{\mathsf{TLAE}}$-model where $\Gamma$ has zero failures and $\Delta$ has
at most one failure, if $\Delta \cup \Gamma$ has at least three total witnesses then its success
ratio is at least $2 / 3$. -/
theorem QuasiModel.IsTLAEModel.two_thirds_le_successRatio_union {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ Γ : ActionType Act}
    (hΓ : M.failSet w α φ Γ = ∅) (hΔ : (M.failSet w α φ Δ).ncard ≤ 1)
    (hu : Δ.union Γ ∈ M.availInstrThreshold w α φ 3) :
    (2 : ℝ) / 3 ≤ M.successRatio w α φ (Δ.union Γ) := by
  have hF_le : (M.failIndices w α φ (Δ.union Γ)).ncard ≤ 1 := by
    have hsub := Set.ncard_le_ncard (M.failIndices_union_subset w α φ Δ Γ)
      ((hM.failIndices_finite w α φ Δ).union (hM.failIndices_finite w α φ Γ))
    have hunion := Set.ncard_union_le (M.failIndices w α φ Δ) (M.failIndices w α φ Γ)
    have hΔ' : (M.failIndices w α φ Δ).ncard ≤ 1 := by rwa [← M.ncard_failSet]
    have hΓ' : (M.failIndices w α φ Γ).ncard = 0 := by rw [← M.ncard_failSet, hΓ, Set.ncard_empty]
    omega
  have hthresh := ((hM.mem_availInstrThreshold_iff_indices w α φ 3 (Δ.union Γ)).mp hu).2
  rw [hM.successRatio_eq_indices]
  set A := (M.achievIndices w α φ (Δ.union Γ)).ncard
  set F := (M.failIndices w α φ (Δ.union Γ)).ncard
  have hden_pos : (0 : ℝ) < ((A + F : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A + F)
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  exact_mod_cast (by omega : 2 * (A + F) ≤ A * 3)

/-- In every quasi-model, any instrument meeting witness threshold $3$ that belongs to
$\mathit{Worst}^{w}_{\alpha}(\phi, 2)$ necessarily belongs to
$\mathit{Worst}^{w}_{\alpha}(\phi, 3)$, precluding simultaneous membership in
$\mathit{Worst}^{w}_{\alpha}(\phi, 2)$ and non-membership in
$\mathit{Worst}^{w}_{\alpha}(\phi, 3)$. -/
theorem no_model_delta_mem_worstInstr_two_and_not_worstInstr_three
    (M : QuasiModel Act Agent W) (w : W) (α : Agent) (φ : Formula Act Agent)
    (Δ : ActionType Act) (hΔ3 : Δ ∈ M.availInstrThreshold w α φ 3)
    (hworst2 : Δ ∈ M.worstInstr w α φ 2) :
    Δ ∈ M.worstInstr w α φ 3 :=
  M.mem_worstInstr_of_le (by omega : 2 ≤ 3) hΔ3 hworst2

end UnionFailureBound

/-- Atomic action labels $\delta$ and $\gamma$ for the branching-time evaluation model. -/
inductive Fig4Act : Type
  | delta | gamma
  deriving DecidableEq, Repr

/-- Finiteness of the two-element atomic action type `Fig4Act`. -/
instance instFiniteFig4Act : Finite Fig4Act :=
  Finite.of_injective (fun | .delta => true | .gamma => false)
    (by rintro (_ | _) (_ | _) h <;> simp at h ⊢)

/-- States of the branching-time evaluation model comparing $\Delta$ and $\Gamma$ at $w_6$. -/
inductive Fig4World : Type
  | w0 | w0Alt | w1 | w2 | w3 | w3Alt | w4 | w5 | w6 | w7 | w8 | w9
  deriving DecidableEq, Repr

private def fig4Parent : Fig4World → Option Fig4World
  | .w0 => none
  | .w0Alt | .w1 => some .w0
  | .w2 => some .w1
  | .w3 => some .w2
  | .w3Alt | .w4 | .w5 => some .w3
  | .w6 | .w7 => some .w5
  | .w8 | .w9 => some .w6

private def fig4Next : Fig4World → Option Fig4World
  | .w0 => some .w1 | .w1 => some .w2 | .w2 => some .w3
  | .w3 => some .w5 | .w5 => some .w6 | .w6 => some .w9 | _ => none

/-- Explicit $\mathcal{L}_{\mathsf{TLAE}}$-model evaluating competing instruments $\Delta$ and
$\Gamma$ across thresholds at state $w_6$. -/
def fig4Model : QuasiModel Fig4Act Unit Fig4World where
  actSet _ a := match a with
    | .delta => {.w1, .w2, .w3Alt, .w6, .w7, .w8}
    | .gamma => {.w0Alt, .w2, .w4, .w5, .w8, .w9}
  expSet _ := {.w4, .w7, .w8}
  relBox u v := fig4Parent v = some u
  relActBox u v := fig4Next u = some v
  relPastBox v u := fig4Parent v = some u
  relHist := Relation.TransGen fun v u ↦ fig4Parent v = some u
  val k := if k = 0 then {.w1, .w2, .w4, .w5, .w7, .w8} else ∅

private theorem fig4_not_relHist_w0 (z : Fig4World) : ¬ fig4Model.relHist .w0 z := by
  intro h; induction h with | single h1 => nomatch h1 | tail _ _ ih => exact ih

private theorem fig4_step_w0 {w u : Fig4World} (hp : fig4Parent w = some u)
    (hu : u = .w0 ∨ fig4Model.relHist u .w0) : fig4Model.relHist w .w0 :=
  hu.elim (fun h ↦ h ▸ .single hp) (fun h ↦ .head hp h)

private theorem fig4_reach_w0 (w : Fig4World) : w = .w0 ∨ fig4Model.relHist w .w0 := by
  have h1 : fig4Model.relHist .w1 .w0 := .single rfl
  have h2 : fig4Model.relHist .w2 .w0 := fig4_step_w0 rfl (.inr h1)
  have h3 : fig4Model.relHist .w3 .w0 := fig4_step_w0 rfl (.inr h2)
  have h5 : fig4Model.relHist .w5 .w0 := fig4_step_w0 rfl (.inr h3)
  have h6 : fig4Model.relHist .w6 .w0 := fig4_step_w0 rfl (.inr h5)
  cases w with
  | w0 => exact Or.inl rfl
  | w0Alt | w1 => exact Or.inr (.single rfl)
  | w2 => exact Or.inr h2
  | w3 => exact Or.inr h3
  | w3Alt | w4 | w5 => exact Or.inr (fig4_step_w0 rfl (.inr h3))
  | w6 | w7 => exact Or.inr (fig4_step_w0 rfl (.inr h5))
  | w8 | w9 => exact Or.inr (fig4_step_w0 rfl (.inr h6))

/-- The branching-time evaluation model `fig4Model` is a valid
$\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem fig4Model_isTLAEModel : fig4Model.IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine ⟨fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv), ?_, pA5_of_subsingleton _, ?_,
    fun _ _ ↦ Iff.rfl, fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv),
    fun _ _ ↦ Iff.rfl, ?_⟩
  · intro w u h; cases w <;> cases u <;> cases h <;> rfl
  · rintro w _ ⟨v, hrel, hvexp⟩
    rcases hvexp with rfl | rfl | rfl <;> cases Option.some.inj hrel.symm
    · exact ⟨.w5, rfl, by simp [fig4Model]⟩
    · exact ⟨.w6, rfl, by simp [fig4Model]⟩
    · exact ⟨.w9, rfl, by simp [fig4Model]⟩
  · intro w
    rcases fig4_reach_w0 w with rfl | hreach
    · exact Or.inl fig4_not_relHist_w0
    · exact Or.inr ⟨.w0, hreach, fig4_not_relHist_w0⟩

private def fig4SpineAt : ℕ → Option Fig4World
  | 0 => some .w6 | 1 => some .w5 | 2 => some .w3
  | 3 => some .w2 | 4 => some .w1 | 5 => some .w0 | _ => none

private theorem fig4_relPastIter_w6 :
    ∀ (i : ℕ) (v : Fig4World), fig4Model.relPastIter i .w6 v ↔ fig4SpineAt i = some v
  | 0, v => by
    rw [fig4Model.toQuasiFrame.relPastIter_zero]
    exact ⟨fun h ↦ h ▸ rfl, Option.some.inj⟩
  | i + 1, v => by
    rw [fig4Model.toQuasiFrame.relPastIter_add i 1]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rw [fig4_relPastIter_w6 i u] at hu
      rcases (fig4Model.toQuasiFrame.relPastIter_succ 0 u v).mp huv with ⟨z, hz, hzv⟩
      rw [fig4Model.toQuasiFrame.relPastIter_zero] at hzv; subst hzv
      match i with
      | 0 | 1 | 2 | 3 | 4 =>
        cases Option.some.inj hu.symm; cases Option.some.inj hz.symm; rfl
      | 5 => cases Option.some.inj hu.symm; cases hz
      | _ + 6 => cases hu
    · match i with
      | 0 =>
        cases Option.some.inj hv.symm
        exact ⟨.w6, (fig4_relPastIter_w6 0 .w6).mpr rfl,
          (fig4Model.toQuasiFrame.relPastIter_succ 0 .w6 .w5).mpr ⟨.w5, rfl, by simp⟩⟩
      | 1 =>
        cases Option.some.inj hv.symm
        exact ⟨.w5, (fig4_relPastIter_w6 1 .w5).mpr rfl,
          (fig4Model.toQuasiFrame.relPastIter_succ 0 .w5 .w3).mpr ⟨.w3, rfl, by simp⟩⟩
      | 2 =>
        cases Option.some.inj hv.symm
        exact ⟨.w3, (fig4_relPastIter_w6 2 .w3).mpr rfl,
          (fig4Model.toQuasiFrame.relPastIter_succ 0 .w3 .w2).mpr ⟨.w2, rfl, by simp⟩⟩
      | 3 =>
        cases Option.some.inj hv.symm
        exact ⟨.w2, (fig4_relPastIter_w6 3 .w2).mpr rfl,
          (fig4Model.toQuasiFrame.relPastIter_succ 0 .w2 .w1).mpr ⟨.w1, rfl, by simp⟩⟩
      | 4 =>
        cases Option.some.inj hv.symm
        exact ⟨.w1, (fig4_relPastIter_w6 4 .w1).mpr rfl,
          (fig4Model.toQuasiFrame.relPastIter_succ 0 .w1 .w0).mpr ⟨.w0, rfl, by simp⟩⟩
      | _ + 5 => cases hv

private theorem fig4_actTypeSet_w1_iff_w3Alt (Θ : ActionType Fig4Act) :
    .w1 ∈ fig4Model.actTypeSet () Θ ↔ .w3Alt ∈ fig4Model.actTypeSet () Θ := by
  induction Θ with
  | atom a => cases a <;> simp [fig4Model]
  | compl Θ ih => simp [ih]
  | union Θ₁ Θ₂ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem fig4_mem_achievIndices_w6_iff (Θ : ActionType Fig4Act) (i : ℕ) :
    i ∈ fig4Model.achievIndices .w6 () (.var 0) Θ ↔
      (i = 1 ∧ .w5 ∈ fig4Model.actTypeSet () Θ ∧ .w3Alt ∉ fig4Model.actTypeSet () Θ) ∨
        (i = 3 ∧ .w2 ∈ fig4Model.actTypeSet () Θ) ∨
        (i = 4 ∧ .w1 ∈ fig4Model.actTypeSet () Θ ∧ .w0Alt ∉ fig4Model.actTypeSet () Θ) := by
  rw [QuasiModel.mem_achievIndices_iff, QuasiModel.satisfies_pastDiaIter_iff]
  simp only [fig4_relPastIter_w6, QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
    QuasiModel.satisfies_pastDia, QuasiModel.satisfies_would_iff, QuasiModel.satisfies_var]
  match i with
  | 0 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      or_false, iff_false]
    rintro ⟨hw6Θ, u, hwu, hu⟩
    cases Option.some.inj hwu.symm
    have hw6φ := hu .w6 rfl hw6Θ; simp [fig4Model] at hw6φ
  | 1 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', true_and, Nat.reduceEqDiff,
      false_and, or_false]
    refine and_congr_right fun _ ↦ ⟨fun ⟨u, hwu, hu⟩ hw3Alt ↦ ?_, fun hnot ↦ ⟨.w3, rfl, ?_⟩⟩
    · cases Option.some.inj hwu.symm
      have hφ := hu .w3Alt rfl hw3Alt; simp [fig4Model] at hφ
    · intro z hz hzΘ; cases z <;> cases hz
      · exact False.elim (hnot hzΘ)
      · simp [fig4Model]
      · simp [fig4Model]
  | 2 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      or_false, iff_false]
    rintro ⟨hw3Θ, u, hwu, hu⟩
    cases Option.some.inj hwu.symm
    have hw3φ := hu .w3 rfl hw3Θ; simp [fig4Model] at hw3φ
  | 3 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      true_and, or_false, false_or]
    exact ⟨fun ⟨hw2Θ, _⟩ ↦ hw2Θ, fun hw2Θ ↦ ⟨hw2Θ, .w1, rfl, fun z hz _ ↦ by
      cases z <;> cases hz; simp [fig4Model]⟩⟩
  | 4 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      true_and, false_or]
    refine and_congr_right fun _ ↦ ⟨fun ⟨u, hwu, hu⟩ hw0Alt ↦ ?_, fun hnot ↦ ⟨.w0, rfl, ?_⟩⟩
    · cases Option.some.inj hwu.symm
      have hφ := hu .w0Alt rfl hw0Alt; simp [fig4Model] at hφ
    · intro z hz hzΘ; cases z <;> cases hz
      · exact False.elim (hnot hzΘ)
      · simp [fig4Model]
  | 5 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      or_false, iff_false]
    rintro ⟨_, _, hwu, _⟩; cases hwu
  | i + 6 =>
    have hne1 : i + 6 ≠ 1 := by omega
    have hne3 : i + 6 ≠ 3 := by omega
    have hne4 : i + 6 ≠ 4 := by omega
    simp [fig4SpineAt, hne1, hne3, hne4]

private theorem fig4_mem_failIndices_w6_iff (Θ : ActionType Fig4Act) (i : ℕ) :
    i ∈ fig4Model.failIndices .w6 () (.var 0) Θ ↔
      (i = 0 ∧ .w6 ∈ fig4Model.actTypeSet () Θ) ∨
        (i = 2 ∧ .w3 ∈ fig4Model.actTypeSet () Θ) := by
  rw [QuasiModel.mem_failIndices_iff, QuasiModel.satisfies_pastDiaIter_iff]
  simp only [fig4_relPastIter_w6, QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
    QuasiModel.satisfies_neg, QuasiModel.satisfies_var, QuasiModel.satisfies_pastDia,
    QuasiModel.satisfies_expWould_iff]
  match i with
  | 0 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', true_and, Nat.reduceEqDiff,
      false_and, or_false]
    exact ⟨fun ⟨hw6Θ, _⟩ ↦ hw6Θ, fun hw6Θ ↦ ⟨hw6Θ, by simp [fig4Model], .w5, rfl,
      fun z hz _ hzexp ↦ by cases z <;> cases hz <;> simp [fig4Model] at hzexp ⊢⟩⟩
  | 1 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      or_false, iff_false]
    rintro ⟨_, hnotφ, _⟩; exact hnotφ (by simp [fig4Model])
  | 2 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      true_and, false_or]
    exact ⟨fun ⟨hw3Θ, _⟩ ↦ hw3Θ, fun hw3Θ ↦ ⟨hw3Θ, by simp [fig4Model], .w2, rfl,
      fun z hz _ hzexp ↦ by cases z <;> cases hz; simp [fig4Model] at hzexp⟩⟩
  | 3 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      or_false]
    rw [iff_false]
    rintro ⟨_, hnotφ, _⟩; exact hnotφ (by simp [fig4Model])
  | 4 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      or_false]
    rw [iff_false]
    rintro ⟨_, hnotφ, _⟩; exact hnotφ (by simp [fig4Model])
  | 5 =>
    simp only [fig4SpineAt, Option.some.injEq, exists_eq_left', Nat.reduceEqDiff, false_and,
      or_false]
    rw [iff_false]
    rintro ⟨_, _, _, hwu, _⟩; cases hwu
  | i + 6 =>
    have hne2 : i + 6 ≠ 2 := by omega
    simp [fig4SpineAt, hne2]

private theorem fig4_ncard_achievIndices_le_two (Θ : ActionType Fig4Act) :
    (fig4Model.achievIndices .w6 () (.var 0) Θ).ncard ≤ 2 := by
  by_cases h1 : 1 ∈ fig4Model.achievIndices .w6 () (.var 0) Θ
  · have hsub : fig4Model.achievIndices .w6 () (.var 0) Θ ⊆ ({1, 3} : Set ℕ) := by
      intro i hi
      rcases (fig4_mem_achievIndices_w6_iff Θ i).mp hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hw1, _⟩
      · simp
      · simp
      · exfalso
        rcases (fig4_mem_achievIndices_w6_iff Θ 1).mp h1 with ⟨_, _, hnot3⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hnot3 ((fig4_actTypeSet_w1_iff_w3Alt Θ).mp hw1)
        · omega
        · omega
    exact (Set.ncard_le_ncard hsub (by simp)).trans (by rw [Set.ncard_pair (by omega)])
  · have hsub : fig4Model.achievIndices .w6 () (.var 0) Θ ⊆ ({3, 4} : Set ℕ) := by
      intro i hi
      rcases (fig4_mem_achievIndices_w6_iff Θ i).mp hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact False.elim (h1 hi)
      · simp
      · simp
    exact (Set.ncard_le_ncard hsub (by simp)).trans (by rw [Set.ncard_pair (by omega)])

private theorem fig4_satisfies_expWould_w6 (Θ : ActionType Fig4Act) :
    fig4Model.Satisfies .w6 (.expWould () Θ (.var 0)) := by
  rw [QuasiModel.satisfies_expWould_iff]
  intro z hz _ hzexp; cases z <;> cases hz <;> simp [fig4Model] at hzexp ⊢

/-- Achievement witness indices of $\Delta$ at $w_6$ are $\{3, 4\}$ (states $w_2$ and $w_1$). -/
theorem fig4Model_achievIndices_delta :
    fig4Model.achievIndices .w6 () (.var 0) (.atom .delta) = {3, 4} := by
  ext i; rw [fig4_mem_achievIndices_w6_iff]; simp [fig4Model]

/-- Failure witness index of $\Delta$ at $w_6$ is $\{0\}$ (state $w_6$). -/
theorem fig4Model_failIndices_delta :
    fig4Model.failIndices .w6 () (.var 0) (.atom .delta) = {0} := by
  ext i; rw [fig4_mem_failIndices_w6_iff]; simp [fig4Model]

/-- Achievement witness indices of $\Gamma$ at $w_6$ are $\{1, 3\}$ (states $w_5$ and $w_2$). -/
theorem fig4Model_achievIndices_gamma :
    fig4Model.achievIndices .w6 () (.var 0) (.atom .gamma) = {1, 3} := by
  ext i; rw [fig4_mem_achievIndices_w6_iff]; simp [fig4Model]

/-- Action $\Gamma$ has no failure witnesses at $w_6$. -/
theorem fig4Model_failIndices_gamma :
    fig4Model.failIndices .w6 () (.var 0) (.atom .gamma) = ∅ := by
  ext i; rw [fig4_mem_failIndices_w6_iff]; simp [fig4Model]

/-- Action $\Delta$ is an available $\phi$-instrument at $w_6$ in `fig4Model`. -/
theorem fig4Model_delta_mem_availInstr :
    ActionType.atom .delta ∈ fig4Model.availInstr .w6 () (.var 0) := by
  rw [QuasiModel.mem_availInstr_iff, QuasiModel.satisfiesInstrAllPast_iff,
    QuasiModel.satisfiesCandInstrAllPast_iff]
  refine ⟨⟨3, ?_⟩, fig4_satisfies_expWould_w6 _⟩
  rw [← QuasiModel.mem_achievIndices_iff, fig4Model_achievIndices_delta]; simp

/-- Action $\Gamma$ is an available $\phi$-instrument at $w_6$ in `fig4Model`. -/
theorem fig4Model_gamma_mem_availInstr :
    ActionType.atom .gamma ∈ fig4Model.availInstr .w6 () (.var 0) := by
  rw [QuasiModel.mem_availInstr_iff, QuasiModel.satisfiesInstrAllPast_iff,
    QuasiModel.satisfiesCandInstrAllPast_iff]
  refine ⟨⟨1, ?_⟩, fig4_satisfies_expWould_w6 _⟩
  rw [← QuasiModel.mem_achievIndices_iff, fig4Model_achievIndices_gamma]; simp

/-- At $w_6$, agent $\alpha$ expects $\Gamma$ to bring about $\phi$, yet $\Gamma$ fails to
guarantee $\phi$ at the unexpected branch $w_9$. -/
theorem fig4Model_gamma_expected_yet_fallible_at_w6 :
    fig4Model.Satisfies .w6 (.expWould () (.atom .gamma) (.var 0)) ∧
      ¬ fig4Model.Satisfies .w6 (.would () (.atom .gamma) (.var 0)) := by
  refine ⟨fig4_satisfies_expWould_w6 _, ?_⟩
  rw [QuasiModel.satisfies_would_iff]; intro h
  have hw9 := h .w9 rfl (by simp [fig4Model]); simp [fig4Model] at hw9

/-- Success ratio of $\Gamma$ at $w_6$ equals $1$. -/
theorem fig4Model_successRatio_gamma :
    fig4Model.successRatio .w6 () (.var 0) (.atom .gamma) = 1 := by
  rw [fig4Model_isTLAEModel.successRatio_eq_indices, fig4Model_achievIndices_gamma,
    fig4Model_failIndices_gamma, Set.ncard_pair (by omega), Set.ncard_empty]
  norm_num

/-- Success ratio of $\Delta$ at $w_6$ equals $2 / 3$. -/
theorem fig4Model_successRatio_delta :
    fig4Model.successRatio .w6 () (.var 0) (.atom .delta) = (2 : ℝ) / 3 := by
  rw [fig4Model_isTLAEModel.successRatio_eq_indices, fig4Model_achievIndices_delta,
    fig4Model_failIndices_delta, Set.ncard_pair (by omega), Set.ncard_singleton]
  norm_num

/-- Action $\Gamma$ meets witness threshold $2$ at $w_6$ in `fig4Model`. -/
theorem fig4Model_gamma_mem_availInstrThreshold_two :
    ActionType.atom .gamma ∈ fig4Model.availInstrThreshold .w6 () (.var 0) 2 := by
  rw [fig4Model_isTLAEModel.mem_availInstrThreshold_iff_indices, fig4Model_achievIndices_gamma,
    fig4Model_failIndices_gamma, Set.ncard_pair (by omega), Set.ncard_empty]
  exact ⟨fig4Model_gamma_mem_availInstr, by omega⟩

/-- Action $\Gamma$ fails to meet witness threshold $3$ at $w_6$ in `fig4Model`. -/
theorem fig4Model_gamma_not_mem_availInstrThreshold_three :
    ActionType.atom .gamma ∉ fig4Model.availInstrThreshold .w6 () (.var 0) 3 := by
  rw [fig4Model_isTLAEModel.mem_availInstrThreshold_iff_indices, fig4Model_achievIndices_gamma,
    fig4Model_failIndices_gamma, Set.ncard_pair (by omega), Set.ncard_empty]
  rintro ⟨_, h⟩; omega

/-- Action $\Delta$ meets witness threshold $3$ at $w_6$ in `fig4Model`. -/
theorem fig4Model_delta_mem_availInstrThreshold_three :
    ActionType.atom .delta ∈ fig4Model.availInstrThreshold .w6 () (.var 0) 3 := by
  rw [fig4Model_isTLAEModel.mem_availInstrThreshold_iff_indices, fig4Model_achievIndices_delta,
    fig4Model_failIndices_delta, Set.ncard_pair (by omega), Set.ncard_singleton]
  exact ⟨fig4Model_delta_mem_availInstr, by omega⟩

/-- At witness threshold $2$, $\Gamma$ is a best $\phi$-instrument at $w_6$ in `fig4Model`. -/
theorem fig4Model_gamma_mem_bestInstr_two :
    ActionType.atom .gamma ∈ fig4Model.bestInstr .w6 () (.var 0) 2 := by
  rw [QuasiModel.mem_bestInstr_iff]
  refine ⟨fig4Model_gamma_mem_availInstrThreshold_two, fun Θ hΘ ↦ ?_⟩
  rw [QuasiModel.betterInstrThreshold_iff, fig4Model_successRatio_gamma]
  exact ⟨fig4Model_gamma_mem_availInstrThreshold_two, hΘ,
    fig4Model_isTLAEModel.successRatio_le_one .w6 () (.var 0) Θ⟩

/-- At witness threshold $2$, $\Gamma$ is strictly better than $\Delta$ at $w_6$ in
`fig4Model`. -/
theorem fig4Model_strictBetterInstrThreshold_two_gamma_delta :
    fig4Model.strictBetterInstrThreshold .w6 () (.var 0) 2 (.atom .gamma) (.atom .delta) := by
  rw [QuasiModel.strictBetterInstrThreshold_iff, fig4Model_successRatio_gamma,
    fig4Model_successRatio_delta]
  exact ⟨fig4Model_gamma_mem_availInstrThreshold_two,
    fig4Model.availInstrThreshold_anti .w6 () (.var 0) (by omega : 2 ≤ 3)
      fig4Model_delta_mem_availInstrThreshold_three, by norm_num⟩

/-- At witness threshold $3$, $\Delta$ becomes a best $\phi$-instrument across the entire action
algebra at $w_6$. -/
theorem fig4Model_delta_mem_bestInstr_three :
    ActionType.atom .delta ∈ fig4Model.bestInstr .w6 () (.var 0) 3 := by
  rw [QuasiModel.mem_bestInstr_iff]
  refine ⟨fig4Model_delta_mem_availInstrThreshold_three, fun Θ hΘ ↦ ?_⟩
  rw [QuasiModel.betterInstrThreshold_iff, fig4Model_successRatio_delta]
  refine ⟨fig4Model_delta_mem_availInstrThreshold_three, hΘ, ?_⟩
  have hA : (fig4Model.achievIndices .w6 () (.var 0) Θ).ncard ≤ 2 :=
    fig4_ncard_achievIndices_le_two Θ
  have hsum := ((fig4Model_isTLAEModel.mem_availInstrThreshold_iff_indices .w6 () (.var 0) 3
    Θ).mp hΘ).2
  rw [fig4Model_isTLAEModel.successRatio_eq_indices]
  set A := (fig4Model.achievIndices .w6 () (.var 0) Θ).ncard
  set F := (fig4Model.failIndices .w6 () (.var 0) Θ).ncard
  have hden : (0 : ℝ) < ((A + F : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A + F)
  rw [div_le_div_iff₀ hden (by norm_num)]
  exact_mod_cast (by omega : A * 3 ≤ 2 * (A + F))

/-- At witness threshold $3$, $\Delta$ is not among the worst $\phi$-instruments at $w_6$
(witnessed by $\overline{\Gamma}$, whose success ratio is $1 / 3 < 2 / 3$). -/
theorem fig4Model_delta_not_mem_worstInstr_three :
    ActionType.atom .delta ∉ fig4Model.worstInstr .w6 () (.var 0) 3 := by
  rw [QuasiModel.mem_worstInstr_iff]; rintro ⟨_, hall⟩
  let Θ : ActionType Fig4Act := (ActionType.atom .gamma).compl
  have hach : fig4Model.achievIndices .w6 () (.var 0) Θ = {4} := by
    ext i; rw [fig4_mem_achievIndices_w6_iff]; simp [Θ, fig4Model]
  have hfail : fig4Model.failIndices .w6 () (.var 0) Θ = {0, 2} := by
    ext i; rw [fig4_mem_failIndices_w6_iff]; simp [Θ, fig4Model]
  have hΘavail : Θ ∈ fig4Model.availInstr .w6 () (.var 0) := by
    rw [QuasiModel.mem_availInstr_iff, QuasiModel.satisfiesInstrAllPast_iff,
      QuasiModel.satisfiesCandInstrAllPast_iff]
    refine ⟨⟨4, ?_⟩, fig4_satisfies_expWould_w6 Θ⟩
    rw [← QuasiModel.mem_achievIndices_iff, hach]; simp
  have hΘ3 : Θ ∈ fig4Model.availInstrThreshold .w6 () (.var 0) 3 := by
    rw [fig4Model_isTLAEModel.mem_availInstrThreshold_iff_indices, hach, hfail,
      Set.ncard_singleton, Set.ncard_pair (by omega)]
    exact ⟨hΘavail, by omega⟩
  have hle := ((fig4Model.betterInstrThreshold_iff .w6 () (.var 0) 3 Θ (.atom .delta)).mp
    (hall Θ hΘ3)).2.2
  rw [fig4Model_successRatio_delta, fig4Model_isTLAEModel.successRatio_eq_indices, hach, hfail,
    Set.ncard_singleton, Set.ncard_pair (by omega)] at hle
  norm_num at hle

/-- Over the full action algebra in `fig4Model`, $\Delta$ is also not among the worst
$\phi$-instruments at witness threshold $2$. -/
theorem fig4Model_delta_not_mem_worstInstr_two :
    ActionType.atom .delta ∉ fig4Model.worstInstr .w6 () (.var 0) 2 :=
  fun h ↦ fig4Model_delta_not_mem_worstInstr_three
    (no_model_delta_mem_worstInstr_two_and_not_worstInstr_three fig4Model .w6 () (.var 0)
      (.atom .delta) fig4Model_delta_mem_availInstrThreshold_three h)

/-- Action $\Gamma$ belongs to `goodInstr` at ratio threshold $3 / 4$ at $w_6$ in `fig4Model`. -/
theorem fig4Model_gamma_mem_goodInstr_threeQuarters :
    ActionType.atom .gamma ∈ fig4Model.goodInstr .w6 () (.var 0) ((3 : ℝ) / 4) := by
  rw [QuasiModel.mem_goodInstr_iff, fig4Model_successRatio_gamma]
  exact ⟨fig4Model_gamma_mem_availInstr, by norm_num⟩

/-- Action $\Delta$ does not belong to `goodInstr` at ratio threshold $3 / 4$ at $w_6$ in
`fig4Model`. -/
theorem fig4Model_delta_not_mem_goodInstr_threeQuarters :
    ActionType.atom .delta ∉ fig4Model.goodInstr .w6 () (.var 0) ((3 : ℝ) / 4) := by
  rw [QuasiModel.mem_goodInstr_iff, fig4Model_successRatio_delta]
  rintro ⟨_, hge⟩; norm_num at hge

/-- Action $\Gamma$ fails the double threshold $(3 / 4, 3)$ at $w_6$ in `fig4Model` due to
insufficient past witnesses. -/
theorem fig4Model_gamma_not_mem_goodInstrThreshold_threeQuarters_three :
    ActionType.atom .gamma ∉ fig4Model.goodInstrThreshold .w6 () (.var 0) ((3 : ℝ) / 4) 3 := by
  rw [QuasiModel.mem_goodInstrThreshold_iff]
  exact fun ⟨h, _⟩ ↦ fig4Model_gamma_not_mem_availInstrThreshold_three h

/-- Action $\Delta$ fails the double threshold $(3 / 4, 3)$ at $w_6$ in `fig4Model` due to its
success ratio $2 / 3 < 3 / 4$. -/
theorem fig4Model_delta_not_mem_goodInstrThreshold_threeQuarters_three :
    ActionType.atom .delta ∉ fig4Model.goodInstrThreshold .w6 () (.var 0) ((3 : ℝ) / 4) 3 := by
  rw [QuasiModel.mem_goodInstrThreshold_iff, fig4Model_successRatio_delta]
  rintro ⟨_, hge⟩; norm_num at hge

/-- Verification of all ten state annotations (`w0` through `w9`) in the branching-time
evaluation model of Figure 4. -/
theorem fig4Model_satisfies_figure4_labels :
    fig4Model.Satisfies .w0 (.would () (.atom .delta) (.var 0)) ∧
      fig4Model.Satisfies .w1 (.would () (.atom .gamma) (.var 0)) ∧
      fig4Model.Satisfies .w1 (.would () (.atom .delta) (.var 0)) ∧
      fig4Model.Satisfies .w1 (.and (translateAct () (.atom .delta)) (.var 0)) ∧
      fig4Model.Satisfies .w2 (.and (translateAct () (.atom .delta)) (.var 0)) ∧
      fig4Model.Satisfies .w2 (translateAct () (.atom .gamma)) ∧
      fig4Model.Satisfies .w3 (.expWould () (.atom .gamma) (.var 0)) ∧
      fig4Model.Satisfies .w4
        (.and (translateAct () (.atom .gamma)) (.and (.var 0) (.expWitness ()))) ∧
      fig4Model.Satisfies .w5 (.and (translateAct () (.atom .gamma)) (.var 0)) ∧
      fig4Model.Satisfies .w5 (.expWould () (.atom .delta) (.var 0)) ∧
      fig4Model.Satisfies .w6 (.and (translateAct () (.atom .delta)) (.neg (.var 0))) ∧
      fig4Model.Satisfies .w7
        (.and (translateAct () (.atom .delta)) (.and (.var 0) (.expWitness ()))) ∧
      fig4Model.Satisfies .w8 (.and (translateAct () (.atom .delta)) (.var 0)) ∧
      fig4Model.Satisfies .w8 (.and (translateAct () (.atom .gamma)) (.expWitness ())) ∧
      fig4Model.Satisfies .w9 (.and (.neg (translateAct () (.atom .delta))) (.neg (.var 0))) ∧
      fig4Model.Satisfies .w9 (translateAct () (.atom .gamma)) := by
  refine ⟨?_, ?_, ?_, by simp [fig4Model], by simp [fig4Model], by simp [fig4Model], ?_,
    by simp [fig4Model], by simp [fig4Model], ?_, by simp [fig4Model], by simp [fig4Model],
    by simp [fig4Model], by simp [fig4Model], by simp [fig4Model], by simp [fig4Model]⟩
  · rw [QuasiModel.satisfies_would_iff]
    intro z hz hzact
    cases z <;> cases hz <;> simp [fig4Model] at hzact ⊢
  · rw [QuasiModel.satisfies_would_iff]
    intro z hz _
    cases z <;> cases hz
    simp [fig4Model]
  · rw [QuasiModel.satisfies_would_iff]
    intro z hz _
    cases z <;> cases hz
    simp [fig4Model]
  · rw [QuasiModel.satisfies_expWould_iff]
    intro z hz _ hzexp
    cases z <;> cases hz <;> simp [fig4Model] at hzexp ⊢
  · rw [QuasiModel.satisfies_expWould_iff]
    intro z hz _ hzexp
    cases z <;> cases hz <;> simp [fig4Model] at hzexp ⊢

/-- Complete threshold and goodness evaluation of $\Gamma$ and $\Delta$ at $w_6$ in `fig4Model`,
showing in particular that $\Delta$ is a best instrument at witness threshold $3$ despite failing
to meet the goodness ratio threshold $3 / 4$. -/
theorem fig4Model_evaluation_at_w6 :
    fig4Model.successRatio .w6 () (.var 0) (.atom .gamma) = 1 ∧
      fig4Model.successRatio .w6 () (.var 0) (.atom .delta) = (2 : ℝ) / 3 ∧
      ActionType.atom .gamma ∈ fig4Model.bestInstr .w6 () (.var 0) 2 ∧
      ActionType.atom .delta ∈ fig4Model.bestInstr .w6 () (.var 0) 3 ∧
      ActionType.atom .delta ∉ fig4Model.worstInstr .w6 () (.var 0) 3 ∧
      ActionType.atom .gamma ∈ fig4Model.goodInstr .w6 () (.var 0) ((3 : ℝ) / 4) ∧
      ActionType.atom .delta ∉ fig4Model.goodInstr .w6 () (.var 0) ((3 : ℝ) / 4) ∧
      ActionType.atom .gamma ∉ fig4Model.goodInstrThreshold .w6 () (.var 0) ((3 : ℝ) / 4) 3 ∧
      ActionType.atom .delta ∉ fig4Model.goodInstrThreshold .w6 () (.var 0) ((3 : ℝ) / 4) 3 :=
  ⟨fig4Model_successRatio_gamma, fig4Model_successRatio_delta, fig4Model_gamma_mem_bestInstr_two,
    fig4Model_delta_mem_bestInstr_three, fig4Model_delta_not_mem_worstInstr_three,
    fig4Model_gamma_mem_goodInstr_threeQuarters, fig4Model_delta_not_mem_goodInstr_threeQuarters,
    fig4Model_gamma_not_mem_goodInstrThreshold_threeQuarters_three,
    fig4Model_delta_not_mem_goodInstrThreshold_threeQuarters_three⟩

end UnionFailureAndEvaluationModel

end Papers.arxiv_2209_02287
