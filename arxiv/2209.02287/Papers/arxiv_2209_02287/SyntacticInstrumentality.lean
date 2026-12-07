module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v2),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2209_02287.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Syntactic Instrumentality Operators, Finite-Past Evaluation, and Success Ratios

Formalizes syntactic candidate and proper instrumentality operators over finite past intervals,
their agent-independent and volitional production variants, Hilbert-system entailments in
$\mathcal{L}_{\mathsf{TLAE}}$, finite-past depth and entire-past stabilization on
$\mathcal{L}_{\mathsf{TLAE}}$-models, available instruments, achievement and failure witness sets,
success ratios, and provable equivalence classes of action types from `arXiv:2209.02287v2` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02287.Formula.candInstr`, `Papers.arxiv_2209_02287.Formula.exCandInstr`,
  `Papers.arxiv_2209_02287.Formula.multiCandInstr`,
  `Papers.arxiv_2209_02287.Formula.multiExCandInstr`,
  `Papers.arxiv_2209_02287.Formula.expWould`, `Papers.arxiv_2209_02287.Formula.instr`,
  `Papers.arxiv_2209_02287.Formula.exInstr`, `Papers.arxiv_2209_02287.Formula.produceInstr`:
  syntactic instrumentality operators over past intervals of length $n$.
- `Papers.arxiv_2209_02287.provable_exInstr_imp_exCandInstr`,
  `Papers.arxiv_2209_02287.provable_instr_imp_candInstr`,
  `Papers.arxiv_2209_02287.provable_exCandInstr_imp_candInstr`,
  `Papers.arxiv_2209_02287.provable_exInstr_imp_instr`,
  `Papers.arxiv_2209_02287.provable_produceInstr_imp_instr`,
  `Papers.arxiv_2209_02287.provable_will_imp_dia`,
  `Papers.arxiv_2209_02287.provable_produce_imp_contingent`,
  `Papers.arxiv_2209_02287.provable_candInstr_imp_multiCandInstr`,
  `Papers.arxiv_2209_02287.provable_multiExCandInstr_imp_multiCandInstr`,
  `Papers.arxiv_2209_02287.provable_multiExCandInstr_imp_pastBoxIter_would`: syntactic
  implications proved in the Hilbert system of $\mathcal{L}_{\mathsf{TLAE}}$.
- `Papers.arxiv_2209_02287.QuasiFrame.IsTLAEFrame.pastDepth`,
  `Papers.arxiv_2209_02287.QuasiModel.SatisfiesCandInstrAllPast`,
  `Papers.arxiv_2209_02287.QuasiModel.SatisfiesInstrAllPast`,
  `Papers.arxiv_2209_02287.QuasiModel.SatisfiesExInstrAllPast`: finite-past depth and
  entire-past semantic instrumentality predicates with finite-interval stabilization.
- `Papers.arxiv_2209_02287.QuasiModel.availInstr`,
  `Papers.arxiv_2209_02287.QuasiModel.achievSet`, `Papers.arxiv_2209_02287.QuasiModel.failSet`,
  `Papers.arxiv_2209_02287.QuasiModel.successRatio`, `Papers.arxiv_2209_02287.EqActFor`,
  `Papers.arxiv_2209_02287.EqAct`: available instruments, witness sets, success ratios, and
  provable equivalence classes of action types.

## Source correspondence

- `Resubmission2022.tex` (`arXiv:2209.02287v2`), Section 2.3,
  Section 2.5, Section 5.1
  (–, contingency of production at line 951, and
  syntactic theorems at lines 1346–1378),
  and Section 5.2 (– and $\mathsf{EqAct}$
  at lines 1556–1558).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Syntactic Elementary Instrumentality Notions -/

section SyntacticOperators

variable {Act : Type u} {Agent : Type v} {W : Type w}

private theorem disjList_range_succ_iff (M : QuasiModel Act Agent W) (w : W) (n : ℕ)
    (g : ℕ → Formula Act Agent) :
    M.Satisfies w (.disjList ((List.range (n + 1)).map g)) ↔ ∃ i ≤ n, M.Satisfies w (g i) := by
  simp only [QuasiModel.satisfies_disjList, List.mem_map, List.mem_range]
  exact ⟨fun ⟨_, ⟨i, hi, hψ⟩, hsat⟩ ↦ ⟨i, Nat.lt_succ_iff.mp hi, hψ ▸ hsat⟩,
    fun ⟨i, hi, hsat⟩ ↦ ⟨_, ⟨i, Nat.lt_succ_iff.mpr hi, rfl⟩, hsat⟩⟩

private theorem conjList_range_succ_iff (M : QuasiModel Act Agent W) (w : W) (n : ℕ)
    (g : ℕ → Formula Act Agent) :
    M.Satisfies w (.conjList ((List.range n).map fun j ↦ g (j + 1))) ↔
      ∀ k, 1 ≤ k → k ≤ n → M.Satisfies w (g k) := by
  simp only [QuasiModel.satisfies_conjList, List.mem_map, List.mem_range]
  refine ⟨fun h k hk1 hkn ↦ ?_, fun h _ ⟨j, hj, hψ⟩ ↦ hψ ▸ h (j + 1) (by omega) (by omega)⟩
  have hjk : k - 1 + 1 = k := by omega
  simpa only [hjk] using h _ ⟨k - 1, by omega, rfl⟩

/-- Candidate $\phi$-instrument for agent $\alpha$ over a past interval of length $n$. -/
def Formula.candInstr (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .disjList ((List.range (n + 1)).map fun i ↦
    .pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ))))
theorem Formula.candInstr_def (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula.candInstr α Δ n φ = .disjList ((List.range (n + 1)).map fun i ↦
      .pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ)))) :=
  Formula.candInstr.eq_1 α Δ n φ
@[simp] theorem QuasiModel.satisfies_candInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    M.Satisfies w (.candInstr α Δ n φ) ↔ ∃ i ≤ n, M.Satisfies w
      (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ)))) := by
  rw [Formula.candInstr_def, disjList_range_succ_iff]

/-- Excellent candidate $\phi$-instrument for agent $\alpha$ over a past interval of length $n$. -/
def Formula.exCandInstr (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and (.candInstr α Δ n φ)
    (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1) (.would α Δ φ)))
theorem Formula.exCandInstr_def (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula.exCandInstr α Δ n φ = .and (.candInstr α Δ n φ)
      (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1) (.would α Δ φ))) :=
  Formula.exCandInstr.eq_1 α Δ n φ
@[simp] theorem QuasiModel.satisfies_exCandInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    M.Satisfies w (.exCandInstr α Δ n φ) ↔ M.Satisfies w (.candInstr α Δ n φ) ∧
      ∀ k, 1 ≤ k → k ≤ n → M.Satisfies w (.pastBoxIter k (.would α Δ φ)) := by
  rw [Formula.exCandInstr_def, satisfies_and,
    conjList_range_succ_iff M w n fun k ↦ .pastBoxIter k (.would α Δ φ)]

/-- Agent-independent candidate $\phi$-instrument over a past interval of length $n$. -/
noncomputable def Formula.multiCandInstr [Fintype Agent] (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Formula Act Agent :=
  .disjList ((Finset.univ : Finset Agent).toList.map fun α ↦ .candInstr α Δ n φ)
theorem Formula.multiCandInstr_def [Fintype Agent] (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Formula.multiCandInstr Δ n φ =
      .disjList ((Finset.univ : Finset Agent).toList.map fun α ↦ .candInstr α Δ n φ) :=
  Formula.multiCandInstr.eq_1 Δ n φ
@[simp] theorem QuasiModel.satisfies_multiCandInstr_iff [Fintype Agent]
    (M : QuasiModel Act Agent W) (w : W) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    M.Satisfies w (.multiCandInstr Δ n φ) ↔ ∃ α : Agent, M.Satisfies w (.candInstr α Δ n φ) := by
  simp only [Formula.multiCandInstr_def, satisfies_disjList, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨α, hψ⟩, h⟩ ↦ ⟨α, hψ ▸ h⟩, fun ⟨α, h⟩ ↦ ⟨_, ⟨α, rfl⟩, h⟩⟩

/-- Agent-independent excellent candidate $\phi$-instrument over a past interval of length $n$. -/
noncomputable def Formula.multiExCandInstr [Fintype Agent] (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Formula Act Agent :=
  .and (.multiCandInstr Δ n φ) (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1)
    (.conjList ((Finset.univ : Finset Agent).toList.map fun α ↦ .would α Δ φ))))
theorem Formula.multiExCandInstr_def [Fintype Agent] (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Formula.multiExCandInstr Δ n φ = .and (.multiCandInstr Δ n φ)
      (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1)
        (.conjList ((Finset.univ : Finset Agent).toList.map fun α ↦ .would α Δ φ)))) :=
  Formula.multiExCandInstr.eq_1 Δ n φ
private theorem satisfies_pastBoxIter_conjList_univ [Fintype Agent]
    (M : QuasiModel Act Agent W) (w : W) (k : ℕ) (f : Agent → Formula Act Agent) :
    M.Satisfies w (.pastBoxIter k (.conjList ((Finset.univ : Finset Agent).toList.map f))) ↔
      ∀ α : Agent, M.Satisfies w (.pastBoxIter k (f α)) := by
  induction k generalizing w with
  | zero =>
    simp only [Formula.pastBoxIter_zero, QuasiModel.satisfies_conjList, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨fun h α ↦ h (f α) ⟨α, rfl⟩, fun h _ ⟨α, hψ⟩ ↦ hψ ▸ h α⟩
  | succ k ih =>
    simp only [Formula.pastBoxIter_succ, QuasiModel.satisfies_pastBox]
    exact ⟨fun h α v hwv ↦ (ih v).mp (h v hwv) α, fun h v hwv ↦ (ih v).mpr fun α ↦ h α v hwv⟩
@[simp] theorem QuasiModel.satisfies_multiExCandInstr_iff [Fintype Agent]
    (M : QuasiModel Act Agent W) (w : W) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    M.Satisfies w (.multiExCandInstr Δ n φ) ↔ M.Satisfies w (.multiCandInstr Δ n φ) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ α : Agent, M.Satisfies w (.pastBoxIter k (.would α Δ φ)) := by
  rw [Formula.multiExCandInstr_def, satisfies_and, conjList_range_succ_iff M w n fun k ↦
    .pastBoxIter k (.conjList ((Finset.univ : Finset Agent).toList.map fun α ↦ .would α Δ φ))]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ satisfies_pastBoxIter_conjList_univ M w k _

/-- Expected `would` modality $[\Delta^{\alpha}]^{\mathrm{would}}_{\mathrm{ex}} \phi$. -/
def Formula.expWould (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) : Formula Act Agent :=
  .box (.imp (.and (translateAct α Δ) (.expWitness α)) φ)
theorem Formula.expWould_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.expWould α Δ φ = .box (.imp (.and (translateAct α Δ) (.expWitness α)) φ) :=
  Formula.expWould.eq_1 α Δ φ
@[simp] theorem QuasiModel.satisfies_expWould_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) : M.Satisfies w (.expWould α Δ φ) ↔
      ∀ v, M.relBox w v → v ∈ M.actTypeSet α Δ → v ∈ M.expSet α → M.Satisfies v φ := by
  simp only [Formula.expWould_def, satisfies_box, satisfies_imp, satisfies_and,
    satisfies_translateAct_iff, satisfies_expWitness, and_imp]

/-- Proper $\phi$-instrument for agent $\alpha$ over a past interval of length $n$. -/
def Formula.instr (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula Act Agent := .and (.candInstr α Δ n φ) (.expWould α Δ φ)
theorem Formula.instr_def (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula.instr α Δ n φ = .and (.candInstr α Δ n φ) (.expWould α Δ φ) :=
  Formula.instr.eq_1 α Δ n φ
@[simp] theorem QuasiModel.satisfies_instr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    M.Satisfies w (.instr α Δ n φ) ↔
      M.Satisfies w (.candInstr α Δ n φ) ∧ M.Satisfies w (.expWould α Δ φ) := by
  simp only [Formula.instr_def, satisfies_and]

/-- Excellent $\phi$-instrument for agent $\alpha$ over a past interval of length $n$. -/
def Formula.exInstr (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula Act Agent := .and (.instr α Δ n φ)
      (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1) (.would α Δ φ)))
theorem Formula.exInstr_def (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula.exInstr α Δ n φ = .and (.instr α Δ n φ)
      (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1) (.would α Δ φ))) :=
  Formula.exInstr.eq_1 α Δ n φ
@[simp] theorem QuasiModel.satisfies_exInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    M.Satisfies w (.exInstr α Δ n φ) ↔ M.Satisfies w (.instr α Δ n φ) ∧
      ∀ k, 1 ≤ k → k ≤ n → M.Satisfies w (.pastBoxIter k (.would α Δ φ)) := by
  rw [Formula.exInstr_def, satisfies_and,
    conjList_range_succ_iff M w n fun k ↦ .pastBoxIter k (.would α Δ φ)]

/-- Volitional `would produce` modality
$[\Delta^{\alpha}]^{\mathrm{would}}_{\mathrm{prod}} \phi$. -/
def Formula.wouldProduce (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula Act Agent := .and (.neg φ) (.and (.would α Δ φ) (.dia (.neg φ)))
theorem Formula.wouldProduce_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.wouldProduce α Δ φ = .and (.neg φ) (.and (.would α Δ φ) (.dia (.neg φ))) :=
  Formula.wouldProduce.eq_1 α Δ φ
@[simp] theorem QuasiModel.satisfies_wouldProduce_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.Satisfies w (.wouldProduce α Δ φ) ↔ ¬ M.Satisfies w φ ∧ M.Satisfies w (.would α Δ φ) ∧
      ∃ v, M.relBox w v ∧ ¬ M.Satisfies v φ := by
  simp only [Formula.wouldProduce_def, satisfies_and, satisfies_neg, satisfies_dia]

/-- Instrument for producing $\phi$ for agent $\alpha$ over a past interval of length $n$. -/
def Formula.produceInstr (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula Act Agent := .and (.disjList ((List.range (n + 1)).map fun i ↦
      .pastDiaIter i (.and (translateAct α Δ) (.pastDia (.wouldProduce α Δ φ)))))
    (.and (.expWould α Δ φ) (.and (.neg φ) (.dia (.and (.neg φ) (.expWitness α)))))
theorem Formula.produceInstr_def (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    Formula.produceInstr α Δ n φ = .and (.disjList ((List.range (n + 1)).map fun i ↦
        .pastDiaIter i (.and (translateAct α Δ) (.pastDia (.wouldProduce α Δ φ)))))
      (.and (.expWould α Δ φ) (.and (.neg φ) (.dia (.and (.neg φ) (.expWitness α))))) :=
  Formula.produceInstr.eq_1 α Δ n φ
@[simp] theorem QuasiModel.satisfies_produceInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (n : ℕ) (φ : Formula Act Agent) :
    M.Satisfies w (.produceInstr α Δ n φ) ↔ (∃ i ≤ n, M.Satisfies w
        (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.wouldProduce α Δ φ))))) ∧
      M.Satisfies w (.expWould α Δ φ) ∧ ¬ M.Satisfies w φ ∧
      ∃ v, M.relBox w v ∧ ¬ M.Satisfies v φ ∧ v ∈ M.expSet α := by
  rw [Formula.produceInstr_def, satisfies_and, disjList_range_succ_iff]
  simp only [satisfies_and, satisfies_neg, satisfies_dia, satisfies_expWitness]

/-! ### Hilbert-System Entailments Between Syntactic Instrumentality Notions -/

private theorem provable_of_taut {φ : Formula Act Agent}
    (h : ∀ b : Formula Act Agent → Bool,
      (∀ ψ, b (.neg ψ) = !b ψ) → (∀ ψ χ, b (.imp ψ χ) = (!b ψ || b χ)) → b φ = true) :
    Provable φ := .ax (.a0 ((Formula.isPropTautology_iff φ).mpr h))
private theorem provable_and_left (ψ χ : Formula Act Agent) : Provable (.imp (.and ψ χ) ψ) :=
  provable_of_taut fun b hb_neg hb_imp ↦ by
    simp only [Formula.and_def, hb_imp, hb_neg]; cases b ψ <;> cases b χ <;> rfl

/-- Any excellent $\phi$-instrument over a past interval of length $n$ is provably an excellent
candidate $\phi$-instrument over the same interval. -/
theorem provable_exInstr_imp_exCandInstr (α : Agent) (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Provable (.imp (.exInstr α Δ n φ) (.exCandInstr α Δ n φ)) := by
  rw [Formula.exInstr_def, Formula.instr_def, Formula.exCandInstr_def]
  refine provable_of_taut fun b hb_neg hb_imp ↦ ?_
  simp only [Formula.and_def, hb_imp, hb_neg]
  cases b (.candInstr α Δ n φ) <;> cases b (.expWould α Δ φ) <;>
    cases b (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1) (.would α Δ φ))) <;> rfl

/-- Any proper $\phi$-instrument over a past interval of length $n$ is provably a candidate
$\phi$-instrument over the same interval. -/
theorem provable_instr_imp_candInstr (α : Agent) (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Provable (.imp (.instr α Δ n φ) (.candInstr α Δ n φ)) := by
  rw [Formula.instr_def]; exact provable_and_left _ _

/-- Any excellent candidate $\phi$-instrument over a past interval of length $n$ is provably a
candidate $\phi$-instrument over the same interval. -/
theorem provable_exCandInstr_imp_candInstr (α : Agent) (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Provable (.imp (.exCandInstr α Δ n φ) (.candInstr α Δ n φ)) := by
  rw [Formula.exCandInstr_def]; exact provable_and_left _ _

/-- Any excellent $\phi$-instrument over a past interval of length $n$ is provably a proper
$\phi$-instrument over the same interval. -/
theorem provable_exInstr_imp_instr (α : Agent) (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Provable (.imp (.exInstr α Δ n φ) (.instr α Δ n φ)) := by
  rw [Formula.exInstr_def]; exact provable_and_left _ _

theorem Provable.imp_pastDia {ψ χ : Formula Act Agent} (h : Provable (.imp ψ χ)) :
    Provable (.imp (.pastDia ψ) (.pastDia χ)) := by
  have hc1 : Provable (.imp (.imp ψ χ) (.imp (.neg χ) (.neg ψ))) :=
    provable_of_taut fun b hb_neg hb_imp ↦ by
      simp only [hb_imp, hb_neg]; cases b ψ <;> cases b χ <;> rfl
  have hbox : Provable (.imp (.pastBox (.neg χ)) (.pastBox (.neg ψ))) :=
    .mp (.necPastBox (.mp h hc1)) (.ax (.a8 (.neg χ) (.neg ψ)))
  refine .mp hbox (provable_of_taut fun b hb_neg hb_imp ↦ ?_)
  simp only [Formula.pastDia_def, hb_imp, hb_neg]
  cases b (.pastBox (.neg ψ)) <;> cases b (.pastBox (.neg χ)) <;> rfl

theorem Provable.imp_pastDiaIter (i : ℕ) {ψ χ : Formula Act Agent} (h : Provable (.imp ψ χ)) :
    Provable (.imp (.pastDiaIter i ψ) (.pastDiaIter i χ)) := by
  induction i with
  | zero => simpa only [Formula.pastDiaIter_zero] using h
  | succ i ih => simp only [Formula.pastDiaIter_succ]; exact ih.imp_pastDia

private theorem provable_imp_and_right (θ : Formula Act Agent) {ψ χ : Formula Act Agent}
    (h : Provable (.imp ψ χ)) : Provable (.imp (.and θ ψ) (.and θ χ)) :=
  .mp h <| provable_of_taut fun b hb_neg hb_imp ↦ by
    simp only [Formula.and_def, hb_imp, hb_neg]; cases b θ <;> cases b ψ <;> cases b χ <;> rfl

private theorem provable_imp_disjList_map {ι : Type*} (l : List ι)
    (f g : ι → Formula Act Agent) (h : ∀ x ∈ l, Provable (.imp (f x) (g x))) :
    Provable (.imp (.disjList (l.map f)) (.disjList (l.map g))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, Formula.disjList_nil]
    exact provable_of_taut fun b hb_neg hb_imp ↦ by
      simp only [Formula.bot_def, hb_imp, hb_neg]; cases b (.var 0) <;> rfl
  | cons x xs ih =>
    simp only [List.map_cons, Formula.disjList_cons]
    refine .mp (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))
      (.mp (h x List.mem_cons_self) (provable_of_taut fun b hb_neg hb_imp ↦ ?_))
    simp only [Formula.or_def, hb_imp, hb_neg]
    cases b (f x) <;> cases b (g x) <;>
      cases b (.disjList (xs.map f)) <;> cases b (.disjList (xs.map g)) <;> rfl

private theorem provable_produce_combine (D₁ D₂ E R : Formula Act Agent)
    (h : Provable (.imp D₁ D₂)) : Provable (.imp (.and D₁ (.and E R)) (.and D₂ E)) :=
  .mp h <| provable_of_taut fun b hb_neg hb_imp ↦ by
    simp only [Formula.and_def, hb_imp, hb_neg]
    cases b D₁ <;> cases b D₂ <;> cases b E <;> cases b R <;> rfl

/-- Any instrument for producing $\phi$ over a past interval of length $n$ is provably a proper
$\phi$-instrument over the same interval. -/
theorem provable_produceInstr_imp_instr (α : Agent) (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) : Provable (.imp (.produceInstr α Δ n φ) (.instr α Δ n φ)) := by
  rw [Formula.produceInstr_def, Formula.instr_def, Formula.candInstr_def]
  have hwp : Provable (.imp (.wouldProduce α Δ φ) (.would α Δ φ)) := by
    rw [Formula.wouldProduce_def]; refine provable_of_taut fun b hb_neg hb_imp ↦ ?_
    simp only [Formula.and_def, hb_imp, hb_neg]
    cases b φ <;> cases b (.would α Δ φ) <;> cases b (.dia (.neg φ)) <;> rfl
  exact provable_produce_combine _ _ _ _ <|
    provable_imp_disjList_map (List.range (n + 1)) _ _ fun i _ ↦
      Provable.imp_pastDiaIter i (provable_imp_and_right (translateAct α Δ) hwp.imp_pastDia)

private theorem Provable.imp_actBox {ψ χ : Formula Act Agent} (h : Provable (.imp ψ χ)) :
    Provable (.imp (.actBox ψ) (.actBox χ)) :=
  .mp (.necActBox h) (.ax (.a2 ψ χ))

/-- Any `will` formula $[\Delta^{\alpha}]^{\mathrm{will}} \phi$ provably entails $\Diamond \phi$ in
$\mathcal{L}_{\mathsf{TLAE}}$. -/
theorem provable_will_imp_dia (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Provable (.imp (.will α Δ φ) (.dia φ)) := by
  rw [Formula.will_def, Formula.would_def, Formula.actDia_def, Formula.dia_def]
  have h1 :
      Provable (.imp (.imp (translateAct α Δ) φ) (.imp (.neg φ) (.neg (translateAct α Δ)))) :=
    provable_of_taut fun b hb_neg hb_imp ↦ by
      simp only [hb_imp, hb_neg]; cases b (translateAct α Δ) <;> cases b φ <;> rfl
  have h2 := h1.imp_actBox
  have h3 : Provable (.imp (.actBox (.imp (.neg φ) (.neg (translateAct α Δ))))
      (.imp (.actBox (.neg φ)) (.actBox (.neg (translateAct α Δ))))) :=
    .ax (.a2 (.neg φ) (.neg (translateAct α Δ)))
  have h4 : Provable (.imp (.box (.imp (translateAct α Δ) φ))
      (.actBox (.imp (translateAct α Δ) φ))) := .ax (.a4 (.imp (translateAct α Δ) φ))
  have h5 : Provable (.imp (.box (.neg φ)) (.actBox (.neg φ))) := .ax (.a4 (.neg φ))
  refine .mp h5 (.mp h4 (.mp h2 (.mp h3 (provable_of_taut fun b hb_neg hb_imp ↦ ?_))))
  simp only [Formula.and_def, hb_imp, hb_neg]
  cases b (.box (.imp (translateAct α Δ) φ)) <;>
    cases b (.actBox (.imp (translateAct α Δ) φ)) <;>
    cases b (.actBox (.imp (.neg φ) (.neg (translateAct α Δ)))) <;>
    cases b (.actBox (.neg φ)) <;>
    cases b (.actBox (.neg (translateAct α Δ))) <;>
    cases b (.box (.neg φ)) <;> rfl

/-- Any production formula $[\Delta^{\alpha}]^{\mathrm{prod}} \phi$ provably ensures contingency
$\Diamond \phi \land \Diamond \neg \phi$ in $\mathcal{L}_{\mathsf{TLAE}}$. -/
theorem provable_produce_imp_contingent (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Provable (.imp (.produce α Δ φ) (.and (.dia φ) (.dia (.neg φ)))) := by
  rw [Formula.produce_def]
  refine .mp (provable_will_imp_dia α Δ φ) (provable_of_taut fun b hb_neg hb_imp ↦ ?_)
  simp only [Formula.and_def, hb_imp, hb_neg]
  cases b φ <;> cases b (.will α Δ φ) <;> cases b (.dia (.neg φ)) <;> cases b (.dia φ) <;> rfl

private theorem provable_imp_disjList_of_mem {ψ : Formula Act Agent} {l : List (Formula Act Agent)}
    (h : ψ ∈ l) : Provable (.imp ψ (.disjList l)) := by
  induction l with
  | nil => nomatch h
  | cons x xs ih =>
    simp only [Formula.disjList_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact provable_of_taut fun b hb_neg hb_imp ↦ by
        simp only [Formula.or_def, hb_imp, hb_neg]; cases b ψ <;> cases b (.disjList xs) <;> rfl
    · exact .mp (ih hmem) <| provable_of_taut fun b hb_neg hb_imp ↦ by
        simp only [Formula.or_def, hb_imp, hb_neg]
        cases b ψ <;> cases b x <;> cases b (.disjList xs) <;> rfl

/-- Any candidate $\phi$-instrument for a specific agent $\alpha$ over a past interval of length $n$
is provably an agent-independent candidate $\phi$-instrument over the same interval. -/
theorem provable_candInstr_imp_multiCandInstr [Fintype Agent] (α : Agent) (Δ : ActionType Act)
    (n : ℕ) (φ : Formula Act Agent) :
    Provable (.imp (.candInstr α Δ n φ) (.multiCandInstr Δ n φ)) := by
  rw [Formula.multiCandInstr_def]
  exact provable_imp_disjList_of_mem
    (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α), rfl⟩)

/-- Any agent-independent excellent candidate $\phi$-instrument over a past interval of length $n$
is provably an agent-independent candidate $\phi$-instrument over the same interval. -/
theorem provable_multiExCandInstr_imp_multiCandInstr [Fintype Agent] (Δ : ActionType Act) (n : ℕ)
    (φ : Formula Act Agent) :
    Provable (.imp (.multiExCandInstr Δ n φ) (.multiCandInstr Δ n φ)) := by
  rw [Formula.multiExCandInstr_def]; exact provable_and_left _ _

private theorem provable_and_right (ψ χ : Formula Act Agent) : Provable (.imp (.and ψ χ) χ) :=
  provable_of_taut fun b hb_neg hb_imp ↦ by
    simp only [Formula.and_def, hb_imp, hb_neg]; cases b ψ <;> cases b χ <;> rfl

private theorem Provable.imp_trans {φ ψ χ : Formula Act Agent}
    (h1 : Provable (.imp φ ψ)) (h2 : Provable (.imp ψ χ)) : Provable (.imp φ χ) :=
  .mp h2 <| .mp h1 <| provable_of_taut fun b _ hb_imp ↦ by
    simp only [hb_imp]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl

private theorem provable_conjList_imp_of_mem {l : List (Formula Act Agent)} {ψ : Formula Act Agent}
    (h : ψ ∈ l) : Provable (.imp (.conjList l) ψ) := by
  induction l with
  | nil => nomatch h
  | cons x xs ih =>
    simp only [Formula.conjList_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact provable_and_left ψ (.conjList xs)
    · exact (provable_and_right x (.conjList xs)).imp_trans (ih hmem)

private theorem Provable.imp_pastBox {ψ χ : Formula Act Agent} (h : Provable (.imp ψ χ)) :
    Provable (.imp (.pastBox ψ) (.pastBox χ)) :=
  .mp (.necPastBox h) (.ax (.a8 ψ χ))

private theorem Provable.imp_pastBoxIter (k : ℕ) {ψ χ : Formula Act Agent}
    (h : Provable (.imp ψ χ)) :
    Provable (.imp (.pastBoxIter k ψ) (.pastBoxIter k χ)) := by
  induction k with
  | zero => simpa only [Formula.pastBoxIter_zero] using h
  | succ k ih => simp only [Formula.pastBoxIter_succ]; exact ih.imp_pastBox

/-- Any agent-independent excellent candidate $\phi$-instrument over a past interval of length $n$
provably entails $\blacksquare^k [\Delta^{\alpha}]^{\mathrm{would}} \phi$ for every agent $\alpha$
and every $1 \le k \le n$. -/
theorem provable_multiExCandInstr_imp_pastBoxIter_would [Fintype Agent] (α : Agent)
    (Δ : ActionType Act) (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (φ : Formula Act Agent) :
    Provable (.imp (.multiExCandInstr Δ n φ) (.pastBoxIter k (.would α Δ φ))) := by
  rw [Formula.multiExCandInstr_def]
  have h1 : Provable (.imp (.and (.multiCandInstr Δ n φ)
      (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1)
        (.conjList ((Finset.univ : Finset Agent).toList.map fun β ↦ .would β Δ φ)))))
      (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1)
        (.conjList ((Finset.univ : Finset Agent).toList.map fun β ↦ .would β Δ φ))))) :=
    provable_and_right _ _
  have hjk : k - 1 + 1 = k := by omega
  have hmem1 : Formula.pastBoxIter k
      (.conjList ((Finset.univ : Finset Agent).toList.map fun β ↦ .would β Δ φ)) ∈
      (List.range n).map fun j ↦ .pastBoxIter (j + 1)
        (.conjList ((Finset.univ : Finset Agent).toList.map fun β ↦ .would β Δ φ)) :=
    List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by rw [hjk]⟩
  have h2 := provable_conjList_imp_of_mem hmem1
  have hmem2 : Formula.would α Δ φ ∈
      (Finset.univ : Finset Agent).toList.map fun β ↦ .would β Δ φ :=
    List.mem_map.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α), rfl⟩
  have h3 := (provable_conjList_imp_of_mem hmem2).imp_pastBoxIter k
  exact h1.imp_trans (h2.imp_trans h3)

end SyntacticOperators

/-! ## Finite-Past Depth, Entire-Past Evaluation, and Success Ratios -/

section FinitePastAndSuccessRatio

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- $i$-step immediate-past reachability along $R_{\blacksquare}$ in a quasi-frame. -/
def QuasiFrame.relPastIter (F : QuasiFrame Act Agent W) : ℕ → W → W → Prop
  | 0, w, v => w = v
  | i + 1, w, v => ∃ u, F.relPastBox w u ∧ F.relPastIter i u v
@[simp] theorem QuasiFrame.relPastIter_zero (F : QuasiFrame Act Agent W) (w v : W) :
    F.relPastIter 0 w v ↔ w = v := by simp [QuasiFrame.relPastIter]
@[simp] theorem QuasiFrame.relPastIter_succ (F : QuasiFrame Act Agent W) (i : ℕ) (w v : W) :
    F.relPastIter (i + 1) w v ↔ ∃ u, F.relPastBox w u ∧ F.relPastIter i u v := by
  simp [QuasiFrame.relPastIter]

theorem QuasiFrame.relPastIter_add (F : QuasiFrame Act Agent W) (i j : ℕ) (w v : W) :
    F.relPastIter (i + j) w v ↔ ∃ u, F.relPastIter i w u ∧ F.relPastIter j u v := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, F.relPastIter_succ]; simp only [ih, F.relPastIter_succ]
    exact ⟨fun ⟨z, hwz, u, hzu, huv⟩ ↦ ⟨u, ⟨z, hwz, hzu⟩, huv⟩,
      fun ⟨u, ⟨z, hwz, hzu⟩, huv⟩ ↦ ⟨z, hwz, u, hzu, huv⟩⟩

theorem QuasiModel.satisfies_pastDiaIter_iff (M : QuasiModel Act Agent W) (w : W) (i : ℕ)
    (ψ : Formula Act Agent) :
    M.Satisfies w (.pastDiaIter i ψ) ↔ ∃ v, M.relPastIter i w v ∧ M.Satisfies v ψ := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    simp only [Formula.pastDiaIter_succ, satisfies_pastDia, QuasiFrame.relPastIter_succ, ih]
    exact ⟨fun ⟨u, hwu, v, huv, hv⟩ ↦ ⟨v, ⟨u, hwu, huv⟩, hv⟩,
      fun ⟨v, ⟨u, hwu, huv⟩, hv⟩ ↦ ⟨u, hwu, v, huv, hv⟩⟩

theorem QuasiModel.satisfies_pastBoxIter_iff (M : QuasiModel Act Agent W) (w : W) (k : ℕ)
    (ψ : Formula Act Agent) :
    M.Satisfies w (.pastBoxIter k ψ) ↔ ∀ v, M.relPastIter k w v → M.Satisfies v ψ := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    simp only [Formula.pastBoxIter_succ, satisfies_pastBox, QuasiFrame.relPastIter_succ, ih]
    exact ⟨fun h v ⟨u, hwu, huv⟩ ↦ h u hwu v huv, fun h u hwu v huv ↦ h v ⟨u, hwu, huv⟩⟩

theorem QuasiFrame.IsTLAEFrame.relPastIter_unique {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) {i : ℕ} {w u v : W}
    (hu : F.relPastIter i w u) (hv : F.relPastIter i w v) : u = v := by
  induction i generalizing w with
  | zero => rw [F.relPastIter_zero] at hu hv; exact hu.symm.trans hv
  | succ i ih =>
    rcases (F.relPastIter_succ i w u).mp hu with ⟨u₁, hwu₁, hu₁⟩
    rcases (F.relPastIter_succ i w v).mp hv with ⟨v₁, hwv₁, hv₁⟩
    cases hF.pA12 w u₁ v₁ hwu₁ hwv₁; exact ih hu₁ hv₁

private theorem transGen_relPastBox_iff_exists_relPastIter (F : QuasiFrame Act Agent W)
    (w v : W) :
    Relation.TransGen F.relPastBox w v ↔ ∃ j : ℕ, F.relPastIter (j + 1) w v := by
  constructor
  · intro h; induction h with
    | single h1 => exact ⟨0, (F.relPastIter_succ 0 w _).mpr ⟨_, h1, by simp⟩⟩
    | tail _ hbc ih =>
      rcases ih with ⟨j, hj⟩
      exact ⟨j + 1, (F.relPastIter_add (j + 1) 1 w _).mpr
        ⟨_, hj, (F.relPastIter_succ 0 _ _).mpr ⟨_, hbc, by simp⟩⟩⟩
  · rintro ⟨j, hj⟩; induction j generalizing w with
    | zero =>
      rcases (F.relPastIter_succ 0 w v).mp hj with ⟨u, hwu, hu⟩
      rw [F.relPastIter_zero] at hu; subst hu; exact .single hwu
    | succ j ih =>
      rcases (F.relPastIter_succ (j + 1) w v).mp hj with ⟨u, hwu, huv⟩
      exact .head hwu (ih u huv)

private theorem exists_terminal_relPastIter {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) (w : W) :
    ∃ d : ℕ, ∃ r : W, F.relPastIter d w r ∧ ∀ z, ¬ F.relPastBox r z := by
  rcases hF.pA13 w with hno | ⟨r, hwr, hr⟩
  · exact ⟨0, w, by simp, fun z hwz ↦ hno z ((hF.pA9_14 w z).mpr (.single hwz))⟩
  · obtain ⟨j, hj⟩ :=
      (transGen_relPastBox_iff_exists_relPastIter F w r).mp ((hF.pA9_14 w r).mp hwr)
    exact ⟨j + 1, r, hj, fun z hrz ↦ hr z ((hF.pA9_14 r z).mpr (.single hrz))⟩

private theorem not_relPastIter_of_terminal {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) {d i : ℕ} {w r v : W}
    (hdr : F.relPastIter d w r) (hr : ∀ z, ¬ F.relPastBox r z) (hdi : d < i) :
    ¬ F.relPastIter i w v := by
  intro hi
  have heq : i = d + ((i - d - 1) + 1) := by omega
  rw [heq, F.relPastIter_add] at hi
  rcases hi with ⟨u, hdu, huv⟩
  have hur : u = r := hF.relPastIter_unique hdu hdr; subst hur
  rcases (F.relPastIter_succ (i - d - 1) u v).mp huv with ⟨z, huz, _⟩
  exact hr z huz

/-- Unique finite past depth of a state $w$ in an $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
noncomputable def QuasiFrame.IsTLAEFrame.pastDepth {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) (w : W) : ℕ :=
  Classical.choose (exists_terminal_relPastIter hF w)
theorem QuasiFrame.IsTLAEFrame.exists_pastRoot {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) (w : W) :
    ∃ r : W, F.relPastIter (hF.pastDepth w) w r ∧ ∀ z, ¬ F.relPastBox r z :=
  Classical.choose_spec (exists_terminal_relPastIter hF w)
theorem QuasiFrame.IsTLAEFrame.not_relPastIter_of_pastDepth_lt {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) {w : W} {i : ℕ} (hi : hF.pastDepth w < i) (v : W) :
    ¬ F.relPastIter i w v := by
  obtain ⟨r, hdr, hr⟩ := hF.exists_pastRoot w
  exact not_relPastIter_of_terminal hF hdr hr hi
theorem QuasiFrame.IsTLAEFrame.pastDepth_unique {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) {w r : W} {d : ℕ}
    (hdr : F.relPastIter d w r) (hr : ∀ z, ¬ F.relPastBox r z) : d = hF.pastDepth w := by
  obtain ⟨r₀, hdr₀, hr₀⟩ := hF.exists_pastRoot w
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact not_relPastIter_of_terminal hF hdr hr hlt hdr₀
  · exact not_relPastIter_of_terminal hF hdr₀ hr₀ hgt hdr

theorem QuasiFrame.IsTLAEFrame.existsUnique_pastChain {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) (w : W) :
    ∃! chain : Fin (hF.pastDepth w + 1) → W,
      chain 0 = w ∧
        (∀ j : Fin (hF.pastDepth w), F.relPastBox (chain j.castSucc) (chain j.succ)) ∧
        ∀ z, ¬ F.relPastBox (chain (Fin.last (hF.pastDepth w))) z := by
  classical
  obtain ⟨r, hdr, hr⟩ := hF.exists_pastRoot w
  have hex : ∀ k ≤ hF.pastDepth w, ∃ v, F.relPastIter k w v := fun k hk ↦ by
    have hsplit : hF.pastDepth w = k + (hF.pastDepth w - k) := by omega
    have hdr' := hdr; rw [hsplit, F.relPastIter_add] at hdr'
    rcases hdr' with ⟨v, hkv, _⟩; exact ⟨v, hkv⟩
  let chain : Fin (hF.pastDepth w + 1) → W :=
    fun j ↦ Classical.choose (hex j.1 (Nat.lt_succ_iff.mp j.2))
  have hiter : ∀ j : Fin (hF.pastDepth w + 1), F.relPastIter j.1 w (chain j) :=
    fun j ↦ Classical.choose_spec (hex j.1 (Nat.lt_succ_iff.mp j.2))
  refine ⟨chain, ⟨hF.relPastIter_unique (hiter 0) (by simp), ?_, ?_⟩, ?_⟩
  · intro j
    rcases (F.relPastIter_add j.1 1 w (chain j.succ)).mp (hiter j.succ) with ⟨u, hu, hustep⟩
    cases hF.relPastIter_unique hu (hiter j.castSucc)
    rcases (F.relPastIter_succ 0 _ (chain j.succ)).mp hustep with ⟨z, hstep, hz⟩
    rw [F.relPastIter_zero] at hz; rwa [← hz]
  · rwa [hF.relPastIter_unique (hiter (Fin.last (hF.pastDepth w))) hdr]
  · rintro c ⟨hc0, hcstep, _⟩
    have hc_iter : ∀ k (hk : k < hF.pastDepth w + 1), F.relPastIter k w (c ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro _; change F.relPastIter 0 w (c 0); simp [hc0]
      | succ k ih =>
        intro hk
        exact (F.relPastIter_add k 1 w _).mpr ⟨c ⟨k, by omega⟩, ih (by omega),
          (F.relPastIter_succ 0 _ _).mpr ⟨_, hcstep ⟨k, by omega⟩, by simp⟩⟩
    funext j; exact hF.relPastIter_unique (hc_iter j.1 j.2) (hiter j)

/-- Finite past depth of a state $w$ in an $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
noncomputable def QuasiModel.IsTLAEModel.pastDepth {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) : ℕ :=
  (M.isTLAEModel_iff.mp hM).pastDepth w
theorem QuasiModel.IsTLAEModel.pastDepth_def {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) : hM.pastDepth w = (M.isTLAEModel_iff.mp hM).pastDepth w :=
  QuasiModel.IsTLAEModel.pastDepth.eq_1 hM w
theorem QuasiModel.IsTLAEModel.not_satisfies_pastDiaIter_of_pastDepth_lt
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {i : ℕ}
    (hi : hM.pastDepth w < i) (ψ : Formula Act Agent) : ¬ M.Satisfies w (.pastDiaIter i ψ) := by
  rw [M.satisfies_pastDiaIter_iff]; rintro ⟨v, hv, _⟩; rw [hM.pastDepth_def] at hi
  exact (M.isTLAEModel_iff.mp hM).not_relPastIter_of_pastDepth_lt hi v hv
theorem QuasiModel.IsTLAEModel.satisfies_pastBoxIter_of_pastDepth_lt
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {k : ℕ}
    (hk : hM.pastDepth w < k) (ψ : Formula Act Agent) : M.Satisfies w (.pastBoxIter k ψ) := by
  rw [M.satisfies_pastBoxIter_iff]; intro v hv; rw [hM.pastDepth_def] at hk
  exact False.elim ((M.isTLAEModel_iff.mp hM).not_relPastIter_of_pastDepth_lt hk v hv)

/-! ### Entire-Past Semantic Instrumentality and Stabilization -/

/-- Entire-past candidate instrumentality predicate. -/
def QuasiModel.SatisfiesCandInstrAllPast (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) : Prop :=
  ∃ i : ℕ, M.Satisfies w (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ))))
theorem QuasiModel.satisfiesCandInstrAllPast_def (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.SatisfiesCandInstrAllPast w α Δ φ = ∃ i : ℕ, M.Satisfies w
      (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ)))) :=
  QuasiModel.SatisfiesCandInstrAllPast.eq_1 M w α Δ φ
@[simp] theorem QuasiModel.satisfiesCandInstrAllPast_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.SatisfiesCandInstrAllPast w α Δ φ ↔ ∃ i : ℕ, M.Satisfies w
      (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ)))) :=
  by rw [satisfiesCandInstrAllPast_def]

/-- Entire-past proper instrumentality predicate. -/
def QuasiModel.SatisfiesInstrAllPast (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) : Prop :=
  M.SatisfiesCandInstrAllPast w α Δ φ ∧ M.Satisfies w (.expWould α Δ φ)
theorem QuasiModel.satisfiesInstrAllPast_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) : M.SatisfiesInstrAllPast w α Δ φ =
      (M.SatisfiesCandInstrAllPast w α Δ φ ∧ M.Satisfies w (.expWould α Δ φ)) :=
  QuasiModel.SatisfiesInstrAllPast.eq_1 M w α Δ φ
@[simp] theorem QuasiModel.satisfiesInstrAllPast_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) : M.SatisfiesInstrAllPast w α Δ φ ↔
      M.SatisfiesCandInstrAllPast w α Δ φ ∧ M.Satisfies w (.expWould α Δ φ) :=
  by rw [satisfiesInstrAllPast_def]

/-- Entire-past excellent instrumentality predicate. -/
def QuasiModel.SatisfiesExInstrAllPast (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) : Prop :=
  M.SatisfiesInstrAllPast w α Δ φ ∧ ∀ k : ℕ, 1 ≤ k → M.Satisfies w (.pastBoxIter k (.would α Δ φ))
theorem QuasiModel.satisfiesExInstrAllPast_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.SatisfiesExInstrAllPast w α Δ φ = (M.SatisfiesInstrAllPast w α Δ φ ∧
      ∀ k : ℕ, 1 ≤ k → M.Satisfies w (.pastBoxIter k (.would α Δ φ))) :=
  QuasiModel.SatisfiesExInstrAllPast.eq_1 M w α Δ φ
@[simp] theorem QuasiModel.satisfiesExInstrAllPast_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.SatisfiesExInstrAllPast w α Δ φ ↔ M.SatisfiesInstrAllPast w α Δ φ ∧
      ∀ k : ℕ, 1 ≤ k → M.Satisfies w (.pastBoxIter k (.would α Δ φ)) :=
  by rw [satisfiesExInstrAllPast_def]

theorem QuasiModel.IsTLAEModel.satisfies_candInstr_iff_allPast {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {n : ℕ} (hn : hM.pastDepth w ≤ n) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.Satisfies w (.candInstr α Δ n φ) ↔ M.SatisfiesCandInstrAllPast w α Δ φ := by
  simp only [QuasiModel.satisfies_candInstr_iff, QuasiModel.satisfiesCandInstrAllPast_iff]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_, hi⟩⟩
  by_contra hlt; exact hM.not_satisfies_pastDiaIter_of_pastDepth_lt (by omega) _ hi
theorem QuasiModel.IsTLAEModel.satisfies_instr_iff_allPast {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {n : ℕ} (hn : hM.pastDepth w ≤ n) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.Satisfies w (.instr α Δ n φ) ↔ M.SatisfiesInstrAllPast w α Δ φ := by
  rw [M.satisfies_instr_iff, M.satisfiesInstrAllPast_iff, hM.satisfies_candInstr_iff_allPast hn]
theorem QuasiModel.IsTLAEModel.satisfies_exInstr_iff_allPast {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {n : ℕ} (hn : hM.pastDepth w ≤ n) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.Satisfies w (.exInstr α Δ n φ) ↔ M.SatisfiesExInstrAllPast w α Δ φ := by
  rw [M.satisfies_exInstr_iff, M.satisfiesExInstrAllPast_iff, hM.satisfies_instr_iff_allPast hn]
  refine and_congr_right fun _ ↦ ⟨fun h k hk1 ↦ ?_, fun h k hk1 _ ↦ h k hk1⟩
  by_cases hkn : k ≤ n
  · exact h k hk1 hkn
  · exact hM.satisfies_pastBoxIter_of_pastDepth_lt (by omega) _

/-! ### Available Instruments, Achievement and Failure Sets, and Success Ratio -/

/-- Set $\mathit{Instr}^{w}_{\alpha}(\phi)$ of available $\phi$-instruments at $w$. -/
def QuasiModel.availInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : Set (ActionType Act) := {Δ | M.SatisfiesInstrAllPast w α Δ φ}
theorem QuasiModel.availInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : M.availInstr w α φ = {Δ | M.SatisfiesInstrAllPast w α Δ φ} :=
  QuasiModel.availInstr.eq_1 M w α φ
@[simp] theorem QuasiModel.mem_availInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    Δ ∈ M.availInstr w α φ ↔ M.SatisfiesInstrAllPast w α Δ φ :=
  by rw [availInstr_def, Set.mem_ofPred_eq]

/-- Set $\mathit{Achiev}^{w}_{\alpha}(\phi, \Delta)$ of achievement witness formulae at $w$. -/
def QuasiModel.achievSet (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) : Set (Formula Act Agent) :=
  {θ | ∃ i : ℕ,
    θ = .pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ))) ∧ M.Satisfies w θ}
theorem QuasiModel.achievSet_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    M.achievSet w α φ Δ = {θ | ∃ i : ℕ,
      θ = .pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ))) ∧ M.Satisfies w θ} :=
  QuasiModel.achievSet.eq_1 M w α φ Δ
@[simp] theorem QuasiModel.mem_achievSet_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (θ : Formula Act Agent) :
    θ ∈ M.achievSet w α φ Δ ↔ ∃ i : ℕ,
      θ = .pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ))) ∧ M.Satisfies w θ :=
  by rw [achievSet_def, Set.mem_ofPred_eq]

/-- Set $\mathit{Fail}^{w}_{\alpha}(\phi, \Delta)$ of failure witness formulae at $w$. -/
def QuasiModel.failSet (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) : Set (Formula Act Agent) :=
  {θ | ∃ i : ℕ,
    θ = .pastDiaIter i (.and (translateAct α Δ) (.and (.neg φ) (.pastDia (.expWould α Δ φ)))) ∧
      M.Satisfies w θ}
theorem QuasiModel.failSet_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    M.failSet w α φ Δ = {θ | ∃ i : ℕ,
      θ = .pastDiaIter i (.and (translateAct α Δ) (.and (.neg φ) (.pastDia (.expWould α Δ φ)))) ∧
        M.Satisfies w θ} := QuasiModel.failSet.eq_1 M w α φ Δ
@[simp] theorem QuasiModel.mem_failSet_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (θ : Formula Act Agent) :
    θ ∈ M.failSet w α φ Δ ↔ ∃ i : ℕ,
      θ = .pastDiaIter i (.and (translateAct α Δ) (.and (.neg φ) (.pastDia (.expWould α Δ φ)))) ∧
        M.Satisfies w θ := by rw [failSet_def, Set.mem_ofPred_eq]

/-- Past step distances witnessing achievement of $\phi$ by $\Delta$ at $w$. -/
def QuasiModel.achievIndices (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) : Set ℕ :=
  {i | M.Satisfies w (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ))))}
theorem QuasiModel.achievIndices_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) : M.achievIndices w α φ Δ =
      {i | M.Satisfies w (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ))))} :=
  QuasiModel.achievIndices.eq_1 M w α φ Δ
@[simp] theorem QuasiModel.mem_achievIndices_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) (i : ℕ) :
    i ∈ M.achievIndices w α φ Δ ↔
      M.Satisfies w (.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ)))) :=
  by rw [achievIndices_def, Set.mem_ofPred_eq]

/-- Past step distances witnessing failure of $\Delta$ for $\phi$ at $w$. -/
def QuasiModel.failIndices (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) : Set ℕ :=
  {i | M.Satisfies w
    (.pastDiaIter i (.and (translateAct α Δ) (.and (.neg φ) (.pastDia (.expWould α Δ φ)))))}
theorem QuasiModel.failIndices_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    M.failIndices w α φ Δ = {i | M.Satisfies w (.pastDiaIter i
      (.and (translateAct α Δ) (.and (.neg φ) (.pastDia (.expWould α Δ φ)))))} :=
  QuasiModel.failIndices.eq_1 M w α φ Δ
@[simp] theorem QuasiModel.mem_failIndices_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (i : ℕ) :
    i ∈ M.failIndices w α φ Δ ↔ M.Satisfies w (.pastDiaIter i
      (.and (translateAct α Δ) (.and (.neg φ) (.pastDia (.expWould α Δ φ))))) :=
  by rw [failIndices_def, Set.mem_ofPred_eq]

private def stripPastDia : Formula Act Agent → ℕ × Formula Act Agent
  | .neg (.pastBox (.neg ψ)) => let p := stripPastDia ψ; (p.1 + 1, p.2)
  | φ => (0, φ)
private theorem stripPastDia_pastDiaIter (i : ℕ) (ψ : Formula Act Agent) :
    stripPastDia (.pastDiaIter i ψ) = ((stripPastDia ψ).1 + i, (stripPastDia ψ).2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Formula.pastDiaIter_succ, Formula.pastDia_def]; simp only [stripPastDia, ih]
    exact Prod.ext (by omega) rfl

theorem Formula.pastDiaIter_injective (ψ : Formula Act Agent) :
    Function.Injective (fun i ↦ Formula.pastDiaIter i ψ) := fun _ _ hij ↦ by
  have h := congrArg (Prod.fst ∘ stripPastDia) hij
  simp only [Function.comp_apply, stripPastDia_pastDiaIter] at h; omega

theorem QuasiModel.achievSet_eq_image_achievIndices (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) : M.achievSet w α φ Δ =
      (fun i ↦ Formula.pastDiaIter i (.and (translateAct α Δ) (.pastDia (.would α Δ φ)))) ''
        M.achievIndices w α φ Δ := by
  ext θ; simp only [mem_achievSet_iff, Set.mem_image, mem_achievIndices_iff]
  exact ⟨fun ⟨i, hθ, hi⟩ ↦ ⟨i, hθ ▸ hi, hθ.symm⟩, fun ⟨i, hi, hθ⟩ ↦ ⟨i, hθ.symm, hθ ▸ hi⟩⟩
theorem QuasiModel.failSet_eq_image_failIndices (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) : M.failSet w α φ Δ =
      (fun i ↦ Formula.pastDiaIter i
        (.and (translateAct α Δ) (.and (.neg φ) (.pastDia (.expWould α Δ φ))))) ''
          M.failIndices w α φ Δ := by
  ext θ; simp only [mem_failSet_iff, Set.mem_image, mem_failIndices_iff]
  exact ⟨fun ⟨i, hθ, hi⟩ ↦ ⟨i, hθ ▸ hi, hθ.symm⟩, fun ⟨i, hi, hθ⟩ ↦ ⟨i, hθ.symm, hθ ▸ hi⟩⟩

theorem QuasiModel.ncard_achievSet (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    (M.achievSet w α φ Δ).ncard = (M.achievIndices w α φ Δ).ncard := by
  rw [M.achievSet_eq_image_achievIndices,
    Set.ncard_image_of_injective _ (Formula.pastDiaIter_injective _)]
theorem QuasiModel.ncard_failSet (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    (M.failSet w α φ Δ).ncard = (M.failIndices w α φ Δ).ncard := by
  rw [M.failSet_eq_image_failIndices,
    Set.ncard_image_of_injective _ (Formula.pastDiaIter_injective _)]

theorem QuasiModel.IsTLAEModel.le_pastDepth_of_mem_achievIndices {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ : ActionType Act}
    {i : ℕ} (hi : i ∈ M.achievIndices w α φ Δ) : i ≤ hM.pastDepth w := by
  by_contra hlt
  exact hM.not_satisfies_pastDiaIter_of_pastDepth_lt (by omega) _
    ((M.mem_achievIndices_iff w α φ Δ i).mp hi)
theorem QuasiModel.IsTLAEModel.le_pastDepth_of_mem_failIndices {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ : ActionType Act}
    {i : ℕ} (hi : i ∈ M.failIndices w α φ Δ) : i ≤ hM.pastDepth w := by
  by_contra hlt
  exact hM.not_satisfies_pastDiaIter_of_pastDepth_lt (by omega) _
    ((M.mem_failIndices_iff w α φ Δ i).mp hi)

theorem QuasiModel.IsTLAEModel.achievIndices_finite {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    (M.achievIndices w α φ Δ).Finite :=
  (Finset.finite_toSet (Finset.range (hM.pastDepth w + 1))).subset fun _ hi ↦ Finset.mem_coe.mpr
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM.le_pastDepth_of_mem_achievIndices hi)))
theorem QuasiModel.IsTLAEModel.failIndices_finite {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    (M.failIndices w α φ Δ).Finite :=
  (Finset.finite_toSet (Finset.range (hM.pastDepth w + 1))).subset fun _ hi ↦ Finset.mem_coe.mpr
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM.le_pastDepth_of_mem_failIndices hi)))
theorem QuasiModel.IsTLAEModel.achievSet_finite {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    (M.achievSet w α φ Δ).Finite := by
  rw [M.achievSet_eq_image_achievIndices]; exact (hM.achievIndices_finite w α φ Δ).image _
theorem QuasiModel.IsTLAEModel.failSet_finite {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    (M.failSet w α φ Δ).Finite := by
  rw [M.failSet_eq_image_failIndices]; exact (hM.failIndices_finite w α φ Δ).image _

theorem QuasiModel.disjoint_achievSet_failSet (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    Disjoint (M.achievSet w α φ Δ) (M.failSet w α φ Δ) := by
  rw [Set.disjoint_left]; intro θ hach hfail
  rcases (M.mem_achievSet_iff w α φ Δ θ).mp hach with ⟨i, hθ, _⟩
  rcases (M.mem_failSet_iff w α φ Δ θ).mp hfail with ⟨j, hj, _⟩
  have h := congrArg (Prod.snd ∘ stripPastDia) (hθ.symm.trans hj)
  simp only [Function.comp_apply, stripPastDia_pastDiaIter] at h
  rw [Formula.and_def (translateAct α Δ), Formula.and_def (translateAct α Δ)] at h
  simp only [stripPastDia] at h
  injection h with h1; injection h1 with _ h2; injection h2 with h3
  rw [Formula.pastDia_def, Formula.and_def] at h3; injection h3 with h4; nomatch h4

theorem QuasiModel.IsTLAEModel.disjoint_achievIndices_failIndices
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    Disjoint (M.achievIndices w α φ Δ) (M.failIndices w α φ Δ) := by
  have hF : M.toQuasiFrame.IsTLAEFrame := M.isTLAEModel_iff.mp hM
  rw [Set.disjoint_left]; intro i hach hfail
  rcases (M.satisfies_pastDiaIter_iff w i _).mp ((M.mem_achievIndices_iff w α φ Δ i).mp hach) with
    ⟨v₁, hv₁, hv₁sat⟩
  rcases (M.satisfies_pastDiaIter_iff w i _).mp ((M.mem_failIndices_iff w α φ Δ i).mp hfail) with
    ⟨v₂, hv₂, hv₂sat⟩
  cases hF.relPastIter_unique hv₁ hv₂
  simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
    QuasiModel.satisfies_pastDia, QuasiModel.satisfies_would_iff] at hv₁sat
  simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_neg] at hv₂sat
  rcases hv₁sat with ⟨hvΔ, u, huv, huwould⟩
  exact hv₂sat.2.1 (huwould v₁ ((hF.pA10_11 u v₁).mpr huv) hvΔ)

theorem QuasiModel.IsTLAEModel.ncard_achievSet_pos {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ : ActionType Act}
    (hΔ : Δ ∈ M.availInstr w α φ) : 0 < (M.achievSet w α φ Δ).ncard := by
  rw [Set.ncard_pos (hM.achievSet_finite w α φ Δ)]
  rcases (M.mem_availInstr_iff w α φ Δ).mp hΔ with ⟨⟨i, hi⟩, _⟩
  exact ⟨_, (M.mem_achievSet_iff w α φ Δ _).mpr ⟨i, rfl, hi⟩⟩
theorem QuasiModel.IsTLAEModel.ncard_achievSet_union_failSet {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    (M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard =
      (M.achievSet w α φ Δ).ncard + (M.failSet w α φ Δ).ncard :=
  Set.ncard_union_eq (M.disjoint_achievSet_failSet w α φ Δ)
    (hM.achievSet_finite w α φ Δ) (hM.failSet_finite w α φ Δ)
theorem QuasiModel.IsTLAEModel.ncard_achievSet_union_failSet_pos {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ : ActionType Act}
    (hΔ : Δ ∈ M.availInstr w α φ) : 0 < (M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard := by
  have hpos := hM.ncard_achievSet_pos hΔ; rw [hM.ncard_achievSet_union_failSet]; omega

/-- Success ratio $\mathit{Succ}^{w}_{\alpha}(\phi, \Delta)$. -/
noncomputable def QuasiModel.successRatio (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) : ℝ :=
  ((M.achievSet w α φ Δ).ncard : ℝ) / ((M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard : ℝ)
theorem QuasiModel.successRatio_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) :
    M.successRatio w α φ Δ = ((M.achievSet w α φ Δ).ncard : ℝ) /
      ((M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard : ℝ) :=
  QuasiModel.successRatio.eq_1 M w α φ Δ
theorem QuasiModel.IsTLAEModel.successRatio_eq_indices {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    M.successRatio w α φ Δ = ((M.achievIndices w α φ Δ).ncard : ℝ) /
      (((M.achievIndices w α φ Δ).ncard + (M.failIndices w α φ Δ).ncard : ℕ) : ℝ) := by
  rw [M.successRatio_def, hM.ncard_achievSet_union_failSet, M.ncard_achievSet, M.ncard_failSet]
theorem QuasiModel.IsTLAEModel.successRatio_pos {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ : ActionType Act}
    (hΔ : Δ ∈ M.availInstr w α φ) : 0 < M.successRatio w α φ Δ := by
  rw [M.successRatio_def]
  exact div_pos (Nat.cast_pos.mpr (hM.ncard_achievSet_pos hΔ))
    (Nat.cast_pos.mpr (hM.ncard_achievSet_union_failSet_pos hΔ))
theorem QuasiModel.IsTLAEModel.successRatio_le_one {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    M.successRatio w α φ Δ ≤ 1 := by
  rw [M.successRatio_def, hM.ncard_achievSet_union_failSet]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right _ _) (Nat.cast_nonneg _)
theorem QuasiModel.IsTLAEModel.successRatio_eq_one_iff {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ : ActionType Act}
    (hΔ : Δ ∈ M.availInstr w α φ) : M.successRatio w α φ Δ = 1 ↔ M.failSet w α φ Δ = ∅ := by
  have ha : 0 < (M.achievSet w α φ Δ).ncard := hM.ncard_achievSet_pos hΔ
  have hden : (((M.achievSet w α φ Δ).ncard + (M.failSet w α φ Δ).ncard : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : (M.achievSet w α φ Δ).ncard + (M.failSet w α φ Δ).ncard ≠ 0)
  rw [M.successRatio_def, hM.ncard_achievSet_union_failSet, div_eq_iff hden, one_mul,
    Nat.cast_add, ← Set.ncard_eq_zero (hM.failSet_finite w α φ Δ)]
  exact ⟨fun h ↦ by exact_mod_cast (by linarith : ((M.failSet w α φ Δ).ncard : ℝ) = 0),
    fun h ↦ by simp [h]⟩

end FinitePastAndSuccessRatio

/-! ## Provable Equivalence of Action Types and $\mathsf{EqAct}$ -/

section ActionEquivalence

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Provable equivalence $\vdash_{\mathsf{TLAE}} t(\Delta^{\alpha}) \leftrightarrow
t(\Gamma^{\alpha})$ of action types for agent $\alpha$. -/
def ActEquiv (Agent : Type v) (α : Agent) (Δ Γ : ActionType Act) : Prop :=
  Provable (Agent := Agent) (.iff (translateAct α Δ) (translateAct α Γ))
theorem actEquiv_def (Agent : Type v) (α : Agent) (Δ Γ : ActionType Act) :
    ActEquiv Agent α Δ Γ = Provable (Agent := Agent) (.iff (translateAct α Δ) (translateAct α Γ)) :=
  ActEquiv.eq_1 Agent α Δ Γ
@[simp] theorem actEquiv_iff (Agent : Type v) (α : Agent) (Δ Γ : ActionType Act) :
    ActEquiv Agent α Δ Γ ↔ Provable (Agent := Agent) (.iff (translateAct α Δ) (translateAct α Γ)) :=
  by rw [actEquiv_def]
theorem actEquiv_refl (Agent : Type v) (α : Agent) (Δ : ActionType Act) :
    ActEquiv Agent α Δ Δ := by
  rw [actEquiv_iff]; refine provable_of_taut fun b hb_neg hb_imp ↦ ?_
  simp only [Formula.iff_def, Formula.and_def, hb_imp, hb_neg]; cases b (translateAct α Δ) <;> rfl
theorem actEquiv_symm {α : Agent} {Δ Γ : ActionType Act} (h : ActEquiv Agent α Δ Γ) :
    ActEquiv Agent α Γ Δ := by
  rw [actEquiv_iff] at h ⊢; refine .mp h (provable_of_taut fun b hb_neg hb_imp ↦ ?_)
  simp only [Formula.iff_def, Formula.and_def, hb_imp, hb_neg]
  cases b (translateAct α Δ) <;> cases b (translateAct α Γ) <;> rfl
theorem actEquiv_trans {α : Agent} {Δ Γ Θ : ActionType Act}
    (h₁ : ActEquiv Agent α Δ Γ) (h₂ : ActEquiv Agent α Γ Θ) : ActEquiv Agent α Δ Θ := by
  rw [actEquiv_iff] at h₁ h₂ ⊢
  refine .mp h₂ (.mp h₁ (provable_of_taut fun b hb_neg hb_imp ↦ ?_))
  simp only [Formula.iff_def, Formula.and_def, hb_imp, hb_neg]
  cases b (translateAct α Δ) <;> cases b (translateAct α Γ) <;> cases b (translateAct α Θ) <;> rfl

/-- Setoid on `ActionType Act` induced by provable equivalence for agent $\alpha$. -/
def actEquivSetoid (Agent : Type v) (α : Agent) : Setoid (ActionType Act) where
  r := ActEquiv Agent α
  iseqv := ⟨actEquiv_refl Agent α, actEquiv_symm, actEquiv_trans⟩

/-- Equivalence classes $[\![ \Delta^{\alpha} ]\!]$ of action types for agent $\alpha$. -/
def EqActFor (Act : Type u) (Agent : Type v) (α : Agent) : Type u :=
  Quotient (actEquivSetoid (Act := Act) Agent α)
theorem eqActFor_def (Act : Type u) (Agent : Type v) (α : Agent) :
    EqActFor Act Agent α = Quotient (actEquivSetoid (Act := Act) Agent α) :=
  EqActFor.eq_1 Act Agent α

/-- Quotient map sending an action type $\Delta$ to $[\![ \Delta^{\alpha} ]\!]$. -/
def EqActFor.mk (α : Agent) (Δ : ActionType Act) : EqActFor Act Agent α :=
  Quotient.mk (actEquivSetoid Agent α) Δ
theorem EqActFor.mk_surjective (α : Agent) :
    Function.Surjective (EqActFor.mk (Act := Act) α) := Quotient.mk_surjective
@[simp] theorem EqActFor.mk_eq_mk_iff (α : Agent) (Δ Γ : ActionType Act) :
    EqActFor.mk α Δ = EqActFor.mk α Γ ↔ ActEquiv Agent α Δ Γ := Quotient.eq

/-- Type $\mathsf{EqAct}$ of all agent-indexed action equivalence classes. -/
def EqAct (Act : Type u) (Agent : Type v) : Type (max u v) := Σ α : Agent, EqActFor Act Agent α
theorem eqAct_def (Act : Type u) (Agent : Type v) :
    EqAct Act Agent = (Σ α : Agent, EqActFor Act Agent α) := EqAct.eq_1 Act Agent

/-- Boolean truth-table evaluation of an `ActionType` under $v : \mathrm{Act} \to \mathrm{Bool}$. -/
def ActionType.evalBool (v : Act → Bool) : ActionType Act → Bool
  | .atom δ => v δ
  | .union Δ Γ => Δ.evalBool v || Γ.evalBool v
  | .compl Δ => !Δ.evalBool v
@[simp] theorem ActionType.evalBool_atom (v : Act → Bool) (δ : Act) :
    (ActionType.atom δ).evalBool v = v δ := by simp [ActionType.evalBool]
@[simp] theorem ActionType.evalBool_union (v : Act → Bool) (Δ Γ : ActionType Act) :
    (Δ.union Γ).evalBool v = (Δ.evalBool v || Γ.evalBool v) := by simp [ActionType.evalBool]
@[simp] theorem ActionType.evalBool_compl (v : Act → Bool) (Δ : ActionType Act) :
    Δ.compl.evalBool v = !Δ.evalBool v := by simp [ActionType.evalBool]
@[simp] theorem ActionType.evalBool_inter (v : Act → Bool) (Δ Γ : ActionType Act) :
    (Δ.inter Γ).evalBool v = (Δ.evalBool v && Γ.evalBool v) := by
  rw [ActionType.inter_def]; simp only [evalBool_compl, evalBool_union]
  cases Δ.evalBool v <;> cases Γ.evalBool v <;> rfl

private theorem boolAssign_translateAct (α : Agent) (b : Formula Act Agent → Bool)
    (hb_neg : ∀ ψ, b (.neg ψ) = !b ψ) (hb_imp : ∀ ψ χ, b (.imp ψ χ) = (!b ψ || b χ))
    (Θ : ActionType Act) :
    b (translateAct α Θ) = Θ.evalBool (fun δ ↦ b (.actWitness α δ)) := by
  induction Θ with
  | atom δ => simp
  | compl Θ ih => simp [hb_neg, ih]
  | union Θ₁ Θ₂ ih₁ ih₂ =>
    simp only [translateAct_union, Formula.or_def, hb_imp, hb_neg, ih₁, ih₂,
      ActionType.evalBool_union]
    cases Θ₁.evalBool (fun δ ↦ b (.actWitness α δ)) <;> rfl

theorem actEquiv_of_evalBool_eq (Agent : Type v) (α : Agent) {Δ Γ : ActionType Act}
    (h : ∀ v : Act → Bool, Δ.evalBool v = Γ.evalBool v) : ActEquiv Agent α Δ Γ := by
  rw [actEquiv_iff]; refine provable_of_taut fun b hb_neg hb_imp ↦ ?_
  have heq : b (translateAct α Δ) = b (translateAct α Γ) := by
    rw [boolAssign_translateAct α b hb_neg hb_imp Δ,
      boolAssign_translateAct α b hb_neg hb_imp Γ, h]
  simp only [Formula.iff_def, Formula.and_def, hb_imp, hb_neg, heq]
  cases b (translateAct α Γ) <;> rfl

private noncomputable def evalEqActOut (α : Agent) (c : EqActFor Act Agent α)
    (v : Act → Bool) : Bool := (Quotient.out c).evalBool v
private theorem evalEqActOut_injective (α : Agent) :
    Function.Injective (evalEqActOut (Act := Act) α) := fun c₁ c₂ h ↦ by
  rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
  exact Quotient.sound (actEquiv_of_evalBool_eq Agent α (congrFun h))

/-- When `Act` is finite, there are only finitely many provable equivalence classes of action
types for a given agent $\alpha$. -/
instance instFiniteEqActFor [Finite Act] (α : Agent) : Finite (EqActFor Act Agent α) := by
  cases nonempty_fintype Act
  exact Finite.of_injective (evalEqActOut α) (evalEqActOut_injective α)

/-- When both `Act` and `Agent` are finite, the set $\mathsf{EqAct}$ of agent-indexed action
equivalence classes is finite. -/
instance instFiniteEqAct [Finite Act] [Finite Agent] : Finite (EqAct Act Agent) := by
  cases nonempty_fintype Act; rw [eqAct_def]
  refine Finite.of_injective
    (fun p : (α : Agent) × EqActFor Act Agent α ↦ (p.1, evalEqActOut p.1 p.2)) ?_
  rintro ⟨α₁, c₁⟩ ⟨α₂, c₂⟩ h
  injection h with hα hc; dsimp only at hα; subst hα; dsimp only at hc
  rw [evalEqActOut_injective α₁ hc]

/-! ### Invariance Under Provably Equivalent Action Types -/

theorem QuasiModel.IsTLAEModel.actTypeSet_eq_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {α : Agent} {Δ Γ : ActionType Act} (h : ActEquiv Agent α Δ Γ) :
    M.actTypeSet α Δ = M.actTypeSet α Γ := by
  ext u
  simpa only [QuasiModel.satisfies_iff, QuasiModel.satisfies_translateAct_iff] using
    ((actEquiv_iff Agent α Δ Γ).mp h).satisfies hM u
theorem QuasiModel.IsTLAEModel.satisfies_would_congr_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (u : W) {α : Agent} {Δ Γ : ActionType Act}
    (h : ActEquiv Agent α Δ Γ) (φ : Formula Act Agent) :
    M.Satisfies u (.would α Δ φ) ↔ M.Satisfies u (.would α Γ φ) := by
  simp only [M.satisfies_would_iff, hM.actTypeSet_eq_of_actEquiv h]
theorem QuasiModel.IsTLAEModel.satisfies_expWould_congr_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (u : W) {α : Agent} {Δ Γ : ActionType Act}
    (h : ActEquiv Agent α Δ Γ) (φ : Formula Act Agent) :
    M.Satisfies u (.expWould α Δ φ) ↔ M.Satisfies u (.expWould α Γ φ) := by
  simp only [M.satisfies_expWould_iff, hM.actTypeSet_eq_of_actEquiv h]
theorem QuasiModel.IsTLAEModel.achievIndices_eq_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) {α : Agent} (φ : Formula Act Agent) {Δ Γ : ActionType Act}
    (h : ActEquiv Agent α Δ Γ) : M.achievIndices w α φ Δ = M.achievIndices w α φ Γ := by
  ext i
  simp only [M.mem_achievIndices_iff, M.satisfies_pastDiaIter_iff, QuasiModel.satisfies_and,
    QuasiModel.satisfies_translateAct_iff, QuasiModel.satisfies_pastDia,
    hM.actTypeSet_eq_of_actEquiv h]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun u ↦ and_congr_right fun _ ↦ hM.satisfies_would_congr_of_actEquiv u h φ
theorem QuasiModel.IsTLAEModel.failIndices_eq_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) {α : Agent} (φ : Formula Act Agent) {Δ Γ : ActionType Act}
    (h : ActEquiv Agent α Δ Γ) : M.failIndices w α φ Δ = M.failIndices w α φ Γ := by
  ext i
  simp only [M.mem_failIndices_iff, M.satisfies_pastDiaIter_iff, QuasiModel.satisfies_and,
    QuasiModel.satisfies_translateAct_iff, QuasiModel.satisfies_neg,
    QuasiModel.satisfies_pastDia, hM.actTypeSet_eq_of_actEquiv h]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
      hM.satisfies_expWould_congr_of_actEquiv u h φ
theorem QuasiModel.IsTLAEModel.mem_availInstr_iff_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) {α : Agent} (φ : Formula Act Agent) {Δ Γ : ActionType Act}
    (h : ActEquiv Agent α Δ Γ) : Δ ∈ M.availInstr w α φ ↔ Γ ∈ M.availInstr w α φ := by
  have hcand : M.SatisfiesCandInstrAllPast w α Δ φ ↔ M.SatisfiesCandInstrAllPast w α Γ φ := by
    simp only [M.satisfiesCandInstrAllPast_iff, ← M.mem_achievIndices_iff,
      hM.achievIndices_eq_of_actEquiv w φ h]
  rw [M.mem_availInstr_iff, M.mem_availInstr_iff, M.satisfiesInstrAllPast_iff,
    M.satisfiesInstrAllPast_iff, hcand, hM.satisfies_expWould_congr_of_actEquiv w h φ]
theorem QuasiModel.IsTLAEModel.successRatio_eq_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) {α : Agent} (φ : Formula Act Agent) {Δ Γ : ActionType Act}
    (h : ActEquiv Agent α Δ Γ) : M.successRatio w α φ Δ = M.successRatio w α φ Γ := by
  rw [hM.successRatio_eq_indices, hM.successRatio_eq_indices,
    hM.achievIndices_eq_of_actEquiv w φ h, hM.failIndices_eq_of_actEquiv w φ h]
theorem QuasiModel.IsTLAEModel.image_successRatio_finite [Finite Act]
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) (w : W) (α : Agent)
    (φ : Formula Act Agent) (S : Set (ActionType Act)) : (M.successRatio w α φ '' S).Finite := by
  let f : EqActFor Act Agent α → ℝ :=
    Quotient.lift (M.successRatio w α φ) fun _ _ h ↦ hM.successRatio_eq_of_actEquiv w φ h
  have himg : M.successRatio w α φ '' S = f '' (EqActFor.mk α '' S) := by
    ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨Δ, hΔ, hr⟩ ↦ ⟨EqActFor.mk α Δ, ⟨Δ, hΔ, rfl⟩, hr⟩,
      fun ⟨_, ⟨Δ, hΔ, rfl⟩, hr⟩ ↦ ⟨Δ, hΔ, hr⟩⟩
  rw [himg]; exact (Set.toFinite (EqActFor.mk α '' S)).image f

end ActionEquivalence

end Papers.arxiv_2209_02287
