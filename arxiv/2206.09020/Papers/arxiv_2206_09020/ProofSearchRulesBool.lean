module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Syntax
public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.ProofSearchCore
public import Papers.arxiv_2206_09020.ProofSearchRulesBase

/-!
# Proof-Search Rule Steps (Phases 0–5: Propositional Rules) for `G3ALC*`

Deterministic fair proof-search phase steps `stepPhase0` through `stepPhase5` implementing the
propositional rules (`negl`, `negr`, `disl`, `disr`, `conl`, `conr`), together with `ValidStep`
soundness/invariant proofs and one-step saturation postconditions.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling in the
  deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section PropositionalPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]

private def extr0 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .neg P⟩ => some fun _ => [seqCF ⟨a, P⟩] | _ => none
private def extr1 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .neg P⟩ => some fun _ => [seqIF ⟨a, P⟩] | _ => none
private def extr2 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .dis P Q⟩ => some fun _ => [seqIF ⟨a, P⟩, seqIF ⟨a, Q⟩] | _ => none
private def extr3 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .dis P Q⟩ => some fun _ => [⟨[], [], [⟨a, P⟩, ⟨a, Q⟩], []⟩] | _ => none
private def extr4 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .con P Q⟩ => some fun _ => [⟨[], [⟨a, P⟩, ⟨a, Q⟩], [], []⟩] | _ => none
private def extr5 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .con P Q⟩ => some fun _ => [seqCF ⟨a, P⟩, seqCF ⟨a, Q⟩] | _ => none

private lemma validStep_step0Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 0 (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr0 X) := by
  refine validStep_delIFStep cfg 0 (fun _ => true) extr0
    (fun _ X _ hx => by rcases X with ⟨_, C⟩; cases C <;> cases hx; rfl)
    (fun b X _ _ _ hx hmem hd => ?_) (fun b X _ _ hb _ hx hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | neg P =>
      cases hx; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delIFSeq_eq, seqCF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_antIF_erase hmem (Deriv.negl d)⟩
    | _ => cases hx
  · rcases X with ⟨a, C⟩; cases C with
    | neg P =>
      cases hx; rw [List.mem_singleton.mp hd']
      exact allowedIn_seqCF (by simpa using ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .neg P⟩ hmem)
    | _ => cases hx

/-- Phase 0 (`negl`): decompose negated antecedent internal formulae `a : ¬ P`. -/
def stepPhase0 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr0) [n]

lemma validStep_stepPhase0 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 0 (stepPhase0 cfg) := by
  unfold stepPhase0; exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step0Item cfg X

lemma stepPhase0_negl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase0 cfg n) {a : Ind} {P : Concept CName RName Ind}
    (hx : ⟨a, .neg P⟩ ∈ n.seq.antIF) : ⟨a, P⟩ ∈ c.seq.conIF := by
  unfold stepPhase0 at hc
  refine foldBranch_del_pres_ensures (·.seq.antIF) (validStep_step0Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delIFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr0)
    (fun b => ⟨a, P⟩ ∈ b.seq.conIF) (fun _ _ hsp hm => pres_conIF hsp (by decide) hm)
    hx (fun b hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr0) rfl rfl hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delIFSeq_eq]

private lemma validStep_step1Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 1 (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr1 X) := by
  refine validStep_delCFStep cfg 1 (fun _ => true) extr1
    (fun _ X _ hx => by rcases X with ⟨_, C⟩; cases C <;> cases hx; rfl)
    (fun b X _ _ _ hx hmem hd => ?_) (fun b X _ _ hb _ hx hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | neg P =>
      cases hx; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCFSeq_eq, seqIF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_conIF_erase hmem (Deriv.negr d)⟩
    | _ => cases hx
  · rcases X with ⟨a, C⟩; cases C with
    | neg P =>
      cases hx; rw [List.mem_singleton.mp hd']
      exact allowedIn_seqIF (by simpa using ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .neg P⟩ hmem)
    | _ => cases hx

/-- Phase 1 (`negr`): decompose negated consequent internal formulae `a : ¬ P`. -/
def stepPhase1 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr1) [n]

lemma validStep_stepPhase1 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 1 (stepPhase1 cfg) := by
  unfold stepPhase1; exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step1Item cfg X

lemma stepPhase1_negr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase1 cfg n) {a : Ind} {P : Concept CName RName Ind}
    (hx : ⟨a, .neg P⟩ ∈ n.seq.conIF) : ⟨a, P⟩ ∈ c.seq.antIF := by
  unfold stepPhase1 at hc
  refine foldBranch_del_pres_ensures (·.seq.conIF) (validStep_step1Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr1)
    (fun b => ⟨a, P⟩ ∈ b.seq.antIF) (fun _ _ hsp hm => pres_antIF hsp (by decide) hm)
    hx (fun b hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr1) rfl rfl hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delCFSeq_eq]

private lemma validStep_step2Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 2 (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr2 X) := by
  refine validStep_delIFStep cfg 2 (fun _ => true) extr2
    (fun _ X _ hx => by rcases X with ⟨_, C⟩; cases C <;> cases hx; rfl)
    (fun b X _ _ _ hx hmem hd => ?_) (fun b X _ _ hb _ hx hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | dis P Q =>
      cases hx
      rcases getDeriv (hd _ (.head _)) with ⟨d₁⟩
      rcases getDeriv (hd _ (.tail _ (.head _))) with ⟨d₂⟩
      simp only [delIFSeq_eq, seqIF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d₁ d₂
      rw [derivable_def]; exact ⟨deriv_antIF_erase hmem (Deriv.disl d₁ d₂)⟩
    | _ => cases hx
  · rcases X with ⟨a, C⟩; cases C with
    | dis P Q =>
      cases hx
      have hPQ : P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .dis P Q⟩ hmem
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact allowedIn_seqIF (by simpa using hPQ.1)
      · rw [List.mem_singleton.mp hd']; exact allowedIn_seqIF (by simpa using hPQ.2)
    | _ => cases hx

/-- Phase 2 (`disl`): branch on disjunctive antecedent internal formulae `a : P ⊔ Q`. -/
def stepPhase2 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr2) [n]

lemma validStep_stepPhase2 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 2 (stepPhase2 cfg) := by
  unfold stepPhase2; exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step2Item cfg X

lemma stepPhase2_disl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase2 cfg n) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : ⟨a, .dis P Q⟩ ∈ n.seq.antIF) : ⟨a, P⟩ ∈ c.seq.antIF ∨ ⟨a, Q⟩ ∈ c.seq.antIF := by
  unfold stepPhase2 at hc
  refine foldBranch_del_mem_or (·.seq.antIF) (validStep_step2Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delIFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr2)
    hx (fun xs b hmem hinv c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr2) rfl rfl hmem hc'
  rcases List.mem_cons.mp hd with rfl | hd
  · refine .inl ?_; simp only [mkNode_seq, delIFSeq_eq, seqIF_eq]
    exact count_lt_mem_append_erase (.head _) (by simp; omega) hinv
  · rw [List.mem_singleton.mp hd]; refine .inr ?_; simp only [mkNode_seq, delIFSeq_eq, seqIF_eq]
    exact count_lt_mem_append_erase (.head _) (by simp; omega) hinv

private lemma validStep_step3Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 3 (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr3 X) := by
  refine validStep_delCFStep cfg 3 (fun _ => true) extr3
    (fun _ X _ hx => by rcases X with ⟨_, C⟩; cases C <;> cases hx; rfl)
    (fun b X _ _ _ hx hmem hd => ?_) (fun b X _ _ hb _ hx hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | dis P Q =>
      cases hx; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCFSeq_eq, List.nil_append, List.cons_append, ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_conIF_erase hmem (Deriv.disr d)⟩
    | _ => cases hx
  · rcases X with ⟨a, C⟩; cases C with
    | dis P Q =>
      cases hx; rw [List.mem_singleton.mp hd']
      have hPQ : P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .dis P Q⟩ hmem
      exact allowedIn_single (by simp) (by simp) (by simp [hPQ.1, hPQ.2]) (by simp)
    | _ => cases hx

/-- Phase 3 (`disr`): decompose disjunctive consequent internal formulae `a : P ⊔ Q`. -/
def stepPhase3 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr3) [n]

lemma validStep_stepPhase3 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 3 (stepPhase3 cfg) := by
  unfold stepPhase3; exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step3Item cfg X

lemma stepPhase3_disr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase3 cfg n) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : ⟨a, .dis P Q⟩ ∈ n.seq.conIF) : ⟨a, P⟩ ∈ c.seq.conIF ∧ ⟨a, Q⟩ ∈ c.seq.conIF := by
  unfold stepPhase3 at hc
  refine foldBranch_del_mem_and (·.seq.conIF) (validStep_step3Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr3)
    hx (fun xs b hmem hinv c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr3) rfl rfl hmem hc'
  rw [List.mem_singleton.mp hd]; simp only [mkNode_seq, delCFSeq_eq]
  exact ⟨count_lt_mem_append_erase (.head _) (by simp; omega) hinv,
    count_lt_mem_append_erase (.tail _ (.head _)) (by simp; omega) hinv⟩

private lemma validStep_step4Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 4 (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr4 X) := by
  refine validStep_delIFStep cfg 4 (fun _ => true) extr4
    (fun _ X _ hx => by rcases X with ⟨_, C⟩; cases C <;> cases hx; rfl)
    (fun b X _ _ _ hx hmem hd => ?_) (fun b X _ _ hb _ hx hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | con P Q =>
      cases hx; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delIFSeq_eq, List.nil_append, List.cons_append, ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_antIF_erase hmem (Deriv.conl d)⟩
    | _ => cases hx
  · rcases X with ⟨a, C⟩; cases C with
    | con P Q =>
      cases hx; rw [List.mem_singleton.mp hd']
      have hPQ : P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .con P Q⟩ hmem
      exact allowedIn_single (by simp) (by simp [hPQ.1, hPQ.2]) (by simp) (by simp)
    | _ => cases hx

/-- Phase 4 (`conl`): decompose conjunctive antecedent internal formulae `a : P ⊓ Q`. -/
def stepPhase4 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr4) [n]

lemma validStep_stepPhase4 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 4 (stepPhase4 cfg) := by
  unfold stepPhase4; exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step4Item cfg X

lemma stepPhase4_conl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase4 cfg n) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : ⟨a, .con P Q⟩ ∈ n.seq.antIF) : ⟨a, P⟩ ∈ c.seq.antIF ∧ ⟨a, Q⟩ ∈ c.seq.antIF := by
  unfold stepPhase4 at hc
  refine foldBranch_del_mem_and (·.seq.antIF) (validStep_step4Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delIFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr4)
    hx (fun xs b hmem hinv c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr4) rfl rfl hmem hc'
  rw [List.mem_singleton.mp hd]; simp only [mkNode_seq, delIFSeq_eq]
  exact ⟨count_lt_mem_append_erase (.head _) (by simp; omega) hinv,
    count_lt_mem_append_erase (.tail _ (.head _)) (by simp; omega) hinv⟩

private lemma validStep_step5Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 5 (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr5 X) := by
  refine validStep_delCFStep cfg 5 (fun _ => true) extr5
    (fun _ X _ hx => by rcases X with ⟨_, C⟩; cases C <;> cases hx; rfl)
    (fun b X _ _ _ hx hmem hd => ?_) (fun b X _ _ hb _ hx hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | con P Q =>
      cases hx
      rcases getDeriv (hd _ (.head _)) with ⟨d₁⟩
      rcases getDeriv (hd _ (.tail _ (.head _))) with ⟨d₂⟩
      simp only [delCFSeq_eq, seqCF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d₁ d₂
      rw [derivable_def]; exact ⟨deriv_conIF_erase hmem (Deriv.conr d₁ d₂)⟩
    | _ => cases hx
  · rcases X with ⟨a, C⟩; cases C with
    | con P Q =>
      cases hx
      have hPQ : P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .con P Q⟩ hmem
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact allowedIn_seqCF (by simpa using hPQ.1)
      · rw [List.mem_singleton.mp hd']; exact allowedIn_seqCF (by simpa using hPQ.2)
    | _ => cases hx

/-- Phase 5 (`conr`): branch on conjunctive consequent internal formulae `a : P ⊓ Q`. -/
def stepPhase5 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr5) [n]

lemma validStep_stepPhase5 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 5 (stepPhase5 cfg) := by
  unfold stepPhase5; exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step5Item cfg X

lemma stepPhase5_conr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase5 cfg n) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : ⟨a, .con P Q⟩ ∈ n.seq.conIF) : ⟨a, P⟩ ∈ c.seq.conIF ∨ ⟨a, Q⟩ ∈ c.seq.conIF := by
  unfold stepPhase5 at hc
  refine foldBranch_del_mem_or (·.seq.conIF) (validStep_step5Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr5)
    hx (fun xs b hmem hinv c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr5) rfl rfl hmem hc'
  rcases List.mem_cons.mp hd with rfl | hd
  · refine .inl ?_; simp only [mkNode_seq, delCFSeq_eq, seqCF_eq]
    exact count_lt_mem_append_erase (.head _) (by simp; omega) hinv
  · rw [List.mem_singleton.mp hd]; refine .inr ?_; simp only [mkNode_seq, delCFSeq_eq, seqCF_eq]
    exact count_lt_mem_append_erase (.head _) (by simp; omega) hinv

end PropositionalPhases

end

end Papers.arxiv_2206_09020
