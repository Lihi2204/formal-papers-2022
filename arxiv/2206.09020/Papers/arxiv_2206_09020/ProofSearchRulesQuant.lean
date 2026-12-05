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
# Proof-Search Rule Steps (Phases 6–11: GCI and Quantifier Rules) for `G3ALC*`

Deterministic fair proof-search phase steps `stepPhase6` through `stepPhase11` implementing the
general concept inclusion and existential/value restriction rules (`gcil`, `gcir`, `exl`, `exr`,
`alll`, `allr`), together with `ValidStep` soundness/invariant proofs and one-step saturation
postconditions.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling in the
  deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section GCIAndQuantifierPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]

private def step6Inner [DecidableEq RelSym] (P Q : Concept CName RName Ind) (a : Ind)
    (b : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if decide (.gci P Q ∈ b.seq.antEF) then
    ([seqCF ⟨a, P⟩, seqIF ⟨a, Q⟩].map (appendSeq b.seq)).map (mkNode b)
  else [b]

private noncomputable def step6Outer [DecidableEq RelSym] :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .gci P Q => fun b => foldBranch b.seen.toList (step6Inner P Q) [b]
  | _ => fun b => [b]

private lemma validStep_step6Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (P Q : Concept CName RName Ind) (a : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 6 (step6Inner P Q a) := by
  unfold step6Inner
  refine validStep_full (ok := fun b : SearchNode CName RName Ind RelSym =>
      decide (.gci P Q ∈ b.seq.antEF))
    (fun b hok hd => ?_) (fun b _ hb hok d' hd' => ?_)
  · simp only [decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (.head _)) with ⟨d₁⟩
    rcases getDeriv (hd _ (.tail _ (.head _))) with ⟨d₂⟩
    simp only [appendSeq_eq, seqCF_eq, seqIF_eq, List.nil_append, List.singleton_append,
      ← Multiset.cons_coe] at d₁ d₂
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.gcil (by simpa using hok) d₁ d₂⟩
  · simp only [decide_eq_true_eq] at hok
    have hPQ : P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
      simpa using ((allowedIn_iff b.seq).mp hb).1 (.gci P Q) hok
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact allowedIn_seqCF (by simpa using hPQ.1)
    · rw [List.mem_singleton.mp hd']; exact allowedIn_seqIF (by simpa using hPQ.2)

private lemma validStep_step6Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 6 (step6Outer F) := by
  unfold step6Outer; cases F with
  | gci P Q => exact foldProj_validStep (·.seen.toList) fun _ a _ => validStep_step6Inner cfg P Q a
  | _ => exact validStep_const cfg 6

/-- Phase 6 (`gcil`): apply non-deleting left GCI rule across all seen individuals. -/
noncomputable def stepPhase6 [DecidableEq RelSym] (_cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF step6Outer [n]

lemma validStep_stepPhase6 [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 6 (stepPhase6 cfg) := by
  unfold stepPhase6
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step6Outer cfg F

lemma stepPhase6_gcil [DecidableEq RelSym] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hc : c ∈ stepPhase6 cfg n)
    {P Q : Concept CName RName Ind} {a : Ind} (hgci : .gci P Q ∈ n.seq.antEF)
    (ha : a ∈ n.seen) : ⟨a, P⟩ ∈ c.seq.conIF ∨ ⟨a, Q⟩ ∈ c.seq.antIF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 6 u v →
      (⟨a, P⟩ ∈ u.seq.conIF ∨ ⟨a, Q⟩ ∈ u.seq.antIF) →
      ⟨a, P⟩ ∈ v.seq.conIF ∨ ⟨a, Q⟩ ∈ v.seq.antIF := fun hsp hp =>
    hp.elim (fun h => .inl (pres_conIF hsp (by decide) h))
      (fun h => .inr (pres_antIF hsp (by decide) h))
  unfold stepPhase6 at hc
  refine foldBranch_stepPres_ensures (fun F _ => validStep_step6Outer cfg F) _ (fun _ _ => hpres)
    hgci (fun b hsp c' hc' => ?_) c hc
  unfold step6Outer at hc'
  refine foldBranch_stepPres_ensures (fun x _ => validStep_step6Inner cfg P Q x) _
    (fun _ _ => hpres) (Finset.mem_toList.mpr (hsp.seen_sub ha)) (fun b' hsp' c'' hc'' => ?_)
    c' hc'
  have hmem : (.gci P Q : ExtFormula CName RName Ind RelSym) ∈ b'.seq.antEF :=
    pres_antEF hsp' (by decide) (pres_antEF hsp (by decide) hgci)
  unfold step6Inner at hc''
  simp only [hmem, decide_true, ite_true, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hc''
  rcases hc'' with rfl | rfl
  · exact .inl (by simp [appendSeq_eq, seqCF_eq])
  · exact .inr (by simp [appendSeq_eq, seqIF_eq])

private noncomputable def extr7 [Infinite Ind] :
    StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym)
  | .gci P Q => some fun b => let x := chooseFresh b.seen; [⟨[], [⟨x, P⟩], [⟨x, Q⟩], []⟩]
  | _ => none

private lemma validStep_step7Item [DecidableEq RelSym] [Infinite Ind] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 7 (delStep (·.conEF) delCESeq (fun _ => true) cfg extr7 F) := by
  refine validStep_delCEStep cfg 7 (fun _ => true) extr7
    (fun F _ hF => by cases F <;> cases hF; rfl)
    (fun b F _ hbs _ hF hmem hd => ?_) (fun b F _ _ hb _ hF hmem d' hd' => ?_) F
  · cases F with
    | gci P Q =>
      cases hF; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCESeq_eq, List.nil_append, List.singleton_append, ← Multiset.cons_coe] at d
      have hfresh : chooseFresh b.seen ∉ indsSequent (⟨↑b.seq.antEF, ↑b.seq.antIF,
          ↑b.seq.conIF, .gci P Q ::ₘ ↑(b.seq.conEF.erase (.gci P Q))⟩ :
            Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_conEF hmem]; exact fun h => chooseFresh_notMem b.seen (hbs h)
      rw [derivable_def]; exact ⟨deriv_conEF_erase hmem (Deriv.gcir hfresh d)⟩
    | _ => cases hF
  · cases F with
    | gci P Q =>
      cases hF; rw [List.mem_singleton.mp hd']
      have hPQ : P.AllowedIn cfg ∧ Q.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.2.2 (.gci P Q) hmem
      exact allowedIn_single (by simp) (by simp [hPQ.1]) (by simp [hPQ.2]) (by simp)
    | _ => cases hF

/-- Phase 7 (`gcir`): decompose consequent GCIs `P ⊑ Q` with fresh witness `b`. -/
noncomputable def stepPhase7 [DecidableEq RelSym] [Infinite Ind] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conEF (delStep (·.conEF) delCESeq (fun _ => true) cfg extr7) [n]

lemma validStep_stepPhase7 [DecidableEq RelSym] [Infinite Ind] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 7 (stepPhase7 cfg) := by
  unfold stepPhase7; exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step7Item cfg F

lemma stepPhase7_gcir [DecidableEq RelSym] [Infinite Ind] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hc : c ∈ stepPhase7 cfg n)
    {P Q : Concept CName RName Ind} (hgci : .gci P Q ∈ n.seq.conEF) :
    ∃ b ∈ c.seen, ⟨b, P⟩ ∈ c.seq.antIF ∧ ⟨b, Q⟩ ∈ c.seq.conIF := by
  unfold stepPhase7 at hc
  refine foldBranch_del_pres_ensures (·.seq.conEF) (validStep_step7Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCESeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr7)
    (fun b => ∃ y ∈ b.seen, ⟨y, P⟩ ∈ b.seq.antIF ∧ ⟨y, Q⟩ ∈ b.seq.conIF)
    (fun _ _ hsp ⟨y, hy, h1, h2⟩ =>
      ⟨y, hsp.seen_sub hy, pres_antIF hsp (by decide) h1, pres_conIF hsp (by decide) h2⟩)
    hgci (fun b hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr7) rfl rfl hmem hc'
  rw [List.mem_singleton.mp hd]
  refine ⟨chooseFresh b.seen, Finset.mem_union_right _ ?_, by simp [delCESeq_eq],
    by simp [delCESeq_eq]⟩
  rw [toSequent_eq, mem_indsSequent_iff]
  exact .inr (.inl ⟨⟨chooseFresh b.seen, P⟩, by simp [delCESeq_eq], by simp⟩)

private noncomputable def extr8 [Infinite Ind] :
    StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .ex r P⟩ =>
    some fun b => let y := chooseFresh b.seen; [⟨[.role r a y], [⟨y, P⟩], [], []⟩]
  | _ => none

private lemma validStep_step8Item [Infinite Ind] (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) :
    ValidStep cfg 8 (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr8 X) := by
  refine validStep_delIFStep cfg 8 (fun _ => true) extr8
    (fun _ X _ hX => by rcases X with ⟨_, C⟩; cases C <;> cases hX; rfl)
    (fun b X _ hbs _ hX hmem hd => ?_) (fun b X _ _ hb _ hX hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | ex r P =>
      cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delIFSeq_eq, List.singleton_append, ← Multiset.cons_coe] at d
      have hfresh : chooseFresh b.seen ∉ indsSequent (⟨↑b.seq.antEF,
          ⟨a, .ex r P⟩ ::ₘ ↑(b.seq.antIF.erase ⟨a, .ex r P⟩), ↑b.seq.conIF, ↑b.seq.conEF⟩ :
            Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_antIF hmem]; exact fun h => chooseFresh_notMem b.seen (hbs h)
      rw [derivable_def]; exact ⟨deriv_antIF_erase hmem (Deriv.exl hfresh d)⟩
    | _ => cases hX
  · rcases X with ⟨a, C⟩; cases C with
    | ex r P =>
      cases hX; rw [List.mem_singleton.mp hd']
      have hrP : r.AllowedIn cfg ∧ P.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .ex r P⟩ hmem
      exact allowedIn_single (by simp [hrP.1]) (by simp [hrP.2]) (by simp) (by simp)
    | _ => cases hX

/-- Phase 8 (`exl`): decompose antecedent existential restrictions `a : ∃ r. P`. -/
noncomputable def stepPhase8 [Infinite Ind] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (delStep (·.antIF) delIFSeq (fun _ => true) cfg extr8) [n]

lemma validStep_stepPhase8 [Infinite Ind] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 8 (stepPhase8 cfg) := by
  unfold stepPhase8; exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step8Item cfg X

lemma stepPhase8_exl [Infinite Ind] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hc : c ∈ stepPhase8 cfg n)
    {r : Role RName} {a : Ind} {P : Concept CName RName Ind}
    (hx : ⟨a, .ex r P⟩ ∈ n.seq.antIF) :
    ∃ b ∈ c.seen, .role r a b ∈ c.seq.antEF ∧ ⟨b, P⟩ ∈ c.seq.antIF := by
  unfold stepPhase8 at hc
  obtain ⟨b, ⟨hb, hr⟩, hp⟩ := foldBranch_del_exists_mem (·.seq.antIF) (validStep_step8Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delIFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr8)
    (fun b' u => b' ∈ u.seen ∧ .role r a b' ∈ u.seq.antEF) (fun b' => ⟨b', P⟩)
    (fun _ _ _ hsp ⟨hb', hr⟩ => ⟨hsp.seen_sub hb', pres_antEF hsp (by decide) hr⟩)
    hx (fun xs u hmem hinv c' hc' => by
      obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr8) rfl rfl hmem hc'
      rw [List.mem_singleton.mp hd]
      refine ⟨chooseFresh u.seen, ⟨Finset.mem_union_right _ ?_, by simp [delIFSeq_eq]⟩, ?_⟩
      · rw [toSequent_eq, mem_indsSequent_iff]
        exact .inl ⟨.role r a (chooseFresh u.seen), by simp [delIFSeq_eq], by simp⟩
      · simp only [mkNode_seq, delIFSeq_eq]
        exact count_lt_mem_append_erase (.head _) (by simp) hinv) c hc
  exact ⟨b, hb, hr, hp⟩

private def step9Inner [DecidableEq RelSym] (r : Role RName) (a : Ind)
    (P : Concept CName RName Ind) (y : Ind) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  if decide (⟨a, .ex r P⟩ ∈ b.seq.conIF) && decide (.role r a y ∈ b.seq.antEF) then
    ([seqCF ⟨y, P⟩].map (appendSeq b.seq)).map (mkNode b)
  else [b]

private def step9Outer [DecidableEq RelSym] :
    IntFormula CName RName Ind → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | ⟨a, .ex r P⟩ => fun b => foldBranch (roleTargets b.seq.antEF r a) (step9Inner r a P) [b]
  | _ => fun b => [b]

private lemma validStep_step9Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (r : Role RName) (a : Ind) (P : Concept CName RName Ind) (y : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 9 (step9Inner r a P y) := by
  unfold step9Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      decide (⟨a, .ex r P⟩ ∈ b.seq.conIF) && decide (.role r a y ∈ b.seq.antEF))
    (fun b hok hd => ?_) (fun b _ hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqCF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.exr (by simpa using hok.2) (by simpa using hok.1) d⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; rw [List.mem_singleton.mp hd']
    have hrP : r.AllowedIn cfg ∧ P.AllowedIn cfg := by
      simpa using ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .ex r P⟩ hok.1
    exact allowedIn_seqCF (by simpa using hrP.2)

private lemma validStep_step9Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) : ValidStep cfg 9 (step9Outer X) := by
  unfold step9Outer; rcases X with ⟨a, C⟩; cases C with
  | ex r P =>
    exact foldProj_validStep (fun b => roleTargets b.seq.antEF r a)
      fun _ y _ => validStep_step9Inner cfg r a P y
  | _ => exact validStep_const cfg 9

/-- Phase 9 (`exr`): instantiate consequent existential restrictions `a : ∃ r. P`. -/
def stepPhase9 [DecidableEq RelSym] (_cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF step9Outer [n]

lemma validStep_stepPhase9 [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 9 (stepPhase9 cfg) := by
  unfold stepPhase9; exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step9Outer cfg X

lemma stepPhase9_exr [DecidableEq RelSym] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hc : c ∈ stepPhase9 cfg n)
    {r : Role RName} {a b : Ind} {P : Concept CName RName Ind}
    (hx : ⟨a, .ex r P⟩ ∈ n.seq.conIF) (hr : .role r a b ∈ n.seq.antEF) :
    ⟨b, P⟩ ∈ c.seq.conIF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 9 u v →
      ⟨b, P⟩ ∈ u.seq.conIF → ⟨b, P⟩ ∈ v.seq.conIF := fun hsp hm => pres_conIF hsp (by decide) hm
  unfold stepPhase9 at hc
  refine foldBranch_stepPres_ensures (fun X _ => validStep_step9Outer cfg X) _
    (fun _ _ => hpres) hx (fun u hsp c' hc' => ?_) c hc
  unfold step9Outer at hc'
  have hr_u : (.role r a b : ExtFormula CName RName Ind RelSym) ∈ u.seq.antEF :=
    pres_antEF hsp (by decide) hr
  refine foldBranch_stepPres_ensures (fun y _ => validStep_step9Inner cfg r a P y) _
    (fun _ _ => hpres) (mem_roleTargets_iff.mpr hr_u) (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hx' : (⟨a, .ex r P⟩ : IntFormula CName RName Ind) ∈ u'.seq.conIF :=
    pres_conIF hsp' (by decide) (pres_conIF hsp (by decide) hx)
  have hr' : (.role r a b : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF :=
    pres_antEF hsp' (by decide) hr_u
  unfold step9Inner at hc''
  simp only [hx', hr', decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil,
    List.mem_singleton] at hc''
  subst hc''; simp [appendSeq_eq, seqCF_eq]

private def step10Inner [DecidableEq RelSym] (r : Role RName) (a : Ind)
    (P : Concept CName RName Ind) (y : Ind) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  if decide (⟨a, .all r P⟩ ∈ b.seq.antIF) && decide (.role r a y ∈ b.seq.antEF) then
    ([seqIF ⟨y, P⟩].map (appendSeq b.seq)).map (mkNode b)
  else [b]

private def step10Outer [DecidableEq RelSym] :
    IntFormula CName RName Ind → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | ⟨a, .all r P⟩ => fun b => foldBranch (roleTargets b.seq.antEF r a) (step10Inner r a P) [b]
  | _ => fun b => [b]

private lemma validStep_step10Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (r : Role RName) (a : Ind) (P : Concept CName RName Ind) (y : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 10 (step10Inner r a P y) := by
  unfold step10Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      decide (⟨a, .all r P⟩ ∈ b.seq.antIF) && decide (.role r a y ∈ b.seq.antEF))
    (fun b hok hd => ?_) (fun b _ hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqIF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.alll (by simpa using hok.2) (by simpa using hok.1) d⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; rw [List.mem_singleton.mp hd']
    have hrP : r.AllowedIn cfg ∧ P.AllowedIn cfg := by
      simpa using ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .all r P⟩ hok.1
    exact allowedIn_seqIF (by simpa using hrP.2)

private lemma validStep_step10Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) : ValidStep cfg 10 (step10Outer X) := by
  unfold step10Outer; rcases X with ⟨a, C⟩; cases C with
  | all r P =>
    exact foldProj_validStep (fun b => roleTargets b.seq.antEF r a)
      fun _ y _ => validStep_step10Inner cfg r a P y
  | _ => exact validStep_const cfg 10

/-- Phase 10 (`alll`): instantiate antecedent value restrictions `a : ∀ r. P`. -/
def stepPhase10 [DecidableEq RelSym] (_cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF step10Outer [n]

lemma validStep_stepPhase10 [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 10 (stepPhase10 cfg) := by
  unfold stepPhase10
  exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step10Outer cfg X

lemma stepPhase10_alll [DecidableEq RelSym] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hc : c ∈ stepPhase10 cfg n)
    {r : Role RName} {a b : Ind} {P : Concept CName RName Ind}
    (hx : ⟨a, .all r P⟩ ∈ n.seq.antIF) (hr : .role r a b ∈ n.seq.antEF) :
    ⟨b, P⟩ ∈ c.seq.antIF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 10 u v →
      ⟨b, P⟩ ∈ u.seq.antIF → ⟨b, P⟩ ∈ v.seq.antIF := fun hsp hm => pres_antIF hsp (by decide) hm
  unfold stepPhase10 at hc
  refine foldBranch_stepPres_ensures (fun X _ => validStep_step10Outer cfg X) _
    (fun _ _ => hpres) hx (fun u hsp c' hc' => ?_) c hc
  unfold step10Outer at hc'
  have hr_u : (.role r a b : ExtFormula CName RName Ind RelSym) ∈ u.seq.antEF :=
    pres_antEF hsp (by decide) hr
  refine foldBranch_stepPres_ensures (fun y _ => validStep_step10Inner cfg r a P y) _
    (fun _ _ => hpres) (mem_roleTargets_iff.mpr hr_u) (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hx' : (⟨a, .all r P⟩ : IntFormula CName RName Ind) ∈ u'.seq.antIF :=
    pres_antIF hsp' (by decide) (pres_antIF hsp (by decide) hx)
  have hr' : (.role r a b : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF :=
    pres_antEF hsp' (by decide) hr_u
  unfold step10Inner at hc''
  simp only [hx', hr', decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil,
    List.mem_singleton] at hc''
  subst hc''; simp [appendSeq_eq, seqIF_eq]

private noncomputable def extr11 [Infinite Ind] :
    StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .all r P⟩ =>
    some fun b => let y := chooseFresh b.seen; [⟨[.role r a y], [], [⟨y, P⟩], []⟩]
  | _ => none

private lemma validStep_step11Item [Infinite Ind] (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) :
    ValidStep cfg 11 (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr11 X) := by
  refine validStep_delCFStep cfg 11 (fun _ => true) extr11
    (fun _ X _ hX => by rcases X with ⟨_, C⟩; cases C <;> cases hX; rfl)
    (fun b X _ hbs _ hX hmem hd => ?_) (fun b X _ _ hb _ hX hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | all r P =>
      cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCFSeq_eq, List.singleton_append, ← Multiset.cons_coe] at d
      have hfresh : chooseFresh b.seen ∉ indsSequent (⟨↑b.seq.antEF, ↑b.seq.antIF,
          ⟨a, .all r P⟩ ::ₘ ↑(b.seq.conIF.erase ⟨a, .all r P⟩), ↑b.seq.conEF⟩ :
            Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_conIF hmem]; exact fun h => chooseFresh_notMem b.seen (hbs h)
      rw [derivable_def]; exact ⟨deriv_conIF_erase hmem (Deriv.allr hfresh d)⟩
    | _ => cases hX
  · rcases X with ⟨a, C⟩; cases C with
    | all r P =>
      cases hX; rw [List.mem_singleton.mp hd']
      have hrP : r.AllowedIn cfg ∧ P.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .all r P⟩ hmem
      exact allowedIn_single (by simp [hrP.1]) (by simp) (by simp [hrP.2]) (by simp)
    | _ => cases hX

/-- Phase 11 (`allr`): decompose consequent value restrictions `a : ∀ r. P`. -/
noncomputable def stepPhase11 [Infinite Ind] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (delStep (·.conIF) delCFSeq (fun _ => true) cfg extr11) [n]

lemma validStep_stepPhase11 [Infinite Ind] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 11 (stepPhase11 cfg) := by
  unfold stepPhase11; exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step11Item cfg X

lemma stepPhase11_allr [Infinite Ind] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hc : c ∈ stepPhase11 cfg n)
    {r : Role RName} {a : Ind} {P : Concept CName RName Ind}
    (hx : ⟨a, .all r P⟩ ∈ n.seq.conIF) :
    ∃ b ∈ c.seen, .role r a b ∈ c.seq.antEF ∧ ⟨b, P⟩ ∈ c.seq.conIF := by
  unfold stepPhase11 at hc
  obtain ⟨b, ⟨hb, hr⟩, hp⟩ := foldBranch_del_exists_mem (·.seq.conIF) (validStep_step11Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCFSeq_eq] using count_append_erase_ge _ _ x z) _ cfg extr11)
    (fun b' u => b' ∈ u.seen ∧ .role r a b' ∈ u.seq.antEF) (fun b' => ⟨b', P⟩)
    (fun _ _ _ hsp ⟨hb', hr⟩ => ⟨hsp.seen_sub hb', pres_antEF hsp (by decide) hr⟩)
    hx (fun xs u hmem hinv c' hc' => by
      obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr11) rfl rfl hmem hc'
      rw [List.mem_singleton.mp hd]
      refine ⟨chooseFresh u.seen, ⟨Finset.mem_union_right _ ?_, by simp [delCFSeq_eq]⟩, ?_⟩
      · rw [toSequent_eq, mem_indsSequent_iff]
        exact .inl ⟨.role r a (chooseFresh u.seen), by simp [delCFSeq_eq], by simp⟩
      · simp only [mkNode_seq, delCFSeq_eq]
        exact count_lt_mem_append_erase (.head _) (by simp) hinv) c hc
  exact ⟨b, hb, hr, hp⟩

end GCIAndQuantifierPhases

end

end Papers.arxiv_2206_09020
