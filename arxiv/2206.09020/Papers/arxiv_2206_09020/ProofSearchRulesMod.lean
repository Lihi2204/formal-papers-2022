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
# Proof-Search Rule Steps (Phases 39–45: Modal, Self, and Top/Bottom Rules)

Deterministic fair proof-search phase steps `stepPhase39` through `stepPhase45` implementing
negated role assertions (`rnegl`, `rnegr`), universal roles (`univl`), local reflexivity (`selfl`,
`selfr`), and bottom/top introduction (`botr`, `topl`), together with `ValidStep`
soundness/invariant proofs and one-step saturation postconditions.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling in the
  deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section ModalAndExtPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind]

section DeletingModalPhases

variable [DecidableEq CName] [DecidableEq RName]

private def extr39 :
    StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym)
  | .negRole r a b => some fun _ => [seqCE (.role r a b)] | _ => none
private def extr40 :
    StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym)
  | .negRole r a b => some fun _ => [seqEF (.role r a b)] | _ => none

section NegRolePhases

variable [DecidableEq RelSym]

private lemma validStep_step39Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 39 (delStep (·.antEF) delEFSeq (·.hasNegRole) cfg extr39 F) := by
  refine validStep_delEFStep cfg 39 (·.hasNegRole) extr39
    (fun F _ hF => by cases F <;> cases hF; rfl)
    (fun b F _ _ hneg hF hmem hd => ?_) (fun b F _ _ hb _ hF hmem d' hd' => ?_) F
  · cases F with
    | negRole r a b' =>
      cases hF; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delEFSeq_eq, seqCE_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_antEF_erase hmem (Deriv.rnegl hneg d)⟩
    | _ => cases hF
  · cases F with
    | negRole r a b' =>
      cases hF; rw [List.mem_singleton.mp hd']
      have hr : cfg.hasNegRole = true ∧ r.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).1 (.negRole r a b') hmem
      exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_role] using hr.2)
    | _ => cases hF

/-- Phase 39 (`rnegl`): decompose antecedent negated roles `¬ r(a, b)` into `conEF`. -/
def stepPhase39 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (delStep (·.antEF) delEFSeq (·.hasNegRole) cfg extr39) [n]

lemma validStep_stepPhase39 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 39 (stepPhase39 cfg) := by
  unfold stepPhase39
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step39Item cfg F

lemma stepPhase39_rnegl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hneg : cfg.hasNegRole = true) (hc : c ∈ stepPhase39 cfg n) {r : Role RName} {a b : Ind}
    (hf : .negRole r a b ∈ n.seq.antEF) : .role r a b ∈ c.seq.conEF := by
  unfold stepPhase39 at hc
  refine foldBranch_del_pres_ensures (·.seq.antEF) (validStep_step39Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delEFSeq_eq] using count_append_erase_ge _ _ x z)
      (·.hasNegRole) cfg extr39)
    (fun u => .role r a b ∈ u.seq.conEF) (fun _ _ hsp hm => pres_conEF hsp (by decide) hm)
    hf (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr39) rfl hneg hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delEFSeq_eq, seqCE_eq]

private lemma validStep_step40Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 40 (delStep (·.conEF) delCESeq (·.hasNegRole) cfg extr40 F) := by
  refine validStep_delCEStep cfg 40 (·.hasNegRole) extr40
    (fun F _ hF => by cases F <;> cases hF; rfl)
    (fun b F _ _ hneg hF hmem hd => ?_) (fun b F _ _ hb _ hF hmem d' hd' => ?_) F
  · cases F with
    | negRole r a b' =>
      cases hF; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCESeq_eq, seqEF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_conEF_erase hmem (Deriv.rnegr hneg d)⟩
    | _ => cases hF
  · cases F with
    | negRole r a b' =>
      cases hF; rw [List.mem_singleton.mp hd']
      have hr : cfg.hasNegRole = true ∧ r.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.2.2 (.negRole r a b') hmem
      exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_role] using hr.2)
    | _ => cases hF

/-- Phase 40 (`rnegr`): decompose consequent negated roles `¬ r(a, b)` into `antEF`. -/
def stepPhase40 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conEF (delStep (·.conEF) delCESeq (·.hasNegRole) cfg extr40) [n]

lemma validStep_stepPhase40 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 40 (stepPhase40 cfg) := by
  unfold stepPhase40
  exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step40Item cfg F

lemma stepPhase40_rnegr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hneg : cfg.hasNegRole = true) (hc : c ∈ stepPhase40 cfg n) {r : Role RName} {a b : Ind}
    (hf : .negRole r a b ∈ n.seq.conEF) : .role r a b ∈ c.seq.antEF := by
  unfold stepPhase40 at hc
  refine foldBranch_del_pres_ensures (·.seq.conEF) (validStep_step40Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCESeq_eq] using count_append_erase_ge _ _ x z)
      (·.hasNegRole) cfg extr40)
    (fun u => .role r a b ∈ u.seq.antEF) (fun _ _ hsp hm => pres_antEF hsp (by decide) hm)
    hf (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr40) rfl hneg hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delCESeq_eq, seqEF_eq]

end NegRolePhases

end DeletingModalPhases

private def step41Inner (cfg : CalcSpec RelSym) (a b : Ind)
    (u : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasUniv then ([seqEF (.role .univ a b)].map (appendSeq u.seq)).map (mkNode u) else [u]

private noncomputable def step41Outer (cfg : CalcSpec RelSym) (a : Ind)
    (u : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch u.seen.toList (step41Inner cfg a) [u]

private lemma validStep_step41Inner (cfg : CalcSpec RelSym) (a b : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 41 (step41Inner cfg a b) := by
  unfold step41Inner
  refine validStep_full (ok := fun _ => cfg.hasUniv) (fun u hok hd => ?_)
    (fun u _ _ hok d' hd' => ?_)
  · rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqEF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.univl hok d⟩
  · rw [List.mem_singleton.mp hd']
    exact allowedIn_seqEF (by simpa using hok)

private lemma validStep_step41Outer (cfg : CalcSpec RelSym) (a : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 41 (step41Outer cfg a) := by
  unfold step41Outer
  exact foldProj_validStep (·.seen.toList) fun _ b _ => validStep_step41Inner cfg a b

/-- Phase 41 (`univl`): introduce universal role assertions `U(a, b)` for all seen `a, b`. -/
noncomputable def stepPhase41 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seen.toList (step41Outer cfg) [n]

lemma validStep_stepPhase41 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 41 (stepPhase41 cfg) := by
  unfold stepPhase41
  exact foldProj_validStep (·.seen.toList) fun _ a _ => validStep_step41Outer cfg a

lemma stepPhase41_univl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (huniv : cfg.hasUniv = true) (hc : c ∈ stepPhase41 cfg n) {a b : Ind} (ha : a ∈ n.seen)
    (hb : b ∈ n.seen) : .role .univ a b ∈ c.seq.antEF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 41 u v →
      .role .univ a b ∈ u.seq.antEF → .role .univ a b ∈ v.seq.antEF :=
    fun hsp hm => pres_antEF hsp (by decide) hm
  unfold stepPhase41 at hc
  refine foldBranch_stepPres_ensures (fun x _ => validStep_step41Outer cfg x) _ (fun _ _ => hpres)
    (Finset.mem_toList.mpr ha) (fun u hsp c' hc' => ?_) c hc
  unfold step41Outer at hc'
  refine foldBranch_stepPres_ensures (fun y _ => validStep_step41Inner cfg a y) _
    (fun _ _ => hpres) (Finset.mem_toList.mpr (hsp.seen_sub hb)) (fun u' _ c'' hc'' => ?_)
    c' hc'
  unfold step41Inner at hc''
  simp only [huniv, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at hc''
  subst hc''; simp [appendSeq_eq, seqEF_eq]

section SelfPhases

variable [DecidableEq CName] [DecidableEq RName]

private def extr42 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .self r⟩ => some fun _ => [seqEF (.role r a a)] | _ => none
private def extr43 : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .self r⟩ => some fun _ => [seqCE (.role r a a)] | _ => none

private lemma validStep_step42Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 42 (delStep (·.antIF) delIFSeq (·.hasSelf) cfg extr42 X) := by
  refine validStep_delIFStep cfg 42 (·.hasSelf) extr42
    (fun _ X _ hX => by rcases X with ⟨_, C⟩; cases C <;> cases hX; rfl)
    (fun b X _ _ hself hX hmem hd => ?_) (fun b X _ _ hb _ hX hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | self r =>
      cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delIFSeq_eq, seqEF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_antIF_erase hmem (Deriv.selfl hself d)⟩
    | _ => cases hX
  · rcases X with ⟨a, C⟩; cases C with
    | self r =>
      cases hX; rw [List.mem_singleton.mp hd']
      have hr : cfg.hasSelf = true ∧ r.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .self r⟩ hmem
      exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_role] using hr.2)
    | _ => cases hX

/-- Phase 42 (`selfl`): decompose antecedent local reflexivity `a : ∃ r. Self` into `r(a, a)`. -/
def stepPhase42 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (delStep (·.antIF) delIFSeq (·.hasSelf) cfg extr42) [n]

lemma validStep_stepPhase42 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 42 (stepPhase42 cfg) := by
  unfold stepPhase42
  exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step42Item cfg X

lemma stepPhase42_selfl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hself : cfg.hasSelf = true) (hc : c ∈ stepPhase42 cfg n) {r : Role RName} {a : Ind}
    (hx : ⟨a, .self r⟩ ∈ n.seq.antIF) : .role r a a ∈ c.seq.antEF := by
  unfold stepPhase42 at hc
  refine foldBranch_del_pres_ensures (·.seq.antIF) (validStep_step42Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delIFSeq_eq] using count_append_erase_ge _ _ x z)
      (·.hasSelf) cfg extr42)
    (fun u => .role r a a ∈ u.seq.antEF) (fun _ _ hsp hm => pres_antEF hsp (by decide) hm)
    hx (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr42) rfl hself hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delIFSeq_eq, seqEF_eq]

private lemma validStep_step43Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 43 (delStep (·.conIF) delCFSeq (·.hasSelf) cfg extr43 X) := by
  refine validStep_delCFStep cfg 43 (·.hasSelf) extr43
    (fun _ X _ hX => by rcases X with ⟨_, C⟩; cases C <;> cases hX; rfl)
    (fun b X _ _ hself hX hmem hd => ?_) (fun b X _ _ hb _ hX hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | self r =>
      cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCFSeq_eq, seqCE_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_conIF_erase hmem (Deriv.selfr hself d)⟩
    | _ => cases hX
  · rcases X with ⟨a, C⟩; cases C with
    | self r =>
      cases hX; rw [List.mem_singleton.mp hd']
      have hr : cfg.hasSelf = true ∧ r.AllowedIn cfg := by
        simpa using ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .self r⟩ hmem
      exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_role] using hr.2)
    | _ => cases hX

/-- Phase 43 (`selfr`): decompose consequent local reflexivity `a : ∃ r. Self` into `r(a, a)`. -/
def stepPhase43 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (delStep (·.conIF) delCFSeq (·.hasSelf) cfg extr43) [n]

lemma validStep_stepPhase43 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 43 (stepPhase43 cfg) := by
  unfold stepPhase43
  exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step43Item cfg X

lemma stepPhase43_selfr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hself : cfg.hasSelf = true) (hc : c ∈ stepPhase43 cfg n) {r : Role RName} {a : Ind}
    (hx : ⟨a, .self r⟩ ∈ n.seq.conIF) : .role r a a ∈ c.seq.conEF := by
  unfold stepPhase43 at hc
  refine foldBranch_del_pres_ensures (·.seq.conIF) (validStep_step43Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCFSeq_eq] using count_append_erase_ge _ _ x z)
      (·.hasSelf) cfg extr43)
    (fun u => .role r a a ∈ u.seq.conEF) (fun _ _ hsp hm => pres_conEF hsp (by decide) hm)
    hx (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr43) rfl hself hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delCFSeq_eq, seqCE_eq]

end SelfPhases

private def step44Item (a : Ind) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  ([seqCF ⟨a, .bot⟩].map (appendSeq b.seq)).map (mkNode b)

private lemma validStep_step44Item (cfg : CalcSpec RelSym) (a : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 44 (step44Item a) := by
  have h : ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 44 (fun b => if true then ([seqCF ⟨a, .bot⟩].map (appendSeq b.seq)).map (mkNode b)
        else [b]) := by
    refine validStep_full (ok := fun _ : SearchNode CName RName Ind RelSym => true)
      (fun b _ hd => ?_) (fun b _ _ _ d' hd' => ?_)
    · rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [appendSeq_eq, seqCF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def, toSequent_eq]; exact ⟨Deriv.botr d⟩
    · rw [List.mem_singleton.mp hd']; exact allowedIn_seqCF (by simp)
  unfold step44Item; simpa only [↓reduceIte] using h

/-- Phase 44 (`botr`): introduce `a : ⊥` in `conIF` for all seen individuals `a`. -/
noncomputable def stepPhase44 (_cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seen.toList step44Item [n]

lemma validStep_stepPhase44 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 44 (stepPhase44 cfg) := by
  unfold stepPhase44
  exact foldProj_validStep (·.seen.toList) fun _ a _ => validStep_step44Item cfg a

lemma stepPhase44_botr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase44 cfg n) {a : Ind} (ha : a ∈ n.seen) : ⟨a, .bot⟩ ∈ c.seq.conIF := by
  unfold stepPhase44 at hc
  refine foldBranch_stepPres_ensures (fun x _ => validStep_step44Item cfg x)
    (fun b => ⟨a, .bot⟩ ∈ b.seq.conIF) (fun _ _ hsp hm => pres_conIF hsp (by decide) hm)
    (Finset.mem_toList.mpr ha) (fun b _ c' hc' => ?_) c hc
  unfold step44Item at hc'
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc'
  subst hc'; simp [appendSeq_eq, seqCF_eq]

private def step45Item (a : Ind) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  ([seqIF ⟨a, .top⟩].map (appendSeq b.seq)).map (mkNode b)

private lemma validStep_step45Item (cfg : CalcSpec RelSym) (a : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 45 (step45Item a) := by
  have h : ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 45 (fun b => if true then ([seqIF ⟨a, .top⟩].map (appendSeq b.seq)).map (mkNode b)
        else [b]) := by
    refine validStep_full (ok := fun _ : SearchNode CName RName Ind RelSym => true)
      (fun b _ hd => ?_) (fun b _ _ _ d' hd' => ?_)
    · rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [appendSeq_eq, seqIF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def, toSequent_eq]; exact ⟨Deriv.topl d⟩
    · rw [List.mem_singleton.mp hd']; exact allowedIn_seqIF (by simp)
  unfold step45Item; simpa only [↓reduceIte] using h

/-- Phase 45 (`topl`): introduce `a : ⊤` in `antIF` for all seen individuals `a`. -/
noncomputable def stepPhase45 (_cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seen.toList step45Item [n]

lemma validStep_stepPhase45 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 45 (stepPhase45 cfg) := by
  unfold stepPhase45
  exact foldProj_validStep (·.seen.toList) fun _ a _ => validStep_step45Item cfg a

lemma stepPhase45_topl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase45 cfg n) {a : Ind} (ha : a ∈ n.seen) : ⟨a, .top⟩ ∈ c.seq.antIF := by
  unfold stepPhase45 at hc
  refine foldBranch_stepPres_ensures (fun x _ => validStep_step45Item cfg x)
    (fun b => ⟨a, .top⟩ ∈ b.seq.antIF) (fun _ _ hsp hm => pres_antIF hsp (by decide) hm)
    (Finset.mem_toList.mpr ha) (fun b _ c' hc' => ?_) c hc
  unfold step45Item at hc'
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc'
  subst hc'; simp [appendSeq_eq, seqIF_eq]

end ModalAndExtPhases

end

end Papers.arxiv_2206_09020
