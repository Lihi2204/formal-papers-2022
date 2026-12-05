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
# Proof-Search Rule Steps (Phases 32–38: Equality, Nominal Reflexivity, and Inequality)

Deterministic fair proof-search phase steps `stepPhase32` through `stepPhase38` implementing
equality reflexivity (`eql`), Euclidean equality (`eqeucl`), atomic equality replacements
(`eqrepli`, `eqreplii`), left nominal introduction (`nomlii`), and inequality rules (`ineql`,
`ineqr`), together with `ValidStep` soundness/invariant proofs and one-step saturation lemmas.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling in the
  deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section EqualityAndInequalityPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind]

private def step32Item (cfg : CalcSpec RelSym) (a : Ind)
    (b : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasEq then ([seqEF (.eq a a)].map (appendSeq b.seq)).map (mkNode b) else [b]

private lemma validStep_step32Item (cfg : CalcSpec RelSym) (a : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 32 (step32Item cfg a) := by
  unfold step32Item
  refine validStep_full (ok := fun _ => cfg.hasEq) (fun b hok hd => ?_)
    (fun b _ _ hok d' hd' => ?_)
  · rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqEF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.eql hok d⟩
  · rw [List.mem_singleton.mp hd']
    exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_eq] using hok)

/-- Phase 32 (`eql`): introduce reflexive equalities `a ≈ a` in `antEF` for all seen `a`. -/
noncomputable def stepPhase32 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seen.toList (step32Item cfg) [n]

lemma validStep_stepPhase32 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 32 (stepPhase32 cfg) := by
  unfold stepPhase32
  exact foldProj_validStep (·.seen.toList) fun _ a _ => validStep_step32Item cfg a

lemma stepPhase32_eql {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (heq : cfg.hasEq = true) (hc : c ∈ stepPhase32 cfg n) {a : Ind} (ha : a ∈ n.seen) :
    .eq a a ∈ c.seq.antEF := by
  unfold stepPhase32 at hc
  refine foldBranch_stepPres_ensures (fun x _ => validStep_step32Item cfg x)
    (fun b => .eq a a ∈ b.seq.antEF) (fun _ _ hsp hm => pres_antEF hsp (by decide) hm)
    (Finset.mem_toList.mpr ha) (fun b _ c' hc' => ?_) c hc
  unfold step32Item at hc'
  simp only [heq, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at hc'
  subst hc'; simp [appendSeq_eq, seqEF_eq]

section EqualityReplacementPhases

variable [DecidableEq CName] [DecidableEq RName]

private def step33Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b c : Ind)
    (u : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasEq && decide (.eq a b ∈ u.seq.antEF) && decide (.eq a c ∈ u.seq.antEF) then
    ([seqEF (.eq b c)].map (appendSeq u.seq)).map (mkNode u)
  else [u]

private def step33Mid [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .eq a' c => if a' = a then step33Inner cfg a b c else fun u => [u]
  | _ => fun u => [u]

private def step33Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .eq a b => fun u => foldBranch u.seq.antEF (step33Mid cfg a b) [u]
  | _ => fun u => [u]

private lemma validStep_step33Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b c : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 33 (step33Inner cfg a b c) := by
  unfold step33Inner
  refine validStep_full
    (ok := fun u : SearchNode CName RName Ind RelSym =>
      cfg.hasEq && decide (.eq a b ∈ u.seq.antEF) && decide (.eq a c ∈ u.seq.antEF))
    (fun u hok hd => ?_) (fun u _ _ hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqEF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.eqeucl hok.1.1 (by simpa using hok.1.2) (by simpa using hok.2) d⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; rw [List.mem_singleton.mp hd']
    exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_eq] using hok.1.1)

private lemma validStep_step33Mid [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 33 (step33Mid cfg a b F) := by
  unfold step33Mid; cases F with
  | eq a' c =>
    dsimp only; split_ifs
    · exact validStep_step33Inner cfg a b c
    · exact validStep_const cfg 33
  | _ => exact validStep_const cfg 33

private lemma validStep_step33Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 33 (step33Outer cfg F) := by
  unfold step33Outer; cases F with
  | eq a b =>
    exact foldProj_validStep (·.seq.antEF) fun _ G _ => validStep_step33Mid cfg a b G
  | _ => exact validStep_const cfg 33

/-- Phase 33 (`eqeucl`): close antecedent equalities under Euclidean transitivity `Euc(≈)`. -/
def stepPhase33 [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (step33Outer cfg) [n]

lemma validStep_stepPhase33 [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 33 (stepPhase33 cfg) := by
  unfold stepPhase33
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step33Outer cfg F

lemma stepPhase33_eqeucl [DecidableEq RelSym] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (heq : cfg.hasEq = true)
    (hc : c ∈ stepPhase33 cfg n) {a b d : Ind} (hab : .eq a b ∈ n.seq.antEF)
    (had : .eq a d ∈ n.seq.antEF) : .eq b d ∈ c.seq.antEF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 33 u v →
      .eq b d ∈ u.seq.antEF → .eq b d ∈ v.seq.antEF := fun hsp hm => pres_antEF hsp (by decide) hm
  unfold stepPhase33 at hc
  refine foldBranch_stepPres_ensures (fun F _ => validStep_step33Outer cfg F) _ (fun _ _ => hpres)
    hab (fun u hsp c' hc' => ?_) c hc
  unfold step33Outer at hc'
  have had_u : (.eq a d : ExtFormula CName RName Ind RelSym) ∈ u.seq.antEF :=
    pres_antEF hsp (by decide) had
  refine foldBranch_stepPres_ensures (fun G _ => validStep_step33Mid cfg a b G) _
    (fun _ _ => hpres) had_u (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hab' : (.eq a b : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF :=
    pres_antEF hsp' (by decide) (pres_antEF hsp (by decide) hab)
  have had' : (.eq a d : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF :=
    pres_antEF hsp' (by decide) had_u
  unfold step33Mid step33Inner at hc''
  simp only [↓reduceIte, heq, hab', had', decide_true, Bool.and_self, List.map_cons,
    List.map_nil, List.mem_singleton] at hc''
  subst hc''; simp [appendSeq_eq, seqEF_eq]

private def step34Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind) (C : CName)
    (u : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasEq && decide (.eq a b ∈ u.seq.antEF) && decide (⟨a, .atom C⟩ ∈ u.seq.antIF) then
    ([seqIF ⟨b, .atom C⟩].map (appendSeq u.seq)).map (mkNode u)
  else [u]

private def step34Mid [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind) :
    IntFormula CName RName Ind → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | ⟨a', .atom C⟩ => if a' = a then step34Inner cfg a b C else fun u => [u]
  | _ => fun u => [u]

private def step34Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .eq a b => fun u => foldBranch u.seq.antIF (step34Mid cfg a b) [u]
  | _ => fun u => [u]

private lemma validStep_step34Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind)
    (C : CName) : ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 34 (step34Inner cfg a b C) := by
  unfold step34Inner
  refine validStep_full
    (ok := fun u : SearchNode CName RName Ind RelSym =>
      cfg.hasEq && decide (.eq a b ∈ u.seq.antEF) && decide (⟨a, .atom C⟩ ∈ u.seq.antIF))
    (fun u hok hd => ?_) (fun u _ _ _ d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqIF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.eqrepli hok.1.1 (by simpa using hok.1.2) (by simpa using hok.2) d⟩
  · rw [List.mem_singleton.mp hd']; exact allowedIn_seqIF (by simp)

private lemma validStep_step34Mid [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind)
    (X : IntFormula CName RName Ind) : ValidStep cfg 34 (step34Mid cfg a b X) := by
  unfold step34Mid; rcases X with ⟨a', P⟩; cases P with
  | atom C =>
    dsimp only; split_ifs
    · exact validStep_step34Inner cfg a b C
    · exact validStep_const cfg 34
  | _ => exact validStep_const cfg 34

private lemma validStep_step34Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 34 (step34Outer cfg F) := by
  unfold step34Outer; cases F with
  | eq a b =>
    exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step34Mid cfg a b X
  | _ => exact validStep_const cfg 34

/-- Phase 34 (`eqrepli`): apply atomic equality replacement `Rep_1(≈)` on antecedent IFs. -/
def stepPhase34 [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (step34Outer cfg) [n]

lemma validStep_stepPhase34 [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 34 (stepPhase34 cfg) := by
  unfold stepPhase34
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step34Outer cfg F

lemma stepPhase34_eqrepli [DecidableEq RelSym] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (heq : cfg.hasEq = true)
    (hc : c ∈ stepPhase34 cfg n) {a b : Ind} {C : CName}
    (hab : .eq a b ∈ n.seq.antEF) (ha : ⟨a, .atom C⟩ ∈ n.seq.antIF) :
    ⟨b, .atom C⟩ ∈ c.seq.antIF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 34 u v →
      ⟨b, .atom C⟩ ∈ u.seq.antIF → ⟨b, .atom C⟩ ∈ v.seq.antIF :=
    fun hsp hm => pres_antIF hsp (by decide) hm
  unfold stepPhase34 at hc
  refine foldBranch_stepPres_ensures (fun F _ => validStep_step34Outer cfg F) _ (fun _ _ => hpres)
    hab (fun u hsp c' hc' => ?_) c hc
  unfold step34Outer at hc'
  have ha_u : (⟨a, .atom C⟩ : IntFormula CName RName Ind) ∈ u.seq.antIF :=
    pres_antIF hsp (by decide) ha
  refine foldBranch_stepPres_ensures (fun X _ => validStep_step34Mid cfg a b X) _
    (fun _ _ => hpres) ha_u (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hab' : (.eq a b : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF :=
    pres_antEF hsp' (by decide) (pres_antEF hsp (by decide) hab)
  have ha' : (⟨a, .atom C⟩ : IntFormula CName RName Ind) ∈ u'.seq.antIF :=
    pres_antIF hsp' (by decide) ha_u
  unfold step34Mid step34Inner at hc''
  simp only [↓reduceIte, heq, hab', ha', decide_true, Bool.and_self, List.map_cons,
    List.map_nil, List.mem_singleton] at hc''
  subst hc''; simp [appendSeq_eq, seqIF_eq]

private def step35Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind)
    (F F' : ExtFormula CName RName Ind RelSym) (u : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasEq && decide (.eq a b ∈ u.seq.antEF) && decide (F ∈ u.seq.antEF) then
    ([seqEF F'].map (appendSeq u.seq)).map (mkNode u)
  else [u]

private def step35Mid [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind)
    (F : ExtFormula CName RName Ind RelSym) (u : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch (atomicReplacements a b F) (step35Inner cfg a b F) [u]

private def step35Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .eq a b => fun u => foldBranch u.seq.antEF (step35Mid cfg a b) [u]
  | _ => fun u => [u]

private lemma validStep_step35Inner [DecidableEq RelSym] (cfg : CalcSpec RelSym) (a b : Ind)
    (F F' : ExtFormula CName RName Ind RelSym) (hmem : F' ∈ atomicReplacements a b F) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 35 (step35Inner cfg a b F F') := by
  unfold step35Inner
  refine validStep_full
    (ok := fun u : SearchNode CName RName Ind RelSym =>
      cfg.hasEq && decide (.eq a b ∈ u.seq.antEF) && decide (F ∈ u.seq.antEF))
    (fun u hok hd => ?_) (fun u _ hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqEF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.eqreplii hok.1.1 (by simpa using hok.1.2) (by simpa using hok.2)
      (mem_atomicReplacements_iff.mp hmem) d⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; rw [List.mem_singleton.mp hd']
    exact allowedIn_seqEF (atomicReplacements_allowedIn (((allowedIn_iff u.seq).mp hb).1 F hok.2)
      hmem)

private lemma validStep_step35Outer [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 35 (step35Outer cfg F) := by
  unfold step35Outer; cases F with
  | eq a b =>
    exact foldProj_validStep (·.seq.antEF) fun _ G _ =>
      foldProj_validStep (fun _ => atomicReplacements a b G)
        fun _ G' hmem => validStep_step35Inner cfg a b G G' hmem
  | _ => exact validStep_const cfg 35

/-- Phase 35 (`eqreplii`): apply atomic equality replacement `Rep_2(≈)` on antecedent EFs. -/
def stepPhase35 [DecidableEq RelSym] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (step35Outer cfg) [n]

lemma validStep_stepPhase35 [DecidableEq RelSym] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 35 (stepPhase35 cfg) := by
  unfold stepPhase35
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step35Outer cfg F

lemma stepPhase35_eqreplii [DecidableEq RelSym] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (heq : cfg.hasEq = true)
    (hc : c ∈ stepPhase35 cfg n) {a b : Ind} {F F' : ExtFormula CName RName Ind RelSym}
    (hab : .eq a b ∈ n.seq.antEF) (hF : F ∈ n.seq.antEF)
    (hrep : ReplaceAtomicEF a b F F') : F' ∈ c.seq.antEF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 35 u v →
      F' ∈ u.seq.antEF → F' ∈ v.seq.antEF := fun hsp hm => pres_antEF hsp (by decide) hm
  unfold stepPhase35 at hc
  refine foldBranch_stepPres_ensures (fun G _ => validStep_step35Outer cfg G) _ (fun _ _ => hpres)
    hab (fun u hsp c' hc' => ?_) c hc
  unfold step35Outer at hc'
  have hF_u : F ∈ u.seq.antEF := pres_antEF hsp (by decide) hF
  refine foldBranch_stepPres_ensures (fun G _ =>
      foldProj_validStep (fun _ => atomicReplacements a b G)
        fun _ G' hmem => validStep_step35Inner cfg a b G G' hmem) _
    (fun _ _ => hpres) hF_u (fun u' hsp' c'' hc'' => ?_) c' hc'
  refine foldBranch_stepPres_ensures
    (fun G' hmem => validStep_step35Inner cfg a b F G' hmem) _
    (fun _ _ => hpres) (mem_atomicReplacements_iff.mpr hrep)
    (fun u'' hsp'' c''' hc''' => ?_) c'' hc''
  have hab' : (.eq a b : ExtFormula CName RName Ind RelSym) ∈ u''.seq.antEF :=
    pres_antEF hsp'' (by decide) (pres_antEF hsp' (by decide) (pres_antEF hsp (by decide) hab))
  have hF' : F ∈ u''.seq.antEF := pres_antEF hsp'' (by decide) (pres_antEF hsp' (by decide) hF_u)
  unfold step35Inner at hc'''
  simp only [heq, hab', hF', decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil,
    List.mem_singleton] at hc'''
  subst hc'''; simp [appendSeq_eq, seqEF_eq]

end EqualityReplacementPhases

private def step36Item (cfg : CalcSpec RelSym) (b : Ind)
    (u : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasNom then ([seqIF ⟨b, .nominal b⟩].map (appendSeq u.seq)).map (mkNode u) else [u]

private lemma validStep_step36Item (cfg : CalcSpec RelSym) (b : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 36 (step36Item cfg b) := by
  unfold step36Item
  refine validStep_full (ok := fun _ => cfg.hasNom) (fun u hok hd => ?_)
    (fun u _ _ hok d' hd' => ?_)
  · rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
    simp only [appendSeq_eq, seqIF_eq, List.singleton_append, ← Multiset.cons_coe] at d
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.nomlii hok d⟩
  · rw [List.mem_singleton.mp hd']; exact allowedIn_seqIF (by simpa using hok)

/-- Phase 36 (`nomlii`): introduce reflexive nominal assertions `b : {b}` for all seen `b`. -/
noncomputable def stepPhase36 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seen.toList (step36Item cfg) [n]

lemma validStep_stepPhase36 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 36 (stepPhase36 cfg) := by
  unfold stepPhase36
  exact foldProj_validStep (·.seen.toList) fun _ b _ => validStep_step36Item cfg b

lemma stepPhase36_nomlii {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hnom : cfg.hasNom = true) (hc : c ∈ stepPhase36 cfg n) {b : Ind} (hb : b ∈ n.seen) :
    ⟨b, .nominal b⟩ ∈ c.seq.antIF := by
  unfold stepPhase36 at hc
  refine foldBranch_stepPres_ensures (fun x _ => validStep_step36Item cfg x)
    (fun u => ⟨b, .nominal b⟩ ∈ u.seq.antIF) (fun _ _ hsp hm => pres_antIF hsp (by decide) hm)
    (Finset.mem_toList.mpr hb) (fun u _ c' hc' => ?_) c hc
  unfold step36Item at hc'
  simp only [hnom, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at hc'
  subst hc'; simp [appendSeq_eq, seqIF_eq]

variable [DecidableEq CName] [DecidableEq RName]

private def extr37 :
    StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym)
  | .ineq a b => some fun _ => [seqCE (.eq a b)] | _ => none
private def extr38 :
    StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym)
  | .ineq a b => some fun _ => [seqEF (.eq a b)] | _ => none

variable [DecidableEq RelSym]

private lemma validStep_step37Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 37 (delStep (·.antEF) delEFSeq (·.hasIneq) cfg extr37 F) := by
  refine validStep_delEFStep cfg 37 (·.hasIneq) extr37
    (fun F _ hF => by cases F <;> cases hF; rfl)
    (fun b F _ _ hineq hF hmem hd => ?_) (fun b F _ hwf _ hineq hF _ d' hd' => ?_) F
  · cases F with
    | ineq a b' =>
      cases hF; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delEFSeq_eq, seqCE_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_antEF_erase hmem (Deriv.ineql hineq d)⟩
    | _ => cases hF
  · cases F <;> cases hF; rw [List.mem_singleton.mp hd']
    exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_eq] using hwf.ineq_eq hineq)

/-- Phase 37 (`ineql`): decompose antecedent inequalities `a ≉ b` into `a ≈ b` in `conEF`. -/
def stepPhase37 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (delStep (·.antEF) delEFSeq (·.hasIneq) cfg extr37) [n]

lemma validStep_stepPhase37 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 37 (stepPhase37 cfg) := by
  unfold stepPhase37
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step37Item cfg F

lemma stepPhase37_ineql {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hineq : cfg.hasIneq = true) (hc : c ∈ stepPhase37 cfg n) {a b : Ind}
    (hf : .ineq a b ∈ n.seq.antEF) : .eq a b ∈ c.seq.conEF := by
  unfold stepPhase37 at hc
  refine foldBranch_del_pres_ensures (·.seq.antEF) (validStep_step37Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delEFSeq_eq] using count_append_erase_ge _ _ x z)
      (·.hasIneq) cfg extr37)
    (fun u => .eq a b ∈ u.seq.conEF) (fun _ _ hsp hm => pres_conEF hsp (by decide) hm)
    hf (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr37) rfl hineq hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delEFSeq_eq, seqCE_eq]

private lemma validStep_step38Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 38 (delStep (·.conEF) delCESeq (·.hasIneq) cfg extr38 F) := by
  refine validStep_delCEStep cfg 38 (·.hasIneq) extr38
    (fun F _ hF => by cases F <;> cases hF; rfl)
    (fun b F _ _ hineq hF hmem hd => ?_) (fun b F _ hwf _ hineq hF _ d' hd' => ?_) F
  · cases F with
    | ineq a b' =>
      cases hF; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCESeq_eq, seqEF_eq, List.nil_append, List.singleton_append,
        ← Multiset.cons_coe] at d
      rw [derivable_def]; exact ⟨deriv_conEF_erase hmem (Deriv.ineqr hineq d)⟩
    | _ => cases hF
  · cases F <;> cases hF; rw [List.mem_singleton.mp hd']
    exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_eq] using hwf.ineq_eq hineq)

/-- Phase 38 (`ineqr`): decompose consequent inequalities `a ≉ b` into `a ≈ b` in `antEF`. -/
def stepPhase38 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conEF (delStep (·.conEF) delCESeq (·.hasIneq) cfg extr38) [n]

lemma validStep_stepPhase38 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 38 (stepPhase38 cfg) := by
  unfold stepPhase38
  exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step38Item cfg F

lemma stepPhase38_ineqr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hineq : cfg.hasIneq = true) (hc : c ∈ stepPhase38 cfg n) {a b : Ind}
    (hf : .ineq a b ∈ n.seq.conEF) : .eq a b ∈ c.seq.antEF := by
  unfold stepPhase38 at hc
  refine foldBranch_del_pres_ensures (·.seq.conEF) (validStep_step38Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCESeq_eq] using count_append_erase_ge _ _ x z)
      (·.hasIneq) cfg extr38)
    (fun u => .eq a b ∈ u.seq.antEF) (fun _ _ hsp hm => pres_antEF hsp (by decide) hm)
    hf (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr38) rfl hineq hmem hc'
  rw [List.mem_singleton.mp hd]; simp [delCESeq_eq, seqEF_eq]

end EqualityAndInequalityPhases

end

end Papers.arxiv_2206_09020
