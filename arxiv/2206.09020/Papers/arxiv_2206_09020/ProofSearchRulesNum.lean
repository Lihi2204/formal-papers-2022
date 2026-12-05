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
# Proof-Search Rule Steps (Phases 24–31: Qualified and Unqualified Number Restrictions)

Deterministic fair proof-search phase steps `stepPhase24` through `stepPhase31` implementing
qualified number restrictions (`qAtMostL`, `qAtLeastR`, `qAtMostR`, `qAtLeastL`) and unqualified
number restrictions (`uAtMostL`, `uAtLeastR`, `uAtMostR`, `uAtLeastL`), together with `ValidStep`
soundness/invariant proofs and one-step saturation postconditions.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling in the
  deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section NumberRestrictionPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

private def numEqBranches {m : ℕ} (bs : Fin m → Ind) :
    List (ListSequent CName RName Ind RelSym) :=
  (ltPairs m).map fun p => seqEF (.eq (bs p.1.1) (bs p.1.2))

private def qualNumBranches (P : Concept CName RName Ind) {m : ℕ} (bs : Fin m → Ind) :
    List (ListSequent CName RName Ind RelSym) :=
  ((List.finRange m).map fun i => seqCF ⟨bs i, P⟩) ++ numEqBranches bs

private lemma allowedIn_numEqBranches {cfg : CalcSpec RelSym} (heq : cfg.hasEq = true)
    {m : ℕ} (bs : Fin m → Ind) :
    ∀ d ∈ (numEqBranches (CName := CName) (RName := RName) (RelSym := RelSym) bs),
      d.toSequent.AllowedIn cfg := by
  intro d hd
  simp only [numEqBranches, List.mem_map] at hd
  rcases hd with ⟨p, _, rfl⟩
  exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_eq] using heq)

private lemma allowedIn_qualNumBranches {cfg : CalcSpec RelSym} (heq : cfg.hasEq = true)
    {P : Concept CName RName Ind} (hP : P.AllowedIn cfg) {m : ℕ} (bs : Fin m → Ind) :
    ∀ d ∈ (qualNumBranches (RelSym := RelSym) P bs), d.toSequent.AllowedIn cfg := by
  intro d hd
  rcases List.mem_append.mp hd with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
    exact allowedIn_seqCF (by simpa using hP)
  · exact allowedIn_numEqBranches heq bs d h2

private lemma role_ofFn_allowedIn {cfg : CalcSpec RelSym} {r : Role RName} (hr : r.AllowedIn cfg)
    {a : Ind} {m : ℕ} (f : Fin m → Ind) :
    ∀ F ∈ (List.ofFn fun i => (.role r a (f i) : ExtFormula CName RName Ind RelSym)),
      F.AllowedIn cfg := by
  intro F hF; rcases List.mem_ofFn.mp hF with ⟨i, rfl⟩; simpa using hr

private lemma int_ofFn_allowedIn {cfg : CalcSpec RelSym} {P : Concept CName RName Ind}
    (hP : P.AllowedIn cfg) {m : ℕ} (f : Fin m → Ind) :
    ∀ X ∈ (List.ofFn fun i => (⟨f i, P⟩ : IntFormula CName RName Ind)), X.AllowedIn cfg := by
  intro X hX; rcases List.mem_ofFn.mp hX with ⟨i, rfl⟩; simpa using hP

private lemma allowedIn_numConcept {cfg : CalcSpec RelSym} {P : Concept CName RName Ind}
    (h : (cfg.hasQualNum = true ∧ P.AllowedIn cfg) ∨
      (cfg.hasUnqualNum = true ∧ P = .top)) : P.AllowedIn cfg := by
  rcases h with ⟨_, hP⟩ | ⟨_, rfl⟩
  · exact hP
  · simp

private lemma pres_qualNumGoal {p : ℕ} (hpCF : p ∉ [1, 3, 5, 11, 26, 30, 43])
    (hpEF : p ∉ [14, 37, 39]) {P : Concept CName RName Ind} {m : ℕ} {bs : Fin m → Ind}
    {cfg : CalcSpec RelSym} {u v : SearchNode CName RName Ind RelSym} (hsp : StepPres cfg p u v)
    (hp : (∃ i, ⟨bs i, P⟩ ∈ u.seq.conIF) ∨ (∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ u.seq.antEF)) :
    (∃ i, ⟨bs i, P⟩ ∈ v.seq.conIF) ∨ (∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ v.seq.antEF) :=
  hp.elim (fun ⟨i, hi⟩ => .inl ⟨i, pres_conIF hsp hpCF hi⟩)
    (fun ⟨i, j, hij, heq⟩ => .inr ⟨i, j, hij, pres_antEF hsp hpEF heq⟩)

variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]

private lemma count_ge_delCFStep (g : CalcSpec RelSym → Bool) (cfg : CalcSpec RelSym)
    (extr : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)) (x b c)
    (hc : c ∈ delStep (·.conIF) delCFSeq g cfg extr x b) (z) :
    (if z = x then List.count z b.seq.conIF - 1 else List.count z b.seq.conIF) ≤
      List.count z c.seq.conIF :=
  count_ge_delStep (fun _ _ _ _ => by simpa [delCFSeq_eq] using count_append_erase_ge _ _ _ _)
    g cfg extr x b c hc z

private lemma count_ge_delIFStep (g : CalcSpec RelSym → Bool) (cfg : CalcSpec RelSym)
    (extr : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)) (x b c)
    (hc : c ∈ delStep (·.antIF) delIFSeq g cfg extr x b) (z) :
    (if z = x then List.count z b.seq.antIF - 1 else List.count z b.seq.antIF) ≤
      List.count z c.seq.antIF :=
  count_ge_delStep (fun _ _ _ _ => by simpa [delIFSeq_eq] using count_append_erase_ge _ _ _ _)
    g cfg extr x b c hc z

section NonDeletingNum

variable [DecidableEq RelSym]

private def step24Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (P : Concept CName RName Ind) (bs : Fin (m + 1) → Ind)
    (b : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasQualNum && decide (⟨a, .atMost m r P⟩ ∈ b.seq.antIF) &&
      (List.finRange (m + 1)).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)) then
    ((qualNumBranches P bs).map (appendSeq b.seq)).map (mkNode b)
  else [b]

private def step24Outer (cfg : CalcSpec RelSym) :
    IntFormula CName RName Ind → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | ⟨a, .atMost m r P⟩ => fun b =>
    foldBranch (allTuples (roleTargets b.seq.antEF r a) (m + 1)) (step24Inner cfg m r a P) [b]
  | _ => fun b => [b]

private lemma validStep_step24Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (P : Concept CName RName Ind) (bs : Fin (m + 1) → Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 24 (step24Inner cfg m r a P bs) := by
  unfold step24Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      cfg.hasQualNum && decide (⟨a, .atMost m r P⟩ ∈ b.seq.antIF) &&
        (List.finRange (m + 1)).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)))
    (fun b hok hd => ?_) (fun b hwf hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies] at hok
    have d₁ : (i : Fin (m + 1)) →
        Deriv cfg (⟨↑b.seq.antEF, ↑b.seq.antIF, ⟨bs i, P⟩ ::ₘ ↑b.seq.conIF, ↑b.seq.conEF⟩ :
          Sequent CName RName Ind RelSym) := fun i => by
      simpa [appendSeq_eq, seqCF_eq] using Classical.choice (getDeriv (hd (seqCF ⟨bs i, P⟩)
        (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
    have d₂ : (i j : Fin (m + 1)) → i < j →
        Deriv cfg (⟨.eq (bs i) (bs j) ::ₘ ↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF,
          ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := fun i j hij => by
      simpa [appendSeq_eq, seqEF_eq] using Classical.choice (getDeriv
        (hd (seqEF (.eq (bs i) (bs j)))
          (List.mem_append_right _ (List.mem_map.mpr ⟨⟨(i, j), hij⟩, mem_ltPairs hij, rfl⟩))))
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.qAtMostL hok.1.1 (fun i => by simpa using hok.2 i) (by simpa using hok.1.2)
      d₁ d₂⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hallow := ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .atMost m r P⟩ hok.1.2
    simp only [IntFormula.allowedIn_def, Concept.allowedIn_atMost] at hallow
    exact allowedIn_qualNumBranches (hwf.qualNum_eq hok.1.1) (allowedIn_numConcept hallow.2)
      bs d' hd'

private lemma validStep_step24Outer (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) : ValidStep cfg 24 (step24Outer cfg X) := by
  unfold step24Outer; rcases X with ⟨a, C⟩; cases C with
  | atMost m r P => exact foldProj_validStep _ fun _ bs _ => validStep_step24Inner cfg m r a P bs
  | _ => exact validStep_const cfg 24

/-- Phase 24 (`qAtMostL`): apply left qualified at-most rule across seen role-target tuples. -/
def stepPhase24 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (step24Outer cfg) [n]

lemma validStep_stepPhase24 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 24 (stepPhase24 cfg) := by
  unfold stepPhase24
  exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step24Outer cfg X

lemma stepPhase24_qAtMostL {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hqual : cfg.hasQualNum = true) (hc : c ∈ stepPhase24 cfg n) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} {bs : Fin (m + 1) → Ind}
    (hx : ⟨a, .atMost m r P⟩ ∈ n.seq.antIF) (hr : ∀ i, .role r a (bs i) ∈ n.seq.antEF) :
    (∃ i, ⟨bs i, P⟩ ∈ c.seq.conIF) ∨ (∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ c.seq.antEF) := by
  let Q : SearchNode CName RName Ind RelSym → Prop := fun u =>
    (∃ i, ⟨bs i, P⟩ ∈ u.seq.conIF) ∨ (∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ u.seq.antEF)
  unfold stepPhase24 at hc
  refine foldBranch_stepPres_ensures (fun X _ => validStep_step24Outer cfg X) Q
    (fun _ _ hsp => pres_qualNumGoal (by decide) (by decide) hsp) hx (fun u hsp c' hc' => ?_) c hc
  unfold step24Outer at hc'
  have hr_u := fun i => pres_antEF hsp (by decide) (hr i)
  refine foldBranch_stepPres_ensures (fun g _ => validStep_step24Inner cfg m r a P g) Q
    (fun _ _ hsp => pres_qualNumGoal (by decide) (by decide) hsp)
    ((mem_allTuples_iff _ bs).mpr fun i => mem_roleTargets_iff.mpr (hr_u i))
    (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hx' := pres_antIF hsp' (by decide) (pres_antIF hsp (by decide) hx)
  have hall : (List.finRange (m + 1)).all (fun i =>
      decide ((.role r a (bs i) : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF)) = true :=
    List.all_eq_true.mpr fun i _ => decide_eq_true_eq.mpr (pres_antEF hsp' (by decide) (hr_u i))
  unfold step24Inner at hc''
  simp only [hqual, hx', decide_true, hall, Bool.and_self, ite_true, List.mem_map] at hc''
  rcases hc'' with ⟨_, ⟨d', hd', rfl⟩, rfl⟩
  rcases List.mem_append.mp hd' with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; exact .inl ⟨i, by simp [appendSeq_eq, seqCF_eq]⟩
  · rcases List.mem_map.mp h2 with ⟨p, _, rfl⟩
    exact .inr ⟨p.1.1, p.1.2, p.2, by simp [appendSeq_eq, seqEF_eq]⟩

private def step25Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (P : Concept CName RName Ind) (bs : Fin m → Ind)
    (b : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasQualNum && decide (⟨a, .atLeast m r P⟩ ∈ b.seq.conIF) &&
      (List.finRange m).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)) then
    ((qualNumBranches P bs).map (appendSeq b.seq)).map (mkNode b)
  else [b]

private def step25Outer (cfg : CalcSpec RelSym) :
    IntFormula CName RName Ind → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | ⟨a, .atLeast m r P⟩ => fun b =>
    foldBranch (allTuples (roleTargets b.seq.antEF r a) m) (step25Inner cfg m r a P) [b]
  | _ => fun b => [b]

private lemma validStep_step25Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (P : Concept CName RName Ind) (bs : Fin m → Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 25 (step25Inner cfg m r a P bs) := by
  unfold step25Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      cfg.hasQualNum && decide (⟨a, .atLeast m r P⟩ ∈ b.seq.conIF) &&
        (List.finRange m).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)))
    (fun b hok hd => ?_) (fun b hwf hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies] at hok
    have d₁ : (i : Fin m) →
        Deriv cfg (⟨↑b.seq.antEF, ↑b.seq.antIF, ⟨bs i, P⟩ ::ₘ ↑b.seq.conIF, ↑b.seq.conEF⟩ :
          Sequent CName RName Ind RelSym) := fun i => by
      simpa [appendSeq_eq, seqCF_eq] using Classical.choice (getDeriv (hd (seqCF ⟨bs i, P⟩)
        (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
    have d₂ : (i j : Fin m) → i < j →
        Deriv cfg (⟨.eq (bs i) (bs j) ::ₘ ↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF,
          ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := fun i j hij => by
      simpa [appendSeq_eq, seqEF_eq] using Classical.choice (getDeriv
        (hd (seqEF (.eq (bs i) (bs j)))
          (List.mem_append_right _ (List.mem_map.mpr ⟨⟨(i, j), hij⟩, mem_ltPairs hij, rfl⟩))))
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.qAtLeastR hok.1.1 (fun i => by simpa using hok.2 i) (by simpa using hok.1.2)
      d₁ d₂⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hallow := ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .atLeast m r P⟩ hok.1.2
    simp only [IntFormula.allowedIn_def, Concept.allowedIn_atLeast] at hallow
    exact allowedIn_qualNumBranches (hwf.qualNum_eq hok.1.1) (allowedIn_numConcept hallow.2)
      bs d' hd'

private lemma validStep_step25Outer (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) : ValidStep cfg 25 (step25Outer cfg X) := by
  unfold step25Outer; rcases X with ⟨a, C⟩; cases C with
  | atLeast m r P => exact foldProj_validStep _ fun _ bs _ => validStep_step25Inner cfg m r a P bs
  | _ => exact validStep_const cfg 25

/-- Phase 25 (`qAtLeastR`): apply right qualified at-least rule across role-target tuples. -/
def stepPhase25 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (step25Outer cfg) [n]

lemma validStep_stepPhase25 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 25 (stepPhase25 cfg) := by
  unfold stepPhase25
  exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step25Outer cfg X

lemma stepPhase25_qAtLeastR {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hqual : cfg.hasQualNum = true) (hc : c ∈ stepPhase25 cfg n) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} {bs : Fin m → Ind}
    (hx : ⟨a, .atLeast m r P⟩ ∈ n.seq.conIF) (hr : ∀ i, .role r a (bs i) ∈ n.seq.antEF) :
    (∃ i, ⟨bs i, P⟩ ∈ c.seq.conIF) ∨ (∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ c.seq.antEF) := by
  let Q : SearchNode CName RName Ind RelSym → Prop := fun u =>
    (∃ i, ⟨bs i, P⟩ ∈ u.seq.conIF) ∨ (∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ u.seq.antEF)
  unfold stepPhase25 at hc
  refine foldBranch_stepPres_ensures (fun X _ => validStep_step25Outer cfg X) Q
    (fun _ _ hsp => pres_qualNumGoal (by decide) (by decide) hsp) hx (fun u hsp c' hc' => ?_) c hc
  unfold step25Outer at hc'
  have hr_u := fun i => pres_antEF hsp (by decide) (hr i)
  refine foldBranch_stepPres_ensures (fun g _ => validStep_step25Inner cfg m r a P g) Q
    (fun _ _ hsp => pres_qualNumGoal (by decide) (by decide) hsp)
    ((mem_allTuples_iff _ bs).mpr fun i => mem_roleTargets_iff.mpr (hr_u i))
    (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hx' := pres_conIF hsp' (by decide) (pres_conIF hsp (by decide) hx)
  have hall : (List.finRange m).all (fun i =>
      decide ((.role r a (bs i) : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF)) = true :=
    List.all_eq_true.mpr fun i _ => decide_eq_true_eq.mpr (pres_antEF hsp' (by decide) (hr_u i))
  unfold step25Inner at hc''
  simp only [hqual, hx', decide_true, hall, Bool.and_self, ite_true, List.mem_map] at hc''
  rcases hc'' with ⟨_, ⟨d', hd', rfl⟩, rfl⟩
  rcases List.mem_append.mp hd' with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; exact .inl ⟨i, by simp [appendSeq_eq, seqCF_eq]⟩
  · rcases List.mem_map.mp h2 with ⟨p, _, rfl⟩
    exact .inr ⟨p.1.1, p.1.2, p.2, by simp [appendSeq_eq, seqEF_eq]⟩

end NonDeletingNum

section QualifiedDeletingNum

variable [Infinite Ind]

private noncomputable def extr26 :
    StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .atMost m r P⟩ => some fun b =>
    let f := chooseFreshTuple b.seen (m + 1)
    [⟨List.ofFn fun i => .role r a (f i), List.ofFn fun i => ⟨f i, P⟩, [], ltEqList f⟩]
  | _ => none

private lemma validStep_step26Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 26 (delStep (·.conIF) delCFSeq (·.hasQualNum) cfg extr26 X) := by
  refine validStep_delCFStep cfg 26 (·.hasQualNum) extr26
    (fun hqual X _ hX => by
      rcases X with ⟨_, C⟩; cases C <;> cases hX; simp [delPhaseConIF_def, hqual])
    (fun b X _ hbs hqual hX hmem hd => ?_)
    (fun b X _ hwf hb hqual hX hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | atMost m r P =>
      cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCFSeq_eq, List.nil_append, ← Multiset.coe_add] at d
      have hfresh : ∀ i, chooseFreshTuple b.seen (m + 1) i ∉ indsSequent (⟨↑b.seq.antEF,
          ↑b.seq.antIF, ⟨a, .atMost m r P⟩ ::ₘ ↑(b.seq.conIF.erase ⟨a, .atMost m r P⟩),
          ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_conIF hmem]
        exact fun i h => chooseFreshTuple_notMem b.seen (m + 1) i (hbs h)
      rw [derivable_def]; exact ⟨deriv_conIF_erase hmem (Deriv.qAtMostR hqual
        (chooseFreshTuple_injective b.seen (m + 1)) hfresh d)⟩
    | _ => cases hX
  · rcases X with ⟨a, C⟩; cases C with
    | atMost m r P =>
      cases hX; rw [List.mem_singleton.mp hd']
      have hallow := ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .atMost m r P⟩ hmem
      simp only [IntFormula.allowedIn_def, Concept.allowedIn_atMost] at hallow
      exact allowedIn_single (role_ofFn_allowedIn hallow.1 _)
        (int_ofFn_allowedIn (allowedIn_numConcept hallow.2) _)
        (by simp) (ltEqList_allowedIn (hwf.qualNum_eq hqual) _)
    | _ => cases hX

/-- Phase 26 (`qAtMostR`): decompose consequent qualified at-most formulae with fresh tuples. -/
noncomputable def stepPhase26 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (delStep (·.conIF) delCFSeq (·.hasQualNum) cfg extr26) [n]

lemma validStep_stepPhase26 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 26 (stepPhase26 cfg) := by
  unfold stepPhase26
  exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step26Item cfg X

lemma stepPhase26_qAtMostR {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hqual : cfg.hasQualNum = true) (hc : c ∈ stepPhase26 cfg n) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} (hx : ⟨a, .atMost m r P⟩ ∈ n.seq.conIF) :
    ∃ b : Fin (m + 1) → Ind,
      (∀ i, b i ∈ c.seen ∧ .role r a (b i) ∈ c.seq.antEF ∧ ⟨b i, P⟩ ∈ c.seq.antIF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ c.seq.conEF) := by
  unfold stepPhase26 at hc
  refine foldBranch_del_pres_ensures (·.seq.conIF) (validStep_step26Item cfg)
    (count_ge_delCFStep (·.hasQualNum) cfg extr26)
    (fun u => ∃ b : Fin (m + 1) → Ind,
      (∀ i, b i ∈ u.seen ∧ .role r a (b i) ∈ u.seq.antEF ∧ ⟨b i, P⟩ ∈ u.seq.antIF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ u.seq.conEF))
    (fun _ _ hsp ⟨b, hb1, hb2⟩ => ⟨b, fun i => ⟨hsp.seen_sub (hb1 i).1,
      pres_antEF hsp (by decide) (hb1 i).2.1, pres_antIF hsp (by decide) (hb1 i).2.2⟩,
      fun i j hij => pres_conEF hsp (by decide) (hb2 i j hij)⟩)
    hx (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr26) rfl hqual hmem hc'
  rw [List.mem_singleton.mp hd]
  refine ⟨chooseFreshTuple u.seen (m + 1), fun i => ⟨Finset.mem_union_right _ ?_, ?_, ?_⟩, ?_⟩
  · rw [toSequent_eq, mem_indsSequent_iff]
    exact .inl ⟨.role r a (chooseFreshTuple u.seen (m + 1) i),
      by simp only [delCFSeq_eq]; exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩),
      by simp⟩
  · simp only [mkNode_seq, delCFSeq_eq]; exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · simp only [mkNode_seq, delCFSeq_eq]; exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro i j hij; simp only [mkNode_seq, delCFSeq_eq, List.mem_append, mem_ltEqList_iff]
    exact .inl ⟨i, j, hij, rfl⟩

private noncomputable def extr27 :
    StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .atLeast m r P⟩ => some fun b =>
    let f := chooseFreshTuple b.seen m
    [⟨List.ofFn fun i => .role r a (f i), List.ofFn fun i => ⟨f i, P⟩, [], ltEqList f⟩]
  | _ => none

private lemma validStep_step27Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 27 (delStep (·.antIF) delIFSeq (·.hasQualNum) cfg extr27 X) := by
  refine validStep_delIFStep cfg 27 (·.hasQualNum) extr27
    (fun hqual X _ hX => by
      rcases X with ⟨_, C⟩; cases C <;> cases hX; simp [delPhaseAntIF_def, hqual])
    (fun b X _ hbs hqual hX hmem hd => ?_)
    (fun b X _ hwf hb hqual hX hmem d' hd' => ?_) X
  · rcases X with ⟨a, C⟩; cases C with
    | atLeast m r P =>
      cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delIFSeq_eq, List.nil_append, ← Multiset.coe_add] at d
      have hfresh : ∀ i, chooseFreshTuple b.seen m i ∉ indsSequent (⟨↑b.seq.antEF,
          ⟨a, .atLeast m r P⟩ ::ₘ ↑(b.seq.antIF.erase ⟨a, .atLeast m r P⟩), ↑b.seq.conIF,
          ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_antIF hmem]
        exact fun i h => chooseFreshTuple_notMem b.seen m i (hbs h)
      rw [derivable_def]; exact ⟨deriv_antIF_erase hmem (Deriv.qAtLeastL hqual
        (chooseFreshTuple_injective b.seen m) hfresh d)⟩
    | _ => cases hX
  · rcases X with ⟨a, C⟩; cases C with
    | atLeast m r P =>
      cases hX; rw [List.mem_singleton.mp hd']
      have hallow := ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .atLeast m r P⟩ hmem
      simp only [IntFormula.allowedIn_def, Concept.allowedIn_atLeast] at hallow
      exact allowedIn_single (role_ofFn_allowedIn hallow.1 _)
        (int_ofFn_allowedIn (allowedIn_numConcept hallow.2) _)
        (by simp) (ltEqList_allowedIn (hwf.qualNum_eq hqual) _)
    | _ => cases hX

/-- Phase 27 (`qAtLeastL`): decompose antecedent qualified at-least formulae with fresh tuples. -/
noncomputable def stepPhase27 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (delStep (·.antIF) delIFSeq (·.hasQualNum) cfg extr27) [n]

lemma validStep_stepPhase27 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 27 (stepPhase27 cfg) := by
  unfold stepPhase27
  exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step27Item cfg X

lemma stepPhase27_qAtLeastL {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hqual : cfg.hasQualNum = true) (hc : c ∈ stepPhase27 cfg n) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} (hx : ⟨a, .atLeast m r P⟩ ∈ n.seq.antIF) :
    ∃ b : Fin m → Ind,
      (∀ i, b i ∈ c.seen ∧ .role r a (b i) ∈ c.seq.antEF ∧ ⟨b i, P⟩ ∈ c.seq.antIF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ c.seq.conEF) := by
  unfold stepPhase27 at hc
  have hcnt :=
    count_ge_delIFStep (CName := CName) (RName := RName) (Ind := Ind) (·.hasQualNum) cfg extr27
  obtain ⟨b, hb1, hb2⟩ := foldBranch_del_ensures (·.seq.antIF) (validStep_step27Item cfg) hcnt
    (fun rem u => ∃ b : Fin m → Ind,
      (∀ i, b i ∈ u.seen ∧ .role r a (b i) ∈ u.seq.antEF ∧
        List.count ⟨b i, P⟩ rem < List.count ⟨b i, P⟩ u.seq.antIF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ u.seq.conEF))
    (fun _ _ _ _ hsp hc' ⟨b, hb1, hb2⟩ => ⟨b, fun i => ⟨hsp.seen_sub (hb1 i).1,
      pres_antEF hsp (by decide) (hb1 i).2.1, count_lt_pres hcnt hc' (hb1 i).2.2⟩,
      fun i j hij => pres_conEF hsp (by decide) (hb2 i j hij)⟩)
    hx (fun xs u hmem hinv c' hc' => by
      obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr27) rfl hqual hmem hc'
      rw [List.mem_singleton.mp hd]
      refine ⟨chooseFreshTuple u.seen m, fun i => ?_, fun i j hij => ?_⟩
      · refine ⟨Finset.mem_union_right _ ?_, by simp [delIFSeq_eq], ?_⟩
        · rw [toSequent_eq, mem_indsSequent_iff]
          exact .inl ⟨.role r a (chooseFreshTuple u.seen m i), by simp [delIFSeq_eq], by simp⟩
        · simp only [mkNode_seq, delIFSeq_eq]
          exact count_lt_mem_append_erase (List.mem_ofFn.mpr ⟨i, rfl⟩) (by simp) hinv
      · simp only [mkNode_seq, delIFSeq_eq, List.mem_append, mem_ltEqList_iff]
        exact .inl ⟨i, j, hij, rfl⟩) c hc
  exact ⟨b, fun i => ⟨(hb1 i).1, (hb1 i).2.1,
    List.count_pos_iff.mp (by simpa using (hb1 i).2.2)⟩, hb2⟩

end QualifiedDeletingNum

section NonDeletingUnqual

variable [DecidableEq RelSym]

private def step28Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (bs : Fin (m + 1) → Ind) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasUnqualNum && decide (⟨a, .atMost m r .top⟩ ∈ b.seq.antIF) &&
      (List.finRange (m + 1)).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)) then
    ((numEqBranches bs).map (appendSeq b.seq)).map (mkNode b)
  else [b]

private def step28Outer (cfg : CalcSpec RelSym) :
    IntFormula CName RName Ind → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | ⟨a, .atMost m r .top⟩ => fun b =>
    foldBranch (allTuples (roleTargets b.seq.antEF r a) (m + 1)) (step28Inner cfg m r a) [b]
  | _ => fun b => [b]

private lemma validStep_step28Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (bs : Fin (m + 1) → Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 28 (step28Inner cfg m r a bs) := by
  unfold step28Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      cfg.hasUnqualNum && decide (⟨a, .atMost m r .top⟩ ∈ b.seq.antIF) &&
        (List.finRange (m + 1)).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)))
    (fun b hok hd => ?_) (fun b hwf _ hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies] at hok
    have d : (i j : Fin (m + 1)) → i < j →
        Deriv cfg (⟨.eq (bs i) (bs j) ::ₘ ↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF,
          ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := fun i j hij => by
      simpa [appendSeq_eq, seqEF_eq] using Classical.choice (getDeriv
        (hd (seqEF (.eq (bs i) (bs j)))
          (List.mem_map.mpr ⟨⟨(i, j), hij⟩, mem_ltPairs hij, rfl⟩)))
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.uAtMostL hok.1.1 (fun i => by simpa using hok.2 i) (by simpa using hok.1.2) d⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact allowedIn_numEqBranches (hwf.unqualNum_eq hok.1.1) bs d' hd'

private lemma validStep_step28Outer (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) : ValidStep cfg 28 (step28Outer cfg X) := by
  unfold step28Outer; rcases X with ⟨a, C⟩; cases C with
  | atMost m r P => cases P with
    | top => exact foldProj_validStep _ fun _ bs _ => validStep_step28Inner cfg m r a bs
    | _ => exact validStep_const cfg 28
  | _ => exact validStep_const cfg 28

/-- Phase 28 (`uAtMostL`): apply left unqualified at-most rule across role-target tuples. -/
def stepPhase28 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF (step28Outer cfg) [n]

lemma validStep_stepPhase28 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 28 (stepPhase28 cfg) := by
  unfold stepPhase28
  exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step28Outer cfg X

lemma stepPhase28_uAtMostL {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hunqual : cfg.hasUnqualNum = true) (hc : c ∈ stepPhase28 cfg n) {a : Ind} {m : ℕ}
    {r : Role RName} {bs : Fin (m + 1) → Ind} (hx : ⟨a, .atMost m r .top⟩ ∈ n.seq.antIF)
    (hr : ∀ i, .role r a (bs i) ∈ n.seq.antEF) :
    ∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ c.seq.antEF := by
  let Q : SearchNode CName RName Ind RelSym → Prop :=
    fun u => ∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ u.seq.antEF
  unfold stepPhase28 at hc
  refine foldBranch_stepPres_ensures (fun X _ => validStep_step28Outer cfg X) Q
    (fun _ _ hsp ⟨i, j, hij, heq⟩ => ⟨i, j, hij, pres_antEF hsp (by decide) heq⟩)
    hx (fun u hsp c' hc' => ?_) c hc
  unfold step28Outer at hc'
  have hr_u := fun i => pres_antEF hsp (by decide) (hr i)
  refine foldBranch_stepPres_ensures (fun g _ => validStep_step28Inner cfg m r a g) Q
    (fun _ _ hsp ⟨i, j, hij, heq⟩ => ⟨i, j, hij, pres_antEF hsp (by decide) heq⟩)
    ((mem_allTuples_iff _ bs).mpr fun i => mem_roleTargets_iff.mpr (hr_u i))
    (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hx' := pres_antIF hsp' (by decide) (pres_antIF hsp (by decide) hx)
  have hall : (List.finRange (m + 1)).all (fun i =>
      decide ((.role r a (bs i) : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF)) = true :=
    List.all_eq_true.mpr fun i _ => decide_eq_true_eq.mpr (pres_antEF hsp' (by decide) (hr_u i))
  unfold step28Inner at hc''
  simp only [hunqual, hx', decide_true, hall, Bool.and_self, ite_true, List.mem_map] at hc''
  rcases hc'' with ⟨_, ⟨d', hd', rfl⟩, rfl⟩
  rcases List.mem_map.mp hd' with ⟨p, _, rfl⟩; exact ⟨p.1.1, p.1.2, p.2, by simp [seqEF_eq]⟩

private def step29Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (bs : Fin m → Ind) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasUnqualNum && decide (⟨a, .atLeast m r .top⟩ ∈ b.seq.conIF) &&
      (List.finRange m).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)) then
    ((numEqBranches bs).map (appendSeq b.seq)).map (mkNode b)
  else [b]

private def step29Outer (cfg : CalcSpec RelSym) :
    IntFormula CName RName Ind → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | ⟨a, .atLeast m r .top⟩ => fun b =>
    foldBranch (allTuples (roleTargets b.seq.antEF r a) m) (step29Inner cfg m r a) [b]
  | _ => fun b => [b]

private lemma validStep_step29Inner (cfg : CalcSpec RelSym) (m : ℕ) (r : Role RName) (a : Ind)
    (bs : Fin m → Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 29 (step29Inner cfg m r a bs) := by
  unfold step29Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      cfg.hasUnqualNum && decide (⟨a, .atLeast m r .top⟩ ∈ b.seq.conIF) &&
        (List.finRange m).all (fun i => decide (.role r a (bs i) ∈ b.seq.antEF)))
    (fun b hok hd => ?_) (fun b hwf _ hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies] at hok
    have d : (i j : Fin m) → i < j →
        Deriv cfg (⟨.eq (bs i) (bs j) ::ₘ ↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF,
          ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := fun i j hij => by
      simpa [appendSeq_eq, seqEF_eq] using Classical.choice (getDeriv
        (hd (seqEF (.eq (bs i) (bs j)))
          (List.mem_map.mpr ⟨⟨(i, j), hij⟩, mem_ltPairs hij, rfl⟩)))
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.uAtLeastR hok.1.1 (fun i => by simpa using hok.2 i) (by simpa using hok.1.2) d⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact allowedIn_numEqBranches (hwf.unqualNum_eq hok.1.1) bs d' hd'

private lemma validStep_step29Outer (cfg : CalcSpec RelSym)
    (X : IntFormula CName RName Ind) : ValidStep cfg 29 (step29Outer cfg X) := by
  unfold step29Outer; rcases X with ⟨a, C⟩; cases C with
  | atLeast m r P => cases P with
    | top => exact foldProj_validStep _ fun _ bs _ => validStep_step29Inner cfg m r a bs
    | _ => exact validStep_const cfg 29
  | _ => exact validStep_const cfg 29

/-- Phase 29 (`uAtLeastR`): apply right unqualified at-least rule across role-target tuples. -/
def stepPhase29 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF (step29Outer cfg) [n]

lemma validStep_stepPhase29 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 29 (stepPhase29 cfg) := by
  unfold stepPhase29
  exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step29Outer cfg X

lemma stepPhase29_uAtLeastR {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hunqual : cfg.hasUnqualNum = true) (hc : c ∈ stepPhase29 cfg n) {a : Ind} {m : ℕ}
    {r : Role RName} {bs : Fin m → Ind} (hx : ⟨a, .atLeast m r .top⟩ ∈ n.seq.conIF)
    (hr : ∀ i, .role r a (bs i) ∈ n.seq.antEF) :
    ∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ c.seq.antEF := by
  let Q : SearchNode CName RName Ind RelSym → Prop :=
    fun u => ∃ i j, i < j ∧ .eq (bs i) (bs j) ∈ u.seq.antEF
  unfold stepPhase29 at hc
  refine foldBranch_stepPres_ensures (fun X _ => validStep_step29Outer cfg X) Q
    (fun _ _ hsp ⟨i, j, hij, heq⟩ => ⟨i, j, hij, pres_antEF hsp (by decide) heq⟩)
    hx (fun u hsp c' hc' => ?_) c hc
  unfold step29Outer at hc'
  have hr_u := fun i => pres_antEF hsp (by decide) (hr i)
  refine foldBranch_stepPres_ensures (fun g _ => validStep_step29Inner cfg m r a g) Q
    (fun _ _ hsp ⟨i, j, hij, heq⟩ => ⟨i, j, hij, pres_antEF hsp (by decide) heq⟩)
    ((mem_allTuples_iff _ bs).mpr fun i => mem_roleTargets_iff.mpr (hr_u i))
    (fun u' hsp' c'' hc'' => ?_) c' hc'
  have hx' := pres_conIF hsp' (by decide) (pres_conIF hsp (by decide) hx)
  have hall : (List.finRange m).all (fun i =>
      decide ((.role r a (bs i) : ExtFormula CName RName Ind RelSym) ∈ u'.seq.antEF)) = true :=
    List.all_eq_true.mpr fun i _ => decide_eq_true_eq.mpr (pres_antEF hsp' (by decide) (hr_u i))
  unfold step29Inner at hc''
  simp only [hunqual, hx', decide_true, hall, Bool.and_self, ite_true, List.mem_map] at hc''
  rcases hc'' with ⟨_, ⟨d', hd', rfl⟩, rfl⟩
  rcases List.mem_map.mp hd' with ⟨p, _, rfl⟩; exact ⟨p.1.1, p.1.2, p.2, by simp [seqEF_eq]⟩

end NonDeletingUnqual

section UnqualifiedDeletingNum

variable [Infinite Ind]

private noncomputable def extr30 :
    StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .atMost m r .top⟩ => some fun b =>
    let f := chooseFreshTuple b.seen (m + 1)
    [⟨List.ofFn fun i => .role r a (f i), [], [], ltEqList f⟩]
  | _ => none

private lemma validStep_step30Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 30
      (delStep (·.conIF) delCFSeq (fun c => c.hasUnqualNum && !c.hasQualNum) cfg extr30 X) := by
  refine validStep_delCFStep cfg 30 (fun c => c.hasUnqualNum && !c.hasQualNum) extr30
    (fun hguard X _ hX => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
      rcases X with ⟨_, C⟩; cases C with
      | atMost m r P => cases P <;> cases hX; simp [delPhaseConIF_def, hguard.2]
      | _ => cases hX)
    (fun b X _ hbs hguard hX hmem hd => ?_)
    (fun b X _ hwf hb hguard hX hmem d' hd' => ?_) X
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    rcases X with ⟨a, C⟩; cases C with
    | atMost m r P =>
      cases P <;> cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCFSeq_eq, List.nil_append, ← Multiset.coe_add] at d
      have hfresh : ∀ i, chooseFreshTuple b.seen (m + 1) i ∉ indsSequent (⟨↑b.seq.antEF,
          ↑b.seq.antIF, ⟨a, .atMost m r .top⟩ ::ₘ ↑(b.seq.conIF.erase ⟨a, .atMost m r .top⟩),
          ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_conIF hmem]
        exact fun i h => chooseFreshTuple_notMem b.seen (m + 1) i (hbs h)
      rw [derivable_def]; exact ⟨deriv_conIF_erase hmem (Deriv.uAtMostR hguard.1
        (chooseFreshTuple_injective b.seen (m + 1)) hfresh d)⟩
    | _ => cases hX
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    rcases X with ⟨a, C⟩; cases C with
    | atMost m r P =>
      cases P <;> cases hX; rw [List.mem_singleton.mp hd']
      have hallow := ((allowedIn_iff b.seq).mp hb).2.2.1 ⟨a, .atMost m r .top⟩ hmem
      simp only [IntFormula.allowedIn_def, Concept.allowedIn_atMost] at hallow
      exact allowedIn_single (role_ofFn_allowedIn hallow.1 _) (by simp) (by simp)
        (ltEqList_allowedIn (hwf.unqualNum_eq hguard.1) _)
    | _ => cases hX

/-- Phase 30 (`uAtMostR`): decompose consequent unqualified at-most formulae when `!hasQualNum`. -/
noncomputable def stepPhase30 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conIF
    (delStep (·.conIF) delCFSeq (fun c => c.hasUnqualNum && !c.hasQualNum) cfg extr30) [n]

lemma validStep_stepPhase30 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 30 (stepPhase30 cfg) := by
  unfold stepPhase30
  exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step30Item cfg X

lemma stepPhase30_uAtMostR {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hunqual : cfg.hasUnqualNum = true) (hnoq : cfg.hasQualNum = false)
    (hc : c ∈ stepPhase30 cfg n) {a : Ind} {m : ℕ} {r : Role RName}
    (hx : ⟨a, .atMost m r .top⟩ ∈ n.seq.conIF) :
    ∃ b : Fin (m + 1) → Ind,
      (∀ i, b i ∈ c.seen ∧ .role r a (b i) ∈ c.seq.antEF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ c.seq.conEF) := by
  unfold stepPhase30 at hc
  refine foldBranch_del_pres_ensures (·.seq.conIF) (validStep_step30Item cfg)
    (count_ge_delCFStep (fun c => c.hasUnqualNum && !c.hasQualNum) cfg extr30)
    (fun u => ∃ b : Fin (m + 1) → Ind,
      (∀ i, b i ∈ u.seen ∧ .role r a (b i) ∈ u.seq.antEF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ u.seq.conEF))
    (fun _ _ hsp ⟨b, hb1, hb2⟩ => ⟨b, fun i => ⟨hsp.seen_sub (hb1 i).1,
      pres_antEF hsp (by decide) (hb1 i).2⟩,
      fun i j hij => pres_conEF hsp (by decide) (hb2 i j hij)⟩)
    hx (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr30) rfl (by simp [hunqual, hnoq]) hmem hc'
  rw [List.mem_singleton.mp hd]
  refine ⟨chooseFreshTuple u.seen (m + 1), fun i => ⟨Finset.mem_union_right _ ?_, ?_⟩, ?_⟩
  · rw [toSequent_eq, mem_indsSequent_iff]
    exact .inl ⟨.role r a (chooseFreshTuple u.seen (m + 1) i),
      by simp only [delCFSeq_eq]; exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩),
      by simp⟩
  · simp only [mkNode_seq, delCFSeq_eq]; exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro i j hij; simp only [mkNode_seq, delCFSeq_eq, List.mem_append, mem_ltEqList_iff]
    exact .inl ⟨i, j, hij, rfl⟩

private noncomputable def extr31 :
    StepExtr CName RName Ind RelSym (IntFormula CName RName Ind)
  | ⟨a, .atLeast m r .top⟩ => some fun b =>
    let f := chooseFreshTuple b.seen m
    [⟨List.ofFn fun i => .role r a (f i), [], [], ltEqList f⟩]
  | _ => none

private lemma validStep_step31Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 31
      (delStep (·.antIF) delIFSeq (fun c => c.hasUnqualNum && !c.hasQualNum) cfg extr31 X) := by
  refine validStep_delIFStep cfg 31 (fun c => c.hasUnqualNum && !c.hasQualNum) extr31
    (fun hguard X _ hX => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
      rcases X with ⟨_, C⟩; cases C with
      | atLeast m r P => cases P <;> cases hX; simp [delPhaseAntIF_def, hguard.2]
      | _ => cases hX)
    (fun b X _ hbs hguard hX hmem hd => ?_)
    (fun b X _ hwf hb hguard hX hmem d' hd' => ?_) X
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    rcases X with ⟨a, C⟩; cases C with
    | atLeast m r P =>
      cases P <;> cases hX; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delIFSeq_eq, List.nil_append, ← Multiset.coe_add] at d
      have hfresh : ∀ i, chooseFreshTuple b.seen m i ∉ indsSequent (⟨↑b.seq.antEF,
          ⟨a, .atLeast m r .top⟩ ::ₘ ↑(b.seq.antIF.erase ⟨a, .atLeast m r .top⟩),
          ↑b.seq.conIF, ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_antIF hmem]
        exact fun i h => chooseFreshTuple_notMem b.seen m i (hbs h)
      rw [derivable_def]; exact ⟨deriv_antIF_erase hmem (Deriv.uAtLeastL hguard.1
        (chooseFreshTuple_injective b.seen m) hfresh d)⟩
    | _ => cases hX
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    rcases X with ⟨a, C⟩; cases C with
    | atLeast m r P =>
      cases P <;> cases hX; rw [List.mem_singleton.mp hd']
      have hallow := ((allowedIn_iff b.seq).mp hb).2.1 ⟨a, .atLeast m r .top⟩ hmem
      simp only [IntFormula.allowedIn_def, Concept.allowedIn_atLeast] at hallow
      exact allowedIn_single (role_ofFn_allowedIn hallow.1 _) (by simp) (by simp)
        (ltEqList_allowedIn (hwf.unqualNum_eq hguard.1) _)
    | _ => cases hX

/-- Phase 31 (`uAtLeastL`): decompose antecedent unqualified at-least formulae when `!hasQualNum`.
-/
noncomputable def stepPhase31 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antIF
    (delStep (·.antIF) delIFSeq (fun c => c.hasUnqualNum && !c.hasQualNum) cfg extr31) [n]

lemma validStep_stepPhase31 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 31 (stepPhase31 cfg) := by
  unfold stepPhase31
  exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step31Item cfg X

lemma stepPhase31_uAtLeastL {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hunqual : cfg.hasUnqualNum = true) (hnoq : cfg.hasQualNum = false)
    (hc : c ∈ stepPhase31 cfg n) {a : Ind} {m : ℕ} {r : Role RName}
    (hx : ⟨a, .atLeast m r .top⟩ ∈ n.seq.antIF) :
    ∃ b : Fin m → Ind,
      (∀ i, b i ∈ c.seen ∧ .role r a (b i) ∈ c.seq.antEF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ c.seq.conEF) := by
  unfold stepPhase31 at hc
  refine foldBranch_del_pres_ensures (·.seq.antIF) (validStep_step31Item cfg)
    (count_ge_delIFStep (fun c => c.hasUnqualNum && !c.hasQualNum) cfg extr31)
    (fun u => ∃ b : Fin m → Ind,
      (∀ i, b i ∈ u.seen ∧ .role r a (b i) ∈ u.seq.antEF) ∧
      (∀ i j, i < j → .eq (b i) (b j) ∈ u.seq.conEF))
    (fun _ _ hsp ⟨b, hb1, hb2⟩ => ⟨b, fun i => ⟨hsp.seen_sub (hb1 i).1,
      pres_antEF hsp (by decide) (hb1 i).2⟩,
      fun i j hij => pres_conEF hsp (by decide) (hb2 i j hij)⟩)
    hx (fun u hmem c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr31) rfl (by simp [hunqual, hnoq]) hmem hc'
  rw [List.mem_singleton.mp hd]
  refine ⟨chooseFreshTuple u.seen m, fun i => ?_, fun i j hij => ?_⟩
  · refine ⟨Finset.mem_union_right _ ?_, by simp [delIFSeq_eq]⟩
    rw [toSequent_eq, mem_indsSequent_iff]
    exact .inl ⟨.role r a (chooseFreshTuple u.seen m i), by simp [delIFSeq_eq], by simp⟩
  · simp only [mkNode_seq, delIFSeq_eq, List.mem_append, mem_ltEqList_iff]
    exact .inl ⟨i, j, hij, rfl⟩

end UnqualifiedDeletingNum

end NumberRestrictionPhases

end

end Papers.arxiv_2206_09020
