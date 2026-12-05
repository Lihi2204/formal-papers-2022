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
# Proof-Search Rule Steps (Phases 12–17: DDRs, Composition, and CRIAs) for `G3ALC*`

Deterministic fair proof-search phase steps `stepPhase12` through `stepPhase17` implementing the
descriptive definitional rules (`ddrl`, `ddrr`), role composition rules (`compl`, `compr`), and
complex role inclusion rules (`crial`, `criar`), together with `ValidStep` soundness/invariant
proofs and one-step saturation postconditions.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling in the
  deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-! ### Phases 12–13: Descriptive Definitional Rules (`ddrl`, `ddrr`) -/

section DDRPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]

private def step12Inner (_cfg : CalcSpec RelSym) (rel : RelSym) (roles : List (Role RName))
    (sch : DDRSchema) (f : Fin sch.varCount → Ind) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  if decide (.rra rel roles ∈ b.seq.antEF) &&
      sch.ant.all (fun x => decide (x.evalSyntax roles f ∈ b.seq.antEF)) then
    ((sch.con.map fun x => seqEF (x.evalSyntax roles f)).map (appendSeq b.seq)).map (mkNode b)
  else [b]

private noncomputable def step12Outer (cfg : CalcSpec RelSym) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .rra rel roles => match cfg.ddrSchema rel with
    | none => fun b => [b]
    | some sch => if roles.length = sch.roleArity then
        fun b => foldBranch (allTuples b.seen.toList sch.varCount)
          (step12Inner cfg rel roles sch) [b]
      else fun b => [b]
  | _ => fun b => [b]

private lemma validStep_step12Inner (cfg : CalcSpec RelSym) (rel : RelSym)
    (roles : List (Role RName)) (sch : DDRSchema) (hsch : cfg.ddrSchema rel = some sch)
    (hlen : roles.length = sch.roleArity) (f : Fin sch.varCount → Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind)
      cfg 12 (step12Inner cfg rel roles sch f) := by
  unfold step12Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      decide (.rra rel roles ∈ b.seq.antEF) &&
      sch.ant.all (fun x => decide (x.evalSyntax roles f ∈ b.seq.antEF)))
    (fun b hok hd => ?_) (fun b hwf hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    have d : (i : Fin sch.con.length) →
        Deriv cfg ⟨(sch.con[i].evalSyntax (CName := CName) (RelSym := RelSym) roles f) ::ₘ
          ↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF, ↑b.seq.conEF⟩ := fun i => by
      have di := Classical.choice (getDeriv
        (hd _ (List.mem_map.mpr ⟨sch.con[i], List.getElem_mem i.isLt, rfl⟩)))
      simpa [appendSeq_eq, seqEF_eq] using di
    rw [derivable_def, toSequent_eq]
    exact ⟨Deriv.ddrl hsch hlen (by simpa using hok.1)
      (fun x hx => by simpa using hok.2 x hx) d⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases List.mem_map.mp hd' with ⟨x, hx, rfl⟩
    have hallow := ((allowedIn_iff b.seq).mp hb).1 (.rra rel roles) hok.1
    simp only [ExtFormula.allowedIn_rra, hsch, Option.some.injEq] at hallow
    rcases hallow with ⟨sch', rfl, _, hroles⟩
    exact allowedIn_seqEF (evalSyntax_allowedIn hwf hsch hlen hroles (.inr hx))

private lemma validStep_step12Outer (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 12 (step12Outer cfg F) := by
  unfold step12Outer; cases F with
  | rra rel roles =>
    dsimp only
    rcases hsch : cfg.ddrSchema rel with _ | sch
    · exact validStep_const cfg 12
    · dsimp only; split_ifs with hlen
      · exact foldProj_validStep (fun b => allTuples b.seen.toList sch.varCount)
          fun _ f _ => validStep_step12Inner cfg rel roles sch hsch hlen f
      · exact validStep_const cfg 12
  | _ => exact validStep_const cfg 12

/-- Phase 12 (`ddrl`): apply non-deleting left descriptive definitional rules across tuples. -/
noncomputable def stepPhase12 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (step12Outer cfg) [n]

lemma validStep_stepPhase12 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 12 (stepPhase12 cfg) := by
  unfold stepPhase12
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step12Outer cfg F

lemma stepPhase12_ddrl {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hc : c ∈ stepPhase12 cfg n) {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema}
    (f : Fin sch.varCount → Ind) (hsch : cfg.ddrSchema rel = some sch)
    (hlen : roles.length = sch.roleArity) (hrra : .rra rel roles ∈ n.seq.antEF)
    (hf : ∀ i, f i ∈ n.seen)
    (hant : ∀ x ∈ sch.ant, x.evalSyntax roles f ∈ n.seq.antEF) :
    ∃ x ∈ sch.con, x.evalSyntax roles f ∈ c.seq.antEF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 12 u v →
      (∃ x ∈ sch.con, x.evalSyntax roles f ∈ u.seq.antEF) →
      ∃ x ∈ sch.con, x.evalSyntax roles f ∈ v.seq.antEF :=
    fun hsp ⟨x, hx, hm⟩ => ⟨x, hx, pres_antEF hsp (by decide) hm⟩
  unfold stepPhase12 at hc
  refine foldBranch_stepPres_ensures (fun F _ => validStep_step12Outer cfg F) _
    (fun _ _ => hpres) hrra (fun b hsp c' hc' => ?_) c hc
  unfold step12Outer at hc'; dsimp only at hc'; rw [hsch] at hc'; dsimp only at hc'
  simp only [hlen, ↓reduceIte] at hc'
  refine foldBranch_stepPres_ensures
    (fun g _ => validStep_step12Inner cfg rel roles sch hsch hlen g) _ (fun _ _ => hpres)
    ((mem_allTuples_iff b.seen.toList f).mpr fun i => Finset.mem_toList.mpr (hsp.seen_sub (hf i)))
    (fun b' hsp' c'' hc'' => ?_) c' hc'
  have hrra' : (.rra rel roles : ExtFormula CName RName Ind RelSym) ∈ b'.seq.antEF :=
    pres_antEF hsp' (by decide) (pres_antEF hsp (by decide) hrra)
  have hant' : sch.ant.all (fun x => decide (x.evalSyntax roles f ∈ b'.seq.antEF)) = true :=
    List.all_eq_true.mpr fun x hx => decide_eq_true_eq.mpr
      (pres_antEF hsp' (by decide) (pres_antEF hsp (by decide) (hant x hx)))
  unfold step12Inner at hc''
  simp only [hrra', decide_true, hant', Bool.and_self, ite_true, List.mem_map] at hc''
  rcases hc'' with ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  exact ⟨x, hx, by simp [appendSeq_eq, seqEF_eq]⟩

private def step13Seq (roles : List (Role RName)) (sch : DDRSchema)
    (f : Fin sch.varCount → Ind) : ListSequent CName RName Ind RelSym :=
  ⟨sch.ant.map (DDAtom.evalSyntax roles f), [], [], sch.con.map (DDAtom.evalSyntax roles f)⟩

private noncomputable def step13Item [Infinite Ind] (cfg : CalcSpec RelSym) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .rra rel roles => match cfg.ddrSchema rel with
    | none => fun b => [b]
    | some sch => if roles.length = sch.roleArity then fun b =>
        if decide (.rra rel roles ∈ b.seq.conEF) then
          let f := chooseFreshTuple b.seen sch.varCount
          let s' := delCESeq b.seq (.rra rel roles) (step13Seq roles sch f)
          [{ seq := s', seen := b.seen ∪ indsSequent s'.toSequent ∪ Finset.univ.image f }]
        else [b]
      else fun b => [b]
  | _ => fun b => [b]

private lemma validStep_step13Item [Infinite Ind] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 13 (step13Item cfg F) := by
  unfold step13Item; cases F with
  | rra rel roles =>
    dsimp only
    rcases hsch : cfg.ddrSchema rel with _ | sch
    · exact validStep_const cfg 13
    · dsimp only; split_ifs with hlen
      · refine
          { derivable := fun b hbs hc => ?_
            allowed := fun b hwf hb c hc => ?_
            inds := fun b hbs c hc => ?_
            pres := fun b c hc => ?_ }
        · split_ifs at hc with hmem
          · simp only [decide_eq_true_eq] at hmem
            rcases getDeriv (hc _ (List.mem_singleton_self _)) with ⟨d⟩
            simp only [delCESeq_eq, step13Seq, List.nil_append, ← Multiset.coe_add] at d
            have hfresh : ∀ i, chooseFreshTuple b.seen sch.varCount i ∉
                indsSequent (⟨↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF,
                  .rra rel roles ::ₘ ↑(b.seq.conEF.erase (.rra rel roles))⟩ :
                    Sequent CName RName Ind RelSym) := by
              rw [← toSequent_eq_erase_conEF hmem]
              exact fun i h => chooseFreshTuple_notMem b.seen sch.varCount i (hbs h)
            rw [derivable_def]; exact ⟨deriv_conEF_erase hmem (Deriv.ddrr hsch hlen
              (chooseFreshTuple_injective b.seen sch.varCount) hfresh d)⟩
          · exact hc _ (List.mem_singleton_self _)
        · split_ifs at hc with hmem
          · simp only [decide_eq_true_eq] at hmem; rw [List.mem_singleton.mp hc]
            have hallow := ((allowedIn_iff b.seq).mp hb).2.2.2 (.rra rel roles) hmem
            simp only [ExtFormula.allowedIn_rra, hsch, Option.some.injEq] at hallow
            rcases hallow with ⟨sch', rfl, _, hroles⟩
            have hsub := (allowedIn_iff b.seq).mp hb
            rw [delCESeq_eq, allowedIn_iff]
            refine ⟨fun G hG => (List.mem_append.mp hG).elim (fun h => by
              rcases List.mem_map.mp h with ⟨x, hx, rfl⟩
              exact evalSyntax_allowedIn hwf hsch hlen hroles (.inl hx)) (hsub.1 G),
              fun X hX => by simpa using hsub.2.1 X hX,
              fun X hX => by simpa using hsub.2.2.1 X hX, fun G hG => (List.mem_append.mp hG).elim
              (fun h => by rcases List.mem_map.mp h with ⟨x, hx, rfl⟩
                           exact evalSyntax_allowedIn hwf hsch hlen hroles (.inr hx))
              (fun h => hsub.2.2.2 G (List.mem_of_mem_erase h))⟩
          · rw [List.mem_singleton.mp hc]; exact hb
        · split_ifs at hc
          · rw [List.mem_singleton.mp hc]
            exact Finset.subset_union_left.trans' Finset.subset_union_right
          · rw [List.mem_singleton.mp hc]; exact hbs
        · split_ifs at hc
          · rw [List.mem_singleton.mp hc]
            refine ⟨Finset.subset_union_left.trans Finset.subset_union_left,
              fun G _ hG => by simp [delCESeq_eq, hG], fun X _ hX => by simp [delCESeq_eq, hX],
              fun X _ hX => by simp [delCESeq_eq, hX], fun G hne hG => ?_⟩
            simp only [delCESeq_eq]
            exact List.mem_append_right _ (mem_erase_of_del_ne delPhaseConEF 13 rfl hne hG)
          · rw [List.mem_singleton.mp hc]; exact stepPres_refl cfg 13 b
      · exact validStep_const cfg 13
  | _ => exact validStep_const cfg 13

private lemma count_ge_step13Item [Infinite Ind] (cfg : CalcSpec RelSym)
    (x : ExtFormula CName RName Ind RelSym) (b c : SearchNode CName RName Ind RelSym)
    (hc : c ∈ step13Item cfg x b) (z : ExtFormula CName RName Ind RelSym) :
    (if z = x then List.count z b.seq.conEF - 1 else List.count z b.seq.conEF) ≤
      List.count z c.seq.conEF := by
  unfold step13Item at hc; cases x with
  | rra rel roles =>
    dsimp only at hc
    rcases hsch : cfg.ddrSchema rel with _ | sch
    · rw [hsch] at hc; dsimp only at hc; rw [List.mem_singleton.mp hc]; split_ifs <;> omega
    · rw [hsch] at hc; dsimp only at hc
      by_cases hlen : roles.length = sch.roleArity
      · simp only [hlen, ↓reduceIte] at hc; split_ifs at hc
        · rw [List.mem_singleton.mp hc]; simp only [delCESeq_eq]
          exact count_append_erase_ge _ _ _ _
        · rw [List.mem_singleton.mp hc]; split_ifs <;> omega
      · simp only [hlen, ↓reduceIte] at hc; rw [List.mem_singleton.mp hc]; split_ifs <;> omega
  | _ => rw [List.mem_singleton.mp hc]; split_ifs <;> omega

/-- Phase 13 (`ddrr`): decompose consequent RRAs using injective fresh tuples. -/
noncomputable def stepPhase13 [Infinite Ind] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conEF (step13Item cfg) [n]

lemma validStep_stepPhase13 [Infinite Ind] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 13 (stepPhase13 cfg) := by
  unfold stepPhase13
  exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step13Item cfg F

lemma stepPhase13_ddrr [Infinite Ind] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hc : c ∈ stepPhase13 cfg n)
    {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hrra : .rra rel roles ∈ n.seq.conEF) :
    ∃ f : Fin sch.varCount → Ind, (∀ i, f i ∈ c.seen) ∧
      (∀ x ∈ sch.ant, x.evalSyntax roles f ∈ c.seq.antEF) ∧
      (∀ x ∈ sch.con, x.evalSyntax roles f ∈ c.seq.conEF) := by
  unfold stepPhase13 at hc
  refine foldBranch_del_pres_ensures (·.seq.conEF) (validStep_step13Item cfg)
    (count_ge_step13Item cfg)
    (fun b => ∃ f : Fin sch.varCount → Ind, (∀ i, f i ∈ b.seen) ∧
      (∀ x ∈ sch.ant, x.evalSyntax roles f ∈ b.seq.antEF) ∧
      (∀ x ∈ sch.con, x.evalSyntax roles f ∈ b.seq.conEF))
    (fun _ _ hsp ⟨f, hf, ha, hc'⟩ => ⟨f, fun i => hsp.seen_sub (hf i),
      fun x hx => pres_antEF hsp (by decide) (ha x hx),
      fun x hx => hsp.conEF_pres _ (by cases x <;> simp [delPhaseConEF_def]) (hc' x hx)⟩)
    hrra (fun b hmem c' hc' => ?_) c hc
  unfold step13Item at hc'; dsimp only at hc'; rw [hsch] at hc'; dsimp only at hc'
  simp only [hlen, ↓reduceIte, hmem, decide_true, List.mem_singleton] at hc'
  subst hc'; refine ⟨chooseFreshTuple b.seen sch.varCount, ?_, ?_, ?_⟩
  · intro i; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro x hx
    simp only [delCESeq_eq, step13Seq, List.mem_append, List.mem_map]
    exact .inl ⟨x, hx, rfl⟩
  · intro x hx
    simp only [delCESeq_eq, step13Seq, List.mem_append, List.mem_map]
    exact .inl ⟨x, hx, rfl⟩

end DDRPhases

/-! ### Phases 14–17: Role Composition and CRIA Rules (`compl`, `compr`, `crial`, `criar`) -/

section CompAndCRIAPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]

private noncomputable def extr14 [Infinite Ind] :
    StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym)
  | .comp r s a x => some fun b =>
    let y := chooseFresh b.seen; [⟨[mkRoleAtom r a y, mkRoleAtom s y x], [], [], []⟩]
  | _ => none

private lemma validStep_step14Item [Infinite Ind] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 14 (delStep (·.antEF) delEFSeq (·.hasComp) cfg extr14 F) := by
  refine validStep_delEFStep cfg 14 (·.hasComp) extr14
    (fun F _ hF => by cases F <;> cases hF; rfl)
    (fun b F _ hbs hcomp hF hmem hd => ?_) (fun b F _ _ hb hcomp hF hmem d' hd' => ?_) F
  · cases F with
    | comp r s a x =>
      cases hF; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delEFSeq_eq, List.cons_append, List.nil_append, ← Multiset.cons_coe] at d
      have hfresh : chooseFresh b.seen ∉ indsSequent
          (⟨.comp r s a x ::ₘ ↑(b.seq.antEF.erase (.comp r s a x)),
            ↑b.seq.antIF, ↑b.seq.conIF, ↑b.seq.conEF⟩ : Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_antEF hmem]; exact fun h => chooseFresh_notMem b.seen (hbs h)
      rw [derivable_def]; exact ⟨deriv_antEF_erase hmem (Deriv.compl hcomp hfresh d)⟩
    | _ => cases hF
  · cases F with
    | comp r s a x =>
      cases hF; rw [List.mem_singleton.mp hd']
      have hrs : r.AllowedIn cfg ∧ s.AllowedIn cfg := by
        simpa [hcomp] using ((allowedIn_iff b.seq).mp hb).1 (.comp r s a x) hmem
      exact allowedIn_single (fun G hG => (List.mem_cons.mp hG).elim
        (fun h => h ▸ by simpa [ExtFormula.allowedIn_mkRoleAtom] using hrs.1)
        (fun h => (List.mem_singleton.mp h) ▸
          by simpa [ExtFormula.allowedIn_mkRoleAtom] using hrs.2))
        (by simp) (by simp) (by simp)
    | _ => cases hF

/-- Phase 14 (`compl`): decompose antecedent role compositions `(r ∘ s)(a, x)`. -/
noncomputable def stepPhase14 [Infinite Ind] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (delStep (·.antEF) delEFSeq (·.hasComp) cfg extr14) [n]

lemma validStep_stepPhase14 [Infinite Ind] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 14 (stepPhase14 cfg) := by
  unfold stepPhase14
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step14Item cfg F

lemma stepPhase14_compl [Infinite Ind] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hcomp : cfg.hasComp = true)
    (hc : c ∈ stepPhase14 cfg n) {r s : RoleExpr RName} {a x : Ind}
    (hmem : .comp r s a x ∈ n.seq.antEF) :
    ∃ b ∈ c.seen, mkRoleAtom r a b ∈ c.seq.antEF ∧ mkRoleAtom s b x ∈ c.seq.antEF := by
  unfold stepPhase14 at hc
  have hcnt := count_ge_delStep (proj := fun s : ListSequent CName RName Ind RelSym => s.antEF)
    (comb := delEFSeq)
    (fun s d x z => by simpa [delEFSeq_eq] using count_append_erase_ge _ _ x z)
    (·.hasComp) cfg extr14
  obtain ⟨b, hb, h1, h2⟩ := foldBranch_del_ensures (·.seq.antEF) (validStep_step14Item cfg) hcnt
    (fun rem u => ∃ b' ∈ u.seen,
      List.count (mkRoleAtom r a b') rem < List.count (mkRoleAtom r a b') u.seq.antEF ∧
      List.count (mkRoleAtom s b' x) rem < List.count (mkRoleAtom s b' x) u.seq.antEF)
    (fun _ _ _ _ hsp hc' ⟨b', hb', hlt1, hlt2⟩ =>
      ⟨b', hsp.seen_sub hb', count_lt_pres hcnt hc' hlt1, count_lt_pres hcnt hc' hlt2⟩)
    hmem (fun xs u hu hinv c' hc' => by
      obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr14) rfl hcomp hu hc'
      rw [List.mem_singleton.mp hd]
      have hne1 : (mkRoleAtom r a (chooseFresh u.seen) : ExtFormula CName RName Ind RelSym) ≠
          .comp r s a x := fun h => by
        have := congrArg (weightEF (RelSym := RelSym) (fun _ => none)) h
        simp only [weightEF_mkRoleAtom, weightEF_comp] at this
        have := weightRoleExpr_pos s; omega
      have hne2 : (mkRoleAtom s (chooseFresh u.seen) x : ExtFormula CName RName Ind RelSym) ≠
          .comp r s a x := fun h => by
        have := congrArg (weightEF (RelSym := RelSym) (fun _ => none)) h
        simp only [weightEF_mkRoleAtom, weightEF_comp] at this
        have := weightRoleExpr_pos r; omega
      refine ⟨chooseFresh u.seen, Finset.mem_union_right _ ?_, ?_, ?_⟩
      · rw [toSequent_eq, mem_indsSequent_iff]
        exact .inl ⟨mkRoleAtom r a (chooseFresh u.seen), by simp [delEFSeq_eq],
          by simp [indsEF_mkRoleAtom]⟩
      · simp only [mkNode_seq, delEFSeq_eq]
        exact count_lt_of_mem_append_erase (.head _) hne1
          (le_trans (by rw [List.count_cons]; split_ifs <;> omega)
            (hinv (mkRoleAtom r a (chooseFresh u.seen))))
      · simp only [mkNode_seq, delEFSeq_eq]
        exact count_lt_of_mem_append_erase (.tail _ (.head _)) hne2
          (le_trans (by rw [List.count_cons]; split_ifs <;> omega)
            (hinv (mkRoleAtom s (chooseFresh u.seen) x)))) c hc
  exact ⟨b, hb, List.count_pos_iff.mp (by simpa using h1),
    List.count_pos_iff.mp (by simpa using h2)⟩

private def step15Inner (cfg : CalcSpec RelSym) (r s : RoleExpr RName) (a x y : Ind)
    (b : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasComp && decide (.comp r s a x ∈ b.seq.conEF) then
    ([seqCE (mkRoleAtom r a y), seqCE (mkRoleAtom s y x)].map (appendSeq b.seq)).map (mkNode b)
  else [b]

private noncomputable def step15Outer (cfg : CalcSpec RelSym) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .comp r s a x => fun b => foldBranch b.seen.toList (step15Inner cfg r s a x) [b]
  | _ => fun b => [b]

private lemma validStep_step15Inner (cfg : CalcSpec RelSym) (r s : RoleExpr RName)
    (a x y : Ind) : ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 15 (step15Inner cfg r s a x y) := by
  unfold step15Inner
  refine validStep_full
    (ok := fun b : SearchNode CName RName Ind RelSym =>
      cfg.hasComp && decide (.comp r s a x ∈ b.seq.conEF))
    (fun b hok hd => ?_) (fun b _ hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (.head _)) with ⟨d₁⟩
    rcases getDeriv (hd _ (.tail _ (.head _))) with ⟨d₂⟩
    simp only [appendSeq_eq, seqCE_eq, List.singleton_append, ← Multiset.cons_coe] at d₁ d₂
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.compr hok.1 (by simpa using hok.2) d₁ d₂⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hrs : r.AllowedIn cfg ∧ s.AllowedIn cfg := by
      simpa [hok.1] using ((allowedIn_iff b.seq).mp hb).2.2.2 (.comp r s a x) hok.2
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_mkRoleAtom] using hrs.1)
    · rw [List.mem_singleton.mp hd']
      exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_mkRoleAtom] using hrs.2)

private lemma validStep_step15Outer (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 15 (step15Outer cfg F) := by
  unfold step15Outer; cases F with
  | comp r s a x =>
    exact foldProj_validStep (·.seen.toList)
      fun _ y _ => validStep_step15Inner cfg r s a x y
  | _ => exact validStep_const cfg 15

/-- Phase 15 (`compr`): apply non-deleting right role composition across seen individuals. -/
noncomputable def stepPhase15 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conEF (step15Outer cfg) [n]

lemma validStep_stepPhase15 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 15 (stepPhase15 cfg) := by
  unfold stepPhase15
  exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step15Outer cfg F

lemma stepPhase15_compr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hcomp : cfg.hasComp = true) (hc : c ∈ stepPhase15 cfg n) {r s : RoleExpr RName}
    {a x b : Ind} (hmem : .comp r s a x ∈ n.seq.conEF) (hb : b ∈ n.seen) :
    mkRoleAtom r a b ∈ c.seq.conEF ∨ mkRoleAtom s b x ∈ c.seq.conEF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 15 u v →
      (mkRoleAtom r a b ∈ u.seq.conEF ∨ mkRoleAtom s b x ∈ u.seq.conEF) →
      mkRoleAtom r a b ∈ v.seq.conEF ∨ mkRoleAtom s b x ∈ v.seq.conEF := fun hsp hp =>
    hp.elim (fun h => .inl (pres_conEF hsp (by decide) h))
      (fun h => .inr (pres_conEF hsp (by decide) h))
  unfold stepPhase15 at hc
  refine foldBranch_stepPres_ensures (fun F _ => validStep_step15Outer cfg F) _
    (fun _ _ => hpres) hmem (fun u hsp c' hc' => ?_) c hc
  unfold step15Outer at hc'
  refine foldBranch_stepPres_ensures (fun y _ => validStep_step15Inner cfg r s a x y) _
    (fun _ _ => hpres) (Finset.mem_toList.mpr (hsp.seen_sub hb)) (fun u' hsp' c'' hc'' => ?_)
    c' hc'
  have hmem' : (.comp r s a x : ExtFormula CName RName Ind RelSym) ∈ u'.seq.conEF :=
    pres_conEF hsp' (by decide) (pres_conEF hsp (by decide) hmem)
  unfold step15Inner at hc''
  simp only [hcomp, hmem', decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hc''
  rcases hc'' with rfl | rfl
  · exact .inl (by simp [appendSeq_eq, seqCE_eq])
  · exact .inr (by simp [appendSeq_eq, seqCE_eq])

private def step16Inner (cfg : CalcSpec RelSym) (lhs : RoleExpr RName) (rhs : Role RName)
    (a b₀ : Ind) (u : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  if cfg.hasCRIA && decide (.cria lhs rhs ∈ u.seq.antEF) then
    ([seqCE (mkRoleAtom lhs a b₀), seqEF (.role rhs a b₀)].map (appendSeq u.seq)).map (mkNode u)
  else [u]

private noncomputable def step16Mid (cfg : CalcSpec RelSym) (lhs : RoleExpr RName)
    (rhs : Role RName) (a : Ind) (u : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch u.seen.toList (step16Inner cfg lhs rhs a) [u]

private noncomputable def step16Outer (cfg : CalcSpec RelSym) :
    ExtFormula CName RName Ind RelSym → SearchNode CName RName Ind RelSym →
      List (SearchNode CName RName Ind RelSym)
  | .cria lhs rhs => fun u => foldBranch u.seen.toList (step16Mid cfg lhs rhs) [u]
  | _ => fun u => [u]

private lemma validStep_step16Inner (cfg : CalcSpec RelSym) (lhs : RoleExpr RName)
    (rhs : Role RName) (a b₀ : Ind) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym)
      cfg 16 (step16Inner cfg lhs rhs a b₀) := by
  unfold step16Inner
  refine validStep_full
    (ok := fun u : SearchNode CName RName Ind RelSym =>
      cfg.hasCRIA && decide (.cria lhs rhs ∈ u.seq.antEF))
    (fun u hok hd => ?_) (fun u _ hb hok d' hd' => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases getDeriv (hd _ (.head _)) with ⟨d₁⟩
    rcases getDeriv (hd _ (.tail _ (.head _))) with ⟨d₂⟩
    simp only [appendSeq_eq, seqCE_eq, seqEF_eq, List.singleton_append,
      ← Multiset.cons_coe] at d₁ d₂
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.crial hok.1 (by simpa using hok.2) d₁ d₂⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlhs : lhs.AllowedIn cfg ∧ rhs.AllowedIn cfg := by
      simpa [hok.1] using ((allowedIn_iff u.seq).mp hb).1 (.cria lhs rhs) hok.2
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_mkRoleAtom] using hlhs.1)
    · rw [List.mem_singleton.mp hd']; exact allowedIn_seqEF (by simpa using hlhs.2)

private lemma validStep_step16Outer (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) : ValidStep cfg 16 (step16Outer cfg F) := by
  unfold step16Outer; cases F with
  | cria lhs rhs =>
    exact foldProj_validStep (·.seen.toList) fun _ a _ =>
      foldProj_validStep (·.seen.toList) fun _ b₀ _ => validStep_step16Inner cfg lhs rhs a b₀
  | _ => exact validStep_const cfg 16

/-- Phase 16 (`crial`): apply non-deleting left CRIA rules across pairs of seen individuals. -/
noncomputable def stepPhase16 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.antEF (step16Outer cfg) [n]

lemma validStep_stepPhase16 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 16 (stepPhase16 cfg) := by
  unfold stepPhase16
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step16Outer cfg F

lemma stepPhase16_crial {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hcria : cfg.hasCRIA = true) (hc : c ∈ stepPhase16 cfg n) {lhs : RoleExpr RName}
    {rhs : Role RName} {a b : Ind} (hmem : .cria lhs rhs ∈ n.seq.antEF)
    (ha : a ∈ n.seen) (hb : b ∈ n.seen) :
    mkRoleAtom lhs a b ∈ c.seq.conEF ∨ .role rhs a b ∈ c.seq.antEF := by
  have hpres : ∀ {u v : SearchNode CName RName Ind RelSym}, StepPres cfg 16 u v →
      (mkRoleAtom lhs a b ∈ u.seq.conEF ∨ .role rhs a b ∈ u.seq.antEF) →
      mkRoleAtom lhs a b ∈ v.seq.conEF ∨ .role rhs a b ∈ v.seq.antEF := fun hsp hp =>
    hp.elim (fun h => .inl (pres_conEF hsp (by decide) h))
      (fun h => .inr (pres_antEF hsp (by decide) h))
  unfold stepPhase16 at hc
  refine foldBranch_stepPres_ensures (fun F _ => validStep_step16Outer cfg F) _
    (fun _ _ => hpres) hmem (fun u hsp c' hc' => ?_) c hc
  unfold step16Outer at hc'
  refine foldBranch_stepPres_ensures (fun x _ => foldProj_validStep (·.seen.toList)
      fun _ y _ => validStep_step16Inner cfg lhs rhs x y) _
    (fun _ _ => hpres) (Finset.mem_toList.mpr (hsp.seen_sub ha)) (fun u' hsp' c'' hc'' => ?_)
    c' hc'
  refine foldBranch_stepPres_ensures (fun y _ => validStep_step16Inner cfg lhs rhs a y) _
    (fun _ _ => hpres) (Finset.mem_toList.mpr (hsp'.seen_sub (hsp.seen_sub hb)))
    (fun u'' hsp'' c''' hc''' => ?_) c'' hc''
  have hmem' : (.cria lhs rhs : ExtFormula CName RName Ind RelSym) ∈ u''.seq.antEF :=
    pres_antEF hsp'' (by decide) (pres_antEF hsp' (by decide) (pres_antEF hsp (by decide) hmem))
  unfold step16Inner at hc'''
  simp only [hcria, hmem', decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hc'''
  rcases hc''' with rfl | rfl
  · exact .inl (by simp [appendSeq_eq, seqCE_eq])
  · exact .inr (by simp [appendSeq_eq, seqEF_eq])

private noncomputable def extr17 [Infinite Ind] :
    StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym)
  | .cria lhs rhs => some fun b =>
    let p := chooseFreshPair b.seen; [⟨[mkRoleAtom lhs p.1 p.2], [], [], [.role rhs p.1 p.2]⟩]
  | _ => none

private lemma validStep_step17Item [Infinite Ind] (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 17 (delStep (·.conEF) delCESeq (·.hasCRIA) cfg extr17 F) := by
  refine validStep_delCEStep cfg 17 (·.hasCRIA) extr17
    (fun F _ hF => by cases F <;> cases hF; rfl)
    (fun b F _ hbs hcria hF hmem hd => ?_) (fun b F _ _ hb hcria hF hmem d' hd' => ?_) F
  · cases F with
    | cria lhs rhs =>
      cases hF; rcases getDeriv (hd _ (List.mem_singleton_self _)) with ⟨d⟩
      simp only [delCESeq_eq, List.singleton_append, ← Multiset.cons_coe] at d
      have ha : (chooseFreshPair b.seen).1 ∉ indsSequent
          (⟨↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF,
            .cria lhs rhs ::ₘ ↑(b.seq.conEF.erase (.cria lhs rhs))⟩ :
              Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_conEF hmem]
        exact fun h => chooseFreshPair_fst_notMem b.seen (hbs h)
      have hb' : (chooseFreshPair b.seen).2 ∉ indsSequent
          (⟨↑b.seq.antEF, ↑b.seq.antIF, ↑b.seq.conIF,
            .cria lhs rhs ::ₘ ↑(b.seq.conEF.erase (.cria lhs rhs))⟩ :
              Sequent CName RName Ind RelSym) := by
        rw [← toSequent_eq_erase_conEF hmem]
        exact fun h => chooseFreshPair_snd_notMem b.seen (hbs h)
      rw [derivable_def]; exact ⟨deriv_conEF_erase hmem
        (Deriv.criar hcria (chooseFreshPair_ne b.seen) ha hb' d)⟩
    | _ => cases hF
  · cases F with
    | cria lhs rhs =>
      cases hF; rw [List.mem_singleton.mp hd']
      have hlhs : lhs.AllowedIn cfg ∧ rhs.AllowedIn cfg := by
        simpa [hcria] using ((allowedIn_iff b.seq).mp hb).2.2.2 (.cria lhs rhs) hmem
      exact allowedIn_single (by simp [ExtFormula.allowedIn_mkRoleAtom, hlhs.1])
        (by simp) (by simp) (by simp [hlhs.2])
    | _ => cases hF

/-- Phase 17 (`criar`): decompose consequent CRIAs using distinct fresh individuals. -/
noncomputable def stepPhase17 [Infinite Ind] (cfg : CalcSpec RelSym)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch n.seq.conEF (delStep (·.conEF) delCESeq (·.hasCRIA) cfg extr17) [n]

lemma validStep_stepPhase17 [Infinite Ind] (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 17 (stepPhase17 cfg) := by
  unfold stepPhase17
  exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step17Item cfg F

lemma stepPhase17_criar [Infinite Ind] {cfg : CalcSpec RelSym}
    {n c : SearchNode CName RName Ind RelSym} (hcria : cfg.hasCRIA = true)
    (hc : c ∈ stepPhase17 cfg n) {lhs : RoleExpr RName} {rhs : Role RName}
    (hmem : .cria lhs rhs ∈ n.seq.conEF) :
    ∃ a b, a ∈ c.seen ∧ b ∈ c.seen ∧
      mkRoleAtom lhs a b ∈ c.seq.antEF ∧ .role rhs a b ∈ c.seq.conEF := by
  unfold stepPhase17 at hc
  refine foldBranch_del_pres_ensures (·.seq.conEF) (validStep_step17Item cfg)
    (count_ge_delStep
      (fun s d x z => by simpa [delCESeq_eq] using count_append_erase_ge _ _ x z)
      (·.hasCRIA) cfg extr17)
    (fun b => ∃ x y, x ∈ b.seen ∧ y ∈ b.seen ∧
      mkRoleAtom lhs x y ∈ b.seq.antEF ∧ .role rhs x y ∈ b.seq.conEF)
    (fun _ _ hsp ⟨x, y, hx, hy, h1, h2⟩ => ⟨x, y, hsp.seen_sub hx, hsp.seen_sub hy,
      pres_antEF hsp (by decide) h1,
      hsp.conEF_pres _ (by simp [delPhaseConEF_def]) h2⟩)
    hmem (fun b hb c' hc' => ?_) c hc
  obtain ⟨d, hd, rfl⟩ := mem_delStep_of_some (extr := extr17) rfl hcria hb hc'
  rw [List.mem_singleton.mp hd]
  refine ⟨(chooseFreshPair b.seen).1, (chooseFreshPair b.seen).2,
    Finset.mem_union_right _ ?_, Finset.mem_union_right _ ?_,
    by simp [delCESeq_eq], by simp [delCESeq_eq]⟩ <;>
  · rw [toSequent_eq, mem_indsSequent_iff]
    exact .inr (.inr (.inr ⟨.role rhs (chooseFreshPair b.seen).1 (chooseFreshPair b.seen).2,
      by simp [delCESeq_eq], by simp⟩))

end CompAndCRIAPhases

end

end Papers.arxiv_2206_09020
