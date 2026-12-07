module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQUpperChain

/-!
# Computable CQ and UCQ Evaluators (`evalCQB`, `evalUCQB`) and Semantic Correctness

Defines flat-counter `SteinerWitness` enumeration `evalCQB` and UCQ entailment checker `evalUCQB`,
and proves exact semantic equivalence with `Nonempty (SteinerWitness ...)` and `EntailsUCQ`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Environment Lookup, CQ Terms, and Iterative Steiner Ancestor Check -/

/-- Computable `termGroundVal` using association list `env`. -/
@[expose] def termGroundValB (cq : CQ) (env : List (ℕ × ℕ)) (t : Term) : Option ℕ :=
  match t with
  | .const c => some c
  | .var v => if cq.exVars.contains v then none else some (envLookup env v)

theorem termGroundValB_eq (cq : CQ) (env : List (ℕ × ℕ)) (t : Term) :
    termGroundValB cq env t = termGroundVal cq (envLookup env) t :=
  (by
    cases t with
    | const c => rfl
    | var v => simp [termGroundValB, termGroundVal_eq2] :
    termGroundValB cq env t = termGroundVal cq (envLookup env) t)

/-- List of all term occurrences in a CQ (length `≤ 2 * cq.atoms.length`). -/
@[expose] def cqTerms (cq : CQ) : List Term :=
  (cq.atoms.map CQAtom.terms).flatten

theorem mem_cqTerms_iff {cq : CQ} {t : Term} :
    t ∈ cqTerms cq ↔ ∃ a ∈ cq.atoms, t ∈ a.terms := by
  simp [cqTerms, List.mem_flatten]

theorem cqTerms_length_le (cq : CQ) : (cqTerms cq).length ≤ 2 * cq.atoms.length := by
  have h1 : ∀ l : List CQAtom, (l.map CQAtom.terms).flatten.length ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have ha : a.terms.length ≤ 2 := by cases a <;> simp [CQAtom.terms_eq1, CQAtom.terms_eq2,
        CQAtom.terms_eq3, CQAtom.terms_eq4]
      omega
  exact h1 cq.atoms

/-- Iterative `N`-step Steiner ancestor test on a base-`(N + 1)` encoded parent vector `parCode`
(`0 = none`, `j + 1 = some j`). -/
@[expose] def steinerAncIterB (P N parCode i k : ℕ) : Bool :=
  ((List.range N).foldl (fun cur _ =>
    if cur == i then i
    else
      let p := vecGet P (N + 1) parCode cur
      if p == 0 then cur else p - 1) k) == i

private theorem steinerAncIterB_aux {P N parCode : ℕ}
    {par : Fin N → Option (Fin N)}
    (hpar : ∀ idx : Fin N,
      let p := vecGet P (N + 1) parCode idx.1
      (p = 0 ∧ par idx = none) ∨ (∃ j : Fin N, p = j.1 + 1 ∧ par idx = some j)) :
    ∀ fuel (i k : Fin N),
      (((List.range fuel).foldl (fun cur _ =>
        if cur == i.1 then i.1
        else
          let p := vecGet P (N + 1) parCode cur
          if p == 0 then cur else p - 1) k.1) == i.1) =
      steinerAncB par fuel i k := by
  have hfix : ∀ (step : ℕ → ℕ → ℕ) (x : ℕ), (∀ n, step x n = x) →
      ∀ l : List ℕ, l.foldl step x = x := by
    intro step x hx l
    induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.foldl_cons, hx, ih]
  intro fuel
  induction fuel with
  | zero =>
    intro i k
    simp only [List.range_zero, List.foldl_nil, steinerAncB_eq1]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
  | succ f ih =>
    intro i k
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [steinerAncB_eq2]
    by_cases heq : k = i
    · subst heq
      have h1 : (k.1 == k.1) = true := beq_self_eq_true _
      simp only [h1, ↓reduceIte, beq_self_eq_true]
      rw [hfix _ k.1 (fun _ => by simp)]
      exact beq_self_eq_true _
    · have hne1 : (k.1 == i.1) = false := beq_false_of_ne (fun h => heq (Fin.ext h))
      have hne2 : (i == k) = false := beq_false_of_ne (Ne.symm heq)
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      rcases hpar k with ⟨hp0, hpn⟩ | ⟨j, hpj, hpSome⟩
      · simp only [hp0, beq_self_eq_true, ↓reduceIte, hpn]
        rw [hfix _ k.1 (fun _ => by simp [hne1, hp0])]
        exact hne1
      · simp only [hpj, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq,
          ↓reduceIte, Nat.add_sub_cancel, hpSome]
        simpa using ih i j

theorem steinerAncIterB_iff {P N parCode : ℕ}
    {par : Fin N → Option (Fin N)}
    (hpar : ∀ idx : Fin N,
      let p := vecGet P (N + 1) parCode idx.1
      (p = 0 ∧ par idx = none) ∨ (∃ j : Fin N, p = j.1 + 1 ∧ par idx = some j))
    (i k : Fin N) :
    steinerAncIterB P N parCode i.1 k.1 = steinerAncB par N i k :=
  steinerAncIterB_aux hpar N i k

/-! ### `atomRoleNFAB`, `checkSteinerWitnessB`, `evalCQB`, and `evalUCQB` -/

/-- Role NFA lookup for atom `a` using precomputed `nfaTbl`. -/
@[expose] def atomRoleNFAB (T : HornSROIQTBox) (nfaTbl : List RoleNFA) (a : CQAtom) : RoleNFA :=
  match a with
  | .role r _ _ =>
      if T.base.roles.contains r then lookupNFA T.base.roles nfaTbl r else singleRoleNFA 0
  | _ => singleRoleNFA 0

/-- Edge-upward role-atom filter predicate used in `checkSteinerWitnessB`. -/
@[expose] def edgeUpAtomB (T : HornSROIQTBox) (P N parCode termCode h1Code i j : ℕ)
    (terms : List Term) (a : CQAtom) (k : ℕ) : Bool :=
  match a with
  | .role r t₁ _ =>
    T.base.roles.contains r &&
    steinerAncIterB P N parCode i (vecGet P N termCode ((terms.idxOf? t₁).getD 0)) &&
    steinerAncIterB P N parCode (vecGet P N h1Code k) j
  | _ => false

/-- Edge-downward role-atom filter predicate used in `checkSteinerWitnessB`. -/
@[expose] def edgeDnAtomB (T : HornSROIQTBox) (P N parCode termCode h2Code i j : ℕ)
    (terms : List Term) (a : CQAtom) (k : ℕ) : Bool :=
  match a with
  | .role r _ t₂ =>
    T.base.roles.contains r &&
    steinerAncIterB P N parCode i (vecGet P N termCode ((terms.idxOf? t₂).getD 0)) &&
    steinerAncIterB P N parCode (vecGet P N h2Code k) j
  | _ => false

/-- Check whether the 7 flat-encoded witness components `(parCode, msCode, termCode, h1Code,
h2Code, uStCode, dStCode)` form a valid `SteinerWitness` of size `N`. -/
@[expose] def checkSteinerWitnessB (T : HornSROIQTBox) (T' : HornALCHOIQTBox) (s : State)
    (OList : List ℕ) (P : ℕ) (invTbl : List ℕ) (st : List Bool) (roots : List ℕ)
    (cq : CQ) (env : List (ℕ × ℕ))
    (atomNFAs : List RoleNFA) (maxQ : ℕ)
    (atomDLs atomS2Rs atomR2Ss atomR2Rs : List (List Bool))
    (N parCode msCode termCode h1Code h2Code uStCode dStCode : ℕ) : Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let U := satU OList.length T'.concepts.length P
  let terms := cqTerms cq
  let K := cq.atoms.length
  -- (A) Forest parent/Markov-state validity
  let okParMs := (List.range N).all fun i =>
    let p := vecGet P (N + 1) parCode i
    let m := vecGet P M msCode i
    decide (m < M) &&
    (if p == 0 then decide (m < numR) else decide (p ≤ i) && decide (numR ≤ m))
  -- (B) Ground term binding
  let okGround := terms.all fun t =>
    match termGroundValB cq env t with
    | none => true
    | some a =>
      match rootIdxOfInd OList U st roots a with
      | none => false
      | some r => vecGet P M msCode (vecGet P N termCode ((terms.idxOf? t).getD 0)) == r
  -- (C) Local atom satisfaction
  let okAtoms := (List.range K).all fun k =>
    match cq.atoms.getD k (.top (.const 0)) with
    | .top _ => true
    | .bot _ => false
    | .concept c t =>
      let nd := vecGet P N termCode ((terms.idxOf? t).getD 0)
      let m := vecGet P M msCode nd
      match T'.concepts.idxOf? c with
      | some jc => satGetCon U st jc (msNodeU OList.length twoM roots m)
      | none =>
        (List.range OList.length).any fun ia =>
          let a := OList.getD ia 0
          s.contains ⟨conceptPred c, [a]⟩ && (rootIdxOfInd OList U st roots a == some m)
    | .role r t₁ t₂ =>
      let i₁ := vecGet P N termCode ((terms.idxOf? t₁).getD 0)
      let i₂ := vecGet P N termCode ((terms.idxOf? t₂).getD 0)
      if T.base.roles.contains r then
        let A := atomNFAs.getD k ⟨2, []⟩
        let q := A.numStates
        let dl := atomDLs.getD k []
        let s2r := atomS2Rs.getD k []
        let r2s := atomR2Ss.getD k []
        let r2r := atomR2Rs.getD k []
        let h1 := vecGet P N h1Code k
        let h2 := vecGet P N h2Code k
        steinerAncIterB P N parCode h1 i₁ &&
        steinerAncIterB P N parCode h2 i₂ &&
        ((List.range N).all fun i =>
          decide (vecGet P maxQ uStCode (k * N + i) < q) &&
          decide (vecGet P maxQ dStCode (k * N + i) < q)) &&
        dl.getD ((vecGet P M msCode i₁ * q + 0) * q + vecGet P maxQ uStCode (k * N + i₁)) false &&
        dl.getD ((vecGet P M msCode i₂ * q + vecGet P maxQ dStCode (k * N + i₂)) * q + 1) false &&
        (((h1 == h2) &&
          dl.getD ((vecGet P M msCode h1 * q + vecGet P maxQ uStCode (k * N + h1)) * q +
            vecGet P maxQ dStCode (k * N + h2)) false) ||
         (List.range numR).any fun r₁ =>
           (List.range numR).any fun r₂ =>
             (List.range q).any fun pm₁ =>
               (List.range q).any fun pm₂ =>
                 s2r.getD (((vecGet P M msCode h1 * q +
                   vecGet P maxQ uStCode (k * N + h1)) * numR + r₁) * q + pm₁) false &&
                 r2r.getD (((r₁ * q + pm₁) * numR + r₂) * q + pm₂) false &&
                 r2s.getD (((r₂ * q + pm₂) * M + vecGet P M msCode h2) * q +
                   vecGet P maxQ dStCode (k * N + h2)) false)
      else
        let m₁ := vecGet P M msCode i₁
        let m₂ := vecGet P M msCode i₂
        (List.range OList.length).any fun ia₁ =>
          (List.range OList.length).any fun ia₂ =>
            let a₁ := OList.getD ia₁ 0
            let a₂ := OList.getD ia₂ 0
            s.contains ⟨rolePred r, [a₁, a₂]⟩ &&
            (rootIdxOfInd OList U st roots a₁ == some m₁) &&
            (rootIdxOfInd OList U st roots a₂ == some m₂)
  -- (D) Compressed-edge reachability
  let okEdges := (List.range N).all fun i =>
    let p := vecGet P (N + 1) parCode i
    if p == 0 then true
    else
      let j := p - 1
      let uKs := (List.range K).filter fun k =>
        edgeUpAtomB T P N parCode termCode h1Code i j terms (cq.atoms.getD k (.top (.const 0))) k
      let dKs := (List.range K).filter fun k =>
        edgeDnAtomB T P N parCode termCode h2Code i j terms (cq.atoms.getD k (.top (.const 0))) k
      chainEdgeCheckB T' OList.length P maxQ invTbl st roots
        (uKs.map fun k => atomNFAs.getD k ⟨2, []⟩)
        (dKs.map fun k => atomNFAs.getD k ⟨2, []⟩)
        (uKs.map fun k => atomDLs.getD k [])
        (dKs.map fun k => atomDLs.getD k [])
        (vecGet P M msCode j) (vecGet P M msCode i)
        (uKs.map fun k => vecGet P maxQ uStCode (k * N + j))
        (dKs.map fun k => vecGet P maxQ dStCode (k * N + j))
        (uKs.map fun k => vecGet P maxQ uStCode (k * N + i))
        (dKs.map fun k => vecGet P maxQ dStCode (k * N + i))
  okParMs && okGround && okAtoms && okEdges

/-- Computable CQ evaluator via bounded `SteinerWitness` enumeration capped by `P`. -/
@[expose] def evalCQB (T : HornSROIQTBox) (T' : HornALCHOIQTBox) (nfaTbl : List RoleNFA)
    (s : State) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (reach : List Bool) (cq : CQ) (env : List (ℕ × ℕ)) : Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let K := cq.atoms.length
  let terms := cqTerms cq
  let atomNFAs := cq.atoms.map (atomRoleNFAB T nfaTbl)
  let maxQ := atomNFAs.foldl (fun acc A => max acc A.numStates) 2
  let atomDLs := atomNFAs.map (downLoopB T' OList.length P invTbl st roots)
  let atomS2Rs := (List.range K).map fun k =>
    subToRootB T' OList.length P invTbl st roots (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Ss := (List.range K).map fun k =>
    rootToSubB T' OList.length P invTbl st roots (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Rs := (List.range K).map fun k =>
    rootToRootB T' OList.length P invTbl st roots (atomNFAs.getD k ⟨2, []⟩)
      (atomDLs.getD k []) (atomS2Rs.getD k []) (atomR2Ss.getD k []) reach
  (List.range (8 * K + 1)).any fun N0 =>
    let N := N0 + 1
    (List.range (powCapP P (N + 1) N)).any fun parCode =>
      (List.range (powCapP P M N)).any fun msCode =>
        (List.range (powCapP P N terms.length)).any fun termCode =>
          (List.range (powCapP P N K)).any fun h1Code =>
            (List.range (powCapP P N K)).any fun h2Code =>
              (List.range (powCapP P maxQ (K * N))).any fun uStCode =>
                (List.range (powCapP P maxQ (K * N))).any fun dStCode =>
                  checkSteinerWitnessB T T' s OList P invTbl st roots cq env
                    atomNFAs maxQ atomDLs atomS2Rs atomR2Ss atomR2Rs
                    N parCode msCode termCode h1Code h2Code uStCode dStCode

/-- Computable UCQ entailment checker via `satGetBot` and `evalCQB`. -/
@[expose] def evalUCQB (T : HornSROIQTBox) (T' : HornALCHOIQTBox) (nfaTbl : List RoleNFA)
    (s : State) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ) (st : List Bool)
    (roots : List ℕ) (reach : List Bool) (uq : UCQ) (env : List (ℕ × ℕ)) : Bool :=
  satGetBot st || uq.any fun cq =>
    evalCQB T T' nfaTbl s OList P invTbl st roots reach cq env

/-! ### Helper Lemmas for `maxQ`, `atomRoleNFAB`, and `filter` -/

theorem foldl_max_ge_init (l : List RoleNFA) (init : ℕ) :
    init ≤ l.foldl (fun acc A => max acc A.numStates) init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a tl ih =>
    exact le_trans (le_max_left _ _) (ih (max init a.numStates))

theorem foldl_max_ge_mem {l : List RoleNFA} {A : RoleNFA} (hA : A ∈ l) (init : ℕ) :
    A.numStates ≤ l.foldl (fun acc B => max acc B.numStates) init := by
  induction l generalizing init with
  | nil => cases hA
  | cons b tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init tl _)
    · exact ih htl _

theorem list_filter_finRange_map_val {n : ℕ} (p : Fin n → Bool) (q : ℕ → Bool)
    (hpq : ∀ k : Fin n, p k = q k.1) :
    ((List.finRange n).filter p).map Fin.val = (List.range n).filter q := by
  have h1 : ∀ (l : List (Fin n)), (l.filter p).map Fin.val = (l.map Fin.val).filter q := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, hpq a]
      cases q a.1 <;> simp [ih]
  rw [h1 (List.finRange n)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

theorem atomRoleNFAB_eq {T : HornSROIQTBox} {rank : ℕ → ℕ} {dir : ℕ → Bool} {B : ℕ}
    {nfaTbl : List RoleNFA}
    (hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r)
    {cq : CQ} (k : Fin cq.atoms.length) :
    atomRoleNFAB T nfaTbl (cq.atoms.get k) =
      match cq.atoms.get k with
      | .role r _ _ =>
        if r ∈ T.base.roles then buildRoleNFAs T rank dir B r else singleRoleNFA 0
      | _ => singleRoleNFA 0 := by
  unfold atomRoleNFAB
  cases cq.atoms.get k with
  | top _ | bot _ | concept _ _ => rfl
  | role r t₁ t₂ =>
    by_cases hr : r ∈ T.base.roles
    · simp [hr, hnfa r hr]
    · simp [hr]

theorem decodeMS_is_root_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P) (idx : ℕ) :
    (∃ q, decodeMS hwf hnodup hsO hnomO hPm hPn idx = .root q) ↔
      idx < (canonRootsB (satU OList.length T'.concepts.length P)
        (satClosureB T' s OList P)).length := by
  dsimp only [decodeMS_def]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨(fun ⟨_, hq⟩ => nomatch hq), fun hlt => absurd hlt h⟩

/-! ### Exact Soundness & Completeness of `evalCQB` -/

theorem evalCQB_sound
    {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {nfaTbl : List RoleNFA}
    (hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.base.nominals ⊆ OList.toFinset)
    {a₀ : ℕ} (ha₀ : a₀ ∈ OList.toFinset)
    {cq : CQ} {env : List (ℕ × ℕ)}
    (hPm : 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P)
    (hPn : 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P)
    (hP_chain : numMS (canonRootsB (satU OList.length
      (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
      (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P) *
      ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2) ^
        (2 * cq.atoms.length) ≤ P) :
    let T' := unfoldSROIQ T rank dir B freshBase
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let reach := reachMSB T' OList.length P (satInvTbl T') st roots
    evalCQB T T' nfaTbl s OList P (satInvTbl T') st roots reach cq env = true →
      Nonempty (SteinerWitness T rank dir B freshBase s OList.toFinset cq (envLookup env)) := by
  intro T' U st roots reach
  have hwf' : T'.WellFormed := unfoldSROIQ_wellFormed hwf rank dir B freshBase hfreshT
  have hnomO' : T'.nominals ⊆ OList.toFinset := by rw [unfoldSROIQ_nominals]; exact hnomO
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let K := cq.atoms.length
  let terms := cqTerms cq
  let atomNFAs := cq.atoms.map (atomRoleNFAB T nfaTbl)
  let maxQ := atomNFAs.foldl (fun acc A => max acc A.numStates) 2
  let atomDLs := atomNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots)
  let atomS2Rs := (List.range K).map fun k =>
    subToRootB T' OList.length P (satInvTbl T') st roots
      (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Ss := (List.range K).map fun k =>
    rootToSubB T' OList.length P (satInvTbl T') st roots
      (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Rs := (List.range K).map fun k =>
    rootToRootB T' OList.length P (satInvTbl T') st roots
      (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k []) (atomS2Rs.getD k []) (atomR2Ss.getD k []) reach
  have hnumR_pos : 0 < numR := by
    obtain ⟨r₀, hr₀, _, _⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha₀
    exact Nat.zero_lt_of_lt hr₀
  have hM_pos : 0 < M := by dsimp only [M, numMS_def]; omega
  have hmaxQ_ge2 : 2 ≤ maxQ := foldl_max_ge_init atomNFAs 2
  have hmaxQ_pos : 0 < maxQ := by omega
  have hatomNFA_getD : ∀ k (hk : k < K),
      atomNFAs.getD k ⟨2, []⟩ = atomRoleNFAB T nfaTbl (cq.atoms.get ⟨k, hk⟩) := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
      Option.map_some, Option.getD_some]; rfl
  have hatomDL_getD : ∀ k (hk : k < K),
      atomDLs.getD k [] =
        downLoopB T' OList.length P (satInvTbl T') st roots (atomNFAs.getD k ⟨2, []⟩) := by
    intro k hk
    have hk' : k < atomNFAs.length := by simpa [atomNFAs] using hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk', Option.getD_some]
  have hatomS2R_getD : ∀ k (hk : k < K),
      atomS2Rs.getD k [] =
        subToRootB T' OList.length P (satInvTbl T') st roots
          (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k []) := by
    intro k hk
    simp [atomS2Rs, List.getD_eq_getElem?_getD, hk]
  have hatomR2S_getD : ∀ k (hk : k < K),
      atomR2Ss.getD k [] =
        rootToSubB T' OList.length P (satInvTbl T') st roots
          (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k []) := by
    intro k hk
    simp [atomR2Ss, List.getD_eq_getElem?_getD, hk]
  have hatomR2R_getD : ∀ k (hk : k < K),
      atomR2Rs.getD k [] =
        rootToRootB T' OList.length P (satInvTbl T') st roots
          (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
          (atomS2Rs.getD k []) (atomR2Ss.getD k []) reach := by
    intro k hk
    simp [atomR2Rs, List.getD_eq_getElem?_getD, hk]
  have hNFA_wf : ∀ r ∈ T.base.roles, (buildRoleNFAs T rank dir B r).WellFormed := fun r _ =>
    (buildRoleNFAsUpTo_wellFormed hwf rank dir B r).1
  intro heval
  unfold evalCQB at heval
  simp only [List.any_eq_true, List.mem_range] at heval
  rcases heval with ⟨N0, hN0, parCode, _, msCode, _, termCode, _, h1Code, _, h2Code, _,
    uStCode, _, dStCode, _, hchk⟩
  let N := N0 + 1
  have hN_pos : 0 < N := Nat.succ_pos N0
  have hN_le : N ≤ 8 * K + 1 := by omega
  unfold checkSteinerWitnessB at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hokParMs, hokGround⟩, hokAtoms⟩, hokEdges⟩
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hokParMs
  simp only [List.all_eq_true, List.mem_range] at hokAtoms
  simp only [List.all_eq_true, List.mem_range] at hokEdges
  simp only [List.all_eq_true] at hokGround
  have hms_lt : ∀ i : Fin N, vecGet P M msCode i.1 < M := fun i => (hokParMs i.1 i.2).1
  have hpar_spec : ∀ i : Fin N,
      let p := vecGet P (N + 1) parCode i.1
      (p = 0 ∧ vecGet P M msCode i.1 < numR) ∨
      (0 < p ∧ p ≤ i.1 ∧ numR ≤ vecGet P M msCode i.1) := by
    intro i
    have h := (hokParMs i.1 i.2).2
    by_cases hp0 : vecGet P (N + 1) parCode i.1 = 0
    · left
      have hp0' : vecGet P (N0 + 1 + 1) parCode i.1 = 0 := hp0
      simp only [hp0', beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact ⟨hp0, h⟩
    · right
      have hne : (vecGet P (N0 + 1 + 1) parCode i.1 == 0) = false := beq_false_of_ne hp0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨Nat.pos_of_ne_zero hp0, h.1, h.2⟩
  let par : Fin N → Option (Fin N) := fun i =>
    if hp0 : vecGet P (N + 1) parCode i.1 = 0 then none
    else some ⟨vecGet P (N + 1) parCode i.1 - 1, by
      have hi := i.2
      rcases hpar_spec i with ⟨h0, _⟩ | ⟨_, hle, _⟩
      · exact absurd h0 hp0
      · omega⟩
  have hpar_lt : ∀ i j, par i = some j → j.1 < i.1 := by
    intro i j hij
    dsimp only [par] at hij
    by_cases hp0 : vecGet P (N + 1) parCode i.1 = 0
    · simp only [hp0, ↓reduceDIte] at hij; cases hij
    · simp only [hp0, ↓reduceDIte, Option.some.injEq] at hij; subst hij
      rcases hpar_spec i with ⟨h0, _⟩ | ⟨hpos, hle, _⟩
      · exact absurd h0 hp0
      · dsimp only; omega
  have hpar_match : ∀ idx : Fin N,
      let p := vecGet P (N + 1) parCode idx.1
      (p = 0 ∧ par idx = none) ∨ (∃ j : Fin N, p = j.1 + 1 ∧ par idx = some j) := by
    intro idx
    dsimp only [par]
    split_ifs with hp0
    · exact Or.inl ⟨hp0, rfl⟩
    · right
      have hi := idx.2
      rcases hpar_spec idx with ⟨h0, _⟩ | ⟨hpos, hle, _⟩
      · exact absurd h0 hp0
      · exact ⟨⟨vecGet P (N + 1) parCode idx.1 - 1, by omega⟩, by dsimp only; omega, rfl⟩
  let ms : Fin N → MState T' s OList.toFinset := fun i =>
    decodeMS hwf' hnodup hsO hnomO' hPm hPn (vecGet P M msCode i.1)
  let nodeOf : Term → Fin N := fun t =>
    ⟨vecGet P N termCode ((terms.idxOf? t).getD 0), vecGet_lt hN_pos⟩
  let h₁ : Fin K → Fin N := fun k => ⟨vecGet P N h1Code k.1, vecGet_lt hN_pos⟩
  let h₂ : Fin K → Fin N := fun k => ⟨vecGet P N h2Code k.1, vecGet_lt hN_pos⟩
  let uSt : Fin K → Fin N → ℕ := fun k i => vecGet P maxQ uStCode (k.1 * N + i.1)
  let dSt : Fin K → Fin N → ℕ := fun k i => vecGet P maxQ dStCode (k.1 * N + i.1)
  refine ⟨{
    N := N
    hN_pos := hN_pos
    hN_le := hN_le
    par := par
    hpar_lt := hpar_lt
    ms := ms
    hroot := fun i => by
      rw [decodeMS_is_root_iff]
      dsimp only [par]
      split_ifs with hp0
      · rcases hpar_spec i with ⟨_, hlt⟩ | ⟨hpos, _, _⟩
        · exact ⟨fun _ => hlt, fun _ => rfl⟩
        · omega
      · rcases hpar_spec i with ⟨h0, _⟩ | ⟨_, _, hge⟩
        · exact absurd h0 hp0
        · exact ⟨(fun h => nomatch h), fun hlt => absurd hlt (Nat.not_lt.mpr hge)⟩
    nodeOf := nodeOf
    hground := fun at_ hat t ht a ha htgv => by
      have ht_mem : t ∈ terms := mem_cqTerms_iff.mpr ⟨at_, hat, ht⟩
      have hgt := hokGround t ht_mem
      rw [termGroundValB_eq, htgv] at hgt
      obtain ⟨r, hr, hri, hdec_r⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha
      change (match rootIdxOfInd OList (satU OList.length T'.concepts.length P)
          (satClosureB T' s OList P) (canonRootsB (satU OList.length T'.concepts.length P)
            (satClosureB T' s OList P)) a with
        | none => false
        | some r => vecGet P M msCode (nodeOf t).1 == r) = true at hgt
      rw [hri] at hgt
      simp only [beq_iff_eq] at hgt
      dsimp only [ms, nodeOf]
      rw [hgt]; dsimp only [decodeMS_def]; simp only [hr, ↓reduceDIte, hdec_r]
    h₁ := h₁
    h₂ := h₂
    uSt := uSt
    dSt := dSt
    hatom := fun k => by
      have hak := hokAtoms k.1 k.2
      have hgetD : cq.atoms.getD k.1 (.top (.const 0)) = cq.atoms.get k := by
        simp [List.getD_eq_getElem?_getD, k.2, List.get_eq_getElem]
      rw [hgetD] at hak
      cases hget : cq.atoms.get k with
      | top t => trivial
      | bot t => rw [hget] at hak; simp at hak
      | concept c t =>
        simp only [hget] at hak ⊢
        cases hcIdx : T'.cIdx c with
        | some jc =>
          have hio := cIdx_eq_some_iff_idxOf?.mp ⟨jc.2, hcIdx⟩
          rw [hio] at hak
          have hu_lt := msNodeU_lt (kO := OList.length) (st := st) (idx := vecGet P M msCode
            (nodeOf t).1) hPm
          have hcon := (satClosureB_iff_concept hwf' hnodup hsO hnomO' hPm hPn hu_lt).mp hak
          have hne := decodeMS_node_nodeEq hwf' hnodup hsO hnomO' hPm hPn
            (vecGet P M msCode (nodeOf t).1)
          exact satFact_con_nodeEq hcon hne
        | none =>
          have hio : T'.concepts.idxOf? c = none := by
            cases h : T'.concepts.idxOf? c with
            | none => rfl
            | some j =>
              obtain ⟨hj, hc'⟩ := cIdx_eq_some_iff_idxOf?.mpr h
              rw [hc'] at hcIdx; cases hcIdx
          rw [hio] at hak
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
            List.contains_iff_mem, beq_iff_eq] at hak
          rcases hak with ⟨ia, hia, hmem_s, hri⟩
          have ha_mem : OList.getD ia 0 ∈ OList.toFinset := by
            rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia,
              Option.getD_some]
            exact List.getElem_mem hia
          obtain ⟨r, hr, hri', hdec_r⟩ :=
            rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha_mem
          rw [hri'] at hri
          have hrm : r = vecGet P M msCode (nodeOf t).1 := Option.some.inj hri
          refine ⟨OList.getD ia 0, ha_mem, hmem_s, ?_⟩
          dsimp only [ms]; rw [← hrm]; dsimp only [decodeMS_def]
          simp only [hr, ↓reduceDIte, hdec_r]
      | role r t₁ t₂ =>
        simp only [hget] at hak ⊢
        by_cases hr : r ∈ T.base.roles
        · have hrc : T.base.roles.contains r = true := List.contains_iff_mem.mpr hr
          simp only [hr, hrc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
            List.mem_range, decide_eq_true_eq] at hak ⊢
          have hA_eq : atomNFAs.getD k.1 ⟨2, []⟩ = buildRoleNFAs T rank dir B r := by
            rw [hatomNFA_getD k.1 k.2, atomRoleNFAB_eq hnfa k, hget]; simp [hr]
          have hdl_eq : atomDLs.getD k.1 [] =
              downLoopB T' OList.length P (satInvTbl T') st roots
                (buildRoleNFAs T rank dir B r) := by
            rw [hatomDL_getD k.1 k.2, hA_eq]
          have hs2r_eq : atomS2Rs.getD k.1 [] =
              subToRootB T' OList.length P (satInvTbl T') st roots
                (buildRoleNFAs T rank dir B r) (atomDLs.getD k.1 []) := by
            rw [hatomS2R_getD k.1 k.2, hA_eq]
          have hr2s_eq : atomR2Ss.getD k.1 [] =
              rootToSubB T' OList.length P (satInvTbl T') st roots
                (buildRoleNFAs T rank dir B r) (atomDLs.getD k.1 []) := by
            rw [hatomR2S_getD k.1 k.2, hA_eq]
          have hr2r_eq : atomR2Rs.getD k.1 [] =
              rootToRootB T' OList.length P (satInvTbl T') st roots
                (buildRoleNFAs T rank dir B r) (atomDLs.getD k.1 [])
                (atomS2Rs.getD k.1 []) (atomR2Ss.getD k.1 []) reach := by
            rw [hatomR2R_getD k.1 k.2, hA_eq]
          have hAwf : (buildRoleNFAs T rank dir B r).WellFormed := hNFA_wf r hr
          have hA2 : 2 ≤ (buildRoleNFAs T rank dir B r).numStates := hAwf.1
          rcases hak with ⟨⟨⟨⟨⟨hanc1, hanc2⟩, hst_lt⟩, hdl1⟩, hdl2⟩, hbridge⟩
          rw [hA_eq] at hst_lt hdl1 hdl2 hbridge
          have hst_lt' : ∀ i : Fin N,
              uSt k i < (buildRoleNFAs T rank dir B r).numStates ∧
              dSt k i < (buildRoleNFAs T rank dir B r).numStates := fun i => hst_lt i.1 i.2
          refine ⟨(steinerAnc_iff_steinerAncB hpar_lt (h₁ k) (nodeOf t₁)).mpr
              (by rw [← steinerAncIterB_iff hpar_match]; exact hanc1),
            (steinerAnc_iff_steinerAncB hpar_lt (h₂ k) (nodeOf t₂)).mpr
              (by rw [← steinerAncIterB_iff hpar_match]; exact hanc2),
            hst_lt', ?_, ?_, ?_⟩
          · rw [hdl_eq] at hdl1
            exact (downLoopB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
              _ (hms_lt (nodeOf t₁)) 0 (by omega) _ (hst_lt' (nodeOf t₁)).1).mp hdl1
          · rw [hdl_eq] at hdl2
            exact (downLoopB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
              _ (hms_lt (nodeOf t₂)) _ (hst_lt' (nodeOf t₂)).2 1 (by omega)).mp hdl2
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
              List.any_eq_true, List.mem_range] at hbridge
            rcases hbridge with ⟨heq12, hdlB⟩ | ⟨r₁, hr₁, r₂, hr₂, pm₁, hpm₁, pm₂, hpm₂,
              ⟨hs2rB, hr2rB⟩, hr2sB⟩
            · left
              rw [hdl_eq] at hdlB
              exact ⟨Fin.ext heq12, (downLoopB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
                _ (hms_lt (h₁ k)) _ (hst_lt' (h₁ k)).1 _ (hst_lt' (h₂ k)).2).mp hdlB⟩
            · right
              rw [hs2r_eq, hdl_eq] at hs2rB
              rw [hr2r_eq, hs2r_eq, hr2s_eq, hdl_eq] at hr2rB
              rw [hr2s_eq, hdl_eq] at hr2sB
              exact ⟨decodeRoot hwf' hnodup hsO hnomO' hPm hPn r₁ hr₁,
                decodeRoot hwf' hnodup hsO hnomO' hPm hPn r₂ hr₂, pm₁, pm₂, hpm₁, hpm₂,
                (subToRootB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
                  _ (hms_lt (h₁ k)) _ (hst_lt' (h₁ k)).1 r₁ hr₁ pm₁ hpm₁).mp hs2rB,
                (rootToRootB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
                  r₁ hr₁ pm₁ hpm₁ r₂ hr₂ pm₂ hpm₂).mp hr2rB,
                (rootToSubB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
                  r₂ hr₂ pm₂ hpm₂ _ (hms_lt (h₂ k)) _ (hst_lt' (h₂ k)).2).mp hr2sB⟩
        · have hrc : T.base.roles.contains r = false := by
            rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]; exact hr
          simp only [hr, hrc, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
            List.mem_range, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hak ⊢
          rcases hak with ⟨ia₁, hia₁, ia₂, hia₂, ⟨hmem_s, hri₁⟩, hri₂⟩
          have ha₁ : OList.getD ia₁ 0 ∈ OList.toFinset := by
            rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia₁,
              Option.getD_some]
            exact List.getElem_mem hia₁
          have ha₂ : OList.getD ia₂ 0 ∈ OList.toFinset := by
            rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia₂,
              Option.getD_some]
            exact List.getElem_mem hia₂
          obtain ⟨r₁, hr₁, hri₁', hdec₁⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha₁
          obtain ⟨r₂, hr₂, hri₂', hdec₂⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha₂
          rw [hri₁'] at hri₁; rw [hri₂'] at hri₂
          have hm₁ : r₁ = vecGet P M msCode (nodeOf t₁).1 := Option.some.inj hri₁
          have hm₂ : r₂ = vecGet P M msCode (nodeOf t₂).1 := Option.some.inj hri₂
          refine ⟨OList.getD ia₁ 0, ha₁, OList.getD ia₂ 0, ha₂, hmem_s, ?_, ?_⟩
          · dsimp only [ms]; rw [← hm₁]; dsimp only [decodeMS_def]
            simp only [hr₁, ↓reduceDIte, hdec₁]
          · dsimp only [ms]; rw [← hm₂]; dsimp only [decodeMS_def]
            simp only [hr₂, ↓reduceDIte, hdec₂]
    hedge := fun i j hij => by
      have hed := hokEdges i.1 i.2
      rcases hpar_match i with ⟨hp0, hpn⟩ | ⟨j', hpj, hpSome⟩
      · rw [hpn] at hij; cases hij
      · have hj_eq : j' = j := Option.some.inj (hpSome.symm.trans hij)
        rw [hj_eq] at hpj
        dsimp only [N] at hpj
        simp only [hpj, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq,
          ↓reduceIte, Nat.add_sub_cancel] at hed
        let uList := edgeUpAtoms T cq par nodeOf h₁ j i
        let dList := edgeDnAtoms T cq par nodeOf h₂ j i
        have huKs_eq : ((List.range K).filter fun k =>
            edgeUpAtomB T P N parCode termCode h1Code i.1 j.1 terms
              (cq.atoms.getD k (.top (.const 0))) k) = uList.map Fin.val := by
          symm
          refine list_filter_finRange_map_val _ _ fun k => ?_
          have hgetD : cq.atoms.getD k.1 (.top (.const 0)) = cq.atoms.get k := by
            simp [List.getD_eq_getElem?_getD, k.2, List.get_eq_getElem]
          rw [hgetD]
          cases cq.atoms.get k with
          | top _ | bot _ | concept _ _ => rfl
          | role r t₁ t₂ =>
            dsimp only [edgeUpAtomB]
            rw [Bool.eq_iff_iff, ← steinerAncIterB_iff hpar_match i (nodeOf t₁),
              ← steinerAncIterB_iff hpar_match (h₁ k) j]
            simp [nodeOf, h₁]
        have hdKs_eq : ((List.range K).filter fun k =>
            edgeDnAtomB T P N parCode termCode h2Code i.1 j.1 terms
              (cq.atoms.getD k (.top (.const 0))) k) = dList.map Fin.val := by
          symm
          refine list_filter_finRange_map_val _ _ fun k => ?_
          have hgetD : cq.atoms.getD k.1 (.top (.const 0)) = cq.atoms.get k := by
            simp [List.getD_eq_getElem?_getD, k.2, List.get_eq_getElem]
          rw [hgetD]
          cases cq.atoms.get k with
          | top _ | bot _ | concept _ _ => rfl
          | role r t₁ t₂ =>
            dsimp only [edgeDnAtomB]
            rw [Bool.eq_iff_iff, ← steinerAncIterB_iff hpar_match i (nodeOf t₂),
              ← steinerAncIterB_iff hpar_match (h₂ k) j]
            simp [nodeOf, h₂]
        dsimp only [N, K, terms] at huKs_eq hdKs_eq
        rw [huKs_eq, hdKs_eq] at hed
        have huNFAs_eq : (uList.map Fin.val).map (fun k => atomNFAs.getD k ⟨2, []⟩) =
            uList.map (atomRoleNFA T rank dir B cq) := by
          rw [List.map_map]
          refine List.map_congr_left fun k hk => ?_
          simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
          dsimp only [Function.comp_apply, atomRoleNFA_def]
          rw [hatomNFA_getD k.1 k.2, atomRoleNFAB_eq hnfa k, List.get_eq_getElem]
          rw [List.get_eq_getElem] at hk
          cases hget : cq.atoms[k.1] with
          | top _ | bot _ | concept _ _ => simp [hget] at hk
          | role r t₁ t₂ =>
            rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
            simp [hk.1.1]
        have hdNFAs_eq : (dList.map Fin.val).map (fun k => atomNFAs.getD k ⟨2, []⟩) =
            dList.map (atomRoleNFA T rank dir B cq) := by
          rw [List.map_map]
          refine List.map_congr_left fun k hk => ?_
          simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
          dsimp only [Function.comp_apply, atomRoleNFA_def]
          rw [hatomNFA_getD k.1 k.2, atomRoleNFAB_eq hnfa k, List.get_eq_getElem]
          rw [List.get_eq_getElem] at hk
          cases hget : cq.atoms[k.1] with
          | top _ | bot _ | concept _ _ => simp [hget] at hk
          | role r t₁ t₂ =>
            rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
            simp [hk.1.1]
        have huDLs_eq : (uList.map Fin.val).map (fun k => atomDLs.getD k []) =
            (uList.map (atomRoleNFA T rank dir B cq)).map
              (downLoopB T' OList.length P (satInvTbl T') st roots) := by
          rw [← huNFAs_eq, List.map_map, List.map_map, List.map_map]
          refine List.map_congr_left fun k _ => ?_
          exact hatomDL_getD k.1 k.2
        have hdDLs_eq : (dList.map Fin.val).map (fun k => atomDLs.getD k []) =
            (dList.map (atomRoleNFA T rank dir B cq)).map
              (downLoopB T' OList.length P (satInvTbl T') st roots) := by
          rw [← hdNFAs_eq, List.map_map, List.map_map, List.map_map]
          refine List.map_congr_left fun k _ => ?_
          exact hatomDL_getD k.1 k.2
        rw [huNFAs_eq, hdNFAs_eq, huDLs_eq, hdDLs_eq, List.map_map, List.map_map,
          List.map_map, List.map_map] at hed
        have hWFu : ∀ A ∈ uList.map (atomRoleNFA T rank dir B cq), A.WellFormed := by
          intro A hA
          rcases List.mem_map.mp hA with ⟨k, hk, rfl⟩
          simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
          dsimp only [atomRoleNFA_def]
          rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk
          cases hget : cq.atoms[k.1] with
          | top _ | bot _ | concept _ _ => simp [hget] at hk
          | role r t₁ t₂ =>
            rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
            exact hNFA_wf r hk.1.1
        have hWFd : ∀ A ∈ dList.map (atomRoleNFA T rank dir B cq), A.WellFormed := by
          intro A hA
          rcases List.mem_map.mp hA with ⟨k, hk, rfl⟩
          simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
          dsimp only [atomRoleNFA_def]
          rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk
          cases hget : cq.atoms[k.1] with
          | top _ | bot _ | concept _ _ => simp [hget] at hk
          | role r t₁ t₂ =>
            rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
            exact hNFA_wf r hk.1.1
        have huLen_le : uList.length ≤ K :=
          (List.length_filter_le _ _).trans (by simp [List.length_finRange, K])
        have hdLen_le : dList.length ≤ K :=
          (List.length_filter_le _ _).trans (by simp [List.length_finRange, K])
        have hP_ch_edge : M * maxQ ^ ((uList.map (atomRoleNFA T rank dir B cq)).length +
            (dList.map (atomRoleNFA T rank dir B cq)).length) ≤ P := by
          refine le_trans (Nat.mul_le_mul_left M
            (Nat.pow_le_pow_right hmaxQ_pos (by simp only [List.length_map]; omega))) hP_chain
        have huT_lt : ∀ idx (hidx : idx < (uList.map (atomRoleNFA T rank dir B cq)).length),
            (uList.map fun k => uSt k j).getD idx 0 <
              ((uList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩).numStates := by
          intro idx hidx
          have hidx' : idx < uList.length := by simpa using hidx
          let k := uList.get ⟨idx, hidx'⟩
          have hk_mem : k ∈ uList := List.get_mem _ _
          simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk_mem
          have hak := hokAtoms k.1 k.2
          have hgetD : cq.atoms.getD k.1 (.top (.const 0)) = cq.atoms[k.1] := by
            simp [List.getD_eq_getElem?_getD, k.2]
          rw [hgetD] at hak
          have hgetU : (uList.map fun k => uSt k j).getD idx 0 = uSt k j := by
            simp [k, List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
          have hgetA : (uList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩ =
              atomRoleNFA T rank dir B cq k := by
            simp [k, List.get_eq_getElem]
          rw [hgetU, hgetA]; dsimp only [atomRoleNFA_def]
          rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk_mem
          cases hget : cq.atoms[k.1] with
          | top _ | bot _ | concept _ _ => simp [hget] at hk_mem
          | role r t₁ t₂ =>
            rw [hget] at hk_mem hak
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_mem
            have hrc : T.base.roles.contains r = true := List.contains_iff_mem.mpr hk_mem.1.1
            simp only [hrc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
              List.mem_range, decide_eq_true_eq] at hak
            have hA_eq : atomNFAs.getD k.1 ⟨2, []⟩ = buildRoleNFAs T rank dir B r := by
              rw [hatomNFA_getD k.1 k.2, atomRoleNFAB_eq hnfa k, List.get_eq_getElem, hget]
              simp [hk_mem.1.1]
            rw [hA_eq] at hak
            exact (hak.1.1.1.2 j.1 j.2).1
        have hdB_lt : ∀ idx (hidx : idx < (dList.map (atomRoleNFA T rank dir B cq)).length),
            (dList.map fun k => dSt k i).getD idx 0 <
              ((dList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩).numStates := by
          intro idx hidx
          have hidx' : idx < dList.length := by simpa using hidx
          let k := dList.get ⟨idx, hidx'⟩
          have hk_mem : k ∈ dList := List.get_mem _ _
          simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk_mem
          have hak := hokAtoms k.1 k.2
          have hgetD : cq.atoms.getD k.1 (.top (.const 0)) = cq.atoms[k.1] := by
            simp [List.getD_eq_getElem?_getD, k.2]
          rw [hgetD] at hak
          have hgetD' : (dList.map fun k => dSt k i).getD idx 0 = dSt k i := by
            simp [k, List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
          have hgetA : (dList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩ =
              atomRoleNFA T rank dir B cq k := by
            simp [k, List.get_eq_getElem]
          rw [hgetD', hgetA]; dsimp only [atomRoleNFA_def]
          rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk_mem
          cases hget : cq.atoms[k.1] with
          | top _ | bot _ | concept _ _ => simp [hget] at hk_mem
          | role r t₁ t₂ =>
            rw [hget] at hk_mem hak
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_mem
            have hrc : T.base.roles.contains r = true := List.contains_iff_mem.mpr hk_mem.1.1
            simp only [hrc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
              List.mem_range, decide_eq_true_eq] at hak
            have hA_eq : atomNFAs.getD k.1 ⟨2, []⟩ = buildRoleNFAs T rank dir B r := by
              rw [hatomNFA_getD k.1 k.2, atomRoleNFAB_eq hnfa k, List.get_eq_getElem, hget]
              simp [hk_mem.1.1]
            rw [hA_eq] at hak
            exact (hak.1.1.1.2 i.1 i.2).2
        have hed' : chainEdgeCheckB T' OList.length P maxQ (satInvTbl T') st roots
            (uList.map (atomRoleNFA T rank dir B cq))
            (dList.map (atomRoleNFA T rank dir B cq))
            ((uList.map (atomRoleNFA T rank dir B cq)).map
              (downLoopB T' OList.length P (satInvTbl T') st roots))
            ((dList.map (atomRoleNFA T rank dir B cq)).map
              (downLoopB T' OList.length P (satInvTbl T') st roots))
            (vecGet P M msCode j.1) (vecGet P M msCode i.1)
            (uList.map fun k => uSt k j) (dList.map fun k => dSt k j)
            (uList.map fun k => uSt k i) (dList.map fun k => dSt k i) = true := by
          refine Eq.trans ?_ hed
          congr 1 <;> simp [List.map_map, uSt, dSt, N, maxQ, atomNFAs]
        obtain ⟨u₀, dEnd, hu₀_len, hdEnd_len, hcr, huDL, hdDL⟩ :=
          chainEdgeCheckB_sound hwf' hnodup hsO hnomO' hPm hPn hmaxQ_pos hWFu hWFd
            (hms_lt j) (hms_lt i) (by simp) (by simp) huT_lt hdB_lt hP_ch_edge hed'
        refine ⟨u₀, dEnd, by simpa using hu₀_len, by simpa using hdEnd_len, hcr,
          fun idx hidx => ?_, fun idx hidx => ?_⟩
        · have h1 := huDL idx (by simpa using hidx)
          have hA : (uList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, by simpa using hidx⟩ =
              atomRoleNFA T rank dir B cq (uList.get ⟨idx, hidx⟩) := by simp [List.get_eq_getElem]
          have hT : (uList.map fun k => uSt k j).getD idx 0 = uSt (uList.get ⟨idx, hidx⟩) j := by
            have hidx' : idx < uList.length := hidx
            simp [List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
          rw [hA, hT] at h1; exact h1
        · have h1 := hdDL idx (by simpa using hidx)
          have hA : (dList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, by simpa using hidx⟩ =
              atomRoleNFA T rank dir B cq (dList.get ⟨idx, hidx⟩) := by simp [List.get_eq_getElem]
          have hB : (dList.map fun k => dSt k i).getD idx 0 = dSt (dList.get ⟨idx, hidx⟩) i := by
            have hidx' : idx < dList.length := hidx
            simp [List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
          rw [hA, hB] at h1; exact h1
  }⟩

theorem atomRoleNFAB_eq2 :
    ∀ (T : HornSROIQTBox) (nfaTbl : List RoleNFA) (a : CQAtom),
      (∀ (r : ℕ) (t₁ t₂ : Term), a = CQAtom.role r t₁ t₂ → False) →
        atomRoleNFAB T nfaTbl a = singleRoleNFA 0 :=
  fun T => atomRoleNFAB.eq_2 T

theorem edgeDnAtomB_eq2 :
    ∀ (T : HornSROIQTBox) (P N parCode termCode h2Code i j : ℕ) (terms : List Term)
      (a : CQAtom) (k : ℕ),
      (∀ (r : ℕ) (t₁ t₂ : Term), a = CQAtom.role r t₁ t₂ → False) →
        edgeDnAtomB T P N parCode termCode h2Code i j terms a k = false :=
  fun T => edgeDnAtomB.eq_2 T

theorem edgeUpAtomB_eq2 :
    ∀ (T : HornSROIQTBox) (P N parCode termCode h1Code i j : ℕ) (terms : List Term)
      (a : CQAtom) (k : ℕ),
      (∀ (r : ℕ) (t₁ t₂ : Term), a = CQAtom.role r t₁ t₂ → False) →
        edgeUpAtomB T P N parCode termCode h1Code i j terms a k = false :=
  fun T => edgeUpAtomB.eq_2 T

theorem atomRoleNFAB_eq1 (T : HornSROIQTBox) (nfaTbl : List RoleNFA) (r : ℕ) (t₁ t₂ : Term) :
    atomRoleNFAB T nfaTbl (CQAtom.role r t₁ t₂) =
        if T.base.roles.contains r = true then lookupNFA T.base.roles nfaTbl r
        else singleRoleNFA 0 :=
  rfl

theorem checkSteinerWitnessB_def (T : HornSROIQTBox) (T' : HornALCHOIQTBox) (s : State)
    (OList : List ℕ) (P : ℕ) (invTbl : List ℕ) (st : List Bool) (roots : List ℕ) (cq : CQ)
    (env : List (ℕ × ℕ)) (atomNFAs : List RoleNFA) (maxQ : ℕ)
    (atomDLs atomS2Rs atomR2Ss atomR2Rs : List (List Bool))
    (N parCode msCode termCode h1Code h2Code uStCode dStCode : ℕ) :
    checkSteinerWitnessB T T' s OList P invTbl st roots cq env atomNFAs maxQ atomDLs atomS2Rs
      atomR2Ss atomR2Rs N parCode msCode termCode h1Code h2Code uStCode dStCode = (
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let U := satU OList.length T'.concepts.length P
  let terms := cqTerms cq
  let K := cq.atoms.length
  -- (A) Forest parent/Markov-state validity
  let okParMs := (List.range N).all fun i =>
    let p := vecGet P (N + 1) parCode i
    let m := vecGet P M msCode i
    decide (m < M) &&
    (if p == 0 then decide (m < numR) else decide (p ≤ i) && decide (numR ≤ m))
  -- (B) Ground term binding
  let okGround := terms.all fun t =>
    match termGroundValB cq env t with
    | none => true
    | some a =>
      match rootIdxOfInd OList U st roots a with
      | none => false
      | some r => vecGet P M msCode (vecGet P N termCode ((terms.idxOf? t).getD 0)) == r
  -- (C) Local atom satisfaction
  let okAtoms := (List.range K).all fun k =>
    match cq.atoms.getD k (.top (.const 0)) with
    | .top _ => true
    | .bot _ => false
    | .concept c t =>
      let nd := vecGet P N termCode ((terms.idxOf? t).getD 0)
      let m := vecGet P M msCode nd
      match T'.concepts.idxOf? c with
      | some jc => satGetCon U st jc (msNodeU OList.length twoM roots m)
      | none =>
        (List.range OList.length).any fun ia =>
          let a := OList.getD ia 0
          s.contains ⟨conceptPred c, [a]⟩ && (rootIdxOfInd OList U st roots a == some m)
    | .role r t₁ t₂ =>
      let i₁ := vecGet P N termCode ((terms.idxOf? t₁).getD 0)
      let i₂ := vecGet P N termCode ((terms.idxOf? t₂).getD 0)
      if T.base.roles.contains r then
        let A := atomNFAs.getD k ⟨2, []⟩
        let q := A.numStates
        let dl := atomDLs.getD k []
        let s2r := atomS2Rs.getD k []
        let r2s := atomR2Ss.getD k []
        let r2r := atomR2Rs.getD k []
        let h1 := vecGet P N h1Code k
        let h2 := vecGet P N h2Code k
        steinerAncIterB P N parCode h1 i₁ &&
        steinerAncIterB P N parCode h2 i₂ &&
        ((List.range N).all fun i =>
          decide (vecGet P maxQ uStCode (k * N + i) < q) &&
          decide (vecGet P maxQ dStCode (k * N + i) < q)) &&
        dl.getD ((vecGet P M msCode i₁ * q + 0) * q + vecGet P maxQ uStCode (k * N + i₁)) false &&
        dl.getD ((vecGet P M msCode i₂ * q + vecGet P maxQ dStCode (k * N + i₂)) * q + 1) false &&
        (((h1 == h2) &&
          dl.getD ((vecGet P M msCode h1 * q + vecGet P maxQ uStCode (k * N + h1)) * q +
            vecGet P maxQ dStCode (k * N + h2)) false) ||
         (List.range numR).any fun r₁ =>
           (List.range numR).any fun r₂ =>
             (List.range q).any fun pm₁ =>
               (List.range q).any fun pm₂ =>
                 s2r.getD (((vecGet P M msCode h1 * q +
                   vecGet P maxQ uStCode (k * N + h1)) * numR + r₁) * q + pm₁) false &&
                 r2r.getD (((r₁ * q + pm₁) * numR + r₂) * q + pm₂) false &&
                 r2s.getD (((r₂ * q + pm₂) * M + vecGet P M msCode h2) * q +
                   vecGet P maxQ dStCode (k * N + h2)) false)
      else
        let m₁ := vecGet P M msCode i₁
        let m₂ := vecGet P M msCode i₂
        (List.range OList.length).any fun ia₁ =>
          (List.range OList.length).any fun ia₂ =>
            let a₁ := OList.getD ia₁ 0
            let a₂ := OList.getD ia₂ 0
            s.contains ⟨rolePred r, [a₁, a₂]⟩ &&
            (rootIdxOfInd OList U st roots a₁ == some m₁) &&
            (rootIdxOfInd OList U st roots a₂ == some m₂)
  -- (D) Compressed-edge reachability
  let okEdges := (List.range N).all fun i =>
    let p := vecGet P (N + 1) parCode i
    if p == 0 then true
    else
      let j := p - 1
      let uKs := (List.range K).filter fun k =>
        edgeUpAtomB T P N parCode termCode h1Code i j terms (cq.atoms.getD k (.top (.const 0))) k
      let dKs := (List.range K).filter fun k =>
        edgeDnAtomB T P N parCode termCode h2Code i j terms (cq.atoms.getD k (.top (.const 0))) k
      chainEdgeCheckB T' OList.length P maxQ invTbl st roots
        (uKs.map fun k => atomNFAs.getD k ⟨2, []⟩)
        (dKs.map fun k => atomNFAs.getD k ⟨2, []⟩)
        (uKs.map fun k => atomDLs.getD k [])
        (dKs.map fun k => atomDLs.getD k [])
        (vecGet P M msCode j) (vecGet P M msCode i)
        (uKs.map fun k => vecGet P maxQ uStCode (k * N + j))
        (dKs.map fun k => vecGet P maxQ dStCode (k * N + j))
        (uKs.map fun k => vecGet P maxQ uStCode (k * N + i))
        (dKs.map fun k => vecGet P maxQ dStCode (k * N + i))
  okParMs && okGround && okAtoms && okEdges
) := rfl

theorem cqTerms_def (cq : CQ) : cqTerms cq = (cq.atoms.map CQAtom.terms).flatten := rfl

theorem edgeDnAtomB_eq1 (T : HornSROIQTBox) (P N parCode termCode h2Code i j : ℕ)
    (terms : List Term) (k r : ℕ) (t₁ t₂ : Term) :
    edgeDnAtomB T P N parCode termCode h2Code i j terms (CQAtom.role r t₁ t₂) k =
        (T.base.roles.contains r &&
            steinerAncIterB P N parCode i
              (vecGet P N termCode ((List.idxOf? t₂ terms).getD 0)) &&
          steinerAncIterB P N parCode (vecGet P N h2Code k) j) :=
  rfl

theorem edgeUpAtomB_eq1 (T : HornSROIQTBox) (P N parCode termCode h1Code i j : ℕ)
    (terms : List Term) (k r : ℕ) (t₁ t₂ : Term) :
    edgeUpAtomB T P N parCode termCode h1Code i j terms (CQAtom.role r t₁ t₂) k =
        (T.base.roles.contains r &&
            steinerAncIterB P N parCode i
              (vecGet P N termCode ((List.idxOf? t₁ terms).getD 0)) &&
          steinerAncIterB P N parCode (vecGet P N h1Code k) j) :=
  rfl

theorem evalCQB_def (T : HornSROIQTBox) (T' : HornALCHOIQTBox) (nfaTbl : List RoleNFA) (s : State)
    (OList : List ℕ) (P : ℕ) (invTbl : List ℕ) (st : List Bool) (roots : List ℕ)
    (reach : List Bool) (cq : CQ) (env : List (ℕ × ℕ)) :
    evalCQB T T' nfaTbl s OList P invTbl st roots reach cq env = (
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let K := cq.atoms.length
  let terms := cqTerms cq
  let atomNFAs := cq.atoms.map (atomRoleNFAB T nfaTbl)
  let maxQ := atomNFAs.foldl (fun acc A => max acc A.numStates) 2
  let atomDLs := atomNFAs.map (downLoopB T' OList.length P invTbl st roots)
  let atomS2Rs := (List.range K).map fun k =>
    subToRootB T' OList.length P invTbl st roots (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Ss := (List.range K).map fun k =>
    rootToSubB T' OList.length P invTbl st roots (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Rs := (List.range K).map fun k =>
    rootToRootB T' OList.length P invTbl st roots (atomNFAs.getD k ⟨2, []⟩)
      (atomDLs.getD k []) (atomS2Rs.getD k []) (atomR2Ss.getD k []) reach
  (List.range (8 * K + 1)).any fun N0 =>
    let N := N0 + 1
    (List.range (powCapP P (N + 1) N)).any fun parCode =>
      (List.range (powCapP P M N)).any fun msCode =>
        (List.range (powCapP P N terms.length)).any fun termCode =>
          (List.range (powCapP P N K)).any fun h1Code =>
            (List.range (powCapP P N K)).any fun h2Code =>
              (List.range (powCapP P maxQ (K * N))).any fun uStCode =>
                (List.range (powCapP P maxQ (K * N))).any fun dStCode =>
                  checkSteinerWitnessB T T' s OList P invTbl st roots cq env
                    atomNFAs maxQ atomDLs atomS2Rs atomR2Ss atomR2Rs
                    N parCode msCode termCode h1Code h2Code uStCode dStCode
) := rfl

theorem evalUCQB_def (T : HornSROIQTBox) (T' : HornALCHOIQTBox) (nfaTbl : List RoleNFA)
    (s : State) (OList : List ℕ) (P : ℕ) (invTbl : List ℕ) (st : List Bool) (roots : List ℕ)
    (reach : List Bool) (uq : UCQ) (env : List (ℕ × ℕ)) :
    evalUCQB T T' nfaTbl s OList P invTbl st roots reach uq env = (
  satGetBot st || uq.any fun cq =>
    evalCQB T T' nfaTbl s OList P invTbl st roots reach cq env
  ) := rfl

theorem termGroundValB_eq1 (cq : CQ) (env : List (ℕ × ℕ)) (c : ℕ) :
    termGroundValB cq env (Term.const c) = some c := rfl

theorem termGroundValB_eq2 (cq : CQ) (env : List (ℕ × ℕ)) (v : ℕ) :
    termGroundValB cq env (Term.var v) =
        if cq.exVars.contains v = true then none else some (envLookup env v) :=
  rfl

end Papers.arxiv_2203_09361
