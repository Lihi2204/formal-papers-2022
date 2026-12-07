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

public import Papers.arxiv_2203_09361.HornALCHOIQComplete
public import Papers.arxiv_2203_09361.HornALCHOIQCompleteAPI
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fintype.Fin

/-!
# Bit-Vector Datalog¬ Rewriting for Horn-ALCHOIQ: Construction, Stratification & Size

This module defines the polynomial-size stratified bit-vector Datalog¬ rewriting
`hornALCHOIQProg` for any normal-form Horn-$\mathcal{ALCHOIQ}$ TBox `T`, UCQ `uq`, free variable
list `freeVars`, and original signature `sigList` (`appendix.tex:54-288`, Theorem 2).

It proves:
- freshness of all derived and answer predicates relative to `sigList` (`hornALCHOIQProg_disj`),
- stratification in 5 strata `0..4` (`hornALCHOIQStrat`),
- safety / range-restriction (`hornALCHOIQProg_isSafe`),
- inclusion of `{0, 1, 2} ∪ T.nominals ∪ uq.consts` in `consts`,
- an explicit polynomial size bound in `‖T‖ + ‖uq‖ + ‖freeVars‖ + ‖sigList‖`.

The semantic equivalence (`EntailsUCQ ↔ ansPred ∈ model`) and **Theorem 2**
(`hornALCHOIQ_ucq_poly_datalogNeg_rewritable`) are proved in `HornALCHOIQRewriting.lean`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Bit-Vector Tuple Encodings -/

/-- Encode a Boolean as `0` or `1`. -/
@[expose]
def encBool (b : Bool) : ℕ := if b then 1 else 0

/-- Encode a concept subset `X ⊆ Fin m` as a length-`m` bit vector of `0`/`1`. -/
@[expose]
def encCSet {m : ℕ} (X : Finset (Fin m)) : List ℕ :=
  (List.finRange m).map fun i => encBool (decide (i ∈ X))

/-- Encode a role subset `R ⊆ Fin k` as a length-`k` bit vector of `0`/`1`. -/
@[expose]
def encRSet {k : ℕ} (R : Finset (Fin k)) : List ℕ :=
  (List.finRange k).map fun j => encBool (decide (j ∈ R))

/-- Encode a `SatNode m` as a length-`(m + 2)` tuple using a leading `isInd` tag bit
(`1` for `.ind a`, `0` for `.anon X`) so `.ind 0` never collides with `.anon ∅`. -/
@[expose]
def encNode {m : ℕ} : SatNode m → List ℕ
  | .ind a => [1, a] ++ List.replicate m 0
  | .anon X => [0, 0] ++ encCSet X

/-- Encode a `COElem m k` as a length-`(m + k + 4)` tuple using a leading `isNamed` tag bit
(`1` for `.named w`, `0` for `.anon R X c`). -/
@[expose]
def encCO {m k : ℕ} : COElem m k → List ℕ
  | .named w => [1] ++ encNode w ++ List.replicate k 0 ++ [0]
  | .anon R X c => [0] ++ encNode (.anon X) ++ encRSet R ++ [c.val]

/-- Node tuple arity `m + 2`. -/
@[expose]
def nodeAr (m : ℕ) : ℕ := m + 2

/-- `COElem` tuple arity `m + k + 4`. -/
@[expose]
def coAr (m k : ℕ) : ℕ := m + k + 4

theorem encCSet_length {m : ℕ} (X : Finset (Fin m)) : (encCSet X).length = m := by
  simp [encCSet]

theorem encRSet_length {k : ℕ} (R : Finset (Fin k)) : (encRSet R).length = k := by
  simp [encRSet]

theorem encNode_length {m : ℕ} (u : SatNode m) : (encNode u).length = nodeAr m := by
  cases u <;> simp [encNode, encCSet_length, nodeAr]

theorem encCO_length {m k : ℕ} (e : COElem m k) : (encCO e).length = coAr m k := by
  cases e <;> simp [encCO, encNode_length, encRSet_length, nodeAr, coAr] <;> omega

theorem encCSet_injective {m : ℕ} {X Y : Finset (Fin m)} (h : encCSet X = encCSet Y) :
    X = Y := by
  ext i
  have hget : (encCSet X)[i.val]'(by rw [encCSet_length]; exact i.isLt) =
      (encCSet Y)[i.val]'(by rw [encCSet_length]; exact i.isLt) := by
    simp [h]
  simp only [encCSet, List.getElem_map, List.getElem_finRange, encBool] at hget
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy] at hget ⊢

theorem encRSet_injective {k : ℕ} {R S : Finset (Fin k)} (h : encRSet R = encRSet S) :
    R = S :=
  encCSet_injective h

theorem encNode_injective {m : ℕ} {u v : SatNode m} (h : encNode u = encNode v) : u = v := by
  cases u <;> cases v <;>
    simp only [encNode, List.cons_append, List.nil_append, List.cons.injEq] at h
  · exact congrArg SatNode.ind h.2.1
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact congrArg SatNode.anon (encCSet_injective h.2.2)

theorem encCO_injective {m k : ℕ} {x y : COElem m k} (h : encCO x = encCO y) : x = y := by
  cases x with
  | named w₁ =>
    cases y with
    | named w₂ =>
      simp only [encCO, List.cons_append, List.nil_append, List.cons.injEq,
        List.append_cancel_right_eq] at h
      exact congrArg COElem.named (encNode_injective h.2)
    | anon _ _ _ =>
      simp only [encCO, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | anon R₁ X₁ c₁ =>
    cases y with
    | named _ =>
      simp only [encCO, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
    | anon R₂ X₂ c₂ =>
      simp only [encCO, List.cons_append, List.nil_append, List.cons.injEq] at h
      have htail := h.2
      have hlen1 : (encNode (.anon X₁) ++ encRSet R₁).length =
          (encNode (.anon X₂) ++ encRSet R₂).length := by
        simp [encNode_length, encRSet_length]
      have hsplit1 := List.append_inj htail hlen1
      have hc : c₁ = c₂ := Fin.ext (by simpa using hsplit1.2)
      have hlen2 : (encNode (.anon X₁)).length = (encNode (.anon X₂)).length := by
        simp [encNode_length]
      have hsplit2 := List.append_inj hsplit1.1 hlen2
      have hX : X₁ = X₂ := by
        have := encNode_injective hsplit2.1; cases this; rfl
      have hR : R₁ = R₂ := encRSet_injective hsplit2.2
      subst hR; subst hX; subst hc; rfl

/-- Decode a length-`m` list of `0`/`1` back to a `Finset (Fin m)`. -/
@[expose]
def decFinset {m : ℕ} (l : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => l[i.val]? == some 1

theorem encCSet_decFinset {m : ℕ} {l : List ℕ} (hlen : l.length = m)
    (hbits : ∀ x ∈ l, x = 0 ∨ x = 1) :
    encCSet (decFinset (m := m) l) = l := by
  apply List.ext_getElem (by rw [encCSet_length, hlen])
  intro i h1 h2
  simp only [encCSet, List.getElem_map, List.getElem_finRange, Fin.val_cast, decFinset,
    Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, encBool]
  rw [List.getElem?_eq_getElem h2]
  rcases hbits l[i] (List.getElem_mem h2) with h0 | h1'
  · simp [h0]
  · simp [h1']

theorem decFinset_encCSet {m : ℕ} (X : Finset (Fin m)) :
    decFinset (m := m) (encCSet X) = X := by
  apply encCSet_injective
  apply encCSet_decFinset (encCSet_length X)
  intro x hx
  simp only [encCSet, List.mem_map, encBool] at hx
  obtain ⟨_, _, rfl⟩ := hx
  split_ifs <;> simp

/-! ### Fresh Predicate Allocation via `Nat.pair` -/

/-- Fresh base predicate ID strictly above all predicates in `sigList`, `T.concepts`, and
`T.roles`. -/
@[expose]
def rewFreshId (T : HornALCHOIQTBox) (sigList : List PredSym) : ℕ :=
  (sigList.foldr (fun p acc => max p.id acc) 0) +
    (T.concepts.foldr max 0) + (T.roles.foldr max 0) + 10

/-- Allocate a fresh predicate with category `cat`, sub-index `sub`, and `arity`. -/
@[expose]
def rewPred (freshId cat sub arity : ℕ) : PredSym :=
  ⟨freshId + Nat.pair cat sub, arity⟩

theorem rewPred_id_ge (freshId cat sub arity : ℕ) :
    freshId ≤ (rewPred freshId cat sub arity).id :=
  Nat.le_add_right freshId _

theorem rewPred_cat_of_eq {freshId c₁ s₁ a₁ c₂ s₂ a₂ : ℕ}
    (h : rewPred freshId c₁ s₁ a₁ = rewPred freshId c₂ s₂ a₂) :
    c₁ = c₂ ∧ s₁ = s₂ ∧ a₁ = a₂ := by
  simp only [rewPred, PredSym.mk.injEq] at h
  have hp : Nat.pair c₁ s₁ = Nat.pair c₂ s₂ := by omega
  have h1 := congrArg (fun n => (Nat.unpair n).1) hp
  have h2 := congrArg (fun n => (Nat.unpair n).2) hp
  simp only [Nat.unpair_pair] at h1 h2
  exact ⟨h1, h2, h.2⟩

/-- Category-to-stratum map (5 strata `0..4`). -/
@[expose]
def catStratum (cat : ℕ) : ℕ :=
  if cat ≤ 10 then 0
  else if cat ≤ 15 then 1
  else if cat ≤ 19 then 2
  else if cat = 20 then 3
  else 4

/-- Stratum function for `hornALCHOIQProg`. -/
@[expose]
def hornALCHOIQStratumFun (freshId : ℕ) (p : PredSym) : ℕ :=
  if p.id < freshId then 0
  else catStratum (Nat.unpair (p.id - freshId)).1

theorem hornALCHOIQStratumFun_rewPred (freshId cat sub arity : ℕ) :
    hornALCHOIQStratumFun freshId (rewPred freshId cat sub arity) = catStratum cat := by
  unfold hornALCHOIQStratumFun rewPred
  have hnot : ¬ (freshId + Nat.pair cat sub < freshId) := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.unpair_pair]

theorem hornALCHOIQStratumFun_lt (freshId : ℕ) (p : PredSym) :
    hornALCHOIQStratumFun freshId p < 5 := by
  cases p
  unfold hornALCHOIQStratumFun catStratum
  split_ifs <;> omega

/-! ### Predicate Constructors by Stratum -/

section Preds
variable (freshId m k : ℕ)

-- Stratum 0 (cat 0..10)
/-- Unary predicate holding for the two Boolean bit constants `0` and `1`. -/
@[expose] def pBit : PredSym := rewPred freshId 0 0 1
/-- Ternary predicate computing the bitwise maximum (`OR`) of two bits. -/
@[expose] def pMax : PredSym := rewPred freshId 1 0 3
/-- Binary predicate encoding the next-column relation in the saturation table. -/
@[expose] def pNextCol : PredSym := rewPred freshId 2 0 2
/-- Bit-vector lexicographic order predicate on anonymous `(R, X)` node tuples. -/
@[expose] def pAnonLe : PredSym := rewPred freshId 3 0 (2 * (k + m))
/-- Predicate marking active saturation nodes (`SatFact.active`). -/
@[expose] def pActive : PredSym := rewPred freshId 4 0 (nodeAr m)
/-- Predicate marking named saturation nodes (`SatFact.named`). -/
@[expose] def pNamed : PredSym := rewPred freshId 5 0 (nodeAr m)
/-- Equality predicate on saturation nodes (`SatFact.eq`). -/
@[expose] def pEq : PredSym := rewPred freshId 6 0 (2 * nodeAr m)
/-- Concept membership predicate for concept index `ic` on saturation nodes. -/
@[expose] def pConcept (ic : ℕ) : PredSym := rewPred freshId 7 ic (nodeAr m)
/-- Role membership predicate for role index `jr` on saturation nodes. -/
@[expose] def pRole (jr : ℕ) : PredSym := rewPred freshId 8 jr (2 * nodeAr m)
/-- Multi-role bit-vector predicate on pairs of saturation nodes (`SatFact.roles`). -/
@[expose] def pRoles : PredSym := rewPred freshId 9 0 (k + 2 * nodeAr m)
/-- Zero-ary inconsistency predicate (`SatFact.bot`). -/
@[expose] def pBot : PredSym := rewPred freshId 10 0 0

-- Stratum 1 (cat 11..15)
/-- Tree-step role predicate for role index `jr` on canonical-object tuples. -/
@[expose] def pRoleTr (jr : ℕ) : PredSym := rewPred freshId 11 jr (2 * coAr m k)
/-- Predicate marking active canonical objects (`CO`). -/
@[expose] def pCOActive : PredSym := rewPred freshId 12 0 (coAr m k)
/-- Concept membership predicate for concept index `ic` on canonical objects. -/
@[expose] def pConceptCO (ic : ℕ) : PredSym := rewPred freshId 13 ic (coAr m k)
/-- Role membership predicate for role index `jr` on canonical objects. -/
@[expose] def pRoleCO (jr : ℕ) : PredSym := rewPred freshId 14 jr (2 * coAr m k)
/-- Equality predicate on canonical objects. -/
@[expose] def pCOEq : PredSym := rewPred freshId 15 0 (2 * coAr m k)

-- Stratum 2 (cat 16..19)
/-- Predicate holding when a tuple of `L` canonical objects matches CQ `qIdx`. -/
@[expose] def pMatch (qIdx L : ℕ) : PredSym := rewPred freshId 16 qIdx (L * coAr m k)
/-- Filtering-graph edge predicate between terms `i` and `j` of CQ `qIdx`. -/
@[expose] def pFiltEdge (qIdx i j L : ℕ) : PredSym :=
  rewPred freshId 17 (Nat.pair qIdx (Nat.pair i j)) (L * coAr m k)
/-- Filtering-graph equality predicate between terms `i` and `j` of CQ `qIdx`. -/
@[expose] def pFiltEq (qIdx i j L : ℕ) : PredSym :=
  rewPred freshId 18 (Nat.pair qIdx (Nat.pair i j)) (L * coAr m k)
/-- Filtering-graph reachability predicate between terms `i` and `j` of CQ `qIdx`. -/
@[expose] def pFiltReach (qIdx i j L : ℕ) : PredSym :=
  rewPred freshId 19 (Nat.pair qIdx (Nat.pair i j)) (L * coAr m k)

-- Stratum 3 (cat 20)
/-- Predicate flagging an invalid (cyclic/unfilterable) CQ match for CQ `qIdx`. -/
@[expose] def pFiltBad (qIdx L : ℕ) : PredSym := rewPred freshId 20 qIdx (L * coAr m k)

-- Stratum 4 (cat 21)
/-- Answer predicate of arity `ar` for the UCQ Datalog¬ rewriting. -/
@[expose] def pAns (ar : ℕ) : PredSym := rewPred freshId 21 0 ar

end Preds

/-! ### Term-Vector Building Helpers -/

/-- Variable vector `[.var base, .var (base+1), ..., .var (base+len-1)]`. -/
@[expose]
def vBlock (base len : ℕ) : List Term :=
  (List.range len).map fun i => Term.var (base + i)

/-- Constant list `[.const c₀, ...]`. -/
@[expose]
def cList (cs : List ℕ) : List Term := cs.map Term.const

/-- Term vector for individual `.ind t`: `[1, t, 0, ..., 0]`. -/
@[expose]
def indVec (t : Term) (m : ℕ) : List Term :=
  [.const 1, t] ++ List.replicate m (.const 0)

/-- Term vector for anonymous node `.anon X`: `[0, 0] ++ xVars`. -/
@[expose]
def anonVec (xVars : List Term) : List Term :=
  [.const 0, .const 0] ++ xVars

/-- Term vector for `COElem.named u`: `[1] ++ u ++ replicate k 0 ++ [0]`. -/
@[expose]
def coNamedVec (u : List Term) (k : ℕ) : List Term :=
  [.const 1] ++ u ++ List.replicate k (.const 0) ++ [.const 0]

/-- Term vector for `COElem.anon R X c`: `[0, 0, 0] ++ xVars ++ rVars ++ [cTerm]`. -/
@[expose]
def coAnonVec (xVars rVars : List Term) (cTerm : Term) : List Term :=
  [.const 0, .const 0, .const 0] ++ xVars ++ rVars ++ [cTerm]

/-- Permute a role variable block `vBlock base k` by `T.invFin` to represent `T.invFinset R`. -/
@[expose]
def invRoleVars (T : HornALCHOIQTBox) (base : ℕ) : List Term :=
  (List.finRange T.roles.length).map fun j => Term.var (base + (T.invFin j).val)

/-- Positive literal shorthand. -/
@[expose]
def posLit (p : PredSym) (args : List Term) : Literal := ⟨true, ⟨p, args⟩⟩

/-- Negated literal shorthand. -/
@[expose]
def negLit (p : PredSym) (args : List Term) : Literal := ⟨false, ⟨p, args⟩⟩

/-- `pBit` guards on a list of terms (only emitted on `.var` terms). -/
@[expose]
def bitGuards (freshId : ℕ) (ts : List Term) : List Literal :=
  ts.map fun t => posLit (pBit freshId) [t]

/-- Elementwise `pMax` literals computing `t⃗ = a⃗ ∪ b⃗`. -/
@[expose]
def maxLits (freshId : ℕ) (a b c : List Term) : List Literal :=
  ((a.zip b).zip c).map fun ⟨⟨x, y⟩, z⟩ => posLit (pMax freshId) [x, y, z]

/-! ### Stratum-0 Rules: Bit/Color Helpers and `SatFact` Saturation -/

/-- Ground facts for `pBit`, `pMax`, `pNextCol` and `k + m + 1` rules for `pAnonLe`. -/
@[expose]
def primHelperRules (freshId m k : ℕ) : DatalogProgram :=
  let len := k + m
  let bitRules : DatalogProgram :=
    [⟨⟨pBit freshId, [.const 0]⟩, []⟩,
     ⟨⟨pBit freshId, [.const 1]⟩, []⟩]
  let maxRules : DatalogProgram :=
    [⟨⟨pMax freshId, [.const 0, .const 0, .const 0]⟩, []⟩,
     ⟨⟨pMax freshId, [.const 0, .const 1, .const 1]⟩, []⟩,
     ⟨⟨pMax freshId, [.const 1, .const 0, .const 1]⟩, []⟩,
     ⟨⟨pMax freshId, [.const 1, .const 1, .const 1]⟩, []⟩]
  let colRules : DatalogProgram :=
    [⟨⟨pNextCol freshId, [.const 0, .const 1]⟩, []⟩,
     ⟨⟨pNextCol freshId, [.const 1, .const 2]⟩, []⟩,
     ⟨⟨pNextCol freshId, [.const 2, .const 0]⟩, []⟩]
  let eqRule : DatalogRule :=
    let vs := vBlock 0 len
    ⟨⟨pAnonLe freshId m k, vs ++ vs⟩, bitGuards freshId vs⟩
  let ltRules : DatalogProgram :=
    (List.range len).map fun pos =>
      let pref := vBlock 0 pos
      let suf1 := vBlock pos (len - pos - 1)
      let suf2 := vBlock (pos + len) (len - pos - 1)
      let lhs := pref ++ [.const 0] ++ suf1
      let rhs := pref ++ [.const 1] ++ suf2
      ⟨⟨pAnonLe freshId m k, lhs ++ rhs⟩,
       bitGuards freshId pref ++ bitGuards freshId suf1 ++ bitGuards freshId suf2⟩
  bitRules ++ maxRules ++ colRules ++ (eqRule :: ltRules)

/-- Rules populating `pActive` and `pNamed` for all active individuals in `s.adom` (via `sigList`)
and all constants in `{0, 1, 2} ∪ T.nominals ∪ uq.consts`. -/
@[expose]
noncomputable def indSeedRules (T : HornALCHOIQTBox) (uq : UCQ) (sigList : List PredSym)
    (freshId : ℕ) : DatalogProgram :=
  let m := T.concepts.length
  let constList : List ℕ :=
    [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList
  let constRules : DatalogProgram :=
    constList.flatMap fun c =>
      [⟨⟨pActive freshId m, indVec (.const c) m⟩, []⟩,
       ⟨⟨pNamed freshId m, indVec (.const c) m⟩, []⟩]
  let sigRules : DatalogProgram :=
    sigList.flatMap fun p =>
      let args := vBlock 0 p.arity
      (List.range p.arity).flatMap fun pos =>
        [⟨⟨pActive freshId m, indVec (.var pos) m⟩, [posLit p args]⟩,
         ⟨⟨pNamed freshId m, indVec (.var pos) m⟩, [posLit p args]⟩]
  constRules ++ sigRules

/-- Core structural `SatFact` rules (ABox import, role/roles bridge, inverse roles, active_r,
anonymous concept membership, equality closure). -/
@[expose]
def satCoreRules (T : HornALCHOIQTBox) (freshId : ℕ) : DatalogProgram :=
  let m := T.concepts.length
  let k := T.roles.length
  let N := nodeAr m
  let aboxConcept : DatalogProgram :=
    (List.finRange m).map fun ic =>
      let c := T.concepts.get ic
      ⟨⟨pConcept freshId m ic.val, indVec (.var 0) m⟩, [posLit (conceptPred c) [.var 0]]⟩
  let aboxRole : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let r := T.roles.get jr
      ⟨⟨pRole freshId m jr.val, indVec (.var 0) m ++ indVec (.var 1) m⟩,
       [posLit (rolePred r) [.var 0, .var 1]]⟩
  let roleOfRoles : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let rVars := (vBlock 0 k).set jr.val (.const 1)
      let uVars := vBlock k N
      let vVars := vBlock (k + N) N
      ⟨⟨pRole freshId m jr.val, uVars ++ vVars⟩,
       [posLit (pRoles freshId m k) (rVars ++ uVars ++ vVars)]⟩
  let rolesOfRole : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let uVars := vBlock 0 N
      let vVars := vBlock N N
      let rConst := cList (encRSet (T.supClosure jr))
      ⟨⟨pRoles freshId m k, rConst ++ uVars ++ vVars⟩,
       [posLit (pRole freshId m jr.val) (uVars ++ vVars)]⟩
  let rolesInvNamed : DatalogRule :=
    let rVars := vBlock 0 k
    let rInv := invRoleVars T 0
    let uVars := vBlock k N
    let vVars := vBlock (k + N) N
    ⟨⟨pRoles freshId m k, rInv ++ vVars ++ uVars⟩,
     [posLit (pRoles freshId m k) (rVars ++ uVars ++ vVars),
      posLit (pNamed freshId m) vVars]⟩
  let rolesActiveR : DatalogRule :=
    let rVars := vBlock 0 k
    let uVars := vBlock k N
    let vVars := vBlock (k + N) N
    ⟨⟨pActive freshId m, vVars⟩,
     [posLit (pRoles freshId m k) (rVars ++ uVars ++ vVars)]⟩
  let anonMemConcept : DatalogProgram :=
    (List.finRange k).flatMap fun jr =>
      (List.finRange m).map fun ic =>
        let uVars := vBlock 0 N
        let yVars := (vBlock N m).set ic.val (.const 1)
        ⟨⟨pConcept freshId m ic.val, anonVec yVars⟩,
         [posLit (pRole freshId m jr.val) (uVars ++ anonVec yVars)]⟩
  let namedEq : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    ⟨⟨pNamed freshId m, vVars⟩,
     [posLit (pNamed freshId m) uVars, posLit (pEq freshId m) (uVars ++ vVars)]⟩
  let eqSymm : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    ⟨⟨pEq freshId m, vVars ++ uVars⟩, [posLit (pEq freshId m) (uVars ++ vVars)]⟩
  let eqTrans : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    let wVars := vBlock (2 * N) N
    ⟨⟨pEq freshId m, uVars ++ wVars⟩,
     [posLit (pEq freshId m) (uVars ++ vVars), posLit (pEq freshId m) (vVars ++ wVars)]⟩
  let conceptEq : DatalogProgram :=
    (List.finRange m).map fun ic =>
      let uVars := vBlock 0 N
      let vVars := vBlock N N
      ⟨⟨pConcept freshId m ic.val, vVars⟩,
       [posLit (pConcept freshId m ic.val) uVars, posLit (pEq freshId m) (uVars ++ vVars)]⟩
  let roleEqL : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let u1 := vBlock 0 N
      let u2 := vBlock N N
      let v := vBlock (2 * N) N
      ⟨⟨pRole freshId m jr.val, u2 ++ v⟩,
       [posLit (pRole freshId m jr.val) (u1 ++ v), posLit (pEq freshId m) (u1 ++ u2)]⟩
  let roleEqR : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let u := vBlock 0 N
      let v1 := vBlock N N
      let v2 := vBlock (2 * N) N
      ⟨⟨pRole freshId m jr.val, u ++ v2⟩,
       [posLit (pRole freshId m jr.val) (u ++ v1), posLit (pEq freshId m) (v1 ++ v2)]⟩
  let rolesEqL : DatalogRule :=
    let rVars := vBlock 0 k
    let u1 := vBlock k N
    let u2 := vBlock (k + N) N
    let v := vBlock (k + 2 * N) N
    ⟨⟨pRoles freshId m k, rVars ++ u2 ++ v⟩,
     [posLit (pRoles freshId m k) (rVars ++ u1 ++ v), posLit (pEq freshId m) (u1 ++ u2)]⟩
  let rolesEqR : DatalogRule :=
    let rVars := vBlock 0 k
    let u := vBlock k N
    let v1 := vBlock (k + N) N
    let v2 := vBlock (k + 2 * N) N
    ⟨⟨pRoles freshId m k, rVars ++ u ++ v2⟩,
     [posLit (pRoles freshId m k) (rVars ++ u ++ v1), posLit (pEq freshId m) (v1 ++ v2)]⟩
  aboxConcept ++ aboxRole ++ roleOfRoles ++ rolesOfRole ++
    [rolesInvNamed, rolesActiveR] ++ anonMemConcept ++
    [namedEq, eqSymm, eqTrans] ++ conceptEq ++ roleEqL ++ roleEqR ++ [rolesEqL, rolesEqR]

/-- TBox-axiom `SatFact` rules (1:1 mirror of all axiom constructors in `SatFact`). -/
@[expose]
def satAxiomRules (T : HornALCHOIQTBox) (freshId : ℕ) : DatalogProgram :=
  let m := T.concepts.length
  let k := T.roles.length
  let N := nodeAr m
  T.axioms.flatMap fun ax =>
    match ax with
    | .conj lhs (some d) =>
      match T.cIdx d with
      | none => []
      | some id =>
        let uVars := vBlock 0 N
        let lhsLits := lhs.filterMap fun c =>
          (T.cIdx c).map fun ic => posLit (pConcept freshId m ic.val) uVars
        [⟨⟨pConcept freshId m id.val, uVars⟩, posLit (pActive freshId m) uVars :: lhsLits⟩]
    | .conj lhs none =>
      let uVars := vBlock 0 N
      let lhsLits := lhs.filterMap fun c =>
        (T.cIdx c).map fun ic => posLit (pConcept freshId m ic.val) uVars
      [⟨⟨pBot freshId, []⟩, posLit (pActive freshId m) uVars :: lhsLits⟩]
    | .exR c r d =>
      match T.cIdx c, T.rIdx r, T.cIdx d with
      | some ic, some jr, some id =>
        let uVars := vBlock 0 N
        let rConst := cList (encRSet (T.supClosure jr))
        let yConst := cList (encCSet ({id} : Finset (Fin m)))
        [⟨⟨pRoles freshId m k, rConst ++ uVars ++ anonVec yConst⟩,
          [posLit (pConcept freshId m ic.val) uVars]⟩]
      | _, _, _ => []
    | .exL r c d =>
      match T.rIdx r, T.cIdx c, T.cIdx d with
      | some jr, some ic, some id =>
        let uVars := vBlock 0 N
        let vVars := vBlock N N
        let ruleNamed : DatalogRule :=
          ⟨⟨pConcept freshId m id.val, uVars⟩,
           [posLit (pRole freshId m jr.val) (uVars ++ vVars),
            posLit (pConcept freshId m ic.val) vVars]⟩
        let rVars := (vBlock 0 k).set (T.invFin jr).val (.const 1)
        let u2 := vBlock k N
        let yVars := vBlock (k + N) m
        let ruleAnon : DatalogRule :=
          ⟨⟨pRoles freshId m k, rVars ++ u2 ++ anonVec (yVars.set id.val (.const 1))⟩,
           [posLit (pConcept freshId m ic.val) u2,
            posLit (pRoles freshId m k) (rVars ++ u2 ++ anonVec yVars)]⟩
        [ruleNamed, ruleAnon]
      | _, _, _ => []
    | .func c r d =>
      match T.cIdx c, T.rIdx r, T.cIdx d with
      | some ic, some jr, some id =>
        let xVars := vBlock 0 N
        let yVars := vBlock N N
        let zVars := vBlock (2 * N) N
        let ruleFuncEq : DatalogRule :=
          ⟨⟨pEq freshId m, yVars ++ zVars⟩,
           [posLit (pConcept freshId m id.val) yVars,
            posLit (pRole freshId m (T.invFin jr).val) (yVars ++ xVars),
            posLit (pConcept freshId m ic.val) xVars,
            posLit (pRole freshId m jr.val) (xVars ++ zVars),
            posLit (pConcept freshId m id.val) zVars,
            posLit (pNamed freshId m) zVars]⟩
        let xm := vBlock 0 N
        let rVars := (vBlock N k).set jr.val (.const 1)
        let yBits := vBlock (N + k) m
        let sVars := (vBlock (N + k + m) k).set jr.val (.const 1)
        let zBits := vBlock (N + 2 * k + m) m
        let tVars := vBlock (N + 2 * k + 2 * m) k
        let wBits := vBlock (N + 3 * k + 2 * m) m
        let ruleMerge : DatalogRule :=
          ⟨⟨pRoles freshId m k, tVars ++ xm ++ anonVec wBits⟩,
           [posLit (pConcept freshId m ic.val) xm,
            posLit (pRoles freshId m k) (rVars ++ xm ++ anonVec yBits),
            posLit (pConcept freshId m id.val) (anonVec yBits),
            posLit (pRoles freshId m k) (sVars ++ xm ++ anonVec zBits),
            posLit (pConcept freshId m id.val) (anonVec zBits)] ++
           maxLits freshId rVars sVars tVars ++
           maxLits freshId yBits zBits wBits⟩
        let pullConceptRules : DatalogProgram :=
          (List.finRange m).map fun ie =>
            let xp := vBlock 0 N
            let yp := vBlock N N
            let rp := (vBlock (2 * N) k).set (T.invFin jr).val (.const 1)
            let sp := (vBlock (2 * N + k) k).set jr.val (.const 1)
            let zp := (vBlock (2 * N + 2 * k) m).set ie.val (.const 1)
            ⟨⟨pConcept freshId m ie.val, yp⟩,
             [posLit (pConcept freshId m ic.val) xp,
              posLit (pRoles freshId m k) (rp ++ yp ++ xp),
              posLit (pConcept freshId m id.val) yp,
              posLit (pRoles freshId m k) (sp ++ xp ++ anonVec zp),
              posLit (pConcept freshId m id.val) (anonVec zp)]⟩
        let xp := vBlock 0 N
        let yp := vBlock N N
        let rp := (vBlock (2 * N) k).set (T.invFin jr).val (.const 1)
        let sBase := 2 * N + k
        let sp := (vBlock sBase k).set jr.val (.const 1)
        let spInv : List Term :=
          (List.finRange k).map fun j =>
            if T.invFin j = jr then .const 1 else Term.var (sBase + (T.invFin j).val)
        let zp := vBlock (sBase + k) m
        let tp := vBlock (sBase + k + m) k
        let rulePullRoles : DatalogRule :=
          ⟨⟨pRoles freshId m k, tp ++ yp ++ xp⟩,
           [posLit (pConcept freshId m ic.val) xp,
            posLit (pRoles freshId m k) (rp ++ yp ++ xp),
            posLit (pConcept freshId m id.val) yp,
            posLit (pRoles freshId m k) (sp ++ xp ++ anonVec zp),
            posLit (pConcept freshId m id.val) (anonVec zp)] ++
           maxLits freshId rp spInv tp⟩
        let ruleFuncNamed : DatalogRule :=
          ⟨⟨pNamed freshId m, yVars⟩,
           [posLit (pConcept freshId m id.val) yVars,
            posLit (pRole freshId m (T.invFin jr).val) (yVars ++ xVars),
            posLit (pConcept freshId m ic.val) xVars,
            posLit (pNamed freshId m) xVars]⟩
        let funcNamedRoleRules : DatalogProgram :=
          (List.finRange k).map fun js =>
            let rB := ((vBlock (2 * N) k).set jr.val (.const 1)).set js.val (.const 1)
            let zB := vBlock (2 * N + k) m
            ⟨⟨pRole freshId m js.val, xVars ++ yVars⟩,
             [posLit (pConcept freshId m ic.val) xVars,
              posLit (pRoles freshId m k) (rB ++ xVars ++ anonVec zB),
              posLit (pConcept freshId m id.val) (anonVec zB),
              posLit (pRole freshId m jr.val) (xVars ++ yVars),
              posLit (pConcept freshId m id.val) yVars,
              posLit (pNamed freshId m) yVars]⟩
        let funcNamedConceptRules : DatalogProgram :=
          (List.finRange m).map fun ie =>
            let rB := (vBlock (2 * N) k).set jr.val (.const 1)
            let zB := (vBlock (2 * N + k) m).set ie.val (.const 1)
            ⟨⟨pConcept freshId m ie.val, yVars⟩,
             [posLit (pConcept freshId m ic.val) xVars,
              posLit (pRoles freshId m k) (rB ++ xVars ++ anonVec zB),
              posLit (pConcept freshId m id.val) (anonVec zB),
              posLit (pRole freshId m jr.val) (xVars ++ yVars),
              posLit (pConcept freshId m id.val) yVars,
              posLit (pNamed freshId m) yVars]⟩
        let rPar := (vBlock (3 * N) k).set (T.invFin jr).val (.const 1)
        let ruleFuncParentEq : DatalogRule :=
          ⟨⟨pEq freshId m, yVars ++ zVars⟩,
           [posLit (pRoles freshId m k) (rPar ++ yVars ++ xVars),
            posLit (pConcept freshId m ic.val) xVars,
            posLit (pConcept freshId m id.val) yVars,
            posLit (pRole freshId m jr.val) (xVars ++ zVars),
            posLit (pConcept freshId m id.val) zVars,
            posLit (pNamed freshId m) zVars]⟩
        [ruleFuncEq, ruleMerge, rulePullRoles, ruleFuncNamed, ruleFuncParentEq] ++
          pullConceptRules ++ funcNamedRoleRules ++ funcNamedConceptRules
      | _, _, _ => []
    | .nomR c a =>
      match T.cIdx c with
      | none => []
      | some ic =>
        let uVars := vBlock 0 N
        [⟨⟨pEq freshId m, uVars ++ indVec (.const a) m⟩,
          [posLit (pConcept freshId m ic.val) uVars]⟩]
    | .roleSub _ _ => []
    | .nomL a c =>
      match T.cIdx c with
      | none => []
      | some ic =>
        [⟨⟨pConcept freshId m ic.val, indVec (.const a) m⟩, []⟩]

/-! ### Stratum-1 Rules: `RoleTr`, `COActive`, `ConceptCO`, `RoleCO`, `COEq` -/

/-- Stratum-1 rules defining `pRoleTr`, `pCOActive`, `pConceptCO`, `pRoleCO`, `pCOEq`. -/
@[expose]
def stratum1Rules (T : HornALCHOIQTBox) (freshId : ℕ) : DatalogProgram :=
  let m := T.concepts.length
  let k := T.roles.length
  let N := nodeAr m
  let E := coAr m k
  let roleTrRules : DatalogProgram :=
    (List.finRange k).flatMap fun jr =>
      let uVars := vBlock 0 N
      let vVars := vBlock N N
      let rNamedNamed : DatalogRule :=
        ⟨⟨pRoleTr freshId m k jr.val, coNamedVec uVars k ++ coNamedVec vVars k⟩,
         [posLit (pNamed freshId m) uVars,
          posLit (pRole freshId m jr.val) (uVars ++ vVars),
          posLit (pNamed freshId m) vVars]⟩
      let rNamedNamedInv : DatalogRule :=
        ⟨⟨pRoleTr freshId m k jr.val, coNamedVec vVars k ++ coNamedVec uVars k⟩,
         [posLit (pNamed freshId m) uVars,
          posLit (pRole freshId m (T.invFin jr).val) (uVars ++ vVars),
          posLit (pNamed freshId m) vVars]⟩
      let rVars := (vBlock 0 k).set jr.val (.const 1)
      let u2 := vBlock k N
      let yBits := vBlock (k + N) m
      let rNamedToAnon : DatalogRule :=
        ⟨⟨pRoleTr freshId m k jr.val,
          coNamedVec u2 k ++ coAnonVec yBits rVars (.const 0)⟩,
         [posLit (pNamed freshId m) u2,
          posLit (pRoles freshId m k) (rVars ++ u2 ++ anonVec yBits),
          negLit (pNamed freshId m) (anonVec yBits)]⟩
      let anonStepRules : DatalogProgram :=
        (List.finRange k).flatMap fun r0 =>
          let zCO := vBlock 0 E
          let xBits := vBlock E m
          let rPrev := vBlock (E + m) k
          let cVar := Term.var (E + m + k)
          let cNext := Term.var (E + m + k + 1)
          let sVars := (vBlock (E + m + k + 2) k).set jr.val (.const 1)
          let yBits2 := vBlock (E + m + 2 * k + 2) m
          let wVars := vBlock (E + m + k + 2) N
          let srcCO := coAnonVec xBits rPrev cVar
          let rInc : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val,
              srcCO ++ coAnonVec yBits2 sVars cNext⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRoles freshId m k) (sVars ++ anonVec xBits ++ anonVec yBits2),
              negLit (pNamed freshId m) (anonVec yBits2),
              posLit (pAnonLe freshId m k) (rPrev ++ xBits ++ sVars ++ yBits2),
              posLit (pNextCol freshId) [cVar, cNext]]⟩
          let rSame : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val,
              srcCO ++ coAnonVec yBits2 sVars cVar⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRoles freshId m k) (sVars ++ anonVec xBits ++ anonVec yBits2),
              negLit (pNamed freshId m) (anonVec yBits2),
              negLit (pAnonLe freshId m k) (rPrev ++ xBits ++ sVars ++ yBits2)]⟩
          let rToNamed : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val, srcCO ++ coNamedVec wVars k⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRole freshId m jr.val) (anonVec xBits ++ wVars),
              posLit (pNamed freshId m) wVars]⟩
          let rToNamedInv : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val, coNamedVec wVars k ++ srcCO⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRole freshId m (T.invFin jr).val) (anonVec xBits ++ wVars),
              posLit (pNamed freshId m) wVars]⟩
          [rInc, rSame, rToNamed, rToNamedInv]
      [rNamedNamed, rNamedNamedInv, rNamedToAnon] ++ anonStepRules
  let coActiveNamed : DatalogRule :=
    let uVars := vBlock 0 N
    ⟨⟨pCOActive freshId m k, coNamedVec uVars k⟩, [posLit (pNamed freshId m) uVars]⟩
  let coActiveAnon : DatalogProgram :=
    (List.finRange k).map fun r0 =>
      let yCO := vBlock 0 E
      let xBits := vBlock E m
      let rBits := vBlock (E + m) k
      let cVar := Term.var (E + m + k)
      let xCO := coAnonVec xBits rBits cVar
      ⟨⟨pCOActive freshId m k, xCO⟩, [posLit (pRoleTr freshId m k r0.val) (yCO ++ xCO)]⟩
  let conceptCORules : DatalogProgram :=
    (List.finRange m).flatMap fun ic =>
      let uVars := vBlock 0 N
      let rNamed : DatalogRule :=
        ⟨⟨pConceptCO freshId m k ic.val, coNamedVec uVars k⟩,
         [posLit (pNamed freshId m) uVars, posLit (pConcept freshId m ic.val) uVars]⟩
      let rAnon : DatalogProgram :=
        (List.finRange k).map fun r0 =>
          let yCO := vBlock 0 E
          let xBits := vBlock E m
          let rBits := vBlock (E + m) k
          let cVar := Term.var (E + m + k)
          let xCO := coAnonVec xBits rBits cVar
          ⟨⟨pConceptCO freshId m k ic.val, xCO⟩,
           [posLit (pRoleTr freshId m k r0.val) (yCO ++ xCO),
            posLit (pConcept freshId m ic.val) (anonVec xBits)]⟩
      rNamed :: rAnon
  let roleCORules : DatalogProgram :=
    (List.finRange k).flatMap fun jr =>
      let xCO := vBlock 0 E
      let yCO := vBlock E E
      [⟨⟨pRoleCO freshId m k jr.val, xCO ++ yCO⟩,
        [posLit (pRoleTr freshId m k jr.val) (xCO ++ yCO)]⟩,
       ⟨⟨pRoleCO freshId m k jr.val, xCO ++ yCO⟩,
        [posLit (pRoleTr freshId m k (T.invFin jr).val) (yCO ++ xCO)]⟩]
  let coEqRefl : DatalogRule :=
    let xCO := vBlock 0 E
    ⟨⟨pCOEq freshId m k, xCO ++ xCO⟩, [posLit (pCOActive freshId m k) xCO]⟩
  let coEqNamed : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    ⟨⟨pCOEq freshId m k, coNamedVec uVars k ++ coNamedVec vVars k⟩,
     [posLit (pNamed freshId m) uVars,
      posLit (pNamed freshId m) vVars,
      posLit (pEq freshId m) (uVars ++ vVars)]⟩
  roleTrRules ++ [coActiveNamed] ++ coActiveAnon ++ conceptCORules ++ roleCORules ++
    [coEqRefl, coEqNamed]

/-! ### Strata 2–4 Rules: Per-CQ Matching, Filtration, Bad Detection, and Answer Predicate -/

/-- Slot `i` (`0 ≤ i < L`) in a uniform `L * E` variable vector `V⃗`. -/
@[expose]
def matchSlot (E i : ℕ) : List Term := vBlock (i * E) E

/-- Full uniform `L * E` variable vector `V⃗ = v⃗₀ ++ ... ++ v⃗_{L-1}`. -/
@[expose]
def matchAllVars (E L : ℕ) : List Term := vBlock 0 (L * E)

/-- For a CQ `cq`, construct the slot term vector for index `i : Fin cq.terms.length` where:
- `.const c` becomes `coNamedVec (indVec (.const c) m) k`,
- free `.var v` (`v ∉ cq.exVars`) becomes `coNamedVec (indVec (.var (freeBase + v)) m) k`,
- existential `.var v` becomes `matchSlot E i.val`. -/
@[expose]
def cqMatchSlot (cq : CQ) (m k freeBase : ℕ) (i : Fin cq.terms.length) : List Term :=
  match cq.terms.get i with
  | .const c => coNamedVec (indVec (.const c) m) k
  | .var v =>
    if v ∉ cq.exVars then coNamedVec (indVec (.var (freeBase + v)) m) k
    else matchSlot (coAr m k) i.val

/-- Full `L * E` match tuple for `cq` using `cqMatchSlot`. -/
@[expose]
def cqMatchTuple (cq : CQ) (m k freeBase : ℕ) : List Term :=
  (List.finRange cq.terms.length).flatMap (cqMatchSlot cq m k freeBase)

/-- Strata 2–3 rules for a single CQ `cq` at index `qIdx`. -/
@[expose]
def cqFiltRules (T : HornALCHOIQTBox) (freshId qIdx : ℕ) (cq : CQ) : DatalogProgram :=
  let m := T.concepts.length
  let k := T.roles.length
  let E := coAr m k
  let L := cq.terms.length
  let freeBase := L * E
  let slots := cqMatchSlot cq m k freeBase
  let tup := cqMatchTuple cq m k freeBase
  let activeLits : List Literal :=
    (List.finRange L).map fun i => posLit (pCOActive freshId m k) (slots i)
  let atomLits : List Literal :=
    cq.atoms.filterMap fun a =>
      match a with
      | .top _ => none
      | .bot _ => some (posLit (pBot freshId) [])
      | .concept c t =>
        match cq.terms.finIdxOf? t, T.cIdx c with
        | some idx, some ic => some (posLit (pConceptCO freshId m k ic.val) (slots idx))
        | _, _ => none
      | .role r t₁ t₂ =>
        match cq.terms.finIdxOf? t₁, cq.terms.finIdxOf? t₂, T.rIdx r with
        | some i₁, some i₂, some jr =>
          some (posLit (pRoleCO freshId m k jr.val) (slots i₁ ++ slots i₂))
        | _, _, _ => none
  let matchRule : DatalogRule :=
    ⟨⟨pMatch freshId m k qIdx L, tup⟩, activeLits ++ atomLits⟩
  let V := matchAllVars E L
  let Vslot (i : Fin L) := matchSlot E i.val
  let edgeRules : DatalogProgram :=
    cq.atoms.flatMap fun a =>
      match a with
      | .role r t₁ t₂ =>
        match cq.terms.finIdxOf? t₁, cq.terms.finIdxOf? t₂, T.rIdx r with
        | some i₁, some i₂, some jr =>
          [⟨⟨pFiltEdge freshId m k qIdx i₁.val i₂.val L, V⟩,
            [posLit (pMatch freshId m k qIdx L) V,
             posLit (pRoleTr freshId m k jr.val) (Vslot i₁ ++ Vslot i₂),
             negLit (pRoleTr freshId m k (T.invFin jr).val) (Vslot i₂ ++ Vslot i₁)]⟩,
           ⟨⟨pFiltEdge freshId m k qIdx i₂.val i₁.val L, V⟩,
            [posLit (pMatch freshId m k qIdx L) V,
             posLit (pRoleTr freshId m k (T.invFin jr).val) (Vslot i₂ ++ Vslot i₁),
             negLit (pRoleTr freshId m k jr.val) (Vslot i₁ ++ Vslot i₂)]⟩]
        | _, _, _ => []
      | _ => []
  let eqRefl : DatalogProgram :=
    (List.finRange L).map fun i =>
      ⟨⟨pFiltEq freshId m k qIdx i.val i.val L, V⟩, [posLit (pMatch freshId m k qIdx L) V]⟩
  let eqSymm : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).map fun j =>
        ⟨⟨pFiltEq freshId m k qIdx j.val i.val L, V⟩,
         [posLit (pFiltEq freshId m k qIdx i.val j.val L) V]⟩
  let eqTrans : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltEq freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltEq freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEq freshId m k qIdx j.val l.val L) V]⟩
  let eqShareChild : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltEq freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEdge freshId m k qIdx l.val j.val L) V]⟩
  let eqEqChild : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).flatMap fun l =>
          (List.finRange L).map fun n =>
            ⟨⟨pFiltEq freshId m k qIdx i.val l.val L, V⟩,
             [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V,
              posLit (pFiltEdge freshId m k qIdx l.val n.val L) V,
              posLit (pFiltEq freshId m k qIdx j.val n.val L) V]⟩
  let reachBase : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).map fun j =>
        ⟨⟨pFiltReach freshId m k qIdx i.val j.val L, V⟩,
         [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V]⟩
  let reachEqR : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltReach freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltReach freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEq freshId m k qIdx j.val l.val L) V]⟩
  let reachEqL : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltReach freshId m k qIdx l.val j.val L, V⟩,
           [posLit (pFiltReach freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEq freshId m k qIdx i.val l.val L) V]⟩
  let reachStep : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltReach freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltReach freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEdge freshId m k qIdx j.val l.val L) V]⟩
  let badCycle : DatalogProgram :=
    (List.finRange L).map fun i =>
      ⟨⟨pFiltBad freshId m k qIdx L, V⟩,
       [posLit (pFiltReach freshId m k qIdx i.val i.val L) V]⟩
  let badIncompat : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).map fun j =>
        ⟨⟨pFiltBad freshId m k qIdx L, V⟩,
         [posLit (pFiltEq freshId m k qIdx i.val j.val L) V,
          negLit (pCOEq freshId m k) (Vslot i ++ Vslot j)]⟩
  let badDiamond : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).flatMap fun l =>
          (List.finRange L).map fun n =>
            ⟨⟨pFiltBad freshId m k qIdx L, V⟩,
             [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V,
              posLit (pFiltEdge freshId m k qIdx i.val l.val L) V,
              negLit (pFiltEq freshId m k qIdx j.val l.val L) V,
              posLit (pFiltReach freshId m k qIdx j.val n.val L) V,
              posLit (pFiltReach freshId m k qIdx l.val n.val L) V]⟩
  [matchRule] ++ edgeRules ++ eqRefl ++ eqSymm ++ eqTrans ++ eqShareChild ++ eqEqChild ++
    reachBase ++ reachEqR ++ reachEqL ++ reachStep ++ badCycle ++ badIncompat ++ badDiamond

/-- Stratum-4 answer rules (`pBot` fallback + per-CQ filtered match rules). -/
@[expose]
def ansRules (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ) (freshId : ℕ) :
    DatalogProgram :=
  let m := T.concepts.length
  let k := T.roles.length
  let E := coAr m k
  let botAnsRule : DatalogRule :=
    let fvTerms := freeVars.map Term.var
    let fvGuards := freeVars.map fun v => posLit (pNamed freshId m) (indVec (.var v) m)
    ⟨⟨pAns freshId freeVars.length, fvTerms⟩, posLit (pBot freshId) [] :: fvGuards⟩
  let cqAnsRules : DatalogProgram :=
    (List.finRange uq.length).map fun qIdx =>
      let cq := uq.get qIdx
      let L := cq.terms.length
      let freeBase := L * E
      let tup := cqMatchTuple cq m k freeBase
      let fvTerms := freeVars.map fun v => Term.var (freeBase + v)
      let fvGuards := freeVars.map fun v =>
        posLit (pNamed freshId m) (indVec (.var (freeBase + v)) m)
      ⟨⟨pAns freshId freeVars.length, fvTerms⟩,
       [posLit (pMatch freshId m k qIdx.val L) tup,
        negLit (pFiltBad freshId m k qIdx.val L) tup] ++ fvGuards⟩
  botAnsRule :: cqAnsRules

/-- The complete polynomial-size stratified Datalog¬ rewriting `R_{T, uq}` for
Horn-$\mathcal{ALCHOIQ}$ (`appendix.tex:54-288`, Theorem 2). -/
@[expose]
noncomputable def hornALCHOIQProg (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) : DatalogProgram :=
  let freshId := rewFreshId T sigList
  let m := T.concepts.length
  let k := T.roles.length
  let cqAll := (List.finRange uq.length).flatMap fun qIdx =>
    cqFiltRules T freshId qIdx.val (uq.get qIdx)
  primHelperRules freshId m k ++
    indSeedRules T uq sigList freshId ++
    satCoreRules T freshId ++
    satAxiomRules T freshId ++
    stratum1Rules T freshId ++
    cqAll ++
    ansRules T uq freeVars freshId


end Papers.arxiv_2203_09361
