module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import Papers.arxiv_2205_02749.SimTables

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Bit-String Simulation Machine for `proofSearch`

Defines the deterministic bit-string state transition machine `simStepBits` and its bounded
iterator `proveVerifierBits` simulating `proofSearch` over `SimTables` and a Boolean coloring
witness `w : List Bool`, and proves `computableInPolyTime_proveVerifierBits` using `PaperLib`
array-machine combinators.

## Main declarations

- `Papers.arxiv_2205_02749.SimInput`: bundled input `((enc, w), t)` for the step machine.
- `Papers.arxiv_2205_02749.simK`, `simStateLen`, `getAct`, `getSp`, `getIn`, `rightChildAt`,
  `repAt`: state layout dimensions, bit-vector accessors, and AST span/canonicalization lookups.
- `Papers.arxiv_2205_02749.simHasClash`, `simOrIdx`, `simAndIdx`, `simDiaIdx`, `simDiaStarIdx`,
  `simBoxIdx`, `simNestIdx`, `simNewComp`: bounded least-index redex selectors.
- `Papers.arxiv_2205_02749.setDoneBits`, `addFormulasBits`, `newNestBits`, `simInitState`,
  `simStepBits`, `proveVerifierBits`: state constructors and full verifier runner.
- `Papers.arxiv_2205_02749.computableInPolyTime_proveVerifierBits`: polynomial-time
  computability of `proveVerifierBits k starIdx`.

## Source correspondence

- `proof-search.tex` (Corollary 1, item 3, lines 354--366,
  and proof lines 365--366): polynomial-time deterministic verification of `proofSearch` along a
  guessed conjunctive coloring witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02749

open Computability

/-! ### Section 1: Polynomial-Time Combinator Helpers -/

section Combinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma poly_astLen {αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ astLen k (f x)) :=
  ((hf.prodMk (pconst (k * k))).comp computableInPolyTime_nthUnaryToken).of_eq fun x ↦
    (astLen_def k (f x)).symm

private lemma poly_tagAt {αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} {u : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tagAt k (f x) (u x)) :=
  ((hf.prodMk (padd (pconst (k * k + 1)) (pmul (pconst 2) hu))).comp
    computableInPolyTime_nthUnaryToken).of_eq fun x ↦ (tagAt_def k (f x) (u x)).symm

private lemma poly_payloadAt {αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} {u : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ payloadAt k (f x) (u x)) :=
  ((hf.prodMk (padd (padd (pconst (k * k + 1)) (pmul (pconst 2) hu)) (pconst 1))).comp
    computableInPolyTime_nthUnaryToken).of_eq fun x ↦ (payloadAt_def k (f x) (u x)).symm

private lemma poly_normPayloadAt {αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (k starIdx : ℕ) {f nr : α → List Bool} {u : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hnr : ComputableInPolyTime ea id nr)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ normPayloadAt k starIdx (f x) (nr x) (u x)) := by
  have htg := poly_tagAt k hf hu
  have hpl := poly_payloadAt k hf hu
  exact (ComputableInPolyTime.ite ((peq htg (pconst 4)).or (peq htg (pconst 5)))
    (ComputableInPolyTime.ite (pgetD hnr hpl) (pconst starIdx) hpl) hpl).of_eq fun x ↦
      (normPayloadAt_def k starIdx (f x) (nr x) (u x)).symm

end Combinators

/-! ### Section 2: Bit-String State Machine Definitions -/

/-- Bundled input `((enc, w), t)` for `simStepBits` consisting of encoded implication `enc`,
coloring witness `w`, and precomputed `SimTables` `t`. -/
abbrev SimInput : Type := (List Bool × List Bool) × SimTables

private noncomputable def encSim :
    SimInput → List ((Bool ⊕ Bool) ⊕ ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool))) :=
  encodeProdList (encodeProdList (id : List Bool → List Bool) id) encodeSimTables

private noncomputable def encStep :
    SimInput × List Bool → List (((Bool ⊕ Bool) ⊕ ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool))) ⊕ Bool) :=
  encodeProdList encSim (id : List Bool → List Bool)

/-- Maximum component capacity `K = 1 + k + m` for `k` standpoints and `m = astLen k enc`. -/
def simK (k : ℕ) (enc : List Bool) : ℕ := 1 + k + astLen k enc

lemma simK_def (k : ℕ) (enc : List Bool) : simK k enc = 1 + k + astLen k enc := by rfl

/-- Total bit length `2 + K * K` of the simulation state vector. -/
def simStateLen (k : ℕ) (enc : List Bool) : ℕ := 2 + simK k enc * simK k enc

lemma simStateLen_def (k : ℕ) (enc : List Bool) :
    simStateLen k enc = 2 + simK k enc * simK k enc := by rfl

private lemma simStateLen_eq (k m : ℕ) :
    2 + (1 + k + m) * (1 + k + m) = 2 + (1 + k + m) + (1 + k + m) * k + (1 + k + m) * m := by
  ring

/-- Reads the active-component bit for component `i` from state `st`. -/
def getAct (st : List Bool) (i : ℕ) : Bool := st.getD (2 + i) false

lemma getAct_def (st : List Bool) (i : ℕ) : getAct st i = st.getD (2 + i) false := by rfl

/-- Reads the standpoint bit testing whether component `i` carries standpoint index `s`. -/
def getSp (k : ℕ) (enc st : List Bool) (i s : ℕ) : Bool :=
  st.getD (2 + simK k enc + i * k + s) false

lemma getSp_def (k : ℕ) (enc st : List Bool) (i s : ℕ) :
    getSp k enc st i s = st.getD (2 + simK k enc + i * k + s) false := by rfl

/-- Reads the formula-membership bit testing whether AST node `u` is in component `i`. -/
def getIn (k : ℕ) (enc st : List Bool) (i u : ℕ) : Bool :=
  st.getD (2 + simK k enc + simK k enc * k + i * astLen k enc + u) false

lemma getIn_def (k : ℕ) (enc st : List Bool) (i u : ℕ) :
    getIn k enc st i u =
      st.getD (2 + simK k enc + simK k enc * k + i * astLen k enc + u) false := by
  rfl

/-- Index of the right child AST node of binary node `u` read from `t.isEndMat`. -/
def rightChildAt (k : ℕ) (enc : List Bool) (t : SimTables) (u : ℕ) : ℕ :=
  firstLT (fun p : (List Bool × SimTables) × ℕ ↦ astLen k p.1.1 + 1)
    (fun r ↦ r.1.1.2.isEndMat.getD ((r.1.2 + 1) * (astLen k r.1.1.1 + 1) + r.2) false)
    ((enc, t), u)

lemma rightChildAt_def (k : ℕ) (enc : List Bool) (t : SimTables) (u : ℕ) :
    rightChildAt k enc t u =
      firstLT (fun p : (List Bool × SimTables) × ℕ ↦ astLen k p.1.1 + 1)
        (fun r ↦ r.1.1.2.isEndMat.getD ((r.1.2 + 1) * (astLen k r.1.1.1 + 1) + r.2) false)
        ((enc, t), u) := by rfl

/-- Canonical least AST index `v < m` representing the same normalized subformula as `u`. -/
def repAt (k : ℕ) (enc : List Bool) (t : SimTables) (u : ℕ) : ℕ :=
  firstLT (fun p : (List Bool × SimTables) × ℕ ↦ astLen k p.1.1)
    (fun r ↦ r.1.1.2.eqMat.getD (r.1.2 * astLen k r.1.1.1 + r.2) false)
    ((enc, t), u)

lemma repAt_def (k : ℕ) (enc : List Bool) (t : SimTables) (u : ℕ) :
    repAt k enc t u =
      firstLT (fun p : (List Bool × SimTables) × ℕ ↦ astLen k p.1.1)
        (fun r ↦ r.1.1.2.eqMat.getD (r.1.2 * astLen k r.1.1.1 + r.2) false)
        ((enc, t), u) := by rfl

/-- Bit-level atomic clash test across all active components. -/
def simHasClash (k : ℕ) (p : SimInput × List Bool) : Bool :=
  let enc := p.1.1.1; let st := p.2; let m := astLen k enc
  (List.range (simK k enc)).any fun i ↦
    getAct st i &&
      (List.range m).any fun u ↦
        decide (tagAt k enc u = 0) && getIn k enc st i u &&
          (List.range m).any fun v ↦
            decide (tagAt k enc v = 1) && decide (payloadAt k enc v = payloadAt k enc u) &&
              getIn k enc st i v

lemma simHasClash_def (k : ℕ) (p : SimInput × List Bool) :
    simHasClash k p =
      (let enc := p.1.1.1; let st := p.2; let m := astLen k enc
      (List.range (simK k enc)).any fun i ↦
        getAct st i &&
          (List.range m).any fun u ↦
            decide (tagAt k enc u = 0) && getIn k enc st i u &&
              (List.range m).any fun v ↦
                decide (tagAt k enc v = 1) && decide (payloadAt k enc v = payloadAt k enc u) &&
                  getIn k enc st i v) := by
  rfl

/-- Least lexicographic index `i * m + u < K * m` of an applicable `or` redex. -/
def simOrIdx (k : ℕ) (p : SimInput × List Bool) : ℕ :=
  firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
    (fun r ↦
      let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
      let m := astLen k enc; let i := r.2 / m; let u := r.2 % m
      getAct st i && decide (tagAt k enc u = 2) && getIn k enc st i u &&
        !(getIn k enc st i (u + 1) && getIn k enc st i (rightChildAt k enc t u))) p

lemma simOrIdx_def (k : ℕ) (p : SimInput × List Bool) :
    simOrIdx k p =
      firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
        (fun r ↦
          let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
          let m := astLen k enc; let i := r.2 / m; let u := r.2 % m
          getAct st i && decide (tagAt k enc u = 2) && getIn k enc st i u &&
            !(getIn k enc st i (u + 1) && getIn k enc st i (rightChildAt k enc t u))) p := by
  rfl

/-- Least lexicographic index `i * m + u < K * m` of an applicable `and` redex. -/
def simAndIdx (k : ℕ) (p : SimInput × List Bool) : ℕ :=
  firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
    (fun r ↦
      let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
      let m := astLen k enc; let i := r.2 / m; let u := r.2 % m
      getAct st i && decide (tagAt k enc u = 3) && getIn k enc st i u &&
        !(getIn k enc st i (u + 1)) && !(getIn k enc st i (rightChildAt k enc t u))) p

lemma simAndIdx_def (k : ℕ) (p : SimInput × List Bool) :
    simAndIdx k p =
      firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
        (fun r ↦
          let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
          let m := astLen k enc; let i := r.2 / m; let u := r.2 % m
          getAct st i && decide (tagAt k enc u = 3) && getIn k enc st i u &&
            !(getIn k enc st i (u + 1)) && !(getIn k enc st i (rightChildAt k enc t u))) p := by
  rfl

/-- Least lexicographic index `i * (m * K) + u * K + j < K * m * K` of an applicable `dia`
redex. -/
def simDiaIdx (k starIdx : ℕ) (p : SimInput × List Bool) : ℕ :=
  firstLT (fun q : SimInput × List Bool ↦
      simK k q.1.1.1 * astLen k q.1.1.1 * simK k q.1.1.1)
    (fun r ↦
      let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
      let m := astLen k enc; let K := simK k enc
      let i := r.2 / (m * K); let u := (r.2 / K) % m; let j := r.2 % K
      let sIdx := normPayloadAt k starIdx enc t.normReach u
      decide (j + 1 < K) && getAct st i && getAct st (j + 1) &&
        decide (tagAt k enc u = 5) && getIn k enc st i u &&
        ((List.range k).any fun sj ↦ getSp k enc st (j + 1) sj &&
          (t.reachMat.getD (sj * k + sIdx) false || decide (sIdx = starIdx) ||
            t.reachMat.getD (starIdx * k + sIdx) false)) &&
        !(getIn k enc st (j + 1) (u + 1))) p

lemma simDiaIdx_def (k starIdx : ℕ) (p : SimInput × List Bool) :
    simDiaIdx k starIdx p =
      firstLT (fun q : SimInput × List Bool ↦
          simK k q.1.1.1 * astLen k q.1.1.1 * simK k q.1.1.1)
        (fun r ↦
          let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
          let m := astLen k enc; let K := simK k enc
          let i := r.2 / (m * K); let u := (r.2 / K) % m; let j := r.2 % K
          let sIdx := normPayloadAt k starIdx enc t.normReach u
          decide (j + 1 < K) && getAct st i && getAct st (j + 1) &&
            decide (tagAt k enc u = 5) && getIn k enc st i u &&
            ((List.range k).any fun sj ↦ getSp k enc st (j + 1) sj &&
              (t.reachMat.getD (sj * k + sIdx) false || decide (sIdx = starIdx) ||
                t.reachMat.getD (starIdx * k + sIdx) false)) &&
            !(getIn k enc st (j + 1) (u + 1))) p := by
  rfl

/-- Least lexicographic index `i * m + u < K * m` of an applicable `diaStar` redex. -/
def simDiaStarIdx (k starIdx : ℕ) (p : SimInput × List Bool) : ℕ :=
  firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
    (fun r ↦
      let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
      let m := astLen k enc; let i := r.2 / m; let u := r.2 % m
      getAct st i && decide (tagAt k enc u = 5) &&
        decide (normPayloadAt k starIdx enc t.normReach u = starIdx) &&
        getIn k enc st i u && !(getIn k enc st 0 (u + 1))) p

lemma simDiaStarIdx_def (k starIdx : ℕ) (p : SimInput × List Bool) :
    simDiaStarIdx k starIdx p =
      firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
        (fun r ↦
          let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
          let m := astLen k enc; let i := r.2 / m; let u := r.2 % m
          getAct st i && decide (tagAt k enc u = 5) &&
            decide (normPayloadAt k starIdx enc t.normReach u = starIdx) &&
            getIn k enc st i u && !(getIn k enc st 0 (u + 1))) p := by
  rfl

/-- Least lexicographic index `i * m + u < K * m` of an applicable `box` redex. -/
def simBoxIdx (k starIdx : ℕ) (p : SimInput × List Bool) : ℕ :=
  firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
    (fun r ↦
      let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
      let m := astLen k enc; let K := simK k enc
      let i := r.2 / m; let u := r.2 % m
      let sIdx := normPayloadAt k starIdx enc t.normReach u
      getAct st i && decide (tagAt k enc u = 4) && getIn k enc st i u &&
        (List.range K).all fun j ↦
          !(decide (j + 1 < K) && getAct st (j + 1) && getSp k enc st (j + 1) sIdx &&
            getIn k enc st (j + 1) (u + 1))) p

lemma simBoxIdx_def (k starIdx : ℕ) (p : SimInput × List Bool) :
    simBoxIdx k starIdx p =
      firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1)
        (fun r ↦
          let enc := r.1.1.1.1; let t := r.1.1.2; let st := r.1.2
          let m := astLen k enc; let K := simK k enc
          let i := r.2 / m; let u := r.2 % m
          let sIdx := normPayloadAt k starIdx enc t.normReach u
          getAct st i && decide (tagAt k enc u = 4) && getIn k enc st i u &&
            (List.range K).all fun j ↦
              !(decide (j + 1 < K) && getAct st (j + 1) && getSp k enc st (j + 1) sIdx &&
                getIn k enc st (j + 1) (u + 1))) p := by
  rfl

/-- Least standpoint index `sIdx < k` lacking a nesting in state `st`. -/
def simNestIdx (k : ℕ) (p : SimInput × List Bool) : ℕ :=
  firstLT (fun _ : SimInput × List Bool ↦ k)
    (fun r ↦
      let enc := r.1.1.1.1; let st := r.1.2; let K := simK k enc; let sIdx := r.2
      (List.range K).all fun j ↦
        !(decide (j + 1 < K) && getAct st (j + 1) && getSp k enc st (j + 1) sIdx)) p

lemma simNestIdx_def (k : ℕ) (p : SimInput × List Bool) :
    simNestIdx k p =
      firstLT (fun _ : SimInput × List Bool ↦ k)
        (fun r ↦
          let enc := r.1.1.1.1; let st := r.1.2; let K := simK k enc; let sIdx := r.2
          (List.range K).all fun j ↦
            !(decide (j + 1 < K) && getAct st (j + 1) && getSp k enc st (j + 1) sIdx)) p := by
  rfl

/-- Least inactive component index in `st`. -/
def simNewComp (k : ℕ) (p : SimInput × List Bool) : ℕ :=
  firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1)
    (fun r ↦ !(getAct r.1.2 r.2)) p

lemma simNewComp_def (k : ℕ) (p : SimInput × List Bool) :
    simNewComp k p =
      firstLT (fun q : SimInput × List Bool ↦ simK k q.1.1.1)
        (fun r ↦ !(getAct r.1.2 r.2)) p := by
  rfl

/-- Marks the bit-string simulation state as done with acceptance bit `acc`. -/
def setDoneBits (k : ℕ) (enc st : List Bool) (acc : Bool) : List Bool :=
  (List.range (simStateLen k enc)).map fun idx ↦
    if decide (idx = 0) then true else if decide (idx = 1) then acc else st.getD idx false

lemma setDoneBits_def (k : ℕ) (enc st : List Bool) (acc : Bool) :
    setDoneBits k enc st acc =
      (List.range (simStateLen k enc)).map fun idx ↦
        if decide (idx = 0) then true else if decide (idx = 1) then acc else st.getD idx false := by
  rfl

/-- Updates `st` by adding subformula node `n1` (and optionally `n2`) to component `comp`. -/
def addFormulasBits (k : ℕ) (enc : List Bool) (t : SimTables) (st : List Bool)
    (comp : ℕ) (hasSecond : Bool) (n1 n2 : ℕ) : List Bool :=
  let m := astLen k enc
  let K := simK k enc
  let offIn := 2 + K + K * k
  (List.range (simStateLen k enc)).map fun idx ↦
    if decide (offIn ≤ idx) then
      let pos := idx - offIn
      st.getD idx false ||
        (decide (pos / m = comp) &&
          (t.eqMat.getD (n1 * m + pos % m) false ||
            (hasSecond && t.eqMat.getD (n2 * m + pos % m) false)))
    else st.getD idx false

lemma addFormulasBits_def (k : ℕ) (enc : List Bool) (t : SimTables) (st : List Bool)
    (comp : ℕ) (hasSecond : Bool) (n1 n2 : ℕ) :
    addFormulasBits k enc t st comp hasSecond n1 n2 =
      (let m := astLen k enc
      let K := simK k enc
      let offIn := 2 + K + K * k
      (List.range (simStateLen k enc)).map fun idx ↦
        if decide (offIn ≤ idx) then
          let pos := idx - offIn
          st.getD idx false ||
            (decide (pos / m = comp) &&
              (t.eqMat.getD (n1 * m + pos % m) false ||
                (hasSecond && t.eqMat.getD (n2 * m + pos % m) false)))
        else st.getD idx false) := by
  rfl

/-- Activates component `newComp` with standpoint `spIdx` and optional initial node `n1`. -/
def newNestBits (k : ℕ) (enc : List Bool) (t : SimTables) (st : List Bool)
    (newComp spIdx : ℕ) (hasFormula : Bool) (n1 : ℕ) : List Bool :=
  let m := astLen k enc
  let K := simK k enc
  let offSp := 2 + K
  let offIn := offSp + K * k
  (List.range (simStateLen k enc)).map fun idx ↦
    if decide (2 ≤ idx) && decide (idx < offSp) then
      if decide (idx - 2 = newComp) then true else st.getD idx false
    else if decide (offSp ≤ idx) && decide (idx < offIn) then
      let pos := idx - offSp
      if decide (pos / k = newComp) then decide (pos % k = spIdx) else st.getD idx false
    else if decide (offIn ≤ idx) then
      let pos := idx - offIn
      if decide (pos / m = newComp) then hasFormula && t.eqMat.getD (n1 * m + pos % m) false
      else st.getD idx false
    else st.getD idx false

lemma newNestBits_def (k : ℕ) (enc : List Bool) (t : SimTables) (st : List Bool)
    (newComp spIdx : ℕ) (hasFormula : Bool) (n1 : ℕ) :
    newNestBits k enc t st newComp spIdx hasFormula n1 =
      (let m := astLen k enc
      let K := simK k enc
      let offSp := 2 + K
      let offIn := offSp + K * k
      (List.range (simStateLen k enc)).map fun idx ↦
        if decide (2 ≤ idx) && decide (idx < offSp) then
          if decide (idx - 2 = newComp) then true else st.getD idx false
        else if decide (offSp ≤ idx) && decide (idx < offIn) then
          let pos := idx - offSp
          if decide (pos / k = newComp) then decide (pos % k = spIdx) else st.getD idx false
        else if decide (offIn ≤ idx) then
          let pos := idx - offIn
          if decide (pos / m = newComp) then hasFormula && t.eqMat.getD (n1 * m + pos % m) false
          else st.getD idx false
        else st.getD idx false) := by
  rfl

/-- Initial bit-string state representing `SearchSequent.initial Γ ψ` with only component `0`
active containing root formula node `0`. -/
def simInitState (k : ℕ) (q : SimInput) : List Bool :=
  let enc := q.1.1; let t := q.2; let m := astLen k enc; let K := simK k enc
  let offSp := 2 + K; let offIn := offSp + K * k
  (List.range (simStateLen k enc)).map fun idx ↦
    if decide (idx = 2) then true
    else if decide (offIn ≤ idx) then
      let pos := idx - offIn
      decide (pos / m = 0) && t.eqMat.getD (pos % m) false
    else false

lemma simInitState_def (k : ℕ) (q : SimInput) :
    simInitState k q =
      (let enc := q.1.1; let t := q.2; let m := astLen k enc; let K := simK k enc
      let offSp := 2 + K; let offIn := offSp + K * k
      (List.range (simStateLen k enc)).map fun idx ↦
        if decide (idx = 2) then true
        else if decide (offIn ≤ idx) then
          let pos := idx - offIn
          decide (pos / m = 0) && t.eqMat.getD (pos % m) false
        else false) := by
  rfl

/-- Single deterministic bit-string simulation step matching `nextSearchStep` and clash detection.
-/
def simStepBits (k starIdx : ℕ) (q : SimInput) (st : List Bool) : List Bool :=
  let enc := q.1.1; let w := q.1.2; let t := q.2
  let m := astLen k enc; let K := simK k enc; let p := (q, st)
  if st.getD 0 false then st
  else if simHasClash k p then setDoneBits k enc st true
  else
    let orI := simOrIdx k p
    if decide (orI < K * m) then
      addFormulasBits k enc t st (orI / m) true (orI % m + 1) (rightChildAt k enc t (orI % m))
    else
      let andI := simAndIdx k p
      if decide (andI < K * m) then
        let i₀ := andI / m; let u₀ := andI % m
        let ch := w.getD (i₀ * m + repAt k enc t u₀) false
        addFormulasBits k enc t st i₀ false
          (if ch then rightChildAt k enc t u₀ else u₀ + 1) 0
      else
        let diaI := simDiaIdx k starIdx p
        if decide (diaI < K * m * K) then
          addFormulasBits k enc t st (diaI % K + 1) false ((diaI / K) % m + 1) 0
        else
          let diaSI := simDiaStarIdx k starIdx p
          if decide (diaSI < K * m) then
            addFormulasBits k enc t st 0 false (diaSI % m + 1) 0
          else
            let boxI := simBoxIdx k starIdx p
            if decide (boxI < K * m) then
              let u₀ := boxI % m
              newNestBits k enc t st (simNewComp k p)
                (normPayloadAt k starIdx enc t.normReach u₀) true (u₀ + 1)
            else
              let nestI := simNestIdx k p
              if decide (nestI < k) then
                newNestBits k enc t st (simNewComp k p) nestI false 0
              else setDoneBits k enc st false

lemma simStepBits_def (k starIdx : ℕ) (q : SimInput) (st : List Bool) :
    simStepBits k starIdx q st =
      (let enc := q.1.1; let w := q.1.2; let t := q.2
      let m := astLen k enc; let K := simK k enc; let p := (q, st)
      if st.getD 0 false then st
      else if simHasClash k p then setDoneBits k enc st true
      else
        let orI := simOrIdx k p
        if decide (orI < K * m) then
          addFormulasBits k enc t st (orI / m) true (orI % m + 1) (rightChildAt k enc t (orI % m))
        else
          let andI := simAndIdx k p
          if decide (andI < K * m) then
            let i₀ := andI / m; let u₀ := andI % m
            let ch := w.getD (i₀ * m + repAt k enc t u₀) false
            addFormulasBits k enc t st i₀ false
              (if ch then rightChildAt k enc t u₀ else u₀ + 1) 0
          else
            let diaI := simDiaIdx k starIdx p
            if decide (diaI < K * m * K) then
              addFormulasBits k enc t st (diaI % K + 1) false ((diaI / K) % m + 1) 0
            else
              let diaSI := simDiaStarIdx k starIdx p
              if decide (diaSI < K * m) then
                addFormulasBits k enc t st 0 false (diaSI % m + 1) 0
              else
                let boxI := simBoxIdx k starIdx p
                if decide (boxI < K * m) then
                  let u₀ := boxI % m
                  newNestBits k enc t st (simNewComp k p)
                    (normPayloadAt k starIdx enc t.normReach u₀) true (u₀ + 1)
                else
                  let nestI := simNestIdx k p
                  if decide (nestI < k) then
                    newNestBits k enc t st (simNewComp k p) nestI false 0
                  else setDoneBits k enc st false) := by
  rfl

lemma simStepBits_done (k starIdx : ℕ) (q : SimInput) {st : List Bool}
    (hst : st.getD 0 false = true) :
    simStepBits k starIdx q st = st := by
  rw [simStepBits_def]; simp only [hst, ↓reduceIte]

/-- Iterates `simStepBits` for `astLen k enc * simK k enc + 1` steps and reads the acceptance
bit at index `1`. -/
def proveVerifierBits (k starIdx : ℕ) (bw : List Bool × List Bool) : Bool :=
  let t := simTablesOfBits k starIdx bw.1
  let q : SimInput := (bw, t)
  let fuel := astLen k bw.1 * simK k bw.1 + 1
  (iterUnary (fun r ↦ simStepBits k starIdx r.1.1 r.2) (simInitState k) q fuel).getD 1 false

lemma proveVerifierBits_def (k starIdx : ℕ) (bw : List Bool × List Bool) :
    proveVerifierBits k starIdx bw =
      (let t := simTablesOfBits k starIdx bw.1
      let q : SimInput := (bw, t)
      let fuel := astLen k bw.1 * simK k bw.1 + 1
      (iterUnary (fun r ↦ simStepBits k starIdx r.1.1 r.2) (simInitState k) q fuel).getD 1 false) :=
  by rfl

/-! ### Section 3: Polynomial-Time Computability of `proveVerifierBits` -/

private lemma poly_simK {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ simK k (f x)) :=
  (padd (pconst (1 + k)) (poly_astLen k hf)).of_eq fun _ ↦ rfl

private lemma poly_simStateLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ simStateLen k (f x)) :=
  (padd (pconst 2) (pmul (poly_simK k hf) (poly_simK k hf))).of_eq fun _ ↦ rfl

private lemma poly_getAct {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {st : α → List Bool} {i : α → ℕ}
    (hst : ComputableInPolyTime ea id st) (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ getAct (st x) (i x)) :=
  (pgetD hst (padd (pconst 2) hi)).of_eq fun _ ↦ rfl

private lemma poly_getSp {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {enc st : α → List Bool} {i s : α → ℕ}
    (henc : ComputableInPolyTime ea id enc) (hst : ComputableInPolyTime ea id st)
    (hi : ComputableInPolyTime ea unaryUnit i) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool (fun x ↦ getSp k (enc x) (st x) (i x) (s x)) :=
  (pgetD hst (padd (padd (padd (pconst 2) (poly_simK k henc)) (pmul hi (pconst k))) hs)).of_eq
    fun _ ↦ rfl

private lemma poly_getIn {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {enc st : α → List Bool} {i u : α → ℕ}
    (henc : ComputableInPolyTime ea id enc) (hst : ComputableInPolyTime ea id st)
    (hi : ComputableInPolyTime ea unaryUnit i) (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea encodeBool (fun x ↦ getIn k (enc x) (st x) (i x) (u x)) :=
  (pgetD hst (padd (padd (padd (padd (pconst 2) (poly_simK k henc))
    (pmul (poly_simK k henc) (pconst k))) (pmul hi (poly_astLen k henc))) hu)).of_eq
    fun _ ↦ rfl

private lemma poly_rightChildAt {α αΓ : Type} {ea : α → List αΓ} (k : ℕ)
    {enc : α → List Bool} {t : α → SimTables} {u : α → ℕ}
    (henc : ComputableInPolyTime ea id enc)
    (ht : ComputableInPolyTime ea encodeSimTables t)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ rightChildAt k (enc x) (t x) (u x)) := by
  let encB :=
    encodeProdList (encodeProdList (id : List Bool → List Bool) encodeSimTables) unaryUnit
  have hbase : ComputableInPolyTime encB unaryUnit
      (fun p : (List Bool × SimTables) × ℕ ↦ astLen k p.1.1 + 1) :=
    padd (poly_astLen k (pfst.comp pfst)) (pconst 1)
  have hpred : ComputableInPolyTime (encodeProdList encB unaryUnit) encodeBool
      (fun r ↦ r.1.1.2.isEndMat.getD ((r.1.2 + 1) * (astLen k r.1.1.1 + 1) + r.2) false) :=
    pgetD (((pfst.comp pfst).comp psnd).comp computableInPolyTime_simTables_isEndMat)
      (padd (pmul (padd (pfst.comp psnd) (pconst 1))
        (padd (poly_astLen k (pfst.comp (pfst.comp pfst))) (pconst 1))) psnd)
  exact ((henc.prodMk ht).prodMk hu).comp (ComputableInPolyTime.first_lt hbase hpred)

private lemma poly_repAt {α αΓ : Type} {ea : α → List αΓ} (k : ℕ)
    {enc : α → List Bool} {t : α → SimTables} {u : α → ℕ}
    (henc : ComputableInPolyTime ea id enc)
    (ht : ComputableInPolyTime ea encodeSimTables t)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ repAt k (enc x) (t x) (u x)) := by
  let encB :=
    encodeProdList (encodeProdList (id : List Bool → List Bool) encodeSimTables) unaryUnit
  have hbase : ComputableInPolyTime encB unaryUnit
      (fun p : (List Bool × SimTables) × ℕ ↦ astLen k p.1.1) :=
    poly_astLen k (pfst.comp pfst)
  have hpred : ComputableInPolyTime (encodeProdList encB unaryUnit) encodeBool
      (fun r ↦ r.1.1.2.eqMat.getD (r.1.2 * astLen k r.1.1.1 + r.2) false) :=
    pgetD (((pfst.comp pfst).comp psnd).comp computableInPolyTime_simTables_eqMat)
      (padd (pmul (pfst.comp psnd) (poly_astLen k (pfst.comp (pfst.comp pfst)))) psnd)
  exact ((henc.prodMk ht).prodMk hu).comp (ComputableInPolyTime.first_lt hbase hpred)

private lemma poly_simHasClash (k : ℕ) :
    ComputableInPolyTime encStep encodeBool (simHasClash k) := by
  let e1 := encodeProdList encStep unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  let e3 := encodeProdList e2 unaryUnit
  have henc1 : ComputableInPolyTime e1 id (fun r ↦ r.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have henc2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.1.1.1) := pfst.comp henc1
  have henc3 : ComputableInPolyTime e3 id (fun r ↦ r.1.1.1.1.1.1) := pfst.comp henc2
  have hst1 : ComputableInPolyTime e1 id (fun r ↦ r.1.2) := pfst.comp psnd
  have hst2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.2) := pfst.comp hst1
  have hst3 : ComputableInPolyTime e3 id (fun r ↦ r.1.1.1.2) := pfst.comp hst2
  have hvPred : ComputableInPolyTime e3 encodeBool _ :=
    ((peq (poly_tagAt k henc3 psnd) (pconst 1)).and
      (peq (poly_payloadAt k henc3 psnd) (poly_payloadAt k henc3 (pfst.comp psnd)))).and
      (poly_getIn k henc3 hst3 (pfst.comp (pfst.comp psnd)) psnd)
  have huPred : ComputableInPolyTime e2 encodeBool _ :=
    ((peq (poly_tagAt k henc2 psnd) (pconst 0)).and
      (poly_getIn k henc2 hst2 (pfst.comp psnd) psnd)).and
      ((poly_astLen k henc2).exists_lt hvPred)
  have hiPred : ComputableInPolyTime e1 encodeBool _ :=
    (poly_getAct hst1 psnd).and ((poly_astLen k henc1).exists_lt huPred)
  exact ((poly_simK k (pfst.comp (pfst.comp pfst))).exists_lt hiPred).of_eq fun _ ↦ rfl

private lemma poly_e1_enc :
    ComputableInPolyTime (encodeProdList encStep unaryUnit) id
      (fun r : (SimInput × List Bool) × ℕ ↦ r.1.1.1.1) :=
  pfst.comp (pfst.comp (pfst.comp pfst))

private lemma poly_e1_t :
    ComputableInPolyTime (encodeProdList encStep unaryUnit) encodeSimTables
      (fun r : (SimInput × List Bool) × ℕ ↦ r.1.1.2) :=
  pfst.comp (pfst.comp psnd)

private lemma poly_e1_st :
    ComputableInPolyTime (encodeProdList encStep unaryUnit) id
      (fun r : (SimInput × List Bool) × ℕ ↦ r.1.2) :=
  pfst.comp psnd

private lemma poly_simKm_bound (k : ℕ) :
    ComputableInPolyTime encStep unaryUnit
      (fun q : SimInput × List Bool ↦ simK k q.1.1.1 * astLen k q.1.1.1) :=
  pmul (poly_simK k (pfst.comp (pfst.comp pfst)))
    (poly_astLen k (pfst.comp (pfst.comp pfst)))

private lemma poly_simOrIdx (k : ℕ) :
    ComputableInPolyTime encStep unaryUnit (simOrIdx k) := by
  have henc := poly_e1_enc; have ht := poly_e1_t; have hst := poly_e1_st
  have hm := poly_astLen k henc; have hi := pdiv psnd hm; have hu := pmod psnd hm
  have hrc := poly_rightChildAt k henc ht hu
  have hP : ComputableInPolyTime (encodeProdList encStep unaryUnit) encodeBool _ :=
    (((poly_getAct hst hi).and (peq (poly_tagAt k henc hu) (pconst 2))).and
      (poly_getIn k henc hst hi hu)).and
      ((poly_getIn k henc hst hi (padd hu (pconst 1))).and (poly_getIn k henc hst hi hrc)).not
  exact (ComputableInPolyTime.first_lt (poly_simKm_bound k) hP).of_eq fun _ ↦ rfl

private lemma poly_simAndIdx (k : ℕ) :
    ComputableInPolyTime encStep unaryUnit (simAndIdx k) := by
  have henc := poly_e1_enc; have ht := poly_e1_t; have hst := poly_e1_st
  have hm := poly_astLen k henc; have hi := pdiv psnd hm; have hu := pmod psnd hm
  have hrc := poly_rightChildAt k henc ht hu
  have hP : ComputableInPolyTime (encodeProdList encStep unaryUnit) encodeBool _ :=
    ((((poly_getAct hst hi).and (peq (poly_tagAt k henc hu) (pconst 3))).and
      (poly_getIn k henc hst hi hu)).and
      (poly_getIn k henc hst hi (padd hu (pconst 1))).not).and
      (poly_getIn k henc hst hi hrc).not
  exact (ComputableInPolyTime.first_lt (poly_simKm_bound k) hP).of_eq fun _ ↦ rfl

private lemma poly_simDiaIdx (k starIdx : ℕ) :
    ComputableInPolyTime encStep unaryUnit (simDiaIdx k starIdx) := by
  let e1 := encodeProdList encStep unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have henc1 := poly_e1_enc; have ht1 := poly_e1_t; have hst1 := poly_e1_st
  have hm1 := poly_astLen k henc1; have hK1 := poly_simK k henc1
  have hi1 := pdiv psnd (pmul hm1 hK1)
  have hu1 := pmod (pdiv psnd hK1) hm1
  have hj1 := pmod psnd hK1
  have henc2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.1.1.1) := pfst.comp henc1
  have ht2 : ComputableInPolyTime e2 encodeSimTables (fun r ↦ r.1.1.1.2) := pfst.comp ht1
  have hst2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.2) := pfst.comp hst1
  have hsIdx2 := poly_normPayloadAt k starIdx henc2
    (ht2.comp computableInPolyTime_simTables_normReach) (pfst.comp hu1)
  have hrm2 := ht2.comp computableInPolyTime_simTables_reachMat
  have hsjP : ComputableInPolyTime e2 encodeBool _ :=
    (poly_getSp k henc2 hst2 (padd (pfst.comp hj1) (pconst 1)) psnd).and
      (((pgetD hrm2 (padd (pmul psnd (pconst k)) hsIdx2)).or (peq hsIdx2 (pconst starIdx))).or
        (pgetD hrm2 (padd (pconst (starIdx * k)) hsIdx2)))
  have hP : ComputableInPolyTime e1 encodeBool _ :=
    ((((((plt (padd hj1 (pconst 1)) hK1).and (poly_getAct hst1 hi1)).and
      (poly_getAct hst1 (padd hj1 (pconst 1)))).and
      (peq (poly_tagAt k henc1 hu1) (pconst 5))).and
      (poly_getIn k henc1 hst1 hi1 hu1)).and
      ((pconst k).exists_lt hsjP)).and
      (poly_getIn k henc1 hst1 (padd hj1 (pconst 1)) (padd hu1 (pconst 1))).not
  have hB := pmul (poly_simKm_bound k) (poly_simK k (pfst.comp (pfst.comp pfst)))
  exact (ComputableInPolyTime.first_lt hB hP).of_eq fun _ ↦ rfl

private lemma poly_simDiaStarIdx (k starIdx : ℕ) :
    ComputableInPolyTime encStep unaryUnit (simDiaStarIdx k starIdx) := by
  have henc := poly_e1_enc; have ht := poly_e1_t; have hst := poly_e1_st
  have hm := poly_astLen k henc; have hi := pdiv psnd hm; have hu := pmod psnd hm
  have hsIdx :=
    poly_normPayloadAt k starIdx henc (ht.comp computableInPolyTime_simTables_normReach) hu
  have hP : ComputableInPolyTime (encodeProdList encStep unaryUnit) encodeBool _ :=
    ((((poly_getAct hst hi).and (peq (poly_tagAt k henc hu) (pconst 5))).and
      (peq hsIdx (pconst starIdx))).and
      (poly_getIn k henc hst hi hu)).and
      (poly_getIn k henc hst (pconst 0) (padd hu (pconst 1))).not
  exact (ComputableInPolyTime.first_lt (poly_simKm_bound k) hP).of_eq fun _ ↦ rfl

private lemma poly_simBoxIdx (k starIdx : ℕ) :
    ComputableInPolyTime encStep unaryUnit (simBoxIdx k starIdx) := by
  let e1 := encodeProdList encStep unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have henc1 := poly_e1_enc; have ht1 := poly_e1_t; have hst1 := poly_e1_st
  have hm1 := poly_astLen k henc1; have hK1 := poly_simK k henc1
  have hi1 := pdiv psnd hm1; have hu1 := pmod psnd hm1
  have henc2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.1.1.1) := pfst.comp henc1
  have ht2 : ComputableInPolyTime e2 encodeSimTables (fun r ↦ r.1.1.1.2) := pfst.comp ht1
  have hst2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.2) := pfst.comp hst1
  have hsIdx2 := poly_normPayloadAt k starIdx henc2
    (ht2.comp computableInPolyTime_simTables_normReach) (pfst.comp hu1)
  have hjP : ComputableInPolyTime e2 encodeBool _ :=
    ((((plt (padd psnd (pconst 1)) (pfst.comp hK1)).and
      (poly_getAct hst2 (padd psnd (pconst 1)))).and
      (poly_getSp k henc2 hst2 (padd psnd (pconst 1)) hsIdx2)).and
      (poly_getIn k henc2 hst2 (padd psnd (pconst 1)) (padd (pfst.comp hu1) (pconst 1)))).not
  have hP : ComputableInPolyTime e1 encodeBool _ :=
    (((poly_getAct hst1 hi1).and (peq (poly_tagAt k henc1 hu1) (pconst 4))).and
      (poly_getIn k henc1 hst1 hi1 hu1)).and
      (hK1.forall_lt hjP)
  exact (ComputableInPolyTime.first_lt (poly_simKm_bound k) hP).of_eq fun _ ↦ rfl

private lemma poly_simNestIdx (k : ℕ) :
    ComputableInPolyTime encStep unaryUnit (simNestIdx k) := by
  let e1 := encodeProdList encStep unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have henc1 : ComputableInPolyTime e1 id (fun r ↦ r.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have hst1 : ComputableInPolyTime e1 id (fun r ↦ r.1.2) := pfst.comp psnd
  have henc2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.1.1.1) := pfst.comp henc1
  have hst2 : ComputableInPolyTime e2 id (fun r ↦ r.1.1.2) := pfst.comp hst1
  have hjP : ComputableInPolyTime e2 encodeBool _ :=
    (((plt (padd psnd (pconst 1)) (pfst.comp (poly_simK k henc1))).and
      (poly_getAct hst2 (padd psnd (pconst 1)))).and
      (poly_getSp k henc2 hst2 (padd psnd (pconst 1)) (pfst.comp psnd))).not
  exact (ComputableInPolyTime.first_lt (pconst (ea := encStep) k)
    ((poly_simK k henc1).forall_lt hjP)).of_eq fun _ ↦ rfl

private lemma poly_simNewComp (k : ℕ) :
    ComputableInPolyTime encStep unaryUnit (simNewComp k) :=
  (ComputableInPolyTime.first_lt (poly_simK k (pfst.comp (pfst.comp pfst)))
    (poly_getAct (pfst.comp psnd) psnd).not).of_eq fun _ ↦ rfl

private lemma poly_setDoneBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {enc st : α → List Bool} {acc : α → Bool}
    (henc : ComputableInPolyTime ea id enc) (hst : ComputableInPolyTime ea id st)
    (hacc : ComputableInPolyTime ea encodeBool acc) :
    ComputableInPolyTime ea id (fun x ↦ setDoneBits k (enc x) (st x) (acc x)) := by
  have hbody := ComputableInPolyTime.ite (peq psnd (pconst 0)) (pconst true)
    (ComputableInPolyTime.ite (peq psnd (pconst 1)) (pfst.comp hacc) (pgetD (pfst.comp hst) psnd))
  exact ((poly_simStateLen k henc).build_bool_list hbody).of_eq fun _ ↦ rfl

private lemma poly_addFormulasBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {enc st : α → List Bool} {t : α → SimTables}
    {comp n1 n2 : α → ℕ} {has2 : α → Bool}
    (henc : ComputableInPolyTime ea id enc) (ht : ComputableInPolyTime ea encodeSimTables t)
    (hst : ComputableInPolyTime ea id st)
    (hcomp : ComputableInPolyTime ea unaryUnit comp)
    (hhas2 : ComputableInPolyTime ea encodeBool has2)
    (hn1 : ComputableInPolyTime ea unaryUnit n1)
    (hn2 : ComputableInPolyTime ea unaryUnit n2) :
    ComputableInPolyTime ea id
      (fun x ↦ addFormulasBits k (enc x) (t x) (st x) (comp x) (has2 x) (n1 x) (n2 x)) := by
  let e1 := encodeProdList ea unaryUnit
  have hm : ComputableInPolyTime e1 unaryUnit _ := pfst.comp (poly_astLen k henc)
  have hK : ComputableInPolyTime e1 unaryUnit _ := pfst.comp (poly_simK k henc)
  have hoff := padd (padd (pconst 2) hK) (pmul hK (pconst k))
  have hpos := psub psnd hoff
  have heqM : ComputableInPolyTime e1 id _ :=
    (pfst.comp ht).comp computableInPolyTime_simTables_eqMat
  have hcur : ComputableInPolyTime e1 encodeBool _ := pgetD (pfst.comp hst) psnd
  have hadd := (peq (pdiv hpos hm) (pfst.comp hcomp)).and
    ((pgetD heqM (padd (pmul (pfst.comp hn1) hm) (pmod hpos hm))).or
      ((pfst.comp hhas2).and (pgetD heqM (padd (pmul (pfst.comp hn2) hm) (pmod hpos hm)))))
  exact ((poly_simStateLen k henc).build_bool_list
    (ComputableInPolyTime.ite (ple hoff psnd) (hcur.or hadd) hcur)).of_eq fun _ ↦ rfl

private lemma poly_newNestBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {enc st : α → List Bool} {t : α → SimTables}
    {nc sp n1 : α → ℕ} {hasF : α → Bool}
    (henc : ComputableInPolyTime ea id enc) (ht : ComputableInPolyTime ea encodeSimTables t)
    (hst : ComputableInPolyTime ea id st)
    (hnc : ComputableInPolyTime ea unaryUnit nc)
    (hsp : ComputableInPolyTime ea unaryUnit sp)
    (hhasF : ComputableInPolyTime ea encodeBool hasF)
    (hn1 : ComputableInPolyTime ea unaryUnit n1) :
    ComputableInPolyTime ea id
      (fun x ↦ newNestBits k (enc x) (t x) (st x) (nc x) (sp x) (hasF x) (n1 x)) := by
  let e1 := encodeProdList ea unaryUnit
  have hm : ComputableInPolyTime e1 unaryUnit _ := pfst.comp (poly_astLen k henc)
  have hK : ComputableInPolyTime e1 unaryUnit _ := pfst.comp (poly_simK k henc)
  have hoffSp := padd (pconst 2) hK
  have hoffIn := padd hoffSp (pmul hK (pconst k))
  have hcur : ComputableInPolyTime e1 encodeBool _ := pgetD (pfst.comp hst) psnd
  have heqM : ComputableInPolyTime e1 id _ :=
    (pfst.comp ht).comp computableInPolyTime_simTables_eqMat
  have hb1 := ComputableInPolyTime.ite (peq (psub psnd (pconst 2)) (pfst.comp hnc))
    (pconst true) hcur
  have hb2 := ComputableInPolyTime.ite
    (peq (pdiv (psub psnd hoffSp) (pconst k)) (pfst.comp hnc))
    (peq (pmod (psub psnd hoffSp) (pconst k)) (pfst.comp hsp)) hcur
  have hb3 := ComputableInPolyTime.ite
    (peq (pdiv (psub psnd hoffIn) hm) (pfst.comp hnc))
    ((pfst.comp hhasF).and
      (pgetD heqM (padd (pmul (pfst.comp hn1) hm) (pmod (psub psnd hoffIn) hm)))) hcur
  have hbody := ComputableInPolyTime.ite ((ple (pconst 2) psnd).and (plt psnd hoffSp)) hb1
    (ComputableInPolyTime.ite ((ple hoffSp psnd).and (plt psnd hoffIn)) hb2
      (ComputableInPolyTime.ite (ple hoffIn psnd) hb3 hcur))
  exact ((poly_simStateLen k henc).build_bool_list hbody).of_eq fun _ ↦ rfl

private lemma poly_simStepBits (k starIdx : ℕ) :
    ComputableInPolyTime encStep id
      (fun p : SimInput × List Bool ↦ simStepBits k starIdx p.1 p.2) := by
  have henc : ComputableInPolyTime encStep id (fun p ↦ p.1.1.1) := pfst.comp (pfst.comp pfst)
  have hw : ComputableInPolyTime encStep id (fun p ↦ p.1.1.2) := pfst.comp (pfst.comp psnd)
  have ht : ComputableInPolyTime encStep encodeSimTables (fun p ↦ p.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime encStep id (fun p ↦ p.2) := psnd
  have hm := poly_astLen k henc; have hK := poly_simK k henc
  have hor := poly_simOrIdx k; have hand := poly_simAndIdx k
  have hdia := poly_simDiaIdx k starIdx; have hdiaS := poly_simDiaStarIdx k starIdx
  have hbox := poly_simBoxIdx k starIdx; have hnest := poly_simNestIdx k
  have hnc := poly_simNewComp k
  have hOrB := poly_addFormulasBits k henc ht hst (pdiv hor hm) (pconst true)
    (padd (pmod hor hm) (pconst 1)) (poly_rightChildAt k henc ht (pmod hor hm))
  have handI := pdiv hand hm; have handU := pmod hand hm
  have hch := pgetD hw (padd (pmul handI hm) (poly_repAt k henc ht handU))
  have hAndB := poly_addFormulasBits k henc ht hst handI (pconst false)
    (ComputableInPolyTime.ite hch (poly_rightChildAt k henc ht handU) (padd handU (pconst 1)))
    (pconst 0)
  have hDiaB := poly_addFormulasBits k henc ht hst (padd (pmod hdia hK) (pconst 1))
    (pconst false) (padd (pmod (pdiv hdia hK) hm) (pconst 1)) (pconst 0)
  have hDiaSB := poly_addFormulasBits k henc ht hst (pconst 0) (pconst false)
    (padd (pmod hdiaS hm) (pconst 1)) (pconst 0)
  have hBoxB := poly_newNestBits k henc ht hst hnc
    (poly_normPayloadAt k starIdx henc (ht.comp computableInPolyTime_simTables_normReach)
      (pmod hbox hm))
    (pconst true) (padd (pmod hbox hm) (pconst 1))
  have hNestB := poly_newNestBits k henc ht hst hnc hnest (pconst false) (pconst 0)
  have hDoneF := poly_setDoneBits k henc hst (pconst false)
  have hDoneT := poly_setDoneBits k henc hst (pconst true)
  exact (ComputableInPolyTime.ite (pgetD hst (pconst 0)) hst
    (ComputableInPolyTime.ite (poly_simHasClash k) hDoneT
      (ComputableInPolyTime.ite (plt hor (pmul hK hm)) hOrB
        (ComputableInPolyTime.ite (plt hand (pmul hK hm)) hAndB
          (ComputableInPolyTime.ite (plt hdia (pmul (pmul hK hm) hK)) hDiaB
            (ComputableInPolyTime.ite (plt hdiaS (pmul hK hm)) hDiaSB
              (ComputableInPolyTime.ite (plt hbox (pmul hK hm)) hBoxB
                (ComputableInPolyTime.ite (plt hnest (pconst k)) hNestB hDoneF)))))))).of_eq
    fun _ ↦ rfl

private lemma astLen_le_length (k : ℕ) (L : List Bool) : astLen k L ≤ L.length := by
  rw [astLen_def, nthUnaryToken_def]
  exact (List.length_filter_le _ _).trans (by simp)

private lemma length_simStepBits (k starIdx : ℕ) (q : SimInput) (st : List Bool)
    (hst : st.length = simStateLen k q.1.1) :
    (simStepBits k starIdx q st).length = simStateLen k q.1.1 := by
  dsimp only [simStepBits]
  split_ifs <;> simp [hst, setDoneBits, addFormulasBits, newNestBits]

private lemma length_iter_simStepBits (k starIdx : ℕ) (q : SimInput) (j : ℕ) :
    (iterUnary (fun r ↦ simStepBits k starIdx r.1.1 r.2) (simInitState k) q j).length =
      simStateLen k q.1.1 := by
  induction j with
  | zero => rw [iterUnary_zero]; simp [simInitState]
  | succ j ih => rw [iterUnary_succ]; exact length_simStepBits k starIdx q _ ih

/-- `proveVerifierBits k starIdx` is computable in polynomial time under
`encodeProdList id id`. -/
theorem computableInPolyTime_proveVerifierBits (k starIdx : ℕ) :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool
      (proveVerifierBits k starIdx) := by
  have henc : ComputableInPolyTime encSim id (fun q : SimInput ↦ q.1.1) := pfst.comp pfst
  have hbound : ComputableInPolyTime encSim unaryUnit
      (fun q : SimInput ↦ astLen k q.1.1 * simK k q.1.1 + 1) :=
    padd (pmul (poly_astLen k henc) (poly_simK k henc)) (pconst 1)
  have hinit : ComputableInPolyTime encSim id (simInitState k) := by
    let e1 := encodeProdList encSim unaryUnit
    have henc1 : ComputableInPolyTime e1 id (fun r ↦ r.1.1.1) := pfst.comp henc
    have hoff := padd (padd (pconst 2) (poly_simK k henc1))
      (pmul (poly_simK k henc1) (pconst k))
    have hpos := psub psnd hoff
    have ht1 : ComputableInPolyTime e1 encodeSimTables (fun r ↦ r.1.2) := pfst.comp psnd
    have heqM := ht1.comp computableInPolyTime_simTables_eqMat
    have hbody := ComputableInPolyTime.ite (peq psnd (pconst 2)) (pconst true)
      (ComputableInPolyTime.ite (ple hoff psnd)
        ((peq (pdiv hpos (poly_astLen k henc1)) (pconst 0)).and
          (pgetD heqM (pmod hpos (poly_astLen k henc1))))
        (pconst false))
    exact ((poly_simStateLen k henc).build_bool_list hbody).of_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encSim unaryUnit) id) id
      (fun r : (SimInput × ℕ) × List Bool ↦ simStepBits k starIdx r.1.1 r.2) :=
    ((pfst.comp pfst).prodMk psnd).comp (poly_simStepBits k starIdx)
  let S_poly : Polynomial ℕ :=
    Polynomial.C 2 + (Polynomial.C (1 + k) + Polynomial.X) * (Polynomial.C (1 + k) + Polynomial.X)
  have hS : ∀ (q : SimInput) (j : ℕ), j ≤ astLen k q.1.1 * simK k q.1.1 + 1 →
      (iterUnary (fun r ↦ simStepBits k starIdx r.1.1 r.2) (simInitState k) q j).length ≤
        S_poly.eval (encSim q).length := fun q j _ ↦ by
    rw [length_iter_simStepBits]
    have hm : astLen k q.1.1 ≤ (encSim q).length := by
      have h1 : astLen k q.1.1 ≤ q.1.1.length := astLen_le_length k q.1.1
      have h2 : q.1.1.length ≤ (encSim q).length := by
        simp [encSim, length_encodeProdList]; omega
      exact h1.trans h2
    simp only [simStateLen, simK, S_poly, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    nlinarith
  have hiter := hbound.iterate_unary hinit hstep S_poly hS
  have hfin := pgetD hiter (pconst 1)
  have hin : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) id) encSim
      (fun bw : List Bool × List Bool ↦ (bw, simTablesOfBits k starIdx bw.1)) :=
    (computableInPolyTime_id _).prodMk (pfst.comp (computableInPolyTime_simTablesOfBits k starIdx))
  exact (hin.comp hfin).of_eq fun _ ↦ rfl

end Papers.arxiv_2205_02749
