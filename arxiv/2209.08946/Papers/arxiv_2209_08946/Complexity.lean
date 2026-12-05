module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, "On the Wiener Index of
   Orientations of Graphs", arXiv:2209.08946, https://arxiv.org/abs/2209.08946v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08946.GabReduction
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Completeness of `Wiener-Orientation` and Orientations of Minimum Wiener Index

Formalizes the Section 3 complexity theorems (Theorem 3) and Section 4 minimum-Wiener-index
results (Observation 1 and comparability-graph characterization) of Peter Dankelmann,
*On the Wiener Index of Orientations of Graphs* (`arXiv:2209.08946v1`):

1. **Section 3 — Theorem 3 (`Wiener-Orientation` is $\mathrm{NP}$-complete, `main.tex`
   lines 653–673)**:
   - Polynomial-time unary-to-binary conversion (`computableInPolyTime_encodeNat_unary`) and
     nondeterministic polynomial-time verification (`wienerOrientationLanguage_inNP`) via bounded
     reachability tables and exact binary threshold comparison.
   - Polynomial-time computability of Dankelmann's reduction `hamSTToWienerOrientation`
     (`computableInPolyTime_hamSTToWienerOrientation`), polynomial-time many-one reducibility
     (`polyTimeManyOneReducible_hamST_wienerOrientation`), $\mathrm{NP}$-hardness
     (`wienerOrientationLanguage_isNPHard`), **Theorem 3**
     (`wienerOrientationLanguage_isNPComplete`), the $\mathrm{P} = \mathrm{NP}$ collapse criterion
     (`inP_wienerOrientationLanguage_iff_eq`), and concrete positive/negative witnesses.
2. **Section 4 — Orientations of Minimum Wiener Index (`main.tex` lines 678–708)**:
   - **Observation 1** (`\label{obs:transitive-orientation}`, `main.tex` lines 693–700):
     `obs_loopless_wienerIndex_ge_and_eq_arcCount_iff`,
     `obs_oriented_wienerIndex_ge_and_eq_arcCount_iff`,
     `card_edgeFinset_le_wienerIndex_of_isOrientationOf`,
     `obs_transitive_orientation_iff_min_wiener`, and
     `wienerIndex_eq_card_edgeFinset_iff_isTransitiveOrientationOf`.
   - Comparability-graph characterization (`main.tex` lines 702–705):
     `exists_orientation_wienerIndex_eq_card_edgeFinset_iff_isComparabilityGraph`,
     `mem_minWienerOrientationLanguage_iff_isComparabilityGraph`, and
     `minWienerOrientationLanguage_eq_comparability`.
   - Complexity consequences and witnesses (`main.tex` lines 705–708):
     `inDTIME_minWienerOrientationLanguage_iff`, `inP_minWienerOrientationLanguage_iff`,
     `minWienerOrientationLanguage_inNP`, and nontrivial positive/negative witnesses on
     `pathGraph 4`, `⊤ : SimpleGraph (Fin 3)`, and `cycleGraph 5`.
-/

@[expose] public section

namespace Papers.arxiv_2209_08946

open Computability Finset Function Relation

/-! ### 1. Local Polynomial-Time Combinators and Binary `encodeNat` Arithmetic -/

section LocalCombinators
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
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by
        simp only [List.mem_range] at hi; simp [hi], List.length_range]

private lemma encodePosNum_cons (p : PosNum) :
    encodePosNum p = decide ((p : ℕ) % 2 = 1) :: Computability.encodeNat ((p : ℕ) / 2) := by
  cases p with
  | one => rfl
  | bit0 q =>
    have hmod : ((PosNum.bit0 q : PosNum) : ℕ) % 2 = 0 := by
      change ((q : ℕ) + (q : ℕ)) % 2 = 0; omega
    have hdiv : ((PosNum.bit0 q : PosNum) : ℕ) / 2 = (q : ℕ) := by
      change ((q : ℕ) + (q : ℕ)) / 2 = (q : ℕ); omega
    have hq : ((q : ℕ) : Num) = Num.pos q := PosNum.of_to_nat' q
    simp only [encodePosNum, hmod, Nat.reduceEqDiff, decide_false, hdiv,
      Computability.encodeNat, hq, encodeNum]
  | bit1 q =>
    have hmod : ((PosNum.bit1 q : PosNum) : ℕ) % 2 = 1 := by
      change ((q : ℕ) + (q : ℕ) + 1) % 2 = 1; omega
    have hdiv : ((PosNum.bit1 q : PosNum) : ℕ) / 2 = (q : ℕ) := by
      change ((q : ℕ) + (q : ℕ) + 1) / 2 = (q : ℕ); omega
    have hq : ((q : ℕ) : Num) = Num.pos q := PosNum.of_to_nat' q
    simp only [encodePosNum, hmod, decide_true, hdiv, Computability.encodeNat, hq, encodeNum]

private lemma encodeNat_zero : Computability.encodeNat 0 = [] := rfl

private lemma encodeNat_eq_cons {n : ℕ} (hn : n ≠ 0) :
    Computability.encodeNat n = decide (n % 2 = 1) :: Computability.encodeNat (n / 2) := by
  have hcast : ((n : Num) : ℕ) = n := Num.to_of_nat n
  rcases hnum : (n : Num) with _ | p
  · rw [hnum] at hcast
    exact (hn hcast.symm).elim
  · rw [hnum] at hcast
    change encodeNum (n : Num) = _
    rw [hnum, encodeNum, ← hcast]
    exact encodePosNum_cons p

private lemma getD_encodeNat (n i : ℕ) :
    (Computability.encodeNat n).getD i false = decide ((n / 2 ^ i) % 2 = 1) := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero, Nat.div_one]
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · rw [encodeNat_eq_cons hn, List.getD_cons_zero]
  | succ i ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeNat_zero]
    · rw [encodeNat_eq_cons hn, List.getD_cons_succ, ih (n / 2), Nat.div_div_eq_div_mul,
        ← pow_succ']

private lemma lt_two_pow_length_encodeNat (n : ℕ) :
    n < 2 ^ (Computability.encodeNat n).length := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeNat_zero]
    · rw [encodeNat_eq_cons hn, List.length_cons, pow_succ]
      have hlt := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      omega

private lemma two_pow_pred_le_of_pos {n : ℕ} (hn : 0 < n) :
    2 ^ ((Computability.encodeNat n).length - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · have hn0 : n ≠ 0 := by omega
      have hdiv_pos : 0 < n / 2 := by omega
      have hlen_pos : 1 ≤ (Computability.encodeNat (n / 2)).length := by
        by_contra h0
        have heq0 : (Computability.encodeNat (n / 2)).length = 0 := by omega
        have hlt := lt_two_pow_length_encodeNat (n / 2)
        rw [heq0, pow_zero] at hlt
        omega
      rw [encodeNat_eq_cons hn0, List.length_cons, Nat.add_sub_cancel,
        show (Computability.encodeNat (n / 2)).length =
          ((Computability.encodeNat (n / 2)).length - 1) + 1 by omega,
        pow_succ]
      have hle := ih (n / 2) (Nat.div_lt_self hn (by decide)) hdiv_pos
      omega

private lemma div_two_pow_pos_iff_lt_length_encodeNat (n i : ℕ) :
    0 < n / 2 ^ i ↔ i < (Computability.encodeNat n).length := by
  have hp : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
  have h1 : 0 < n / 2 ^ i ↔ 2 ^ i ≤ n := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Nat.div_eq_zero_iff_lt hp, not_lt]
  rw [h1]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [encodeNat_zero, List.length_nil, Nat.not_lt_zero, iff_false, not_le]
    exact hp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    constructor
    · intro hle
      by_contra hge
      have hpow : 2 ^ (Computability.encodeNat n).length ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
      have hlt := lt_two_pow_length_encodeNat n
      omega
    · intro hlt
      have hpow : 2 ^ i ≤ 2 ^ ((Computability.encodeNat n).length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact hpow.trans (two_pow_pred_le_of_pos hn_pos)

private lemma length_encodeNat_le_self (n : ℕ) :
    (Computability.encodeNat n).length ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [encodeNat_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hlt_pow : (Computability.encodeNat n).length - 1 <
        2 ^ ((Computability.encodeNat n).length - 1) := Nat.lt_two_pow_self
    have hpow_le := two_pow_pred_le_of_pos hn_pos
    omega

private lemma computableInPolyTime_divTwoPow_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p : ℕ × ℕ ↦ p.1 / 2 ^ p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    List.replicate (q.2.length / 2) true
  have hinv : ∀ p k, iterUnary step init p k = List.replicate (p.1 / 2 ^ k) true := by
    rintro ⟨n, _⟩ k
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      simp [step, Nat.div_div_eq_div_mul, ← pow_succ]
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) init :=
    (pfst.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((pdiv (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)).prodMk
      (pconst true)).comp computableInPolyTime_list_replicate
  have hiter := psnd.iterate_unary hinit hstep Polynomial.X fun ⟨n, i⟩ j _ ↦ by
    rw [hinv (n, i) j]
    simp only [List.length_replicate, Polynomial.eval_X, length_encodeProdList, length_unaryUnit]
    exact (Nat.div_le_self n (2 ^ j)).trans (Nat.le_add_right n i)
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨n, i⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (n, i) i]; simp

/-- Converting a unary natural number (`unaryUnit`) into its canonical LSB-first binary encoding
`Computability.encodeNat : ℕ → List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_encodeNat_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) Computability.encodeNat := by
  have hbinLen : ComputableInPolyTime unaryUnit unaryUnit
      (fun n ↦ (Computability.encodeNat n).length) := by
    have hpred : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
        (fun p : ℕ × ℕ ↦ decide (0 < p.1 / 2 ^ p.2)) :=
      plt (pconst 0) computableInPolyTime_divTwoPow_unary
    refine ((computableInPolyTime_id unaryUnit).count_lt hpred).of_eq fun n ↦ ?_
    dsimp only [id_eq]
    have hiff : (fun i ↦ decide (0 < n / 2 ^ i)) =
        (fun i ↦ decide (i < (Computability.encodeNat n).length)) := funext fun i ↦ by
      simp only [decide_eq_decide]
      exact div_two_pow_pos_iff_lt_length_encodeNat n i
    rw [hiff]
    exact count_range_lt_eq n (Computability.encodeNat n).length (length_encodeNat_le_self n)
  have hbit : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide ((p.1 / 2 ^ p.2) % 2 = 1)) :=
    peq (pmod computableInPolyTime_divTwoPow_unary (pconst 2)) (pconst 1)
  refine (hbinLen.build_bool_list hbit).of_eq fun n ↦ ?_
  refine List.ext_getElem (by simp) fun i _ h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hget := getD_encodeNat n i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hget
  exact hget.symm

private def binLeStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let b₁ := p.1.1.1.getD p.1.2 false
  let b₂ := p.1.1.2.getD p.1.2 false
  [if b₁ == b₂ then p.2.headD false else b₂]

private def binLeBool (L₁ L₂ : List Bool) : Bool :=
  (iterUnary binLeStep (fun _ ↦ [true]) (L₁, L₂) (L₁.length + L₂.length)).headD false

private lemma mod_two_pow_succ_eq (x k : ℕ) :
    x % 2 ^ (k + 1) = 2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k := by
  have hp : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hrem : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hp
  have hbit : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdecomp : x = 2 ^ (k + 1) * ((x / 2 ^ k) / 2) +
      (2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k) :=
    calc x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := (Nat.div_add_mod x (2 ^ k)).symm
      _ = 2 ^ k * (2 * ((x / 2 ^ k) / 2) + (x / 2 ^ k) % 2) + x % 2 ^ k := by
          rw [Nat.div_add_mod (x / 2 ^ k) 2]
      _ = 2 ^ (k + 1) * ((x / 2 ^ k) / 2) + (2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k) := by
          rw [pow_succ]; ring
  have hlt : 2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ]; nlinarith
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma binLeStep_invariant (M W k : ℕ) :
    iterUnary binLeStep (fun _ ↦ [true]) (Computability.encodeNat M, Computability.encodeNat W) k =
      [decide (M % 2 ^ k ≤ W % 2 ^ k)] := by
  induction k with
  | zero => simp [pow_zero, Nat.mod_one]
  | succ k ih =>
    rw [iterUnary_succ, ih]
    simp only [binLeStep, getD_encodeNat, List.headD_cons, List.cons.injEq, and_true]
    rw [mod_two_pow_succ_eq M k, mod_two_pow_succ_eq W k]
    have hm : M % 2 ^ k < 2 ^ k := Nat.mod_lt M (by positivity)
    have hw : W % 2 ^ k < 2 ^ k := Nat.mod_lt W (by positivity)
    have hbm : (M / 2 ^ k) % 2 = 0 ∨ (M / 2 ^ k) % 2 = 1 := by omega
    have hbw : (W / 2 ^ k) % 2 = 0 ∨ (W / 2 ^ k) % 2 = 1 := by omega
    rcases hbm with hmb | hmb <;> rcases hbw with hwb | hwb <;> rw [hmb, hwb] <;>
      simp only [Nat.reduceEqDiff, decide_false, decide_true, beq_self_eq_true,
        Bool.false_beq, Bool.true_beq, ↓reduceIte]
    · exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
    · symm; exact decide_eq_true (by omega)
    · symm; exact decide_eq_false (by omega)
    · exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

private lemma binLeBool_encodeNat (M W : ℕ) :
    binLeBool (Computability.encodeNat M) (Computability.encodeNat W) = decide (M ≤ W) := by
  unfold binLeBool
  rw [binLeStep_invariant]
  simp only [List.headD_cons]
  let B := (Computability.encodeNat M).length + (Computability.encodeNat W).length
  have hM : M < 2 ^ B := (lt_two_pow_length_encodeNat M).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hW : W < 2 ^ B := (lt_two_pow_length_encodeNat W).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  rw [Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hW]

private lemma computableInPolyTime_binLeBool :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ binLeBool p.1 p.2) := by
  let enc0 := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  have hlen := computableInPolyTime_length (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : List Bool × List Bool ↦ p.1.length + p.2.length) :=
    padd (pfst.comp hlen) (psnd.comp hlen)
  have hL1 : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hL2 : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hk : ComputableInPolyTime encS unaryUnit
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.2) := pfst.comp psnd
  have hb1 := pgetD hL1 hk
  have hb2 := pgetD hL2 hk
  have hprev : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) binLeStep :=
    ((ComputableInPolyTime.ite (hb1.beq_bool hb2) hprev hb2).comp
      computableInPolyTime_list_encodeBool_to_list).of_eq fun _ ↦ rfl
  have hlen_inv : ∀ p j, (iterUnary binLeStep (fun _ ↦ [true]) p j).length = 1 := fun p j ↦ by
    induction j with
    | zero => simp [iterUnary_zero]
    | succ j _ => simp [iterUnary_succ, binLeStep]
  have hiter := hbound.iterate_unary (pconst [true]) hstep (Polynomial.C 1) fun p j _ ↦ by
    rw [hlen_inv p j]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun _ ↦ rfl

/-! ### 2. Section 3 Part A: Unconditional `InNP` Membership of `Wiener-Orientation` -/

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private def digraphOfBits (n : ℕ) (w : List Bool) : Digraph (Fin n) where
  Adj i j := w.getD (i.1 * n + j.1) false = true

private lemma digraphOfBits_adj (n : ℕ) (w : List Bool) (i j : Fin n) :
    (digraphOfBits n w).Adj i j ↔ w.getD (i.1 * n + j.1) false = true := Iff.rfl

private noncomputable def bitsOfDigraph {n : ℕ} (D : Digraph (Fin n)) : List Bool :=
  let _ := Classical.decRel D.Adj
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ decide (D.Adj i j)

private lemma length_bitsOfDigraph {n : ℕ} (D : Digraph (Fin n)) :
    (bitsOfDigraph D).length = n * n := by
  simp [bitsOfDigraph, List.length_flatMap, List.sum_replicate]

private lemma digraphOfBits_bitsOfDigraph {n : ℕ} (D : Digraph (Fin n)) :
    digraphOfBits n (bitsOfDigraph D) = D := by
  ext i j
  change (bitsOfDigraph D).getD (i.1 * n + j.1) false = true ↔ D.Adj i j
  rw [List.getD_eq_getElem?_getD]
  unfold bitsOfDigraph
  rw [getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  classical
  simp [i.2, j.2]

private noncomputable def isOrientationBool (I : SimpleGraph.FinGraph) (w : List Bool) : Bool :=
  (List.range I.1).all fun i ↦
    (List.range I.1).all fun j ↦
      let bij := w.getD (i * I.1 + j) false
      let bji := w.getD (j * I.1 + i) false
      let gij := (SimpleGraph.encodeFinGraph I).getD (i * I.1 + j) false
      (!(bij && bji)) && ((bij || bji) == gij)

private lemma isOrientationBool_eq_true_iff (I : SimpleGraph.FinGraph) (w : List Bool) :
    isOrientationBool I w = true ↔ (digraphOfBits I.1 w).IsOrientationOf I.2 := by
  classical
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  simp only [isOrientationBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      intro hij hji
      have hspec := (h i.1 i.2 j.1 j.2).1
      change (w.getD (i.1 * I.1 + j.1) false && w.getD (j.1 * I.1 + i.1) false) = false at hspec
      rw [hij, hji] at hspec
      exact Bool.noConfusion hspec
    · ext i j
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
      have hspec := (h i.1 i.2 j.1 j.2).2
      rw [encodeFinGraph_getD_entry I i j] at hspec
      have hb := (congrArg (· = true) hspec).to_iff
      simpa only [digraphOfBits_adj, Bool.or_eq_true, decide_eq_true_eq] using hb
  · rintro ⟨hinf, hsup⟩ i hi j hj
    let fi : Fin I.1 := ⟨i, hi⟩
    let fj : Fin I.1 := ⟨j, hj⟩
    have h1 : ¬ ((digraphOfBits I.1 w).Adj fi fj ∧ (digraphOfBits I.1 w).Adj fj fi) := by
      have hext := (congrFun (congrFun (congrArg Digraph.Adj hinf) fi) fj).to_iff
      simpa only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false] using hext
    have h2 : ((digraphOfBits I.1 w).Adj fi fj ∨ (digraphOfBits I.1 w).Adj fj fi) ↔
        I.2.Adj fi fj := by
      have hext := (congrFun (congrFun (congrArg Digraph.Adj hsup) fi) fj).to_iff
      simpa only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj] using hext
    rw [encodeFinGraph_getD_entry I fi fj]
    change (w.getD (i * I.1 + j) false && w.getD (j * I.1 + i) false) = false ∧
      (w.getD (i * I.1 + j) false || w.getD (j * I.1 + i) false) = decide (I.2.Adj fi fj)
    refine ⟨?_, ?_⟩
    · rw [Bool.and_eq_false_iff]
      by_cases hij : w.getD (i * I.1 + j) false = true
      · right
        exact Bool.eq_false_iff.mpr fun hji ↦ h1 ⟨hij, hji⟩
      · left; exact Bool.eq_false_iff.mpr hij
    · apply Bool.eq_iff_iff.mpr
      dsimp only [digraphOfBits, fi, fj] at h2
      simpa only [Bool.or_eq_true, decide_eq_true_eq] using h2

private lemma computableInPolyTime_isOrientationBool :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      encodeBool (fun p ↦ isOrientationBool p.1 p.2) := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encI := encodeProdList enc0 unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime enc0 unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hnIJ : ComputableInPolyTime encIJ unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn0
  have hbitsIJ : ComputableInPolyTime encIJ (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hbits0
  have hwIJ : ComputableInPolyTime encIJ (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hiIJ : ComputableInPolyTime encIJ unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hjIJ : ComputableInPolyTime encIJ unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hbij := pgetD hwIJ (padd (pmul hiIJ hnIJ) hjIJ)
  have hbji := pgetD hwIJ (padd (pmul hjIJ hnIJ) hiIJ)
  have hgij := pgetD hbitsIJ (padd (pmul hiIJ hnIJ) hjIJ)
  have hcell := (hbij.and hbji).not.and ((hbij.or hbji).beq_bool hgij)
  exact hn0.forall_lt ((pfst.comp hn0).forall_lt hcell)

private def reachInit (n : ℕ) : List Bool :=
  (List.range (n * n)).map fun idx ↦ decide (idx / n = idx % n)

private def reachStepBody (n : ℕ) (w prev : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    prev.getD idx false ||
      (List.range n).any fun u ↦
        prev.getD ((idx / n) * n + u) false && w.getD (u * n + idx % n) false

private def reachStep (p : ((ℕ × List Bool) × ℕ) × List Bool) : List Bool :=
  reachStepBody p.1.1.1 p.1.1.2 p.2

private def reachRun (n : ℕ) (w : List Bool) (k : ℕ) : List Bool :=
  iterUnary reachStep (fun nw ↦ reachInit nw.1) (n, w) k

private lemma length_reachRun (n : ℕ) (w : List Bool) (k : ℕ) :
    (reachRun n w k).length = n * n := by
  cases k with
  | zero => simp [reachRun, reachInit]
  | succ k => simp [reachRun, reachStep, reachStepBody]

private lemma getD_reachRun_eq_true_iff (n : ℕ) (w : List Bool) (k : ℕ) (s t : Fin n) :
    (reachRun n w k).getD (s.1 * n + t.1) false = true ↔
      (digraphOfBits n w).edist s t ≤ k := by
  have hn_pos : 0 < n := s.pos
  have hdiv : ∀ x y : Fin n, (x.1 * n + y.1) / n = x.1 := fun x y ↦ by
    rw [Nat.mul_comm x.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt y.2, Nat.add_zero]
  have hmod : ∀ x y : Fin n, (x.1 * n + y.1) % n = y.1 := fun x y ↦ by
    rw [Nat.mul_comm x.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2]
  have hidx_lt : ∀ x y : Fin n, x.1 * n + y.1 < n * n := fun x y ↦ by
    have hx1 : x.1 + 1 ≤ n := x.2
    have hmul : (x.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hx1
    have hy : y.1 < n := y.2
    linarith
  induction k generalizing s t with
  | zero =>
    have hlt := hidx_lt s t
    rw [reachRun, iterUnary_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [reachInit, hlt]), Option.getD_some]
    simp only [reachInit, List.getElem_map, List.getElem_range, hdiv s t, hmod s t,
      decide_eq_true_eq, Nat.cast_zero, nonpos_iff_eq_zero, Digraph.edist_eq_zero_iff, Fin.ext_iff]
  | succ k ih =>
    have hlt := hidx_lt s t
    rw [reachRun, iterUnary_succ]
    change (reachStepBody n w (reachRun n w k)).getD (s.1 * n + t.1) false = true ↔ _
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [reachStepBody, hlt]), Option.getD_some]
    simp only [reachStepBody, List.getElem_map, List.getElem_range, hdiv s t, hmod s t,
      Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (hprev | ⟨u, hu, hpu, hwu⟩)
      · exact (ih s t |>.mp hprev).trans (Nat.cast_le.mpr (Nat.le_succ k))
      · let fu : Fin n := ⟨u, hu⟩
        have he1 : (digraphOfBits n w).edist s fu ≤ k := (ih s fu).mp hpu
        have he2 : (digraphOfBits n w).edist fu t ≤ 1 := Digraph.edist_le_of_adj hwu
        exact ((digraphOfBits n w).edist_triangle s fu t).trans (by
          rw [Nat.cast_add, Nat.cast_one]; exact add_le_add he1 he2)
    · intro hed
      obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hed
      cases p with
      | nil =>
        left
        exact (ih s s).mpr (by simp)
      | @cons u _ q e =>
        right
        have hq_len : TauCeti.ArrowWalk.length q ≤ k := by
          change TauCeti.ArrowWalk.length q + 1 ≤ k + 1 at hp; omega
        have he1 : (digraphOfBits n w).edist s u ≤ k :=
          (Digraph.edist_le_length q).trans (Nat.cast_le.mpr hq_len)
        exact ⟨u.1, u.2, (ih s u).mpr he1, e.down⟩

private lemma length_vertices_arrowWalk {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : p.vertices.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | @cons _ _ q _ ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.length_concat, ih]
    rfl

private lemma edist_le_card_of_reflTransGen {n : ℕ} {D : Digraph (Fin n)} {s t : Fin n}
    (h : ReflTransGen D.Adj s t) : D.edist s t ≤ n := by
  have hne : D.edist s t ≠ ⊤ := Digraph.edist_ne_top_iff_reflTransGen.mpr h
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨p, hp, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hd.symm
  have hnd : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hvc : p.vertices.length ≤ Fintype.card (Fin n) := hnd.length_le_card
  rw [length_vertices_arrowWalk, hlen, Fintype.card_fin] at hvc
  rw [← hd]
  exact Nat.cast_le.mpr (by omega)

private def wienerCountBool (n : ℕ) (w : List Bool) : ℕ :=
  ((List.range ((n * n) * n)).filter fun m ↦
    (reachRun n w n).getD (m / n) false &&
      !((reachRun n w (m % n)).getD (m / n) false)).length

private lemma length_filter_range_mul (A B : ℕ) (P : ℕ → ℕ → Bool) :
    ((List.range (A * B)).filter fun m ↦ P (m / B) (m % B)).length =
      ∑ a ∈ Finset.range A, ((List.range B).filter fun b ↦ P a b).length := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih,
      Finset.sum_range_succ, List.filter_map, List.length_map]
    congr 2
    refine List.filter_congr fun b hb ↦ ?_
    have hb_lt : b < B := List.mem_range.mp hb
    have hB_pos : 0 < B := Nat.zero_lt_of_lt hb_lt
    have hdiv : (A * B + b) / B = A := by
      rw [Nat.mul_comm A B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hb_lt, Nat.add_zero]
    have hmod : (A * B + b) % B = b := by
      rw [Nat.mul_comm A B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
    dsimp only [Function.comp_apply]
    rw [hdiv, hmod]

private lemma sum_range_mul (A B : ℕ) (f : ℕ → ℕ) :
    ∑ idx ∈ Finset.range (A * B), f idx =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f (i * B + j) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma wienerCountBool_eq_wienerIndex (n : ℕ) (w : List Bool) :
    wienerCountBool n w = (digraphOfBits n w).wienerIndex := by
  unfold wienerCountBool
  rw [length_filter_range_mul (n * n) n
      (fun idx k ↦ (reachRun n w n).getD idx false && !((reachRun n w k).getD idx false)),
    sum_range_mul n n, ← Fin.sum_univ_eq_sum_range, Digraph.wienerIndex_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hrn : (reachRun n w n).getD (s.1 * n + t.1) false = true
  · have hed : (digraphOfBits n w).edist s t ≤ n :=
      (getD_reachRun_eq_true_iff n w n s t).mp hrn
    have hreach : ReflTransGen (digraphOfBits n w).Adj s t :=
      Digraph.edist_ne_top_iff_reflTransGen.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hed)
    have hcast := Digraph.natCast_dist_eq_edist_of_reflTransGen hreach
    have hd_le : (digraphOfBits n w).dist s t ≤ n := Nat.cast_le.mp (hcast.trans_le hed)
    have hflt : (List.range n).filter
          (fun k ↦ (reachRun n w n).getD (s.1 * n + t.1) false &&
            !((reachRun n w k).getD (s.1 * n + t.1) false)) =
        (List.range n).filter (fun k ↦ decide (k < (digraphOfBits n w).dist s t)) := by
      refine List.filter_congr fun k _ ↦ ?_
      rw [hrn, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', ← Bool.not_eq_true, getD_reachRun_eq_true_iff, ← hcast,
        Nat.cast_le, not_le, decide_eq_true_eq]
    rw [hflt]
    exact count_range_lt_eq n ((digraphOfBits n w).dist s t) hd_le
  · have hrnF : (reachRun n w n).getD (s.1 * n + t.1) false = false :=
      Bool.eq_false_iff.mpr hrn
    have hnot_reach : ¬ ReflTransGen (digraphOfBits n w).Adj s t := fun hr ↦
      hrn ((getD_reachRun_eq_true_iff n w n s t).mpr (edist_le_card_of_reflTransGen hr))
    rw [Digraph.dist_eq_zero_of_not_reflTransGen hnot_reach, List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    intro k _
    rw [hrnF, Bool.false_and]
    exact Bool.false_ne_true

private lemma computableInPolyTime_reachRun :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool) (fun q ↦ reachRun q.1.1 q.1.2 q.2) := by
  let encNW := encodeProdList unaryUnit (id : List Bool → List Bool)
  let encR := encodeProdList encNW unaryUnit
  let initR : (ℕ × List Bool) × ℕ → List Bool := fun q ↦ reachInit q.1.1
  let stepR : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool → List Bool :=
    fun p ↦ reachStepBody p.1.1.1.1 p.1.1.1.2 p.2
  have heq_iter : ∀ q j, iterUnary stepR initR q j = reachRun q.1.1 q.1.2 j := fun q j ↦ by
    unfold reachRun
    induction j with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ j ih => rw [iterUnary_succ, iterUnary_succ, ih]; rfl
  have hnR : ComputableInPolyTime encR unaryUnit (fun q : (ℕ × List Bool) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hinitR : ComputableInPolyTime encR (id : List Bool → List Bool) initR := by
    have hn1 : ComputableInPolyTime (encodeProdList encR unaryUnit) unaryUnit
        (fun p : ((ℕ × List Bool) × ℕ) × ℕ ↦ p.1.1.1) := pfst.comp hnR
    exact ((pmul hnR hnR).build_bool_list (peq (pdiv psnd hn1) (pmod psnd hn1))).of_eq fun _ ↦ rfl
  let encS := encodeProdList (encodeProdList encR unaryUnit) (id : List Bool → List Bool)
  let encSI := encodeProdList encS unaryUnit
  let encSIU := encodeProdList encSI unaryUnit
  have hnS : ComputableInPolyTime encS unaryUnit
      (fun p : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool ↦ p.1.1.1.1) :=
    (pfst.comp pfst).comp hnR
  have hnSI : ComputableInPolyTime encSI unaryUnit
      (fun r : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ ↦ r.1.1.1.1.1) := pfst.comp hnS
  have hprevSI : ComputableInPolyTime encSI (id : List Bool → List Bool)
      (fun r : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hidxSI : ComputableInPolyTime encSI unaryUnit
      (fun r : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ ↦ r.2) := psnd
  have hnU : ComputableInPolyTime encSIU unaryUnit
      (fun t : (((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ t.1.1.1.1.1.1) :=
    pfst.comp hnSI
  have hwU : ComputableInPolyTime encSIU (id : List Bool → List Bool)
      (fun t : (((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ t.1.1.1.1.1.2) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp (pfst.comp psnd)
  have hprevU : ComputableInPolyTime encSIU (id : List Bool → List Bool)
      (fun t : (((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ t.1.1.2) :=
    pfst.comp hprevSI
  have hidxU : ComputableInPolyTime encSIU unaryUnit
      (fun t : (((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ t.1.2) :=
    pfst.comp hidxSI
  have huU : ComputableInPolyTime encSIU unaryUnit
      (fun t : (((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ t.2) := psnd
  have hany := hnSI.exists_lt
    ((pgetD hprevU (padd (pmul (pdiv hidxU hnU) hnU) huU)).and
      (pgetD hwU (padd (pmul huU hnU) (pmod hidxU hnU))))
  have hstepR : ComputableInPolyTime encS (id : List Bool → List Bool) stepR :=
    ((pmul hnS hnS).build_bool_list ((pgetD hprevSI hidxSI).or hany)).of_eq fun _ ↦ rfl
  have hiter := psnd.iterate_unary hinitR hstepR (Polynomial.X * Polynomial.X)
    fun ⟨⟨n, w⟩, k⟩ j _ ↦ by
      rw [heq_iter ((n, w), k) j, length_reachRun]
      simp only [encNW, Polynomial.eval_mul, Polynomial.eval_X, length_encodeProdList,
        length_unaryUnit, id_eq]
      exact Nat.mul_le_mul (by omega) (by omega)
  exact hiter.of_eq fun q ↦ heq_iter q q.2

private lemma computableInPolyTime_wienerCountBool :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      unaryUnit (fun nw ↦ wienerCountBool nw.1 nw.2) := by
  let encNW := encodeProdList unaryUnit (id : List Bool → List Bool)
  let encM := encodeProdList encNW unaryUnit
  have hn0 : ComputableInPolyTime encNW unaryUnit (fun nw : ℕ × List Bool ↦ nw.1) := pfst
  have hbound := pmul (pmul hn0 hn0) hn0
  have hnwM : ComputableInPolyTime encM encNW (fun q : (ℕ × List Bool) × ℕ ↦ q.1) := pfst
  have hnM : ComputableInPolyTime encM unaryUnit (fun q : (ℕ × List Bool) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hmM : ComputableInPolyTime encM unaryUnit (fun q : (ℕ × List Bool) × ℕ ↦ q.2) := psnd
  have hidx := pdiv hmM hnM
  have hk := pmod hmM hnM
  have hRn := (hnwM.prodMk hnM).comp computableInPolyTime_reachRun
  have hRk := (hnwM.prodMk hk).comp computableInPolyTime_reachRun
  exact hbound.count_lt ((pgetD hRn hidx).and (pgetD hRk hidx).not)

/-- Unconditional $\mathrm{NP}$ membership of `Wiener-Orientation` (`wienerOrientationLanguage`
under `encodeWienerOrientation`): an orientation certificate `w : List Bool` of length `≤ |I|` is
verified in deterministic polynomial time by checking orientation validity on `I.1`, computing the
exact directed Wiener index in unary via `n`-step reachability layers, converting to binary
`Computability.encodeNat`, and checking `I.2 ≤ D.wienerIndex`. -/
theorem wienerOrientationLanguage_inNP :
    InNP encodeWienerOrientation wienerOrientationLanguage := by
  let enc := encodeProdList encodeWienerOrientation (id : List Bool → List Bool)
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph
      (fun p : WienerOrientationInstance × List Bool ↦ p.1.1) :=
    pfst.comp (computableInPolyTime_fst SimpleGraph.encodeFinGraph Computability.encodeNat)
  have hencNatId : ComputableInPolyTime Computability.encodeNat (id : List Bool → List Bool)
      Computability.encodeNat :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hMbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : WienerOrientationInstance × List Bool ↦ Computability.encodeNat p.1.2) :=
    (pfst.comp (computableInPolyTime_snd SimpleGraph.encodeFinGraph Computability.encodeNat)).comp
      hencNatId
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : WienerOrientationInstance × List Bool ↦ p.1.1.1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : WienerOrientationInstance × List Bool ↦ p.2) := psnd
  have hchkOrient := (hG.prodMk hw).comp computableInPolyTime_isOrientationBool
  have hWbits := ((hn.prodMk hw).comp computableInPolyTime_wienerCountBool).comp
    computableInPolyTime_encodeNat_unary
  have hchkLe := (hMbits.prodMk hWbits).comp computableInPolyTime_binLeBool
  refine inNP_iff.mpr ⟨Polynomial.X, _, hchkOrient.and hchkLe, fun I ↦ ?_⟩
  simp only [mem_wienerOrientationLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    Function.comp_apply, isOrientationBool_eq_true_iff, wienerCountBool_eq_wienerIndex,
    binLeBool_encodeNat, decide_eq_true_eq]
  constructor
  · rintro ⟨D, hDO, hle⟩
    refine ⟨bitsOfDigraph D, ?_, ?_⟩
    · rw [length_bitsOfDigraph, encodeWienerOrientation_def, length_encodeProdList,
        SimpleGraph.length_encodeFinGraph]
      exact Nat.le_add_right _ _
    · rw [digraphOfBits_bitsOfDigraph]
      exact ⟨hDO, hle⟩
  · rintro ⟨w, _, hDO, hle⟩
    exact ⟨digraphOfBits I.1.1 w, hDO, hle⟩

/-! ### 3. Section 3 Part B: Polynomial-Time Reduction and Theorem 3 (`NP`-Completeness) -/

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

private lemma hamSTAdjBool_eq_guarded_getD (I : HamSTInstance) (i j : ℕ) :
    hamSTAdjBool I i j =
      if decide (i < I.n) && decide (j < I.n) then
        (encodeHamST I).getD (2 * I.n + (i * I.n + j)) false
      else false := by
  by_cases hi : i < I.n
  · by_cases hj : j < I.n
    · rw [hamSTAdjBool_eq_getD I hi hj]
      simp [hi, hj]
    · simp [hamSTAdjBool_def, hi, hj]
  · simp [hamSTAdjBool_def, hi]

private lemma computableInPolyTime_hamSTAdjBool_at {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → HamSTInstance} {fi fj : α → ℕ}
    (hI : ComputableInPolyTime ea encodeHamST fI)
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ hamSTAdjBool (fI x) (fi x) (fj x)) := by
  have hn := hI.comp computableInPolyTime_numVertices_hamST
  have hcond := (plt hi hn).and (plt hj hn)
  have hraw := (hI.prodMk (hi.prodMk hj)).comp computableInPolyTime_adj_hamST
  exact (ComputableInPolyTime.ite hcond hraw (pconst false)).of_eq fun x ↦
    (hamSTAdjBool_eq_guarded_getD (fI x) (fi x) (fj x)).symm

private lemma computableInPolyTime_smallHamST :
    ComputableInPolyTime encodeHamST encodeBool
      (fun I ↦ smallHamSTBool I.n I.source.1 I.target.1 (hamSTAdjBool I)) := by
  have hI := computableInPolyTime_id encodeHamST
  have hn := computableInPolyTime_numVertices_hamST
  have hs := computableInPolyTime_source_hamST
  have ht := computableInPolyTime_target_hamST
  have hne := (peq hs ht).not
  have hadj_st := computableInPolyTime_hamSTAdjBool_at hI hs ht
  have hm := psub (psub (pconst 3) hs) ht
  have hadj_sm := computableInPolyTime_hamSTAdjBool_at hI hs hm
  have hadj_mt := computableInPolyTime_hamSTAdjBool_at hI hm ht
  exact (ComputableInPolyTime.ite (peq hn (pconst 1)) (pconst true)
    (ComputableInPolyTime.ite (peq hn (pconst 2)) (hne.and hadj_st)
      (ComputableInPolyTime.ite (peq hn (pconst 3)) ((hne.and hadj_sm).and hadj_mt)
        (pconst false)))).of_eq fun I ↦ by
    simp only [smallHamSTBool_def, id_eq]
    split_ifs with h1 h2 h3 <;> simp_all

private noncomputable def graphGabFinAdjBool (I : HamSTInstance) (x y : ℕ) : Bool :=
  let n := I.n
  let a := I.source.1
  let b := I.target.1
  let n31 := n * (n * n) + 1
  let b0 := n + n31
  (hamSTAdjBool I x y) ||
    ((decide (x = n) && decide (y = a)) || (decide (y = n) && decide (x = a))) ||
    ((decide (x = n) && decide (n < y) && decide (y < b0)) ||
      (decide (y = n) && decide (n < x) && decide (x < b0))) ||
    ((decide (x = b0) && decide (y = b)) || (decide (y = b0) && decide (x = b))) ||
    ((decide (x = b0) && decide (b0 < y)) || (decide (y = b0) && decide (b0 < x)))

private lemma graphGabFinAdjBool_eq_decide (I : HamSTInstance)
    (x y : Fin (2 * I.n ^ 3 + I.n + 2)) :
    (let _ := Classical.decRel (graphGabFin I.graph I.source I.target).Adj
     decide ((graphGabFin I.graph I.source I.target).Adj x y)) =
      graphGabFinAdjBool I x.1 y.1 := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, graphGabFin_adj_iff]
  have hn3 : I.n * (I.n * I.n) = I.n ^ 3 := by ring
  have hham : hamSTAdjBool I x.1 y.1 = true ↔
      ∃ (hx : x.1 < I.n) (hy : y.1 < I.n), I.graph.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    rw [hamSTAdjBool_def]
    by_cases hx : x.1 < I.n
    · by_cases hy : y.1 < I.n
      · simp [hx, hy]
      · simp [hx, hy]
    · simp [hx]
  unfold graphGabFinAdjBool
  simp only [hn3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hham, or_assoc, and_assoc]

private lemma computableInPolyTime_graphGabFin :
    ComputableInPolyTime encodeHamST SimpleGraph.encodeFinGraph
      (fun I ↦ ⟨2 * I.n ^ 3 + I.n + 2, graphGabFin I.graph I.source I.target⟩) := by
  let enc1 := encodeProdList encodeHamST unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_numVertices_hamST
  have hn30 := pmul hn0 (pmul hn0 hn0)
  have hN0 : ComputableInPolyTime encodeHamST unaryUnit
      (fun I : HamSTInstance ↦ 2 * I.n ^ 3 + I.n + 2) :=
    (padd (padd (pmul (pconst 2) hn30) hn0) (pconst 2)).of_eq fun _ ↦ by ring
  have hN1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : HamSTInstance × ℕ ↦ 2 * p.1.n ^ 3 + p.1.n + 2) := pfst.comp hN0
  have hI : ComputableInPolyTime enc2 encodeHamST (fun q : (HamSTInstance × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hx : ComputableInPolyTime enc2 unaryUnit (fun q : (HamSTInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hy : ComputableInPolyTime enc2 unaryUnit (fun q : (HamSTInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hn := hI.comp computableInPolyTime_numVertices_hamST
  have ha := hI.comp computableInPolyTime_source_hamST
  have hb := hI.comp computableInPolyTime_target_hamST
  have hn31 := padd (pmul hn (pmul hn hn)) (pconst 1)
  have hb0 := padd hn hn31
  have hadjG := computableInPolyTime_hamSTAdjBool_at hI hx hy
  have hc1 := ((peq hx hn).and (peq hy ha)).or ((peq hy hn).and (peq hx ha))
  have hc2 := (((peq hx hn).and (plt hn hy)).and (plt hy hb0)).or
    (((peq hy hn).and (plt hn hx)).and (plt hx hb0))
  have hc3 := ((peq hx hb0).and (peq hy hb)).or ((peq hy hb0).and (peq hx hb))
  have hc4 := ((peq hx hb0).and (plt hb0 hy)).or ((peq hy hb0).and (plt hb0 hx))
  have hedge : ComputableInPolyTime enc2 encodeBool
      (fun q : (HamSTInstance × ℕ) × ℕ ↦ graphGabFinAdjBool q.1.1 q.1.2 q.2) :=
    ((((hadjG.or hc1).or hc2).or hc3).or hc4).of_eq fun _ ↦ rfl
  have hbits := hN0.build_flatMap_bool (hN1.build_bool_list hedge)
  refine hbits.of_encode_eq fun I ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def]
  dsimp only
  refine flatMap_finRange_eq_range (2 * I.n ^ 3 + I.n + 2) _ _ fun x ↦ ?_
  exact map_finRange_eq_range (2 * I.n ^ 3 + I.n + 2) _ _ fun y ↦ graphGabFinAdjBool_eq_decide I x y

private lemma computableInPolyTime_wienerThresholdM_bin :
    ComputableInPolyTime encodeHamST Computability.encodeNat
      (fun I : HamSTInstance ↦ wienerThresholdM I.n) := by
  have hn := computableInPolyTime_numVertices_hamST
  have hn2 := pmul hn hn
  have hn3 := pmul hn hn2
  have hn4 := pmul hn2 hn2
  have hn6 := pmul hn3 hn3
  have hn7 := pmul hn hn6
  have hM_unary : ComputableInPolyTime encodeHamST unaryUnit
      (fun I : HamSTInstance ↦ wienerThresholdM I.n) :=
    (padd (padd (padd (padd (padd hn7 (pmul (pconst 3) hn6))
      (pmul (pconst 2) hn4)) (pmul (pconst 4) hn3)) hn) (pconst 1)).of_eq fun I ↦ by
      rw [wienerThresholdM_apply]; ring
  exact (hM_unary.comp computableInPolyTime_encodeNat_unary).of_encode_eq fun _ ↦ rfl

/-- Dankelmann's reduction `hamSTToWienerOrientation` (`main.tex` lines 657–673) is computable in
deterministic polynomial time from `encodeHamST` to `encodeWienerOrientation`. -/
theorem computableInPolyTime_hamSTToWienerOrientation :
    ComputableInPolyTime encodeHamST encodeWienerOrientation hamSTToWienerOrientation := by
  have hge4 := ple (pconst 4) computableInPolyTime_numVertices_hamST
  have hbig : ComputableInPolyTime encodeHamST encodeWienerOrientation
      (fun I : HamSTInstance ↦
        (⟨2 * I.n ^ 3 + I.n + 2, graphGabFin I.graph I.source I.target⟩, wienerThresholdM I.n)) :=
    computableInPolyTime_graphGabFin.prodMk computableInPolyTime_wienerThresholdM_bin
  have hsmall := ComputableInPolyTime.ite computableInPolyTime_smallHamST
    (pconst (eb := encodeWienerOrientation) yesWienerInstance)
    (pconst (eb := encodeWienerOrientation) noWienerInstance)
  exact (ComputableInPolyTime.ite hge4 hbig hsmall).of_eq fun I ↦ by
    rw [hamSTToWienerOrientation_def]
    by_cases h : 4 ≤ I.n <;> simp [h]

/-- Polynomial-time many-one (Karp) reduction from `Hamiltonian (a, b)-Path` (`hamSTLanguage`
under `encodeHamST`) to `Wiener-Orientation` (`wienerOrientationLanguage` under
`encodeWienerOrientation`, `main.tex` lines 657–673). -/
theorem polyTimeManyOneReducible_hamST_wienerOrientation :
    PolyTimeManyOneReducible encodeHamST encodeWienerOrientation
      hamSTLanguage wienerOrientationLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨hamSTToWienerOrientation, computableInPolyTime_hamSTToWienerOrientation,
      fun I ↦ (hamSTToWienerOrientation_mem_iff I).symm⟩

/-- `wienerOrientationLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeWienerOrientation`. -/
theorem wienerOrientationLanguage_isNPHard :
    IsNPHard encodeWienerOrientation wienerOrientationLanguage :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_dirHamST.trans
      polyTimeManyOneReducible_dirHamST_hamST).trans
      polyTimeManyOneReducible_hamST_wienerOrientation)

/-- **Theorem 3** (`main.tex` lines 653–655): `Wiener-Orientation` (`wienerOrientationLanguage`
under `encodeWienerOrientation`) is unconditionally $\mathrm{NP}$-complete. -/
theorem wienerOrientationLanguage_isNPComplete :
    IsNPComplete encodeWienerOrientation wienerOrientationLanguage :=
  isNPComplete_iff.mpr ⟨wienerOrientationLanguage_inNP, wienerOrientationLanguage_isNPHard⟩

/-- **Cook–Karp $\mathrm{P} = \mathrm{NP}$ Collapse Criterion for `Wiener-Orientation`**:
`wienerOrientationLanguage` belongs to `InP encodeWienerOrientation` if and only if
`InP encodeWienerOrientation` and `InNP encodeWienerOrientation` coincide on all decision
languages over `WienerOrientationInstance`. -/
theorem inP_wienerOrientationLanguage_iff_eq :
    InP encodeWienerOrientation wienerOrientationLanguage ↔
      {S : Set WienerOrientationInstance | InP encodeWienerOrientation S} =
        {S : Set WienerOrientationInstance | InNP encodeWienerOrientation S} :=
  wienerOrientationLanguage_isNPComplete.inP_iff_eq

/-- Concrete `n ≥ 4` yes-instance witness mapped through the $G^{a,b}$ construction (`n = 9`):
`hamSTToWienerOrientation (dirHamSTToHamST yesWitnessDirHamST) ∈ wienerOrientationLanguage`. -/
theorem hamSTToWienerOrientation_largeYesWitness_mem :
    hamSTToWienerOrientation (dirHamSTToHamST yesWitnessDirHamST) ∈ wienerOrientationLanguage :=
  (hamSTToWienerOrientation_mem_iff _).mpr dirHamSTToHamST_yesWitness_mem

/-- Concrete `n < 4` yes-instance witness (`n = 3`):
`hamSTToWienerOrientation yesWitnessHamST ∈ wienerOrientationLanguage`. -/
theorem hamSTToWienerOrientation_yesWitness_mem :
    hamSTToWienerOrientation yesWitnessHamST ∈ wienerOrientationLanguage :=
  (hamSTToWienerOrientation_mem_iff yesWitnessHamST).mpr yesWitnessHamST_mem

/-- Concrete `n ≥ 4` no-instance witness mapped through the $G^{a,b}$ construction (`n = 4`):
`hamSTToWienerOrientation noWitnessHamST ∉ wienerOrientationLanguage`. -/
theorem hamSTToWienerOrientation_noWitness_not_mem :
    hamSTToWienerOrientation noWitnessHamST ∉ wienerOrientationLanguage :=
  fun h ↦ noWitnessHamST_not_mem ((hamSTToWienerOrientation_mem_iff noWitnessHamST).mp h)

/-- Non-vacuity of `wienerOrientationLanguage` via nontrivial `G^{a,b}` reduction instances. -/
theorem exists_mem_and_not_mem_wienerOrientationLanguage :
    ∃ I₁ I₂ : WienerOrientationInstance,
      I₁ ∈ wienerOrientationLanguage ∧ I₂ ∉ wienerOrientationLanguage :=
  ⟨hamSTToWienerOrientation (dirHamSTToHamST yesWitnessDirHamST),
    hamSTToWienerOrientation noWitnessHamST,
    hamSTToWienerOrientation_largeYesWitness_mem,
    hamSTToWienerOrientation_noWitness_not_mem⟩

/-! ### 4. Section 4: Minimum Wiener Index, Observation 1, and Comparability Graphs -/

private lemma adj_of_nodup_isChain_ne {V : Type*} {D : Digraph V}
    (htr : ∀ ⦃a b c : V⦄, a ≠ c → D.Adj a b → D.Adj b c → D.Adj a c) :
    ∀ {L : List V}, L.Nodup → L.IsChain D.Adj →
      ∀ {x y : V}, x ≠ y → L.head? = some x → L.getLast? = some y → D.Adj x y
  | [], _, _, _, _, _, hx, _ => by simp at hx
  | [_], _, _, _, _, hxy, hx, hy =>
    absurd ((Option.some.inj hx).symm.trans (Option.some.inj hy)) hxy
  | [_, _], _, hch, _, _, _, hx, hy => by
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj (by simpa using hy)
    exact (List.isChain_cons_cons.mp hch).1
  | a :: b :: c :: cs, hnd, hch, _, _, hxy, hx, hy => by
    obtain rfl := Option.some.inj hx
    have hch2 := (List.isChain_cons_cons.mp hch).2
    have hac : D.Adj a c := htr (fun heq ↦ (List.nodup_cons.mp hnd).1 (by simp [heq]))
      (List.isChain_cons_cons.mp hch).1 (List.isChain_cons_cons.mp hch2).1
    have hnd' : (a :: c :: cs).Nodup := by
      rw [List.nodup_cons] at hnd ⊢
      exact ⟨fun hm ↦ hnd.1 (List.mem_cons_of_mem b hm), (List.nodup_cons.mp hnd.2).2⟩
    exact adj_of_nodup_isChain_ne htr hnd'
      (List.isChain_cons_cons.mpr ⟨hac, (List.isChain_cons_cons.mp hch2).2⟩)
      hxy rfl (by simpa using hy)

/-- **Observation 1 (Loopless Digraph Form)** (`main.tex` lines 693–700): for every finite
loopless digraph `D`, its Wiener index is
at least its arc count `D.arcCount`, with equality if and only if whenever there is a directed path
from `u` to a distinct vertex `v`, `D` contains the arc `(u, v)`. -/
theorem obs_loopless_wienerIndex_ge_and_eq_arcCount_iff {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) :
    D.arcCount ≤ D.wienerIndex ∧
      (D.wienerIndex = D.arcCount ↔ ∀ u v : V, u ≠ v → ReflTransGen D.Adj u v → D.Adj u v) := by
  refine ⟨hD.arcCount_le_wienerIndex, hD.wienerIndex_eq_arcCount_iff.trans ⟨?_, ?_⟩⟩
  · intro htr u v hne hreach
    obtain ⟨P, hP⟩ := Digraph.reflTransGen_iff_exists_isDirectedPathFromTo.mp hreach
    exact adj_of_nodup_isChain_ne htr hP.isDirectedPath.nodup hP.isDirectedPath.isChain
      hne hP.head?_eq hP.getLast?_eq
  · intro hpath a b c hac hab hbc
    exact hpath a c hac ((ReflTransGen.single hab).tail hbc)

/-- **Observation 1 (Oriented Digraph Form)** (`main.tex` lines 697–700): for every finite
oriented digraph `D`,
`D.arcCount ≤ D.wienerIndex`, with equality `D.wienerIndex = D.arcCount` if and only if
`D.IsTransitive`. -/
theorem obs_oriented_wienerIndex_ge_and_eq_arcCount_iff {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) :
    D.arcCount ≤ D.wienerIndex ∧ (D.wienerIndex = D.arcCount ↔ D.IsTransitive) :=
  ⟨hD.isLoopless.arcCount_le_wienerIndex, hD.wienerIndex_eq_arcCount_iff_isTransitive⟩

/-- Every orientation `D` of a finite simple graph `G` with `m = #G.edgeFinset` edges satisfies
`m ≤ D.wienerIndex` (`main.tex` lines 689–690, 702–703). -/
theorem card_edgeFinset_le_wienerIndex_of_isOrientationOf {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} (hD : D.IsOrientationOf G) :
    #G.edgeFinset ≤ D.wienerIndex :=
  hD.card_edgeFinset_le_wienerIndex

/-- **Observation 1 (Graph Orientation Form)** (`main.tex` lines 697–704): for an orientation
`D` of a finite simple graph `G`,
`D.wienerIndex = #G.edgeFinset` holds if and only if `D.IsTransitive`. -/
theorem obs_transitive_orientation_iff_min_wiener {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} (hD : D.IsOrientationOf G) :
    D.wienerIndex = #G.edgeFinset ↔ D.IsTransitive :=
  hD.wienerIndex_eq_card_edgeFinset_iff.trans
    (Digraph.isTransitiveOrientationOf_iff.trans ⟨And.right, fun ht ↦ ⟨hD, ht⟩⟩)

/-- Bundled orientation variant of Observation 1: for an orientation `D` of `G`,
`D.wienerIndex = #G.edgeFinset` holds if and only if `D.IsTransitiveOrientationOf G`. -/
theorem wienerIndex_eq_card_edgeFinset_iff_isTransitiveOrientationOf {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} (hD : D.IsOrientationOf G) :
    D.wienerIndex = #G.edgeFinset ↔ D.IsTransitiveOrientationOf G :=
  hD.wienerIndex_eq_card_edgeFinset_iff

/-- A finite simple graph `G` of size `m = #G.edgeFinset` admits an orientation of Wiener index `m`
if and only if `G` has a transitive orientation (`G.IsComparabilityGraph`, `main.tex`
lines 702–704). -/
theorem exists_orientation_wienerIndex_eq_card_edgeFinset_iff_isComparabilityGraph
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ D.wienerIndex = #G.edgeFinset) ↔
      G.IsComparabilityGraph :=
  SimpleGraph.exists_orientation_wienerIndex_eq_card_edgeFinset_iff G

/-- Exact characterization of `minWienerOrientationLanguage` (`main.tex` lines 702–705): a finite
simple graph `I : SimpleGraph.FinGraph` admits an orientation whose Wiener index equals
`Nat.card I.2.edgeSet` if and only if `I.2` is a comparability graph. -/
theorem mem_minWienerOrientationLanguage_iff_isComparabilityGraph (I : SimpleGraph.FinGraph) :
    I ∈ minWienerOrientationLanguage ↔ I.2.IsComparabilityGraph := by
  classical
  rw [mem_minWienerOrientationLanguage_iff, Nat.card_eq_fintype_card, I.2.card_edgeSet]
  exact SimpleGraph.exists_orientation_wienerIndex_eq_card_edgeFinset_iff I.2

/-- Set-level identity between `minWienerOrientationLanguage` and the comparability-graph language
on `SimpleGraph.FinGraph` (`main.tex` lines 702–707). -/
theorem minWienerOrientationLanguage_eq_comparability :
    minWienerOrientationLanguage = {I : SimpleGraph.FinGraph | I.2.IsComparabilityGraph} :=
  Set.ext mem_minWienerOrientationLanguage_iff_isComparabilityGraph

/-- Deterministic time-$T$ complexity equivalence (`main.tex` lines 705–707): deciding whether a
finite graph has an orientation of Wiener index `m` in `InDTIME SimpleGraph.encodeFinGraph T` is
equivalent to deciding comparability (`I.2.IsComparabilityGraph`) in the same time bound `T`. -/
theorem inDTIME_minWienerOrientationLanguage_iff (T : ℕ → ℕ) :
    InDTIME SimpleGraph.encodeFinGraph T minWienerOrientationLanguage ↔
      InDTIME SimpleGraph.encodeFinGraph T
        {I : SimpleGraph.FinGraph | I.2.IsComparabilityGraph} := by
  rw [minWienerOrientationLanguage_eq_comparability]

/-- Polynomial-time complexity equivalence (`main.tex` lines 705–707):
`minWienerOrientationLanguage` belongs to `InP SimpleGraph.encodeFinGraph` if and only if
comparability graph recognition belongs to `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_minWienerOrientationLanguage_iff :
    InP SimpleGraph.encodeFinGraph minWienerOrientationLanguage ↔
      InP SimpleGraph.encodeFinGraph {I : SimpleGraph.FinGraph | I.2.IsComparabilityGraph} := by
  rw [minWienerOrientationLanguage_eq_comparability]

private def isTransitiveBool (n : ℕ) (w : List Bool) : Bool :=
  (List.range n).all fun a ↦
    (List.range n).all fun b ↦
      (List.range n).all fun c ↦
        !(w.getD (a * n + b) false && w.getD (b * n + c) false) || w.getD (a * n + c) false

private lemma isTransitiveBool_eq_true_iff (n : ℕ) (w : List Bool) :
    isTransitiveBool n w = true ↔ (digraphOfBits n w).IsTransitive := by
  simp only [isTransitiveBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Digraph.isTransitive_iff]
  constructor
  · intro h a b c hab hbc
    rcases h a.1 a.2 b.1 b.2 c.1 c.2 with (hna | hnb) | hac
    · exact Bool.noConfusion (hna.symm.trans hab)
    · exact Bool.noConfusion (hnb.symm.trans hbc)
    · exact hac
  · intro h a ha b hb c hc
    by_cases hab : w.getD (a * n + b) false = true
    · by_cases hbc : w.getD (b * n + c) false = true
      · right; exact h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) hab hbc
      · left; right; exact Bool.eq_false_iff.mpr hbc
    · left; left; exact Bool.eq_false_iff.mpr hab

private lemma computableInPolyTime_isTransitiveBool :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      encodeBool (fun nw ↦ isTransitiveBool nw.1 nw.2) := by
  let enc0 := encodeProdList unaryUnit (id : List Bool → List Bool)
  let encA := encodeProdList enc0 unaryUnit
  let encAB := encodeProdList encA unaryUnit
  let encABC := encodeProdList encAB unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun nw : ℕ × List Bool ↦ nw.1) := pfst
  have hnA : ComputableInPolyTime encA unaryUnit (fun p : (ℕ × List Bool) × ℕ ↦ p.1.1) :=
    pfst.comp hn0
  have hnAB : ComputableInPolyTime encAB unaryUnit
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.1) := pfst.comp hnA
  have hnC : ComputableInPolyTime encABC unaryUnit
      (fun r : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) := pfst.comp hnAB
  have hwC : ComputableInPolyTime encABC (id : List Bool → List Bool)
      (fun r : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have haC : ComputableInPolyTime encABC unaryUnit
      (fun r : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.2) := (pfst.comp pfst).comp psnd
  have hbC : ComputableInPolyTime encABC unaryUnit
      (fun r : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hcC : ComputableInPolyTime encABC unaryUnit
      (fun r : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ ↦ r.2) := psnd
  have hab := pgetD hwC (padd (pmul haC hnC) hbC)
  have hbc := pgetD hwC (padd (pmul hbC hnC) hcC)
  have hac := pgetD hwC (padd (pmul haC hnC) hcC)
  exact hn0.forall_lt (hnA.forall_lt (hnAB.forall_lt ((hab.and hbc).not.or hac)))

/-- Unconditional $\mathrm{NP}$ membership of `minWienerOrientationLanguage` under
`SimpleGraph.encodeFinGraph`. -/
theorem minWienerOrientationLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph minWienerOrientationLanguage := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hchk := computableInPolyTime_isOrientationBool.and
    ((hn.prodMk psnd).comp computableInPolyTime_isTransitiveBool)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hchk, fun I ↦ ?_⟩
  rw [mem_minWienerOrientationLanguage_iff_isComparabilityGraph,
    SimpleGraph.isComparabilityGraph_iff]
  simp only [Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true,
    Function.comp_apply, isOrientationBool_eq_true_iff, isTransitiveBool_eq_true_iff,
    Digraph.isTransitiveOrientationOf_iff]
  constructor
  · rintro ⟨D, hDO, htr⟩
    refine ⟨bitsOfDigraph D, (length_bitsOfDigraph D).le, ?_⟩
    rw [digraphOfBits_bitsOfDigraph]
    exact ⟨hDO, htr⟩
  · rintro ⟨w, _, hDO, htr⟩
    exact ⟨digraphOfBits I.1 w, hDO, htr⟩

/-- Positive Section 4 witness on $P_4$: `⟨4, pathGraph 4⟩` admits an orientation whose Wiener
index equals its edge count (`3`). -/
theorem pathFourFinGraph_mem_minWienerOrientationLanguage :
    (⟨4, SimpleGraph.pathGraph 4⟩ : SimpleGraph.FinGraph) ∈ minWienerOrientationLanguage :=
  (mem_minWienerOrientationLanguage_iff_isComparabilityGraph _).mpr
    SimpleGraph.isComparabilityGraph_pathGraph_four

/-- Positive Section 4 witness on $K_3$: `⟨3, ⊤⟩` admits an orientation whose Wiener index equals
its edge count (`3`). -/
theorem topThreeFinGraph_mem_minWienerOrientationLanguage :
    (⟨3, ⊤⟩ : SimpleGraph.FinGraph) ∈ minWienerOrientationLanguage :=
  (mem_minWienerOrientationLanguage_iff_isComparabilityGraph _).mpr
    SimpleGraph.isComparabilityGraph_top_fin_three

/-- Negative Section 4 witness on $C_5$: `⟨5, cycleGraph 5⟩` has no orientation whose Wiener index
equals its edge count (`5`). -/
theorem cycleFiveFinGraph_not_mem_minWienerOrientationLanguage :
    (⟨5, SimpleGraph.cycleGraph 5⟩ : SimpleGraph.FinGraph) ∉ minWienerOrientationLanguage :=
  fun h ↦ SimpleGraph.not_isComparabilityGraph_cycleGraph_five
    ((mem_minWienerOrientationLanguage_iff_isComparabilityGraph _).mp h)

/-- Non-vacuity of `minWienerOrientationLanguage` on nontrivial multi-edge graphs ($P_4$ and $C_5$).
-/
theorem exists_mem_and_not_mem_minWienerOrientationLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ minWienerOrientationLanguage ∧ I₂ ∉ minWienerOrientationLanguage :=
  ⟨⟨4, SimpleGraph.pathGraph 4⟩, ⟨5, SimpleGraph.cycleGraph 5⟩,
    pathFourFinGraph_mem_minWienerOrientationLanguage,
    cycleFiveFinGraph_not_mem_minWienerOrientationLanguage⟩

end Papers.arxiv_2209_08946
