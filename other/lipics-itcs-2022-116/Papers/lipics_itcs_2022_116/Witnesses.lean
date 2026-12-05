module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronen Shaltiel and Emanuele Viola, "On
   Hardness Assumptions Needed for "Extreme High-End" PRGs and Fast Derandomization",
   lipics-itcs-2022-116, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.116. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_116.Definitions
public import Papers.lipics_itcs_2022_116.FixingCost
public import Papers.lipics_itcs_2022_116.HardnessAmplification

import CslibFrontier.Computability.Circuit.Complexity
import Mathlib.Tactic

/-!
# Joint Non-Vacuity Witnesses

This module constructs concrete, intended-domain witnesses jointly satisfying all hypotheses of
every main proposition and theorem in `Papers.lipics_itcs_2022_116`:

* `witness_proposition2`: A stretching pairwise-independent parity PRG (`r = 2`, `m = 3`,
  `ε = 1/10 < 1/6`) invoking `proposition2_derandomization_correct` and
  `proposition2_derandomization_time`.
* `witness_proposition8`: A 1-query oracle circuit for unary negation (`ℓ = 1`, `q = 1`, `a = 0`,
  `m = 1`, `s = 0`) invoking `proposition8_oracle_circuit_hardness_loss`.
* `witness_theorem11_prg`, `witness_theorem11_peg`, `witness_theorem14`: A concrete 1-bit-stretch
  black-box PRG/PEG construction `Con f x = (x, f x)` (`ℓ = r = 25`, `m = k = 26`, `a = 2`,
  `q = 1`, `ρ = 55/100`, `ε = 1/10`, `j = 1`) invoking `theorem11_prg`, `theorem11_peg`, and
  `theorem14_peg_seed_lower_bound`.
* `witness_theorem12_fixCost`, `witness_theorem12_no_prg_reduction`: Concrete parameters
  (`ℓ = r = 25`, `m = 65`, `a = 0`, `j = 1`, `h = 34`, `ρ = 55/100`, `ε = 1/10`) invoking
  `theorem12_random_con_fixCost` and `theorem12_random_con_no_prg_reduction`.
* `witness_theorem15`: A concrete Hadamard-code black-box hardness amplification proof
  (`ℓ = 6`, `ℓ' = 64`, `ε = 1/10`, `a = 5`, `q = 2^64`) whose list-decoding bound follows from
  Parseval's identity, invoking `theorem15_hardness_amplification_query_lower_bound`.
-/

public section

namespace Papers.lipics_itcs_2022_116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Witness for Proposition 2 -/

/-- A stretching parity PRG `G : {0,1}^2 → {0,1}^3` mapping `(y₀, y₁) ↦ (y₀, y₁, y₀ ⊕ y₁)`. -/
@[expose] def parityPRG23 (y : BitString 2) : BitString 3 :=
  ![y 0, y 1, xor (y 0) (y 1)]

/-- A 3-bit test `D(z₀, z₁, z₂) = z₀ ∨ z₁` with acceptance probability `3/4 ≥ 2/3`. -/
@[expose] def orFirstTwoTest (z : BitString 3) : Bool :=
  z 0 || z 1

/-- Joint non-vacuity witness invoking `proposition2_derandomization_correct` and
`proposition2_derandomization_time` on `parityPRG23` and `orFirstTwoTest`. -/
theorem witness_proposition2 :
    prgMajorityDecider parityPRG23 orFirstTwoTest = true ∧
      12 + 2 ^ 2 * 3 ≤ 2 ^ 2 * (3 + 3) := by
  have hunif : uniformAcceptProb orFirstTwoTest = 3 / 4 := by
    rw [uniformAcceptProb_eq]
    have hcard : (Finset.univ.filter (fun z : BitString 3 =>
        orFirstTwoTest z = true)).card = 6 := by decide
    rw [hcard]
    norm_num
  have hprg : prgAcceptProb parityPRG23 orFirstTwoTest = 3 / 4 := by
    rw [prgAcceptProb_eq]
    have hcard : (Finset.univ.filter (fun y : BitString 2 =>
        orFirstTwoTest (parityPRG23 y) = true)).card = 3 := by decide
    rw [hcard]
    norm_num
  have hIsPRG : IsEpsPRGFor parityPRG23 orFirstTwoTest (1 / 10) := by
    rw [isEpsPRGFor_iff]
    rw [hprg, hunif]
    norm_num
  have hcorr := proposition2_derandomization_correct hIsPRG (by norm_num : (1 : ℝ) / 10 < 1 / 6)
  have htime := proposition2_derandomization_time (r := 2) (m := 3) (timeAllG := 12) (timeG := 3)
    (by norm_num)
  exact ⟨hcorr.1 (by rw [hunif]; norm_num), htime⟩

/-! ### Witness for Proposition 8 -/

/-- Unary negation as a 1-bit Boolean function. -/
@[expose] def notFn1 : BooleanFunction 1 :=
  fun x => !x 0

/-- Singleton language `{ [false] }` whose length-1 slice is `notFn1`. -/
@[expose] def falseSingletonLang : Language Bool :=
  { [false] }

/-- A 1-gate oracle circuit querying `A` on its single input bit. -/
@[expose] def oneQueryCircuit : Circuit oracleSignature 1 1 :=
  Circuit.oneGate (σ := oracleSignature) (.query 1) id

/-- A size-1 De Morgan circuit family computing every slice of `falseSingletonLang`. -/
@[expose] def falseSingletonSliceCircuit : ∀ k, Circuit signature k 1
  | 1 => Circuit.oneGate (σ := signature) .not id
  | _ => Circuit.oneGate (σ := signature) (.const false) Fin.elim0

private theorem notFn1_complexity_pos :
    0 < complexity interpretation (single notFn1) := by
  have h1 : 1 ≤ complexity interpretation (single notFn1) :=
    one_le_complexity_single (I := interpretation) (f := notFn1) fun i h => by
      have h0 := congrFun h (fun _ => false)
      simp [notFn1] at h0
  omega

/-- Joint non-vacuity witness invoking `proposition8_oracle_circuit_hardness_loss` on
`oneQueryCircuit`, `falseSingletonLang`, `falseSingletonSliceCircuit`, and `notFn1`. -/
theorem witness_proposition8 : (0 : ℕ) < 1 * 1 + 0 := by
  have hslice : ∀ k (x : BitString k),
      falseSingletonLang.slice k x =
        if h : k = 1 then !(x ⟨0, by omega⟩) else false := by
    intro k x
    by_cases hk : k = 1
    · subst hk
      rw [dite_eq_left rfl]
      have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [h0]
      cases hx : x 0
      · simp only [Bool.not_false]
        exact Language.slice_eq_true_iff.mpr (by
          simp only [falseSingletonLang, List.ofFn_succ, List.ofFn_zero, hx]
          exact rfl)
      · simp only [Bool.not_true]
        refine Bool.eq_false_iff.mpr fun h => ?_
        have hmem : List.ofFn x ∈ falseSingletonLang := Language.slice_eq_true_iff.mp h
        simp only [falseSingletonLang, List.ofFn_succ, List.ofFn_zero, hx] at hmem
        exact Bool.noConfusion (List.cons.inj hmem).1
    · simp only [hk, ↓reduceDIte]
      refine Bool.eq_false_iff.mpr fun h => ?_
      have hmem : List.ofFn x ∈ falseSingletonLang := Language.slice_eq_true_iff.mp h
      have hEq : List.ofFn x = [false] := hmem
      have hlen := congrArg List.length hEq
      simp [hk] at hlen
  have hcomp : oneQueryCircuit.Computes (oracleInterpretation falseSingletonLang)
      (single notFn1) := by
    intro x
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [oneQueryCircuit, Circuit.eval_oneGate, oracleInterpretation_query, id_eq,
      single, notFn1]
    rw [hslice 1 x]
    rfl
  have hq : oneQueryCircuit.program.cost OracleOp.queryWeight ≤ 1 := by
    decide
  have ha : oneQueryCircuit.program.cost baseGateWeight ≤ 0 := by
    decide
  have hD_comp : ∀ k, (falseSingletonSliceCircuit k).Computes interpretation
      (single (falseSingletonLang.slice k)) := by
    intro k x
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [single, hslice k x]
    match k with
    | 1 =>
      simp [falseSingletonSliceCircuit, Circuit.eval_oneGate, interpretation]
    | 0 =>
      simp [falseSingletonSliceCircuit, Circuit.eval_oneGate, interpretation]
    | k' + 2 =>
      simp [falseSingletonSliceCircuit, Circuit.eval_oneGate, interpretation]
  have hD_size : ∀ k, (falseSingletonSliceCircuit k).size ≤ 1 := by
    intro k
    match k with
    | 1 => rfl
    | 0 => rfl
    | k' + 2 => rfl
  exact proposition8_oracle_circuit_hardness_loss oneQueryCircuit hcomp hq ha
    falseSingletonSliceCircuit hD_comp hD_size notFn1_complexity_pos

/-! ### Witnesses for Theorems 11 (PRG & PEG) and 14 -/

/-- Append one bit to the end of an `ℓ`-bit string. -/
@[expose] def appendBit {ℓ : ℕ} (x : BitString ℓ) (b : Bool) : BitString (ℓ + 1) :=
  fun i => if h : i.val < ℓ then x ⟨i.val, h⟩ else b

/-- 1-bit-stretch PRG/PEG construction `Con f x = (x, f x)`. -/
@[expose] def appendFnCon (ℓ : ℕ) (f : BooleanFunction ℓ) (x : BitString ℓ) :
    BitString (ℓ + 1) :=
  appendBit x (f x)

/-- 1-query, 2-bit-advice reduction querying `D(x, α₀)` and XORing with `α₁`. -/
@[expose] def appendFnRed (ℓ : ℕ) (x : BitString ℓ) (α : BitString 2) :
    DecisionTree (BitString (ℓ + 1)) Bool :=
  .node (appendBit x (α 0)) (.leaf (α 1)) (.leaf (!(α 1)))

private theorem eval_appendFnRed (ℓ : ℕ) (x : BitString ℓ) (α : BitString 2)
    (D : BooleanFunction (ℓ + 1)) :
    (appendFnRed ℓ x α).eval D = xor (D (appendBit x (α 0))) (α 1) := by
  simp only [appendFnRed, DecisionTree.eval_node]
  cases D (appendBit x (α 0)) <;> cases α 1 <;> rfl

private theorem depth_appendFnRed (ℓ : ℕ) (x : BitString ℓ) (α : BitString 2) :
    (appendFnRed ℓ x α).depth ≤ 1 := by
  simp [appendFnRed]

private def appendBitEquiv (ℓ : ℕ) :
    (BitString ℓ × Bool) ≃ BitString (ℓ + 1) where
  toFun p := appendBit p.1 p.2
  invFun z := (fun i => z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, z ⟨ℓ, Nat.lt_succ_self ℓ⟩)
  left_inv p := by
    ext i
    · simp [appendBit, i.isLt]
    · simp [appendBit]
  right_inv z := by
    funext i
    simp only [appendBit]
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      have hi : i.val < ℓ + 1 := i.isLt
      omega

private theorem appendFnCon_bias_identity (ℓ : ℕ) (f : BooleanFunction ℓ)
    (D : BooleanFunction (ℓ + 1)) :
    agreementProb (fun x => D (appendBit x true)) f +
      agreementProb (fun x => !D (appendBit x false)) f - 1 =
      2 * (prgAcceptProb (appendFnCon ℓ f) D - uniformAcceptProb D) := by
  let ind (b : Bool) : ℝ := if b = true then 1 else 0
  have hagree : ∀ g : BooleanFunction ℓ,
      agreementProb g f = (∑ x : BitString ℓ, ind (g x == f x)) / (2 : ℝ) ^ ℓ := by
    intro g
    rw [agreementProb_eq]
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    cases g x <;> cases f x <;> simp [ind]
  have hprg : prgAcceptProb (appendFnCon ℓ f) D =
      (∑ x : BitString ℓ, ind (D (appendBit x (f x)))) / (2 : ℝ) ^ ℓ := by
    rw [prgAcceptProb_eq]; unfold appendFnCon
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    cases D (appendBit x (f x)) <;> simp [ind]
  have hunif : uniformAcceptProb D =
      ((∑ x : BitString ℓ, ind (D (appendBit x false))) +
        (∑ x : BitString ℓ, ind (D (appendBit x true)))) / (2 * (2 : ℝ) ^ ℓ) := by
    rw [uniformAcceptProb_eq]
    have hpow : (2 : ℝ) ^ (ℓ + 1) = 2 * (2 : ℝ) ^ ℓ := by ring
    rw [hpow]
    congr 1
    rw [Finset.card_filter]
    push_cast
    have hsum1 : (∑ z : BitString (ℓ + 1), if D z = true then (1 : ℝ) else 0) =
        ∑ p : BitString ℓ × Bool, ind (D (appendBit p.1 p.2)) := by
      refine (Fintype.sum_equiv (appendBitEquiv ℓ) _ _ fun p => ?_).symm
      rfl
    rw [hsum1, Fintype.sum_prod_type]
    have hbool : ∀ x : BitString ℓ,
        (∑ b : Bool, ind (D (appendBit x b))) =
          ind (D (appendBit x false)) + ind (D (appendBit x true)) := by
      intro x
      simp [add_comm]
    simp_rw [hbool, Finset.sum_add_distrib]
  have hpt : ∀ x : BitString ℓ,
      ind (D (appendBit x true) == f x) + ind ((!D (appendBit x false)) == f x) - 1 =
        2 * ind (D (appendBit x (f x))) -
          (ind (D (appendBit x false)) + ind (D (appendBit x true))) := by
    intro x
    cases hf : f x <;> cases h0 : D (appendBit x false) <;> cases h1 : D (appendBit x true) <;>
      simp [ind] <;> norm_num
  have hsum_pt :
      (∑ x : BitString ℓ, ind (D (appendBit x true) == f x)) +
        (∑ x : BitString ℓ, ind ((!D (appendBit x false)) == f x)) - (2 : ℝ) ^ ℓ =
        2 * (∑ x : BitString ℓ, ind (D (appendBit x (f x)))) -
          ((∑ x : BitString ℓ, ind (D (appendBit x false))) +
            (∑ x : BitString ℓ, ind (D (appendBit x true)))) := by
    have hcard : (∑ _x : BitString ℓ, (1 : ℝ)) = (2 : ℝ) ^ ℓ := by
      rw [Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul, mul_one]; norm_cast
    calc (∑ x : BitString ℓ, ind (D (appendBit x true) == f x)) +
          (∑ x : BitString ℓ, ind ((!D (appendBit x false)) == f x)) - (2 : ℝ) ^ ℓ
        = ∑ x : BitString ℓ,
            (ind (D (appendBit x true) == f x) + ind ((!D (appendBit x false)) == f x) - 1) := by
          rw [← hcard, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ x : BitString ℓ,
            (2 * ind (D (appendBit x (f x))) -
              (ind (D (appendBit x false)) + ind (D (appendBit x true)))) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = 2 * (∑ x : BitString ℓ, ind (D (appendBit x (f x)))) -
            ((∑ x : BitString ℓ, ind (D (appendBit x false))) +
              (∑ x : BitString ℓ, ind (D (appendBit x true)))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hagree, hagree, hprg, hunif]
  have hpos : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  field_simp [hpos]
  linarith

private theorem agreementProb_not_left {ℓ : ℕ} (g f : BooleanFunction ℓ) :
    agreementProb (fun x => !g x) f = 1 - agreementProb g f := by
  rw [agreementProb_eq, agreementProb_eq]
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : BitString ℓ => (!g x) = f x))
      (Finset.univ.filter (fun x : BitString ℓ => g x = f x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    cases g x <;> cases f x <;> simp_all
  have hun : Finset.univ.filter (fun x : BitString ℓ => (!g x) = f x) ∪
      Finset.univ.filter (fun x : BitString ℓ => g x = f x) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases g x <;> cases f x <;> simp
  have hcard_sum : (Finset.univ.filter (fun x : BitString ℓ => (!g x) = f x)).card +
      (Finset.univ.filter (fun x : BitString ℓ => g x = f x)).card = 2 ^ ℓ := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
    rw [Finset.card_univ, card_bitString]
  have hpos : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hreal : ((Finset.univ.filter (fun x : BitString ℓ => (!g x) = f x)).card : ℝ) +
      ((Finset.univ.filter (fun x : BitString ℓ => g x = f x)).card : ℝ) = (2 : ℝ) ^ ℓ := by
    exact_mod_cast hcard_sum
  field_simp [hpos]
  linarith

private theorem appendFnCon_blackBoxPRG (ℓ : ℕ) {ρ ε : ℝ} (hρε : ρ ≤ 1 / 2 + ε) :
    BlackBoxHardFnToPRGProof (appendFnCon ℓ) (appendFnRed ℓ) ρ ε := by
  intro f D hbreak
  have hgt : ε < |prgAcceptProb (appendFnCon ℓ f) D - uniformAcceptProb D| := by
    exact (epsPRGBreaks_iff _ _ _).mp hbreak
  have hid := appendFnCon_bias_identity ℓ f D
  rcases lt_abs.mp hgt with hpos | hneg
  · have hsum : 1 + 2 * ε <
        agreementProb (fun x => D (appendBit x true)) f +
          agreementProb (fun x => !D (appendBit x false)) f := by linarith
    by_cases h1 : 1 / 2 + ε ≤ agreementProb (fun x => D (appendBit x true)) f
    · refine ⟨![true, false], ?_⟩
      rw [rhoHardFnBreaks_iff]
      have heq : (fun x => (appendFnRed ℓ x ![true, false]).eval D) =
          (fun x => D (appendBit x true)) := by
        funext x; rw [eval_appendFnRed]; simp
      rw [heq]; linarith
    · refine ⟨![false, true], ?_⟩
      rw [rhoHardFnBreaks_iff]
      have heq : (fun x => (appendFnRed ℓ x ![false, true]).eval D) =
          (fun x => !D (appendBit x false)) := by
        funext x; rw [eval_appendFnRed]; simp
      rw [heq]; linarith
  · have hnot1 := agreementProb_not_left (fun x => D (appendBit x true)) f
    have hnot0 := agreementProb_not_left (fun x => !D (appendBit x false)) f
    have hdbl : (fun x => !(!D (appendBit x false))) = (fun x => D (appendBit x false)) := by
      funext x; simp
    rw [hdbl] at hnot0
    have hsum : 1 + 2 * ε <
        agreementProb (fun x => !D (appendBit x true)) f +
          agreementProb (fun x => D (appendBit x false)) f := by linarith
    by_cases h1 : 1 / 2 + ε ≤ agreementProb (fun x => !D (appendBit x true)) f
    · refine ⟨![true, true], ?_⟩
      rw [rhoHardFnBreaks_iff]
      have heq : (fun x => (appendFnRed ℓ x ![true, true]).eval D) =
          (fun x => !D (appendBit x true)) := by
        funext x; rw [eval_appendFnRed]; simp
      rw [heq]; linarith
    · refine ⟨![false, false], ?_⟩
      rw [rhoHardFnBreaks_iff]
      have heq : (fun x => (appendFnRed ℓ x ![false, false]).eval D) =
          (fun x => D (appendBit x false)) := by
        funext x; rw [eval_appendFnRed]; simp
      rw [heq]; linarith

private theorem appendFnCon_blackBoxPEG (ℓ : ℕ) {ρ ε : ℝ} (hρε : ρ ≤ 1 / 2 + ε) :
    BlackBoxHardFnToPEGProof (appendFnCon ℓ) (appendFnRed ℓ) ρ (ℓ + 1) ε := by
  intro f D hpeg
  apply appendFnCon_blackBoxPRG ℓ hρε f D
  intro hprg
  apply hpeg
  intro _
  exact (le_abs_self _).trans hprg

private theorem witness25_ha : ((2 : ℕ) : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ 25 := by
  rw [theorem11Nu_eq]; norm_num

private theorem witness25_hj : ((1 : ℕ) : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ 25 / ((25 : ℕ) : ℝ) := by
  rw [theorem11Nu_eq]; norm_num

private theorem witness25_hq : MakesAtMostQueries (appendFnRed 25) 1 :=
  fun x α => depth_appendFnRed 25 x α

/-- Joint non-vacuity witness invoking `theorem11_prg` on `appendFnCon 25` and
`appendFnRed 25`. -/
theorem witness_theorem11_prg :
    fixCost (appendFnCon 25) 1 ≤
      (((2 : ℝ) + (1 : ℝ) * (Real.logb 2 (1 : ℝ) + 9) : ℝ) : EReal) ∧
      ((2 : ℝ) + (1 : ℝ) * (Real.logb 2 (1 : ℝ) + 9)) ≤
        (2 : ℝ) + (1 : ℝ) * ((25 : ℝ) + 9) := by
  have h := theorem11_prg (ℓ := 25) (r := 25) (m := 26) (a := 2) (q := 1) (j := 1)
    (ρ := 55 / 100) (ε := 1 / 10) (appendFnCon 25) (appendFnRed 25)
    (appendFnCon_blackBoxPRG 25 (by norm_num : (55 : ℝ) / 100 ≤ 1 / 2 + 1 / 10))
    witness25_hq witness25_ha (by norm_num) (by norm_num) (by norm_num) witness25_hj
  simpa using h

/-- Joint non-vacuity witness invoking `theorem11_peg` on `appendFnCon 25` and
`appendFnRed 25`. -/
theorem witness_theorem11_peg :
    CanFixWithCost (appendFnCon 25) 1 ((2 : ℝ) + (1 : ℝ) * (Real.logb 2 (1 : ℝ) + 9)) ∧
      fixCost (appendFnCon 25) 1 ≤
        (((2 : ℝ) + (1 : ℝ) * (Real.logb 2 (1 : ℝ) + 9) : ℝ) : EReal) := by
  have h := theorem11_peg (ℓ := 25) (r := 25) (m := 26) (k := 26) (a := 2) (q := 1) (j := 1)
    (ρ := 55 / 100) (ε := 1 / 10) (appendFnCon 25) (appendFnRed 25)
    (appendFnCon_blackBoxPEG 25 (by norm_num : (55 : ℝ) / 100 ≤ 1 / 2 + 1 / 10))
    witness25_hq (by omega) witness25_ha (by norm_num) (by norm_num) (by norm_num) witness25_hj
  simpa using h

/-- Joint non-vacuity witness invoking `theorem14_peg_seed_lower_bound` on `appendFnCon 25` and
`appendFnRed 25`. -/
theorem witness_theorem14 :
    (25 : ℝ) - Real.logb 2 (25 : ℝ) - 21 ≤ (25 : ℝ) := by
  have h := theorem14_peg_seed_lower_bound (ℓ := 25) (r := 25) (m := 26) (k := 26)
    (a := 2) (q := 1) (ρ := 55 / 100) (ε := 1 / 10) (appendFnCon 25) (appendFnRed 25)
    (appendFnCon_blackBoxPEG 25 (by norm_num : (55 : ℝ) / 100 ≤ 1 / 2 + 1 / 10))
    witness25_hq (by omega) witness25_ha (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-! ### Witnesses for Theorem 12 -/

/-- Joint non-vacuity witness invoking `theorem12_random_con_fixCost` on parameters
`ℓ = r = 25`, `m = 65`, `j = 1`, `h = 34`. -/
theorem witness_theorem12_fixCost :
    uniformFrac (fun Con : BooleanFunction 25 → (BitString 25 → BitString 65) =>
        CanFixWithCost Con 1 34) ≤
      (2 : ℝ) ^ ((65 * 1 : ℤ) - (Nat.floor ((2 : ℝ) ^ ((2 : ℝ) ^ 25 - 34)) : ℤ)) := by
  exact theorem12_random_con_fixCost (ℓ := 25) (r := 25) (m := 65) (j := 1) (h := 34)
    (by omega) (by norm_num) (by norm_num) (by norm_num)

/-- Joint non-vacuity witness invoking `theorem12_random_con_no_prg_reduction` on parameters
`ℓ = r = 25`, `m = 65`, `a = 0`, `j = 1`, `ρ = 55/100`, `ε = 1/10`. -/
theorem witness_theorem12_no_prg_reduction :
    uniformFrac (fun Con : BooleanFunction 25 → (BitString 25 → BitString 65) =>
        ∃ (q : ℕ) (Red : BitString 25 → BitString 0 → DecisionTree (BitString 65) Bool),
          q ≤ 2 ^ 25 ∧ MakesAtMostQueries Red q ∧
            BlackBoxHardFnToPRGProof Con Red (55 / 100) (1 / 10)) ≤
      (2 : ℝ) ^ (((65 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) -
        (Nat.floor ((2 : ℝ) ^ ((2 : ℝ) ^ 25 -
          (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (((25 : ℕ) : ℝ) + 9)))) : ℤ)) := by
  exact theorem12_random_con_no_prg_reduction
    (ℓ := 25) (r := 25) (m := 65) (a := 0) (j := 1) (ρ := 55 / 100) (ε := 1 / 10)
    (by omega) (by rw [theorem11Nu_eq]; norm_num) (by norm_num) (by norm_num)
    witness25_hj (by norm_num) (by norm_num)

/-! ### Witness for Theorem 15 (Hadamard Code + Parseval List Decoding) -/

/-- Hadamard encoding parametric in `e : BitString ℓ ≃ Fin ℓ'`. -/
@[expose] def hadamardConGen {ℓ ℓ' : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (f : BooleanFunction ℓ) (y : BitString ℓ') : Bool :=
  decide (Odd (Finset.univ.filter
    (fun x : BitString ℓ => f x = true ∧ y (e x) = true)).card)

/-- Sign character `χ_f(y) = (-1)^{⟨f, y⟩}` associated with `hadamardConGen e`. -/
private def hadamardChiGen {ℓ ℓ' : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (f : BooleanFunction ℓ) (y : BitString ℓ') : ℝ :=
  if hadamardConGen e f y = true then -1 else 1

private theorem hadamardChiGen_eq_prod {ℓ ℓ' : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (f : BooleanFunction ℓ) (y : BitString ℓ') :
    hadamardChiGen e f y =
      ∏ x : BitString ℓ,
        if f x = true ∧ y (e x) = true then (-1 : ℝ) else 1 := by
  unfold hadamardChiGen hadamardConGen
  have hprod : (∏ x : BitString ℓ,
      if f x = true ∧ y (e x) = true then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (Finset.univ.filter
        (fun x : BitString ℓ => f x = true ∧ y (e x) = true)).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod]
  by_cases hodd : Odd (Finset.univ.filter
      (fun x : BitString ℓ => f x = true ∧ y (e x) = true)).card
  · simp [hodd, Odd.neg_one_pow hodd]
  · have heven : Even (Finset.univ.filter
        (fun x : BitString ℓ => f x = true ∧ y (e x) = true)).card :=
      Nat.not_odd_iff_even.mp hodd
    simp [hodd, Even.neg_one_pow heven]

private theorem sum_hadamardChiGen_mul {ℓ ℓ' : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (f₁ f₂ : BooleanFunction ℓ) :
    (∑ y : BitString ℓ', hadamardChiGen e f₁ y * hadamardChiGen e f₂ y) =
      if f₁ = f₂ then (2 : ℝ) ^ ℓ' else 0 := by
  by_cases hEq : f₁ = f₂
  · subst hEq
    simp only [↓reduceIte]
    have hsq : ∀ y : BitString ℓ', hadamardChiGen e f₁ y * hadamardChiGen e f₁ y = 1 := by
      intro y; unfold hadamardChiGen; split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul, mul_one]
    norm_cast
  · simp only [hEq, ↓reduceIte]
    have hprod_mul : ∀ y : BitString ℓ',
        hadamardChiGen e f₁ y * hadamardChiGen e f₂ y =
          ∏ x : BitString ℓ,
            if f₁ x ≠ f₂ x ∧ y (e x) = true then (-1 : ℝ) else 1 := by
      intro y
      rw [hadamardChiGen_eq_prod, hadamardChiGen_eq_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      cases f₁ x <;> cases f₂ x <;> cases y (e x) <;> norm_num
    simp_rw [hprod_mul]
    let eFun : (BitString ℓ → Bool) ≃ BitString ℓ' :=
      Equiv.arrowCongr e (Equiv.refl Bool)
    have hrew : (∑ y : BitString ℓ',
        ∏ x : BitString ℓ,
          if f₁ x ≠ f₂ x ∧ y (e x) = true then (-1 : ℝ) else 1) =
        ∑ z : BitString ℓ → Bool,
          ∏ x : BitString ℓ, if f₁ x ≠ f₂ x ∧ z x = true then (-1 : ℝ) else 1 := by
      refine (Fintype.sum_equiv eFun _ _ fun z => ?_).symm
      refine Finset.prod_congr rfl fun x _ => ?_
      simp [eFun]
    rw [hrew, ← Fintype.prod_sum (fun x (b : Bool) =>
      if f₁ x ≠ f₂ x ∧ b = true then (-1 : ℝ) else 1)]
    have hex : ∃ x : BitString ℓ, f₁ x ≠ f₂ x := by
      by_contra hall
      push Not at hall
      exact hEq (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    simp [hx₀]

private theorem sum_sign_hadamardChiGen {ℓ ℓ' : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (D : BooleanFunction ℓ') (f : BooleanFunction ℓ) :
    (∑ y : BitString ℓ', (if D y = true then (-1 : ℝ) else 1) * hadamardChiGen e f y) =
      (2 : ℝ) ^ ℓ' * (2 * agreementProb D (hadamardConGen e f) - 1) := by
  have hpt : ∀ y : BitString ℓ',
      (if D y = true then (-1 : ℝ) else 1) * hadamardChiGen e f y =
        2 * (if D y = hadamardConGen e f y then (1 : ℝ) else 0) - 1 := by
    intro y
    unfold hadamardChiGen
    cases D y <;> cases hadamardConGen e f y <;> norm_num
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcard : (∑ y : BitString ℓ', if D y = hadamardConGen e f y then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun y : BitString ℓ' => D y = hadamardConGen e f y)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have hcard1 : (∑ _y : BitString ℓ', (1 : ℝ)) = (2 : ℝ) ^ ℓ' := by
    rw [Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul, mul_one]; norm_cast
  rw [hcard, hcard1, agreementProb_eq]
  have hpos : (2 : ℝ) ^ ℓ' ≠ 0 := by positivity
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm ((2 : ℝ) ^ ℓ') 2, mul_assoc,
    mul_div_cancel₀ _ hpos]

private theorem hadamard_list_card_le_gen {ℓ ℓ' : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (D : BooleanFunction ℓ') (S : Finset (BooleanFunction ℓ))
    (hS : ∀ f ∈ S, RhoHardFnBreaks D (hadamardConGen e f) (1 / 2 + 1 / 10)) :
    S.card ≤ 25 := by
  let g (y : BitString ℓ') : ℝ := if D y = true then -1 else 1
  let c (f : BooleanFunction ℓ) : ℝ :=
    (∑ y : BitString ℓ', g y * hadamardChiGen e f y) / (2 : ℝ) ^ ℓ'
  have hbessel : ∑ f ∈ S, c f ^ 2 ≤ 1 := by
    have hnn : (0 : ℝ) ≤
        ∑ y : BitString ℓ', (g y - ∑ f ∈ S, c f * hadamardChiGen e f y) ^ 2 :=
      Finset.sum_nonneg fun y _ => sq_nonneg _
    have hexpand :
        (∑ y : BitString ℓ', (g y - ∑ f ∈ S, c f * hadamardChiGen e f y) ^ 2) =
          (2 : ℝ) ^ ℓ' - (2 : ℝ) ^ ℓ' * ∑ f ∈ S, c f ^ 2 := by
      have hterm : ∀ y : BitString ℓ',
          (g y - ∑ f ∈ S, c f * hadamardChiGen e f y) ^ 2 =
            g y ^ 2 - 2 * g y * (∑ f ∈ S, c f * hadamardChiGen e f y) +
              (∑ f ∈ S, c f * hadamardChiGen e f y) ^ 2 := fun y => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ y : BitString ℓ', g y ^ 2) = (2 : ℝ) ^ ℓ' := by
        have hgsq : ∀ y, g y ^ 2 = 1 := fun y => by unfold g; split_ifs <;> norm_num
        simp_rw [hgsq, Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul, mul_one]
        norm_cast
      have h2 : (∑ y : BitString ℓ', 2 * g y * (∑ f ∈ S, c f * hadamardChiGen e f y)) =
          2 * (2 : ℝ) ^ ℓ' * ∑ f ∈ S, c f ^ 2 := by
        have hrew : ∀ y : BitString ℓ',
            2 * g y * (∑ f ∈ S, c f * hadamardChiGen e f y) =
              ∑ f ∈ S, 2 * c f * (g y * hadamardChiGen e f y) := by
          intro y
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => by ring
        simp_rw [hrew]
        rw [Finset.sum_comm]
        have hinner : ∀ f ∈ S,
            (∑ y : BitString ℓ', 2 * c f * (g y * hadamardChiGen e f y)) =
              2 * (2 : ℝ) ^ ℓ' * c f ^ 2 := by
          intro f _
          rw [← Finset.mul_sum]
          have hc : (∑ y : BitString ℓ', g y * hadamardChiGen e f y) = (2 : ℝ) ^ ℓ' * c f := by
            unfold c
            have hpos : (2 : ℝ) ^ ℓ' ≠ 0 := by positivity
            rw [mul_div_cancel₀ _ hpos]
          rw [hc]
          ring
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have h3 : (∑ y : BitString ℓ', (∑ f ∈ S, c f * hadamardChiGen e f y) ^ 2) =
          (2 : ℝ) ^ ℓ' * ∑ f ∈ S, c f ^ 2 := by
        have hsq : ∀ y : BitString ℓ',
            (∑ f ∈ S, c f * hadamardChiGen e f y) ^ 2 =
              ∑ f₁ ∈ S, ∑ f₂ ∈ S,
                c f₁ * c f₂ * (hadamardChiGen e f₁ y * hadamardChiGen e f₂ y) := by
          intro y
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun f₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f₂ _ => by ring
        simp_rw [hsq]
        rw [Finset.sum_comm]
        have hinner : ∀ f₁ ∈ S,
            (∑ y : BitString ℓ', ∑ f₂ ∈ S,
              c f₁ * c f₂ * (hadamardChiGen e f₁ y * hadamardChiGen e f₂ y)) =
              (2 : ℝ) ^ ℓ' * c f₁ ^ 2 := by
          intro f₁ hf₁
          rw [Finset.sum_comm]
          have hinner2 : ∀ f₂ ∈ S,
              (∑ y : BitString ℓ', c f₁ * c f₂ * (hadamardChiGen e f₁ y * hadamardChiGen e f₂ y)) =
                if f₁ = f₂ then (2 : ℝ) ^ ℓ' * c f₁ ^ 2 else 0 := by
            intro f₂ _
            rw [← Finset.mul_sum, sum_hadamardChiGen_mul]
            split_ifs with hEq
            · subst hEq; ring
            · ring
          rw [Finset.sum_congr rfl hinner2, Finset.sum_ite_eq S f₁]
          simp [hf₁]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      rw [h1, h2, h3]
      ring
    rw [hexpand] at hnn
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ' := by positivity
    nlinarith
  have hlow : ∀ f ∈ S, (1 / 25 : ℝ) ≤ c f ^ 2 := by
    intro f hf
    have hbr : (1 / 2 + 1 / 10 : ℝ) ≤ agreementProb D (hadamardConGen e f) := hS f hf
    have hcf : c f = 2 * agreementProb D (hadamardConGen e f) - 1 := by
      unfold c
      rw [sum_sign_hadamardChiGen]
      have hpos : (2 : ℝ) ^ ℓ' ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hpos]
    rw [hcf]
    have h1 : (1 / 5 : ℝ) ≤ 2 * agreementProb D (hadamardConGen e f) - 1 := by linarith
    nlinarith
  have hsum_low : (S.card : ℝ) * (1 / 25 : ℝ) ≤ ∑ f ∈ S, c f ^ 2 := by
    calc (S.card : ℝ) * (1 / 25 : ℝ)
        = ∑ _f ∈ S, (1 / 25 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, c f ^ 2 := Finset.sum_le_sum fun f hf => hlow f hf
  have hcard_r : (S.card : ℝ) ≤ 25 := by linarith
  exact_mod_cast hcard_r

/-- Generic decision tree querying all coordinates in `xs` and then applying `g`. -/
@[expose] def readAll {ι : Type*} [DecidableEq ι] :
    List ι → ((ι → Bool) → Bool) → DecisionTree ι Bool
  | [], g => .leaf (g (fun _ => false))
  | i :: is, g =>
    .node i
      (readAll is (fun D => g (Function.update D i false)))
      (readAll is (fun D => g (Function.update D i true)))

private theorem eval_readAll {ι : Type*} [DecidableEq ι] (xs : List ι)
    (g : (ι → Bool) → Bool) (D : ι → Bool) :
    (readAll xs g).eval D = g (fun j => if j ∈ xs then D j else false) := by
  induction xs generalizing g with
  | nil =>
    simp [readAll]
  | cons i is ih =>
    simp only [readAll, DecisionTree.eval_node]
    cases hDi : D i
    · simp only [Bool.cond_false, ih]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [hDi]
      · simp [Function.update, hji]
    · simp only [Bool.cond_true, ih]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [hDi]
      · simp [Function.update, hji]

private theorem depth_readAll_le {ι : Type*} [DecidableEq ι] (xs : List ι)
    (g : (ι → Bool) → Bool) :
    (readAll xs g).depth ≤ xs.length := by
  induction xs generalizing g with
  | nil => simp [readAll]
  | cons i is ih =>
    simp only [readAll, DecisionTree.depth_node, List.length_cons]
    have h0 := ih (fun D => g (Function.update D i false))
    have h1 := ih (fun D => g (Function.update D i true))
    omega

/-- Parametric Hadamard list-decoder indexing heavy codewords by `α : {0,1}^a`. -/
@[expose] noncomputable def hadamardDecodeGen {ℓ ℓ' a : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (D : BooleanFunction ℓ') (α : BitString a) : BooleanFunction ℓ :=
  let _ : DecidablePred (fun f : BooleanFunction ℓ =>
      RhoHardFnBreaks D (hadamardConGen e f) (1 / 2 + 1 / 10)) :=
    Classical.decPred _
  let L : List (BooleanFunction ℓ) :=
    (Finset.univ.filter (fun f : BooleanFunction ℓ =>
      RhoHardFnBreaks D (hadamardConGen e f) (1 / 2 + 1 / 10))).toList
  let idx : ℕ := (Fintype.equivFin (BitString a) α).val
  L.getD idx (fun _ => false)

/-- Parametric oracle decision-tree reduction querying all `2 ^ ℓ'` inputs of `D`. -/
@[expose] noncomputable def hadamardRedGen {ℓ ℓ' a : ℕ} (e : BitString ℓ ≃ Fin ℓ')
    (x : BitString ℓ) (α : BitString a) : DecisionTree (BitString ℓ') Bool :=
  readAll (Finset.univ : Finset (BitString ℓ')).toList (fun D => hadamardDecodeGen e D α x)

private theorem hadamard_blackBox_gen {ℓ ℓ' a : ℕ} (e : BitString ℓ ≃ Fin ℓ') (ha : 25 ≤ 2 ^ a) :
    BlackBoxHardFnToHardFnProof (hadamardConGen e) (hadamardRedGen e (a := a)) 1 (1 / 2 + 1 / 10) ∧
      MakesAtMostQueries (hadamardRedGen e (a := a)) (2 ^ ℓ') := by
  classical
  constructor
  · intro f D hbreak
    let S : Finset (BooleanFunction ℓ) :=
      Finset.univ.filter (fun f' : BooleanFunction ℓ =>
        RhoHardFnBreaks D (hadamardConGen e f') (1 / 2 + 1 / 10))
    have hfS : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hbreak⟩
    have hfL : f ∈ S.toList := Finset.mem_toList.mpr hfS
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hfL
    have hcard_S : S.card ≤ 25 :=
      hadamard_list_card_le_gen e D S fun f' hf' => (Finset.mem_filter.mp hf').2
    have hlen_S : S.toList.length = S.card := Finset.length_toList S
    have hcarda : Fintype.card (BitString a) = 2 ^ a := card_bitString a
    have hk_lta : k < Fintype.card (BitString a) := by omega
    let α : BitString a := (Fintype.equivFin (BitString a)).symm ⟨k, hk_lta⟩
    refine ⟨α, ?_⟩
    rw [show RhoHardFnBreaks (fun x => (hadamardRedGen e x α).eval D) f 1 ↔
        HardFnBreaks (fun x => (hadamardRedGen e x α).eval D) f from Iff.rfl, hardFnBreaks_iff_eq]
    funext x
    unfold hadamardRedGen
    rw [eval_readAll]
    have hD_eq : (fun j : BitString ℓ' =>
        if j ∈ (Finset.univ : Finset (BitString ℓ')).toList then D j else false) = D := by
      funext j
      simp
    rw [hD_eq]
    unfold hadamardDecodeGen
    have hidx : (Fintype.equivFin (BitString a) α).val = k := by
      simp [α]
    change (S.toList.getD (Fintype.equivFin (BitString a) α).val (fun _ => false)) x = f x
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some, hk_eq]
  · intro x α
    unfold hadamardRedGen
    calc (readAll (Finset.univ : Finset (BitString ℓ')).toList
            (fun D => hadamardDecodeGen e D α x)).depth
        ≤ (Finset.univ : Finset (BitString ℓ')).toList.length := depth_readAll_le _ _
      _ = (Finset.univ : Finset (BitString ℓ')).card := Finset.length_toList _
      _ = 2 ^ ℓ' := by rw [Finset.card_univ, card_bitString]

/-- Canonical enumeration `BitString 6 ≃ Fin 64`. -/
@[expose] noncomputable def bitString6EquivFin64 : BitString 6 ≃ Fin 64 :=
  Fintype.equivOfCardEq (by rw [card_bitString, Fintype.card_fin]; norm_num)

/-- Joint non-vacuity witness invoking `theorem15_hardness_amplification_query_lower_bound` on
`hadamardConGen bitString6EquivFin64` and `hadamardRedGen bitString6EquivFin64` with
`ℓ = 6`, `ℓ' = 64`, `ε = 1/10`, `a = 5`, `q = 2^64`. -/
theorem witness_theorem15 :
    max (1 / (24 * ((1 : ℝ) / 10)))
        ((1 / 4 : ℝ) * ((6 : ℝ) - Real.logb 2 (2 * (5 : ℝ)))) ≤ ((2 ^ 64 : ℕ) : ℝ) := by
  obtain ⟨hproof, hq_bound⟩ :=
    hadamard_blackBox_gen bitString6EquivFin64 (a := 5) (by norm_num)
  have hℓ' : Real.logb 2 (1 / ((1 : ℝ) / 10)) + 2 ≤ (64 : ℝ) := by
    have h10 : Real.logb 2 (10 : ℝ) ≤ 4 := by
      calc Real.logb 2 (10 : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    have hdiv : (1 : ℝ) / ((1 : ℝ) / 10) = 10 := by norm_num
    rw [hdiv]
    linarith
  have h := theorem15_hardness_amplification_query_lower_bound
    (ℓ := 6) (ℓ' := 64) (a := 5) (q := 2 ^ 64) (ε := 1 / 10)
    (hadamardConGen bitString6EquivFin64)
    (hadamardRedGen bitString6EquivFin64 (a := 5))
    hproof hq_bound
    (by norm_num) (by norm_num) hℓ' (by norm_num)
  simpa using h

end Papers.lipics_itcs_2022_116
