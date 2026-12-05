module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05865.Defs
public import Papers.arxiv_2207_05865.Classifiers
public import Papers.arxiv_2207_05865.FixedAnsatz
public import Papers.arxiv_2207_05865.HardnessCompilation
public import Papers.arxiv_2207_05865.ForrelationEvalCircuit
public import CslibFrontier.Computability.Circuit.Quantum.Uniform

import CslibFrontier.Computability.Complexity.Classes.BQP.ConstantGap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `PromiseBQP`-Completeness of `k`-Forrelation and `odd-k`-Forrelation, and Universal Expressiveness

This module completes the complexity-theoretic core of `arXiv:2207.05865` unconditionally under
standard Lean axioms:

1. **`PromiseBQP` membership** (`explicitKForrelation_mem_PromiseBQP`,
   `explicitOddKForrelation_mem_PromiseBQP`): via `forrelationEvalFamily`
   (`ForrelationEvalCircuit.lean`).
2. **`PromiseBQP` hardness** (`explicitOddKForrelation_promiseBQPHard`,
   `explicitKForrelation_promiseBQPHard`): amplifies any `PromiseBQP` uniform circuit family via
   `F.threshold (fun _ => 180) (fun _ => 90)` (`exp (-10) ≤ 1 / 243`) and compiles it via
   `compileCircuitToMultiHot` (`HardnessCompilation.lean`) in deterministic polynomial time.
3. **Theorem 1 (`main.tex:578-602`) and Theorem 2 (`main.tex:564-573`)**:
   - `explicitOddKForrelation_promiseBQPComplete`
   - `explicitKForrelation_promiseBQPComplete`
4. **Universal expressiveness of VQC and repaired `m = 3` QSVM for `BQP`** (`main.tex:203-217,
   303-391, 405-479`): `vqc_universal_expressiveness_BQP` and `qsvm_universal_expressiveness_BQP`,
   wired to the polynomial-size fixed ansatz circuit (`FixedAnsatz.lean`), together with a joint
   non-vacuity witness (`universal_expressiveness_BQP_witness`).
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### `PromiseBQP` Membership of Explicit `k`-Forrelation and `odd-k`-Forrelation -/

/-- **Membership in `PromiseBQP` (explicit restricted `k`-Forrelation)** (`main.tex:564-573`):
the uniform quantum circuit family `forrelationEvalFamily` accepts yes-instances with probability
`≥ 9/25` and no-instances with probability `≤ 1/10000`, placing `explicitKForrelation` in
`PromiseBQP`. -/
theorem explicitKForrelation_mem_PromiseBQP :
    explicitKForrelation ∈ PromiseBQP encMultiHot := by
  refine mem_PromiseBQP_of_gap (s := (1 : ℝ) / 10000) (c := (9 : ℝ) / 25) (by norm_num)
    forrelationEvalFamily (fun inst hinst => ?_) (fun inst hinst => ?_)
  · rw [mem_explicitKForrelation_yes] at hinst
    have hn : 1 ≤ inst.n := le_trans (by decide : 1 ≤ 3) hinst.1.three_le_n
    rw [acceptProb_forrelationEvalFamily inst hn]
    have hphi : (3 : ℝ) / 5 ≤ inst.phi := hinst.2
    nlinarith
  · rw [mem_explicitKForrelation_no] at hinst
    have hn : 1 ≤ inst.n := le_trans (by decide : 1 ≤ 3) hinst.1.three_le_n
    rw [acceptProb_forrelationEvalFamily inst hn]
    have habs : |inst.phi| ≤ (1 : ℝ) / 100 := hinst.2
    have hlo : -((1 : ℝ) / 100) ≤ inst.phi := (abs_le.mp habs).1
    have hhi : inst.phi ≤ (1 : ℝ) / 100 := (abs_le.mp habs).2
    nlinarith

/-- **Membership in `PromiseBQP` (explicit `odd-k`-Forrelation)** (`main.tex:578-581`). -/
theorem explicitOddKForrelation_mem_PromiseBQP :
    explicitOddKForrelation ∈ PromiseBQP encMultiHot := by
  rw [mem_PromiseBQP_iff]
  obtain ⟨F, hyes, hno⟩ := mem_PromiseBQP_iff.mp explicitKForrelation_mem_PromiseBQP
  exact ⟨F, fun inst h => hyes inst (explicitOddKForrelation_yes_subset h),
    fun inst h => hno inst (explicitOddKForrelation_no_subset h)⟩

/-! ### `PromiseBQP`-Hardness and `PromiseBQP`-Completeness (Theorems 1 & 2) -/

private theorem exp_neg_ten_le : Real.exp (-10 : ℝ) ≤ (1 : ℝ) / 243 := by
  have h5 : (-10 : ℝ) = (5 : ℕ) * (-2 : ℝ) := by norm_num
  rw [h5, Real.exp_nat_mul]
  have hpow : (Real.exp (-2 : ℝ)) ^ 5 ≤ ((1 : ℝ) / 3) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_neg_two_le_one_third 5
  linarith [show ((1 : ℝ) / 3) ^ 5 = (1 : ℝ) / 243 by norm_num]

/-- **`PromiseBQP`-hardness of explicit `odd-k`-Forrelation** (`main.tex:578-602`): every problem in
`PromiseBQP` reduces in deterministic polynomial time to `explicitOddKForrelation`. -/
theorem explicitOddKForrelation_promiseBQPHard :
    PromiseBQPHard encMultiHot explicitOddKForrelation := by
  rw [promiseBQPHard_iff]
  intro α encA X hX
  obtain ⟨F, hFyes, hFno⟩ := mem_PromiseBQP_iff.mp hX
  have h180 : ComputableInPolyTime (fun _ : ℕ => 180) encUnary encUnary := .const 180
  have h90 : ComputableInPolyTime (fun _ : ℕ => 90) encUnary encUnary := .const 90
  set G : UniformCircuitFamily := F.threshold (fun _ => 180) (fun _ => 90) h180 h90
  set red : α → MultiHotInstance :=
    fun a => compileCircuitToMultiHot (G.width (encA a).length) (encA a) (G.gates (encA a).length)
  have hred_poly : ComputableInPolyTime red encA encMultiHot := by
    have hraw := computableInPolyTime_compileFamily G
    have hbits : ComputableInPolyTime (fun a => encMultiHot (red a)) encA encBits :=
      hraw.comp (of_eq (f := encA) (encOut := encBits) fun _ => rfl)
    exact hbits.of_enc_eq fun _ => rfl
  refine ⟨red, hred_poly, fun a ha => ?_, fun a ha => ?_⟩
  · have hGyes : (3 : ℝ) / 5 ≤ G.acceptProb (encA a) := by
      have hbound := F.one_sub_exp_le_acceptProb_threshold h180 h90 (encA a)
        (δ := (1 : ℝ) / 6) (by norm_num) (by
          have hfa := hFyes a ha
          norm_num
          linarith)
      have harg : -2 * ((180 : ℕ) : ℝ) * ((1 : ℝ) / 6) ^ 2 = -10 := by norm_num
      rw [harg] at hbound
      linarith [exp_neg_ten_le]
    rw [mem_explicitOddKForrelation_yes]
    refine ⟨compileCircuitToMultiHot_isValidRestricted ..,
      compileCircuitToMultiHot_odd_k .., compileCircuitToMultiHot_three_le_k .., ?_⟩
    rw [compileCircuitToMultiHot_phi]
    exact hGyes
  · have hGno : G.acceptProb (encA a) ≤ (1 : ℝ) / 100 := by
      have hbound := F.acceptProb_threshold_le_exp h180 h90 (encA a)
        (δ := (1 : ℝ) / 6) (by norm_num) (by
          have hfa := hFno a ha
          norm_num
          linarith)
      have harg : -2 * ((180 : ℕ) : ℝ) * ((1 : ℝ) / 6) ^ 2 = -10 := by norm_num
      rw [harg] at hbound
      linarith [exp_neg_ten_le]
    rw [mem_explicitOddKForrelation_no]
    refine ⟨compileCircuitToMultiHot_isValidRestricted ..,
      compileCircuitToMultiHot_odd_k .., compileCircuitToMultiHot_three_le_k .., ?_⟩
    rw [compileCircuitToMultiHot_phi]
    change |G.acceptProb (encA a)| ≤ (1 : ℝ) / 100
    rw [abs_of_nonneg (G.acceptProb_nonneg (encA a))]
    exact hGno

/-- **`PromiseBQP`-hardness of explicit restricted `k`-Forrelation** (`main.tex:564-573`). -/
theorem explicitKForrelation_promiseBQPHard :
    PromiseBQPHard encMultiHot explicitKForrelation :=
  explicitOddKForrelation_promiseBQPHard.mono
    explicitOddKForrelation_yes_subset explicitOddKForrelation_no_subset

/-- **Theorem 1 (`main.tex:578-602`)**: explicit `odd-k`-Forrelation is **`PromiseBQP`-complete**,
proved unconditionally under standard Lean axioms. -/
theorem explicitOddKForrelation_promiseBQPComplete :
    PromiseBQPComplete encMultiHot explicitOddKForrelation :=
  promiseBQPComplete_iff.mpr
    ⟨explicitOddKForrelation_mem_PromiseBQP, explicitOddKForrelation_promiseBQPHard⟩

/-- **Theorem 2 (`main.tex:564-573`)**: explicit restricted `k`-Forrelation is
**`PromiseBQP`-complete**, proved unconditionally under standard Lean axioms. -/
theorem explicitKForrelation_promiseBQPComplete :
    PromiseBQPComplete encMultiHot explicitKForrelation :=
  promiseBQPComplete_iff.mpr
    ⟨explicitKForrelation_mem_PromiseBQP, explicitKForrelation_promiseBQPHard⟩

/-! ### Universal Expressiveness of VQC and Repaired `m = 3` QSVM for `BQP` -/

/-- **Universal expressiveness of variational quantum classifiers for `BQP`**
(`main.tex:203-217, 303-391, 449-479`): every decision problem `A ∈ BQP encA` reduces in
polynomial time to a restricted `odd-k`-Forrelation instance whose quantum feature circuit is
implemented exactly by the polynomial-size fixed ansatz `fixedAnsatzCircuit` (`≤ k * n^3`
multi-controlled phase gates) and classified exactly by the VQC with variational unitary `W = I`
and any bias `b ∈ (7/25, 4999/5000)`. -/
theorem vqc_universal_expressiveness_BQP {α : Type} {encA : α ↪ List Bool} {A : Set α}
    (hA : A ∈ BQP encA) {b : ℝ} (hb₁ : (7 : ℝ) / 25 < b) (hb₂ : b < (4999 : ℝ) / 5000) :
    ∃ f : α → MultiHotInstance,
      ComputableInPolyTime f encA encMultiHot ∧
      (∀ a, (f a).IsValidRestricted ∧ Odd (f a).k ∧ 3 ≤ (f a).k ∧
        fixedAnsatzCircuit (f a).bits = (f a).unitary) ∧
      (∀ a, a ∈ A →
        vqcClassify
          (vqcProb (fixedAnsatzCircuit (f a).bits) 1 (vqcProjectorPlus (vqcZeroIndicator (f a).n)))
          b = 1) ∧
      (∀ a, a ∉ A →
        vqcClassify
          (vqcProb (fixedAnsatzCircuit (f a).bits) 1 (vqcProjectorPlus (vqcZeroIndicator (f a).n)))
          b = -1) := by
  obtain ⟨f, hfpoly, hfyes, hfno⟩ :=
    explicitOddKForrelation_promiseBQPHard.reduces_BQP hA
  obtain ⟨_, hvqc_yes, hvqc_no⟩ := vqc_solves_explicitOddKForrelation hb₁ hb₂
  refine ⟨f, hfpoly, fun a => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · by_cases ha : a ∈ A
    · have hmem := mem_explicitOddKForrelation_yes.mp (hfyes ha)
      exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, fixedAnsatzCircuit_eq_unitary (f a) hmem.1⟩
    · have hmem := mem_explicitOddKForrelation_no.mp (hfno ha)
      exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, fixedAnsatzCircuit_eq_unitary (f a) hmem.1⟩
  · have hmem := hfyes ha
    have hvalid := (mem_explicitOddKForrelation_yes.mp hmem).1
    rw [fixedAnsatzCircuit_eq_unitary (f a) hvalid]
    exact hvqc_yes (f a) hmem
  · have hmem := hfno ha
    have hvalid := (mem_explicitOddKForrelation_no.mp hmem).1
    rw [fixedAnsatzCircuit_eq_unitary (f a) hvalid]
    exact hvqc_no (f a) hmem

/-- **Universal expressiveness of quantum-kernel SVMs for `BQP` (repaired `m = 3`
training set)** (`main.tex:203-217, 405-479`): every decision problem `A ∈ BQP encA` reduces in
polynomial time to a restricted `odd-k`-Forrelation instance whose quantum feature circuit is
implemented by the polynomial-size fixed ansatz `fixedAnsatzCircuit` and classified exactly by the
uniquely optimal `m = 3` QSVM trained on `{(x⁺, +1), (x⁻_0, -1), (x⁻_1, -1)}` for every `C > 0`
and every bias `b ∈ (-min (4/3) C / 25, -min (4/3) C / 10000)`. -/
theorem qsvm_universal_expressiveness_BQP {α : Type} {encA : α ↪ List Bool} {A : Set α}
    (hA : A ∈ BQP encA) {C b : ℝ} (hC : 0 < C)
    (hb₁ : -(min ((4 : ℝ) / 3) C) / 25 < b) (hb₂ : b < -(min ((4 : ℝ) / 3) C) / 10000) :
    ∃ f : α → MultiHotInstance,
      ComputableInPolyTime f encA encMultiHot ∧
      (∀ a, ∃ hvalid : (f a).IsValidRestricted,
        Odd (f a).k ∧ 3 ≤ (f a).k ∧
        fixedAnsatzCircuit (f a).bits = (f a).unitary ∧
        let sStar : ℝ := min ((4 : ℝ) / 3) C
        let Us := qsvmThreeSampleUnitaries (f a).n (f a).k hvalid.three_le_n
        let αStar : Fin 3 → ℝ := ![sStar, sStar / 2, sStar / 2]
        IsSvmDualOptimal C (Matrix.of fun u v => quantumKernel (Us u) (Us v))
          qsvmThreeSampleLabels αStar ∧
        (a ∈ A → qsvmPredict Us qsvmThreeSampleLabels αStar b
          (fixedAnsatzCircuit (f a).bits) = 1) ∧
        (a ∉ A → qsvmPredict Us qsvmThreeSampleLabels αStar b
          (fixedAnsatzCircuit (f a).bits) = -1)) := by
  obtain ⟨f, hfpoly, hfyes, hfno⟩ :=
    explicitOddKForrelation_promiseBQPHard.reduces_BQP hA
  refine ⟨f, hfpoly, fun a => ?_⟩
  have hmem_or : f a ∈ explicitOddKForrelation.yes ∨ f a ∈ explicitOddKForrelation.no := by
    by_cases ha : a ∈ A
    · exact Or.inl (hfyes ha)
    · exact Or.inr (hfno ha)
  have hvalid : (f a).IsValidRestricted := by
    rcases hmem_or with h | h
    · exact (mem_explicitOddKForrelation_yes.mp h).1
    · exact (mem_explicitOddKForrelation_no.mp h).1
  have hodd : Odd (f a).k := by
    rcases hmem_or with h | h
    · exact (mem_explicitOddKForrelation_yes.mp h).2.1
    · exact (mem_explicitOddKForrelation_no.mp h).2.1
  have hk3 : 3 ≤ (f a).k := by
    rcases hmem_or with h | h
    · exact (mem_explicitOddKForrelation_yes.mp h).2.2.1
    · exact (mem_explicitOddKForrelation_no.mp h).2.2.1
  obtain ⟨_, hopt, hqyes, hqno⟩ :=
    qsvm_three_sample_solves_explicitKForrelation hvalid.three_le_n hodd hk3 hC hb₁ hb₂
  have hcast :
      forrelationUnitary (fun i x => (f a).funcs i (fun r => x (Fin.cast rfl r)))
          (fun i => ((f a).funcs_isSignValued i).comp _) = (f a).unitary := by
    rw [MultiHotInstance.unitary_eq]
    rfl
  refine ⟨hvalid, hodd, hk3, fixedAnsatzCircuit_eq_unitary (f a) hvalid, hopt,
    fun ha => ?_, fun ha => ?_⟩
  · rw [fixedAnsatzCircuit_eq_unitary (f a) hvalid, ← hcast]
    exact hqyes (f a) rfl (explicitOddKForrelation_yes_subset (hfyes ha))
  · rw [fixedAnsatzCircuit_eq_unitary (f a) hvalid, ← hcast]
    exact hqno (f a) rfl (explicitOddKForrelation_no_subset (hfno ha))

/-- **Joint non-vacuity witness for Theorems 1–2 and BQP universal expressiveness**: exhibits a
non-trivial `BQP` decision language (`A = {x | x.headD false = true}`, with `[true] ∈ A` and
`[false] ∉ A`) satisfying `A ∈ BQP encBits` together with valid VQC and QSVM parameters. -/
theorem universal_expressiveness_BQP_witness :
    let A : Set (List Bool) := {x | x.headD false = true}
    A ∈ BQP encBits ∧ [true] ∈ A ∧ [false] ∉ A ∧
      (∃ b : ℝ, (7 : ℝ) / 25 < b ∧ b < (4999 : ℝ) / 5000) ∧
      (∃ C b : ℝ, 0 < C ∧ -(min ((4 : ℝ) / 3) C) / 25 < b ∧
        b < -(min ((4 : ℝ) / 3) C) / 10000) := by
  dsimp only
  let F : UniformCircuitFamily :=
    { width := fun n => max 1 n
      gates := fun _ => []
      computableInPolyTime_width := unary_max.comp ((const 1).prod id')
      computableInPolyTime_gates := const []
      le_width := fun n => le_max_right 1 n
      width_pos := fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)
      wellFormed := fun _ _ hg => by simp at hg }
  have hFprob : ∀ x : List Bool, F.acceptProb x = if x.headD false = true then 1 else 0 := by
    intro x
    change Cslib.Quantum.acceptProb (max 1 x.length) [] x = _
    unfold Cslib.Quantum.acceptProb Circuit.run measureProb
    simp only [Circuit.ofCodes_nil, Circuit.eval_nil]
    have hpos : 0 < max 1 x.length := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 x.length)
    have hbit : inputState (max 1 x.length) x ⟨0, hpos⟩ = x.headD false := by
      cases x with
      | nil => simp [inputState]
      | cons b xs => simp [inputState]
    by_cases hmem : inputState (max 1 x.length) x ∈ accepting (max 1 x.length)
    · rw [Finset.sum_eq_single (inputState (max 1 x.length) x)]
      · have ht : x.headD false = true := by
          rw [← hbit]; exact (mem_accepting hpos).mp hmem
        rw [ht]
        simp [ket_apply]
      · intro z _ hz; simp [ket_apply, hz]
      · intro h; exact absurd hmem h
    · have hf : x.headD false = false := by
        rw [← hbit]
        exact Bool.eq_false_iff.mpr (mt (mem_accepting hpos).mpr hmem)
      rw [Finset.sum_eq_zero, hf]
      · simp
      · intro z hz
        have hne : z ≠ inputState (max 1 x.length) x := fun heq => hmem (heq ▸ hz)
        simp [ket_apply, hne]
  refine ⟨⟨F, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩, by simp, by simp,
    ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, -1 / 100, by norm_num, by norm_num, by norm_num⟩⟩
  · have hx' : x.headD false = true := hx
    rw [encBits_apply, hFprob, ite_eq_left hx']
    norm_num
  · have hx' : x.headD false ≠ true := hx
    rw [encBits_apply, hFprob, ite_eq_right hx']
    norm_num

end Papers.arxiv_2207_05865
