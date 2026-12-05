module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.RP
public import Papers.arxiv_2202_07961.Defs
public import Papers.arxiv_2202_07961.PrimeDensityGRH

import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Computability.Complexity.Problems.ModularSquareRoot
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.BitString.Binary
import Papers.arxiv_2202_07961.Algorithms
import Papers.arxiv_2202_07961.Bounds
import Papers.arxiv_2202_07961.ComplexityCoNP
import Papers.arxiv_2202_07961.GaloisRadical
import Papers.arxiv_2202_07961.PrimeDensityCorp
import Papers.arxiv_2202_07961.SplittingPrimes

/-!
# Complexity Bounds for `2-RIT` and Joint Witnesses (`arXiv:2202.07961`)

This module proves the headline `2-RIT` complexity theorems of N. Balaji, K. Nosan,
M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical Expressions"* (`arXiv:2202.07961`),
together with unconditional non-degenerate joint witnesses (companion to `ComplexityCoNP.lean`
which proves Theorem `th:rit-conp`):

- `twoRIT_mem_coRP_of_grh` (Theorem `th:squareRIT-coRP` Part 1, `overview.tex:392`,
  `corp.tex:159`): assuming `DirichletRiemannHypothesis` (Dirichlet `L`-function GRH),
  `twoRITLanguage ∈ coRP encTwoRITInstance`.
- `twoRIT_mem_coNP` (Theorem `th:squareRIT-coRP` Part 2, `overview.tex:392`, `corp.tex:167`):
  unconditionally, `twoRITLanguage ∈ coNP encTwoRITInstance`.
- `rit_and_twoRIT_nondegenerate_witnesses`: unconditional non-degenerate membership and
  non-membership witnesses for `ritLanguage`, `CoprimeRITSpec`, and `twoRITLanguage`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); conditional
hypotheses (`DirichletRiemannHypothesis`) are explicit `Prop` binders. All declarations live inside
`namespace Papers.arxiv_2202_07961`.
-/

public section

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM Polynomial NumberField
open scoped BigOperators NumberField

namespace Papers.arxiv_2202_07961

/-! ### 1. Deduplication soundness and norm helper for `2-RIT` -/

/-- Deduplicates the prime radicands of a `TwoRITInstance`, applies `bound_norm` and
`rit_soundness` via `Circuit.mapInputs`, and produces a nonzero algebraic integer norm
`N_val ≤ 2 ^ (2 ^ (s ^ 3))` whenever `inst ∉ twoRITLanguage`, together with both soundness
directions for any prime `p` in the repaired progression `twoRITProgression`. -/
private lemma twoRIT_dedup_norm_and_soundness (inst : TwoRITInstance) {s : ℕ}
    (hs4 : 4 ≤ s) (hs_rit : ritSize inst.toRITInstance ≤ s) :
    ∃ N_val : ℕ,
      N_val ≤ 2 ^ (2 ^ (s ^ 3)) ∧
      (inst ∉ twoRITLanguage → 0 < N_val) ∧
      ∀ (p q : ℕ), p.Prime →
        p % 8 = 1 →
        (∀ a ∈ List.ofFn inst.primes, ¬ p ∣ a ∧ IsSquare (a : ZMod p) ∧
          ((ModularSquareRoot.sqrtMod p a q : ℕ) : ZMod p) ^ 2 = (a : ZMod p)) →
        let roots := (List.ofFn inst.primes).map fun a => ModularSquareRoot.sqrtMod p a q
        (inst ∈ twoRITLanguage →
          evalArithCircuitMod p ⟨inst.numVars, inst.circuit⟩ roots % p = 0) ∧
        (evalArithCircuitMod p ⟨inst.numVars, inst.circuit⟩ roots % p = 0 → p ∣ N_val) := by
  classical
  obtain ⟨hk_le, hC_sz, hC_const, ha_le, _⟩ := ritSize_bounds hs_rit
  change inst.numVars ≤ s at hk_le
  change inst.circuit.size ≤ s at hC_sz
  change circuitConstMax inst.circuit ≤ 2 ^ s at hC_const
  let L : List ℕ := List.ofFn inst.primes
  let U : List ℕ := L.dedup
  let m : ℕ := U.length
  let u : Fin m → ℕ := fun j => U[j.val]
  let d2 : Fin m → ℕ := fun _ => 2
  have hu_prime : ∀ j : Fin m, (u j).Prime := fun j => by
    have hmem : u j ∈ L := List.mem_dedup.mp (List.getElem_mem j.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨i, hi⟩
    rw [← hi]; exact inst.isPrime i
  have hu_pos : ∀ j : Fin m, 0 < u j := fun j => (hu_prime j).pos
  have hu_le : ∀ j : Fin m, u j ≤ 2 ^ s := fun j => by
    have hmem : u j ∈ L := List.mem_dedup.mp (List.getElem_mem j.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨i, hi⟩
    rw [← hi]; exact ha_le i
  have hu_nodup : U.Nodup := List.nodup_dedup L
  have hu_cop : Pairwise fun i j : Fin m => Nat.Coprime (u i) (u j) := by
    intro i j hij
    refine (Nat.coprime_primes (hu_prime i) (hu_prime j)).mpr fun heq => hij ?_
    have h1 : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hu_nodup).mp heq
    exact Fin.ext h1
  have hu_irr : ∀ j : Fin m, Irreducible (Polynomial.X ^ d2 j - Polynomial.C (u j : ℚ)) :=
    fun j => irreducible_X_sq_sub_prime_rat (hu_prime j)
  have hd2_pos : ∀ j : Fin m, 0 < d2 j := fun _ => by norm_num
  have hd2_le : ∀ j : Fin m, d2 j ≤ 2 ^ s := fun _ =>
    (by norm_num : 2 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by omega) hs4)
  have hm_le : m ≤ s :=
    (List.Sublist.length_le (List.dedup_sublist L)).trans (by simpa [L] using hk_le)
  have hex_idx : ∀ i : Fin inst.numVars, ∃ j : Fin m, u j = inst.primes i := by
    intro i
    have hmem : inst.primes i ∈ U := List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hju⟩
    exact ⟨⟨j, hj⟩, hju⟩
  choose idx hidx using hex_idx
  let C' : AlgebraicCircuit m := inst.circuit.mapInputs idx
  have hC'_sz : C'.size ≤ s := by simpa [C'] using hC_sz
  have hC'_const : circuitConstMax C' ≤ 2 ^ s := by
    rw [circuitConstMax_mapInputs]; exact hC_const
  let _ := radicalSplittingField_numberField (a := u) hd2_pos
  let K := radicalSplittingField d2 u
  let rInt : Fin m → 𝓞 K := fun j => ⟨radicalGen d2 u j, isIntegral_radicalGen (hd2_pos j)⟩
  let αInt : 𝓞 K := circuitEval C' rInt
  set N_val : ℕ := (Algebra.norm ℤ αInt).natAbs
  have hN_le : N_val ≤ 2 ^ (2 ^ (s ^ 3)) :=
    bound_norm hs4 hm_le C' hC'_sz hC'_const hd2_pos hd2_le hu_le
  refine ⟨N_val, hN_le, ?_, ?_⟩
  · intro hnotmem
    have hα_ne : αInt ≠ 0 := by
      intro h0
      let embKC : 𝓞 K →+* ℂ := (IntermediateField.val K).toRingHom.comp (algebraMap (𝓞 K) K)
      have hL : embKC αInt = circuitEval C' (fun j => radicalComplex 2 (u j)) :=
        map_circuitEval embKC C' rInt
      have hR : Complex.ofRealHom (circuitEval C' (fun j => realRadical 2 (u j))) =
          circuitEval C' (fun j => radicalComplex 2 (u j)) :=
        map_circuitEval Complex.ofRealHom C' (fun j => realRadical 2 (u j))
      have hreal0 : circuitEval C' (fun j => realRadical 2 (u j)) = 0 := by
        apply Complex.ofReal_injective
        change Complex.ofRealHom _ = 0
        rw [hR, ← hL, h0, map_zero]
      rw [circuitEval_mapInputs] at hreal0
      have hcomp : (fun j => realRadical 2 (u j)) ∘ idx = fun i => Real.sqrt (inst.primes i) := by
        funext i; simp [hidx i, realRadical_two]
      rw [hcomp] at hreal0
      exact hnotmem hreal0
    have hnorm_ne : Algebra.norm ℤ αInt ≠ 0 := by
      intro h0
      have hQ : Algebra.norm ℚ (αInt : K) = 0 := by
        rw [← Algebra.coe_norm_int αInt, h0, Int.cast_zero]
      exact hα_ne (Subtype.ext ((Algebra.norm_eq_zero_iff (R := ℚ)).mp hQ))
    exact Int.natAbs_pos.mpr hnorm_ne
  · intro p q hp hp8 hprog roots
    have h2_dvd : ∀ j : Fin m, d2 j ∣ p - 1 := fun _ => by dsimp only [d2]; omega
    have hndvd_u : ∀ j : Fin m, ¬ p ∣ u j := fun j =>
      (hprog (u j) (List.mem_dedup.mp (List.getElem_mem j.isLt))).1
    have hsq_u : ∀ j : Fin m,
        ((ModularSquareRoot.sqrtMod p (u j) q : ℕ) : ZMod p) ^ d2 j = (u j : ZMod p) := fun j =>
      (hprog (u j) (List.mem_dedup.mp (List.getElem_mem j.isLt))).2.2
    have hsplit : SplitsCompletelyIn K p :=
      splitsCompletely_radicalSplittingField_of_roots hd2_pos hp h2_dvd hndvd_u
        fun j => ⟨(ModularSquareRoot.sqrtMod p (u j) q : ZMod p), hsq_u j⟩
    have hsound := rit_soundness hd2_pos hu_pos hu_cop hu_irr hsplit hsq_u (circuitPoly C')
    have hroots_ofFn : roots =
      List.ofFn fun i => ModularSquareRoot.sqrtMod p (inst.primes i) q := by
      simp [roots, List.map_ofFn, Function.comp_def]
    have heval_eq :
        ((evalArithCircuitMod p ⟨inst.numVars, inst.circuit⟩ roots : ℕ) : ZMod p) =
          MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
            (fun j => (ModularSquareRoot.sqrtMod p (u j) q : ZMod p)) (circuitPoly C') := by
      rw [hroots_ofFn, evalArithCircuitMod_zmod hp.pos inst.circuit, eval₂_circuitPoly,
        circuitEval_mapInputs]
      congr 1; funext i; simp [hidx i]
    refine ⟨?_, ?_⟩
    · intro hmem
      have hf0 : MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun j => realRadical (d2 j) (u j))
          (circuitPoly C') = 0 := by
        rw [eval₂_circuitPoly, circuitEval_mapInputs]
        have hcomp : (fun j => realRadical (d2 j) (u j)) ∘ idx =
            fun i => Real.sqrt (inst.primes i) := by
          funext i; simp [hidx i, d2, realRadical_two]
        rw [hcomp]; exact hmem
      have hmod0 : ((evalArithCircuitMod p ⟨inst.numVars, inst.circuit⟩ roots : ℕ) : ZMod p) = 0 :=
        heval_eq.trans (hsound.1 hf0)
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hmod0)
    · intro hzero
      have hmod0 : MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
          (fun j => (ModularSquareRoot.sqrtMod p (u j) q : ZMod p)) (circuitPoly C') = 0 := by
        rw [← heval_eq]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hzero)
      have hdvd_int : (p : ℤ) ∣ Algebra.norm ℤ αInt := by
        have h2 := hsound.2 hmod0
        have hev : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) rInt (circuitPoly C') = αInt :=
          eval₂_circuitPoly (R := 𝓞 K) C' rInt
        exact hev ▸ h2
      exact Int.natCast_dvd.mp hdvd_int

private lemma twoRITProgression_modulus_le {inst : TwoRITInstance} {s : ℕ}
    (hs4 : 4 ≤ s) (hs_rit : ritSize inst.toRITInstance ≤ s) :
    (twoRITProgression (List.ofFn inst.primes)).1.2 ≤ 2 ^ (2 * s ^ 2) := by
  obtain ⟨hk_le, _, _, ha_le, _⟩ := ritSize_bounds hs_rit
  change inst.numVars ≤ s at hk_le
  have hspec := twoRITProgression_spec (L := List.ofFn inst.primes) (fun a ha => by
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact inst.isPrime i)
  obtain ⟨_, _, hq_le, _, hM_eq, _, _, _⟩ := hspec
  have hlen_odd : (oddDistinct (List.ofFn inst.primes)).length ≤ s :=
    (oddDistinct_spec _).2.2.trans (by simpa using hk_le)
  have hprod_le : (oddDistinct (List.ofFn inst.primes)).prod ≤ 2 ^ (s ^ 2) := by
    have hmem_le : ∀ a ∈ oddDistinct (List.ofFn inst.primes), a ≤ 2 ^ s := by
      intro a ha
      have haL := ((oddDistinct_spec _).1 a).mp ha |>.1
      rcases List.mem_ofFn.mp haL with ⟨i, rfl⟩
      exact ha_le i
    have h1 : (oddDistinct (List.ofFn inst.primes)).prod ≤
        (2 ^ s) ^ (oddDistinct (List.ofFn inst.primes)).length := by
      have haux : ∀ L : List ℕ, (∀ a ∈ L, a ≤ 2 ^ s) → L.prod ≤ (2 ^ s) ^ L.length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x xs ih =>
            intro hx
            rw [List.prod_cons, List.length_cons, pow_succ']
            exact Nat.mul_le_mul (hx x List.mem_cons_self)
              (ih fun y hy => hx y (List.mem_cons_of_mem x hy))
      exact haux _ hmem_le
    calc (oddDistinct (List.ofFn inst.primes)).prod
        ≤ (2 ^ s) ^ (oddDistinct (List.ofFn inst.primes)).length := h1
      _ = 2 ^ (s * (oddDistinct (List.ofFn inst.primes)).length) := (pow_mul 2 s _).symm
      _ ≤ 2 ^ (s ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by rw [sq]; exact Nat.mul_le_mul_left s hlen_odd)
  have h8q_le : 8 * (twoRITProgression (List.ofFn inst.primes)).2 ≤ 2 ^ (s ^ 2) := by
    have hq_le' : (twoRITProgression (List.ofFn inst.primes)).2 ≤ 16 * (s + 2) ^ 2 := by
      simp only [List.length_ofFn] at hq_le
      exact hq_le.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
    have hs2_pow : s + 2 ≤ 2 ^ s := by
      have haux : ∀ n : ℕ, 4 ≤ n → n + 2 ≤ 2 ^ n := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m _ ih => rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      exact haux s hs4
    have hexp : 7 + 2 * s ≤ s ^ 2 := by nlinarith
    calc 8 * (twoRITProgression (List.ofFn inst.primes)).2
        ≤ 8 * (16 * (s + 2) ^ 2) := Nat.mul_le_mul_left 8 hq_le'
      _ = 2 ^ 7 * ((s + 2) * (s + 2)) := by ring
      _ ≤ 2 ^ 7 * (2 ^ s * 2 ^ s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hs2_pow hs2_pow)
      _ = 2 ^ (7 + 2 * s) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (s ^ 2) := Nat.pow_le_pow_right (by omega) hexp
  rw [hM_eq]
  calc 8 * (twoRITProgression (List.ofFn inst.primes)).2 *
        (oddDistinct (List.ofFn inst.primes)).prod
      ≤ 2 ^ (s ^ 2) * 2 ^ (s ^ 2) := Nat.mul_le_mul h8q_le hprod_le
    _ = 2 ^ (2 * s ^ 2) := by rw [← pow_add]; ring_nf

/-! ### 5. Theorem `th:squareRIT-coRP` Part 1: `2-RIT ∈ coRP` under GRH -/

private lemma ofBits_replicate_false_append_true (L : ℕ) :
    ofBits (List.replicate L false ++ [true]) = 2 ^ L := by
  rw [ofBits_append, ofBits_replicate_false, List.length_replicate, zero_add]
  have h1 : ofBits [true] = 1 := rfl
  rw [h1, mul_one]

/-- Randomized polynomial-time verifier for `twoRITLanguageᶜ`: using random bitstring `r` of
length `L`, it samples `cand = (ofBits r % (2^L / M)) * M + b` in the repaired progression
`(b, M, q*) = twoRITProgression (List.ofFn inst.primes)`, checks primality of `cand`, computes
modular square roots via `ModularSquareRoot.sqrtMod cand a q*`, and accepts iff the modular
circuit evaluation is nonzero. -/
private def twoRITRandVerifier (isPrime : ℕ → Bool) (x : TwoRITInstance × List Bool) : Bool :=
  let inst := x.1
  let r := x.2
  let primesL := List.ofFn inst.primes
  let prog := twoRITProgression primesL
  let b := prog.1.1
  let M := prog.1.2
  let q := prog.2
  let twoPowL := ofBits (List.replicate r.length false ++ [true])
  let Q := twoPowL / M
  let u := ofBits r
  let cand := (u % Q) * M + b
  let roots := primesL.map fun a => ModularSquareRoot.sqrtMod cand a q
  isPrime cand &&
    decide (evalArithCircuitMod cand ⟨inst.numVars, inst.circuit⟩ roots % cand ≠ 0)

private lemma computableInPolyTime_twoRITRandVerifier {isPrime : ℕ → Bool}
    (hisPrime : ComputableInPolyTime isPrime encNat encBool) :
    ComputableInPolyTime (twoRITRandVerifier isPrime)
      (encPair encTwoRITInstance encBits) encBool := by
  let encIn := encPair encTwoRITInstance encBits
  have hinst := ComputableInPolyTime.fst encTwoRITInstance encBits
  have hr := ComputableInPolyTime.snd encTwoRITInstance encBits
  let unpackTwo : TwoRITInstance → (Σ k, AlgebraicCircuit k) × List ℕ :=
    fun inst => (⟨inst.numVars, inst.circuit⟩, List.ofFn inst.primes)
  have hunpack : ComputableInPolyTime unpackTwo encTwoRITInstance
      (encPair encAlgebraicCircuit (encList encNat)) :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hcirc : ComputableInPolyTime
      (fun x : TwoRITInstance × List Bool =>
        (⟨x.1.numVars, x.1.circuit⟩ : Σ k, AlgebraicCircuit k))
      encIn encAlgebraicCircuit :=
    ((ComputableInPolyTime.fst encAlgebraicCircuit (encList encNat)).comp hunpack).comp hinst
  have hprimes : ComputableInPolyTime
      (fun x : TwoRITInstance × List Bool => List.ofFn x.1.primes)
      encIn (encList encNat) :=
    ((ComputableInPolyTime.snd encAlgebraicCircuit (encList encNat)).comp hunpack).comp hinst
  have hprog := computableInPolyTime_twoRITProgression.comp hprimes
  have hb : ComputableInPolyTime
      (fun x : TwoRITInstance × List Bool => (twoRITProgression (List.ofFn x.1.primes)).1.1)
      encIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp hprog)
  have hM : ComputableInPolyTime
      (fun x : TwoRITInstance × List Bool => (twoRITProgression (List.ofFn x.1.primes)).1.2)
      encIn encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp hprog)
  have hq : ComputableInPolyTime
      (fun x : TwoRITInstance × List Bool => (twoRITProgression (List.ofFn x.1.primes)).2)
      encIn encNat :=
    (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp hprog
  have hrlen : ComputableInPolyTime (fun x : TwoRITInstance × List Bool => x.2.length)
      encIn encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp hr
  have htwoPowL : ComputableInPolyTime
      (fun x : TwoRITInstance × List Bool => ofBits (List.replicate x.2.length false ++ [true]))
      encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.bitsReplicate false).comp hrlen) (.const [true]))
  have hQ := ComputableInPolyTime.binary_div' htwoPowL hM
  have hu := ComputableInPolyTime.bitsToNat.comp hr
  have hcand := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mod' hu hQ) hM) hb
  have hsqrt_step : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => ModularSquareRoot.sqrtMod p.1.1 p.2 p.1.2)
      (encPair (encPair encNat encNat) encNat) encNat :=
    ModularSquareRoot.computableInPolyTime_sqrtMod
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _))
  have hroots := ComputableInPolyTime.mapWith hsqrt_step (hcand.prod hq) hprimes
  have hc1 := hisPrime.comp hcand
  have heval := computableInPolyTime_evalArithCircuitMod.comp (hcand.prod (hcirc.prod hroots))
  have hc2 : ComputableInPolyTime
      (fun x : TwoRITInstance × List Bool =>
        decide (evalArithCircuitMod
          ((ofBits x.2 % (ofBits (List.replicate x.2.length false ++ [true]) /
            (twoRITProgression (List.ofFn x.1.primes)).1.2)) *
            (twoRITProgression (List.ofFn x.1.primes)).1.2 +
            (twoRITProgression (List.ofFn x.1.primes)).1.1)
          ⟨x.1.numVars, x.1.circuit⟩
          ((List.ofFn x.1.primes).map fun a =>
            ModularSquareRoot.sqrtMod
              ((ofBits x.2 % (ofBits (List.replicate x.2.length false ++ [true]) /
                (twoRITProgression (List.ofFn x.1.primes)).1.2)) *
                (twoRITProgression (List.ofFn x.1.primes)).1.2 +
                (twoRITProgression (List.ofFn x.1.primes)).1.1)
              a (twoRITProgression (List.ofFn x.1.primes)).2) %
          ((ofBits x.2 % (ofBits (List.replicate x.2.length false ++ [true]) /
            (twoRITProgression (List.ofFn x.1.primes)).1.2)) *
            (twoRITProgression (List.ofFn x.1.primes)).1.2 +
            (twoRITProgression (List.ofFn x.1.primes)).1.1) ≠ 0))
      encIn encBool := by
    have h := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' heval hcand) (.const 0))
    convert h using 1; funext x; simp
  unfold twoRITRandVerifier
  exact ComputableInPolyTime.bool_and' hc1 hc2

/-- **Theorem `th:squareRIT-coRP` Part 1 (`overview.tex:392-394`, `corp.tex:159-165`)**:
assuming `DirichletRiemannHypothesis` (the Generalized Riemann Hypothesis for Dirichlet
`L`-functions), the `2-RIT` problem `twoRITLanguage` belongs to `coRP` under the canonical binary
encoding `encTwoRITInstance`. -/
theorem twoRIT_mem_coRP_of_grh (hGRH : DirichletRiemannHypothesis) :
    twoRITLanguage ∈ coRP encTwoRITInstance := by
  classical
  obtain ⟨isPrime, hisPrime_poly, hisPrime_iff⟩ := mem_P.mp primes_mem_P
  obtain ⟨s₁, hs₁4, hprob_prime_fn⟩ := prop_density_corp_prime_prob_of_grh
  have hprob_prime : ∀ {s M b : ℕ},
      s₁ ≤ s → 0 < M → M ≤ 2 ^ (2 * s ^ 2) → b < M → Nat.Coprime b M →
        0 < (corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card ∧
        1 / (6 * (s : ℝ) ^ 3) ≤
          (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) /
            ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ) :=
    fun {s M b} => hprob_prime_fn hGRH (s := s) (M := M) (b := b)
  obtain ⟨s₂, hs₂4, hprob_div⟩ := prop_density_corp_div_norm_prob
  set S₀ : ℕ := max (max s₁ s₂) 8
  let p_rand : Polynomial ℕ := Polynomial.C 5 * (Polynomial.X + Polynomial.C (S₀ + 2)) ^ 3
  let q_succ : Polynomial ℕ := Polynomial.C 24 * (Polynomial.X + Polynomial.C (S₀ + 2)) ^ 3
  rw [mem_coRP]
  refine RPWithSuccess_subset_RP (ρ := fun n => 1 / ((q_succ.eval n : ℕ) : ℝ)) q_succ
    (fun n => ⟨?_, le_rfl⟩) ?_
  · dsimp only [q_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    positivity
  refine ⟨p_rand, twoRITRandVerifier isPrime,
    computableInPolyTime_twoRITRandVerifier hisPrime_poly, fun inst => ⟨?_, ?_⟩⟩
  · -- Completeness on `inst ∈ twoRITLanguageᶜ`: acceptance fraction `≥ 1 / (24 * s^3)`.
    intro hnotmem
    set n : ℕ := (encTwoRITInstance inst).length
    set s : ℕ := n + S₀ + 2
    have hs_eval : p_rand.eval n = 5 * s ^ 3 := by
      dsimp only [p_rand, s]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    have hq_eval : q_succ.eval n = 24 * s ^ 3 := by
      dsimp only [q_succ, s]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    have hs1_le : s₁ ≤ s := by have : s₁ ≤ S₀ := (le_max_left _ _).trans (le_max_left _ _); omega
    have hs2_le : s₂ ≤ s := by have : s₂ ≤ S₀ := (le_max_right _ _).trans (le_max_left _ _); omega
    have hs8 : 8 ≤ s := by have : 8 ≤ S₀ := le_max_right _ _; omega
    have hs4 : 4 ≤ s := by omega
    have hs_rit : ritSize inst.toRITInstance ≤ s := (twoRIT_ritSize_le inst).trans (by omega)
    let L : ℕ := 5 * s ^ 3
    let prog := twoRITProgression (List.ofFn inst.primes)
    let b : ℕ := prog.1.1
    let M : ℕ := prog.1.2
    let q : ℕ := prog.2
    have hspec := twoRITProgression_spec (L := List.ofFn inst.primes) (fun a ha => by
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact inst.isPrime i)
    obtain ⟨_, _, _, _, _, hb_lt_M, hcop_bM, hprime_prop⟩ := hspec
    have hM_pos : 0 < M := Nat.zero_lt_of_lt hb_lt_M
    have hM_le : M ≤ 2 ^ (2 * s ^ 2) := twoRITProgression_modulus_le hs4 hs_rit
    obtain ⟨N_val, hN_le, hN_pos_of, hdedup⟩ := twoRIT_dedup_norm_and_soundness inst hs4 hs_rit
    have hN_pos : 0 < N_val := hN_pos_of hnotmem
    -- Count good primes in `[0, Q * M)` where `Q = 2^L / M`.
    let Q : ℕ := 2 ^ L / M
    have hM_le_quarter : 4 * M ≤ 2 ^ L := by
      have hexp : 2 * s ^ 2 + 2 ≤ L := by
        dsimp only [L]
        have hs2_ge1 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s (by omega)
        have h8s2 : 8 * s ^ 2 ≤ s ^ 3 := by
          calc 8 * s ^ 2 ≤ s * s ^ 2 := Nat.mul_le_mul_right _ hs8
            _ = s ^ 3 := by ring
        omega
      calc 4 * M ≤ 4 * 2 ^ (2 * s ^ 2) := Nat.mul_le_mul_left 4 hM_le
        _ = 2 ^ (2 * s ^ 2 + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hexp
    have hQ_pos : 0 < Q := Nat.div_pos (by omega) hM_pos
    have hQM_le : Q * M ≤ 2 ^ L := by rw [mul_comm]; exact Nat.mul_div_le (2 ^ L) M
    have hQM_ge_half : 2 ^ L ≤ 2 * (Q * M) := by
      have hdiv : M * Q + 2 ^ L % M = 2 ^ L := Nat.div_add_mod (2 ^ L) M
      have hmod : 2 ^ L % M < M := Nat.mod_lt (2 ^ L) hM_pos
      have hQM_eq : M * Q = Q * M := mul_comm M Q
      have hM_le_QM : M ≤ Q * M := Nat.le_mul_of_pos_left M hQ_pos
      omega
    let Good : Finset ℕ := (Finset.range (Q * M)).filter
      fun p => p.Prime ∧ p ≡ b [MOD M] ∧ ¬ p ∣ N_val
    -- Every `(j, p) ∈ Finset.range M ×ˢ Good` yields a distinct accepted `L`-bit string `r`!
    have hcard_accept : M * Good.card ≤ acceptCount (twoRITRandVerifier isPrime) inst L := by
      let f : ℕ × ℕ → (Fin L → Bool) := fun jp =>
        if h : jp.1 * Q + jp.2 / M < 2 ^ L then
          (Cslib.BitString.equivFin L).symm ⟨jp.1 * Q + jp.2 / M, h⟩
        else fun _ => false
      have hmaps : ∀ jp ∈ (Finset.range M) ×ˢ Good,
          f jp ∈ Finset.univ.filter fun w : Fin L → Bool =>
            twoRITRandVerifier isPrime (inst, List.ofFn w) = true := by
        intro ⟨j, p⟩ hjp
        obtain ⟨hj, hp⟩ := Finset.mem_product.mp hjp
        have hj_lt : j < M := Finset.mem_range.mp hj
        obtain ⟨hp_lt, hp_p, hp_mod, hp_ndvd⟩ := Finset.mem_filter.mp hp
        have hk_lt : p / M < Q := (Nat.div_lt_iff_lt_mul hM_pos).mpr (Finset.mem_range.mp hp_lt)
        have hu_lt : j * Q + p / M < 2 ^ L := by
          have h1 : (j + 1) * Q ≤ M * Q := Nat.mul_le_mul_right Q hj_lt
          have h2 : j * Q + Q = (j + 1) * Q := by ring
          have h3 : M * Q = Q * M := mul_comm M Q
          omega
        have hofBits : ofBits (List.ofFn (f (j, p))) = j * Q + p / M := by
          simp only [f, hu_lt, ↓reduceDIte, ofBits_ofFn, Equiv.apply_symm_apply]
        have hcand_eq : (ofBits (List.ofFn (f (j, p))) % Q) * M + b = p := by
          rw [hofBits, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk_lt]
          have hpm : p % M = b := by
            change p % M = b % M at hp_mod
            rwa [Nat.mod_eq_of_lt hb_lt_M] at hp_mod
          have hdm := Nat.div_add_mod p M
          rw [hpm, mul_comm] at hdm
          exact hdm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [twoRITRandVerifier, List.length_ofFn, ofBits_replicate_false_append_true,
          Bool.and_eq_true, decide_eq_true_eq]
        change isPrime ((ofBits (List.ofFn (f (j, p))) % Q) * M + b) = true ∧
          evalArithCircuitMod ((ofBits (List.ofFn (f (j, p))) % Q) * M + b)
            ⟨inst.numVars, inst.circuit⟩
            ((List.ofFn inst.primes).map fun a =>
              ModularSquareRoot.sqrtMod ((ofBits (List.ofFn (f (j, p))) % Q) * M + b) a q) %
            ((ofBits (List.ofFn (f (j, p))) % Q) * M + b) ≠ 0
        rw [hcand_eq]
        refine ⟨(hisPrime_iff p).mp hp_p, ?_⟩
        intro hzero
        obtain ⟨hp8, _, hroots_ok⟩ := hprime_prop p hp_p hp_mod
        exact hp_ndvd ((hdedup p q hp_p hp8 hroots_ok).2 hzero)
      have hinj : Set.InjOn f ((Finset.range M ×ˢ Good : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨j₁, p₁⟩ h1 ⟨j₂, p₂⟩ h2 heq
        obtain ⟨hj1, hp1⟩ := Finset.mem_product.mp h1
        obtain ⟨hj2, hp2⟩ := Finset.mem_product.mp h2
        have hj1_lt : j₁ < M := Finset.mem_range.mp hj1
        have hj2_lt : j₂ < M := Finset.mem_range.mp hj2
        obtain ⟨hp1_lt, _, hp1_mod, _⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2_lt, _, hp2_mod, _⟩ := Finset.mem_filter.mp hp2
        have hk1_lt : p₁ / M < Q := (Nat.div_lt_iff_lt_mul hM_pos).mpr (Finset.mem_range.mp hp1_lt)
        have hk2_lt : p₂ / M < Q := (Nat.div_lt_iff_lt_mul hM_pos).mpr (Finset.mem_range.mp hp2_lt)
        have hu1_lt : j₁ * Q + p₁ / M < 2 ^ L := by
          have ha1 : (j₁ + 1) * Q ≤ M * Q := Nat.mul_le_mul_right Q hj1_lt
          have ha2 : j₁ * Q + Q = (j₁ + 1) * Q := by ring
          have ha3 : M * Q = Q * M := mul_comm M Q
          omega
        have hu2_lt : j₂ * Q + p₂ / M < 2 ^ L := by
          have hb1 : (j₂ + 1) * Q ≤ M * Q := Nat.mul_le_mul_right Q hj2_lt
          have hb2 : j₂ * Q + Q = (j₂ + 1) * Q := by ring
          have hb3 : M * Q = Q * M := mul_comm M Q
          omega
        have hval_eq : j₁ * Q + p₁ / M = j₂ * Q + p₂ / M := by
          have h := congrArg (fun w => ofBits (List.ofFn w)) heq
          simpa only [f, hu1_lt, hu2_lt, ↓reduceDIte, ofBits_ofFn, Equiv.apply_symm_apply] using h
        have hk_eq : p₁ / M = p₂ / M := by
          have hm := congrArg (· % Q) hval_eq
          rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hk1_lt, Nat.mod_eq_of_lt hk2_lt] at hm
        have hj_eq : j₁ = j₂ := by
          have hqeq : j₁ * Q = j₂ * Q := by omega
          exact Nat.eq_of_mul_eq_mul_right hQ_pos hqeq
        have hp_eq : p₁ = p₂ := by
          have hm1 : p₁ % M = b := by
            change p₁ % M = b % M at hp1_mod; rwa [Nat.mod_eq_of_lt hb_lt_M] at hp1_mod
          have hm2 : p₂ % M = b := by
            change p₂ % M = b % M at hp2_mod; rwa [Nat.mod_eq_of_lt hb_lt_M] at hp2_mod
          have hd1 := Nat.div_add_mod p₁ M; have hd2 := Nat.div_add_mod p₂ M
          rw [← hd1, ← hd2, hk_eq, hm1, hm2]
        exact Prod.ext hj_eq hp_eq
      have hcard := Finset.card_le_card_of_injOn f hmaps hinj
      simpa only [Finset.card_product, Finset.card_range, acceptCount] using hcard
    -- Lower-bound `Good.card` via `prop_density_corp_prime_prob_of_grh` and
    -- `prop_density_corp_div_norm_prob`.
    have hprime_prob := (hprob_prime hs1_le hM_pos hM_le hb_lt_M hcop_bM).2
    have hdiv_prob := hprob_div hs2_le hM_pos hM_le hcop_bM hN_pos hN_le
    obtain ⟨hpi_pos, hbad_ratio⟩ := hdiv_prob
    set piCnt : ℕ := primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3))
    have hceil_eq : Nat.ceil ((2 : ℝ) ^ (5 * s ^ 3)) = 2 ^ L := by
      exact_mod_cast Nat.ceil_natCast (2 ^ L)
    let AllP : Finset ℕ := (Finset.range (2 ^ L)).filter fun p => p.Prime ∧ p ≡ b [MOD M]
    let BadP : Finset ℕ := (Finset.range (2 ^ L)).filter
      fun p => p.Prime ∧ p ≡ b [MOD M] ∧ p ∣ N_val
    let GoodAll : Finset ℕ := (Finset.range (2 ^ L)).filter
      fun p => p.Prime ∧ p ≡ b [MOD M] ∧ ¬ p ∣ N_val
    have hAllP_card : AllP.card = piCnt := by
      dsimp only [piCnt, AllP]; rw [primesInAPCount_eq_card, hceil_eq]
    have hsplit_all : GoodAll.card + BadP.card = piCnt := by
      rw [← hAllP_card]
      have hun : GoodAll ∪ BadP = AllP := by
        ext p
        simp only [GoodAll, BadP, AllP, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hd : p ∣ N_val
          · exact Or.inr ⟨h1, h2, h3, hd⟩
          · exact Or.inl ⟨h1, h2, h3, hd⟩
      have hdisj : Disjoint GoodAll BadP :=
        Finset.disjoint_left.mpr fun p h1 h2 =>
          (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.2
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    have hGood_diff : GoodAll.card ≤ Good.card + 1 := by
      have hsub : GoodAll ⊆ Good ∪ {Q * M + b} := by
        intro p hp
        obtain ⟨hp_lt, hp_p, hp_mod, hp_ndvd⟩ := Finset.mem_filter.mp hp
        by_cases hlt : p < Q * M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
            hp_p, hp_mod, hp_ndvd⟩)
        · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
          have hpm : p % M = b := by
            change p % M = b % M at hp_mod; rwa [Nat.mod_eq_of_lt hb_lt_M] at hp_mod
          have hdiv_ge : Q ≤ p / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
          have hdiv_le : p / M ≤ Q := Nat.div_le_div_right (Finset.mem_range.mp hp_lt).le
          have hdiv_eq : p / M = Q := by omega
          have hdm := Nat.div_add_mod p M
          rw [hdiv_eq, hpm, mul_comm] at hdm
          exact hdm.symm
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (by simp only [Finset.card_singleton, le_refl]))
    have hsample_ge_Q : (Q : ℝ) ≤ ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ) := by
      have h1 := (card_filter_modEq_bounds (N := 2 ^ L) hM_pos hb_lt_M).1
      have h2 : corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3)) =
          (Finset.range (2 ^ L)).filter fun p => p ≡ b [MOD M] := by
        rw [corpSampleSet_eq_filter, hceil_eq]
      rw [h2]; exact_mod_cast h1
    have hpi_ge_Q : (1 / (6 * (s : ℝ) ^ 3)) * (Q : ℝ) ≤ (piCnt : ℝ) := by
      have hcard_pos : 0 < (corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card := by
        have : (0 : ℝ) < ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ) :=
          lt_of_lt_of_le (Nat.cast_pos.mpr hQ_pos) hsample_ge_Q
        exact_mod_cast this
      have h1 := (le_div_iff₀ (Nat.cast_pos.mpr hcard_pos)).mp hprime_prob
      exact (mul_le_mul_of_nonneg_left hsample_ge_Q (by positivity)).trans h1
    have hBad_le_quarter : (BadP.card : ℝ) ≤ (1 / 4 : ℝ) * (piCnt : ℝ) := by
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr hpi_pos)).mp hbad_ratio
      have hpow_le : (2 : ℝ) ^ (-((s ^ 3 : ℕ) : ℤ)) ≤ 1 / 4 := by
        rw [zpow_neg, zpow_natCast, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num]
        have hs3_ge2 : 2 ≤ s ^ 3 :=
          le_trans (by omega : 2 ≤ s) (Nat.le_self_pow (by omega : 3 ≠ 0) s)
        exact inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) hs3_ge2)
      exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
    have hpi_ge4 : (4 : ℝ) ≤ (piCnt : ℝ) := by
      have hQ_ge : 24 * (s : ℝ) ^ 3 ≤ (Q : ℝ) := by
        have h1 : 24 * s ^ 3 * M ≤ 2 ^ L := by
          have hs_pow : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
          have h24 : 24 * s ^ 3 ≤ 2 ^ (3 * s + 5) := by
            calc 24 * s ^ 3 ≤ 32 * (s * s * s) := by ring_nf; omega
              _ ≤ 2 ^ 5 * (2 ^ s * 2 ^ s * 2 ^ s) :=
                  Nat.mul_le_mul_left 32 (Nat.mul_le_mul (Nat.mul_le_mul hs_pow hs_pow) hs_pow)
              _ = 2 ^ (3 * s + 5) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
          have hexp : 3 * s + 5 + 2 * s ^ 2 ≤ L := by
            dsimp only [L]
            have h8s2 : 8 * s ^ 2 ≤ s ^ 3 := by
              calc 8 * s ^ 2 ≤ s * s ^ 2 := Nat.mul_le_mul_right _ hs8
                _ = s ^ 3 := by ring
            have h8s : 8 * s ≤ s ^ 2 := by
              calc 8 * s ≤ s * s := Nat.mul_le_mul_right _ hs8
                _ = s ^ 2 := by ring
            omega
          calc 24 * s ^ 3 * M ≤ 2 ^ (3 * s + 5) * 2 ^ (2 * s ^ 2) := Nat.mul_le_mul h24 hM_le
            _ = 2 ^ (3 * s + 5 + 2 * s ^ 2) := (pow_add _ _ _).symm
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hexp
        exact_mod_cast (Nat.le_div_iff_mul_le hM_pos).mpr h1
      have hmul := mul_le_mul_of_nonneg_left hQ_ge (by positivity : (0 : ℝ) ≤ 1 / (6 * (s : ℝ) ^ 3))
      have h4eq : 1 / (6 * (s : ℝ) ^ 3) * (24 * (s : ℝ) ^ 3) = 4 := by
        calc 1 / (6 * (s : ℝ) ^ 3) * (24 * (s : ℝ) ^ 3)
            = 4 * ((6 * (s : ℝ) ^ 3) / (6 * (s : ℝ) ^ 3)) := by ring
          _ = 4 := by rw [div_self (by positivity), mul_one]
      linarith
    have hGood_ge : (1 / 2 : ℝ) * (piCnt : ℝ) ≤ (Good.card : ℝ) := by
      have h1 : (GoodAll.card : ℝ) + (BadP.card : ℝ) = (piCnt : ℝ) := by exact_mod_cast hsplit_all
      have h2 : (GoodAll.card : ℝ) ≤ (Good.card : ℝ) + 1 := by exact_mod_cast hGood_diff
      linarith
    dsimp only
    rw [hs_eval, hq_eval]
    have hQM_r : (2 : ℝ) ^ L ≤ 2 * ((M : ℝ) * (Q : ℝ)) := by
      have : 2 ^ L ≤ 2 * (M * Q) := by rw [mul_comm M Q]; exact hQM_ge_half
      exact_mod_cast this
    have hacc_r : (M : ℝ) * (Good.card : ℝ) ≤
        (acceptCount (twoRITRandVerifier isPrime) inst L : ℝ) := by exact_mod_cast hcard_accept
    calc 1 / (((24 * s ^ 3 : ℕ) : ℝ)) * (2 : ℝ) ^ L
        ≤ 1 / (24 * (s : ℝ) ^ 3) * (2 * ((M : ℝ) * (Q : ℝ))) := by
            push_cast; exact mul_le_mul_of_nonneg_left hQM_r (by positivity)
      _ = (M : ℝ) * ((1 / 2 : ℝ) * ((1 / (6 * (s : ℝ) ^ 3)) * (Q : ℝ))) := by ring
      _ ≤ (M : ℝ) * ((1 / 2 : ℝ) * (piCnt : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi_ge_Q (by norm_num))
              (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (Good.card : ℝ) :=
            mul_le_mul_of_nonneg_left hGood_ge (Nat.cast_nonneg M)
      _ ≤ (acceptCount (twoRITRandVerifier isPrime) inst L : ℝ) := hacc_r
  · -- Zero false positives on `inst ∈ twoRITLanguage`: no random string is accepted.
    intro hmem
    have hmem' : inst ∈ twoRITLanguage := by simpa using hmem
    intro r
    simp only [Bool.eq_false_iff, ne_eq, twoRITRandVerifier, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨hp_b, heval_ne⟩
    set prog := twoRITProgression (List.ofFn inst.primes)
    set cand := (ofBits (List.ofFn r) % (ofBits (List.replicate (List.ofFn r).length false ++
        [true]) / prog.1.2)) * prog.1.2 + prog.1.1
    have hp : cand.Prime := (hisPrime_iff cand).mpr hp_b
    have hspec := twoRITProgression_spec (L := List.ofFn inst.primes) (fun a ha => by
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact inst.isPrime i)
    obtain ⟨_, _, _, _, _, _, _, hprime_prop⟩ := hspec
    have hmod : cand ≡ prog.1.1 [MOD prog.1.2] := by
      change cand % prog.1.2 = prog.1.1 % prog.1.2
      dsimp only [cand]
      rw [Nat.mul_add_mod_self_right]
    obtain ⟨hp8, _, hroots_ok⟩ := hprime_prop cand hp hmod
    set s : ℕ := max 4 (ritSize inst.toRITInstance)
    obtain ⟨_, _, _, hdedup⟩ := twoRIT_dedup_norm_and_soundness inst (le_max_left _ _)
      (le_max_right _ _)
    exact heval_ne ((hdedup cand prog.2 hp hp8 hroots_ok).1 hmem')

/-! ### 6. Theorem `th:squareRIT-coRP` Part 2: `2-RIT ∈ coNP` unconditionally -/

/-- Nondeterministic polynomial-time checker for `twoRITLanguageᶜ` (unconditional). -/
private def twoRITNonZeroCheck (isPrime : ℕ → Bool) (x : TwoRITInstance × ℕ) : Bool :=
  let inst := x.1
  let p := x.2
  let primesL := List.ofFn inst.primes
  let prog := twoRITProgression primesL
  let b := prog.1.1
  let M := prog.1.2
  let q := prog.2
  let roots := primesL.map fun a => ModularSquareRoot.sqrtMod p a q
  isPrime p && decide (p % M = b) &&
    decide (evalArithCircuitMod p ⟨inst.numVars, inst.circuit⟩ roots % p ≠ 0)

private lemma computableInPolyTime_twoRITNonZeroCheck {isPrime : ℕ → Bool}
    (hisPrime : ComputableInPolyTime isPrime encNat encBool) :
    ComputableInPolyTime (twoRITNonZeroCheck isPrime)
      (encPair encTwoRITInstance encNat) encBool := by
  let encIn := encPair encTwoRITInstance encNat
  have hinst := ComputableInPolyTime.fst encTwoRITInstance encNat
  have hp := ComputableInPolyTime.snd encTwoRITInstance encNat
  let unpackTwo : TwoRITInstance → (Σ k, AlgebraicCircuit k) × List ℕ :=
    fun inst => (⟨inst.numVars, inst.circuit⟩, List.ofFn inst.primes)
  have hunpack : ComputableInPolyTime unpackTwo encTwoRITInstance
      (encPair encAlgebraicCircuit (encList encNat)) :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hcirc : ComputableInPolyTime
      (fun x : TwoRITInstance × ℕ =>
        (⟨x.1.numVars, x.1.circuit⟩ : Σ k, AlgebraicCircuit k))
      encIn encAlgebraicCircuit :=
    ((ComputableInPolyTime.fst encAlgebraicCircuit (encList encNat)).comp hunpack).comp hinst
  have hprimes : ComputableInPolyTime
      (fun x : TwoRITInstance × ℕ => List.ofFn x.1.primes)
      encIn (encList encNat) :=
    ((ComputableInPolyTime.snd encAlgebraicCircuit (encList encNat)).comp hunpack).comp hinst
  have hprog := computableInPolyTime_twoRITProgression.comp hprimes
  have hb : ComputableInPolyTime
      (fun x : TwoRITInstance × ℕ => (twoRITProgression (List.ofFn x.1.primes)).1.1)
      encIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp hprog)
  have hM : ComputableInPolyTime
      (fun x : TwoRITInstance × ℕ => (twoRITProgression (List.ofFn x.1.primes)).1.2)
      encIn encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp hprog)
  have hq : ComputableInPolyTime
      (fun x : TwoRITInstance × ℕ => (twoRITProgression (List.ofFn x.1.primes)).2)
      encIn encNat :=
    (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp hprog
  have hsqrt_step : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => ModularSquareRoot.sqrtMod p.1.1 p.2 p.1.2)
      (encPair (encPair encNat encNat) encNat) encNat :=
    ModularSquareRoot.computableInPolyTime_sqrtMod
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _))
  have hroots := ComputableInPolyTime.mapWith hsqrt_step (hp.prod hq) hprimes
  have hc1 := hisPrime.comp hp
  have hc2 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' hp hM) hb
  have heval := computableInPolyTime_evalArithCircuitMod.comp (hp.prod (hcirc.prod hroots))
  have hc3 : ComputableInPolyTime
      (fun x : TwoRITInstance × ℕ =>
        decide (evalArithCircuitMod x.2 ⟨x.1.numVars, x.1.circuit⟩
          ((List.ofFn x.1.primes).map fun a =>
            ModularSquareRoot.sqrtMod x.2 a (twoRITProgression (List.ofFn x.1.primes)).2) %
          x.2 ≠ 0))
      encIn encBool := by
    have h := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' heval hp) (.const 0))
    convert h using 1; funext x; simp
  unfold twoRITNonZeroCheck
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3

/-- **Theorem `th:squareRIT-coRP` Part 2 (`overview.tex:392-394`, `corp.tex:167-170`,
unconditional)**: without any unproven assumption, the `2-RIT` problem `twoRITLanguage` belongs
to `coNP` under the canonical binary encoding `encTwoRITInstance`. -/
theorem twoRIT_mem_coNP : twoRITLanguage ∈ coNP encTwoRITInstance := by
  classical
  obtain ⟨isPrime, hisPrime_poly, hisPrime_iff⟩ := mem_P.mp primes_mem_P
  obtain ⟨s₃, hs₃4, hpi_gt⟩ := exists_primesInAPCount_two_pow_3s3_gt
  let p_wit : Polynomial ℕ := Polynomial.C 3 * (Polynomial.X + Polynomial.C (s₃ + 4)) ^ 3
  rw [mem_coNP]
  refine mem_NP_of_check (p := p_wit) Decoder.nat
    (computableInPolyTime_twoRITNonZeroCheck hisPrime_poly) ?_ ?_
  · -- Soundness.
    intro inst p hacc
    simp only [twoRITNonZeroCheck, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨hp_b, hmod_eq⟩, heval_ne⟩ := hacc
    have hp : p.Prime := (hisPrime_iff p).mpr hp_b
    set prog := twoRITProgression (List.ofFn inst.primes)
    have hspec := twoRITProgression_spec (L := List.ofFn inst.primes) (fun a ha => by
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact inst.isPrime i)
    obtain ⟨_, _, _, _, _, hb_lt_M, _, hprime_prop⟩ := hspec
    have hmod : p ≡ prog.1.1 [MOD prog.1.2] := by
      change p % prog.1.2 = prog.1.1 % prog.1.2
      rw [hmod_eq, Nat.mod_eq_of_lt hb_lt_M]
    obtain ⟨hp8, _, hroots_ok⟩ := hprime_prop p hp hmod
    set s : ℕ := max 4 (ritSize inst.toRITInstance)
    obtain ⟨_, _, _, hdedup⟩ := twoRIT_dedup_norm_and_soundness inst (le_max_left _ _)
      (le_max_right _ _)
    intro hmem
    exact heval_ne ((hdedup p prog.2 hp hp8 hroots_ok).1 hmem)
  · -- Completeness (unconditional via `exists_primesInAPCount_two_pow_3s3_gt`).
    intro inst hnotmem
    set s : ℕ := (encTwoRITInstance inst).length + s₃ + 4
    have hs3_le : s₃ ≤ s := by omega
    have hs4 : 4 ≤ s := by omega
    have hs_rit : ritSize inst.toRITInstance ≤ s := (twoRIT_ritSize_le inst).trans (by omega)
    set prog := twoRITProgression (List.ofFn inst.primes)
    let b : ℕ := prog.1.1
    let M : ℕ := prog.1.2
    let q : ℕ := prog.2
    have hspec := twoRITProgression_spec (L := List.ofFn inst.primes) (fun a ha => by
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact inst.isPrime i)
    obtain ⟨_, _, _, _, _, hb_lt_M, hcop_bM, hprime_prop⟩ := hspec
    have hM_pos : 0 < M := Nat.zero_lt_of_lt hb_lt_M
    have hM_le : M ≤ 2 ^ (2 * s ^ 2) := twoRITProgression_modulus_le hs4 hs_rit
    obtain ⟨N_val, hN_le, hN_pos_of, hdedup⟩ := twoRIT_dedup_norm_and_soundness inst hs4 hs_rit
    have hN_pos : 0 < N_val := hN_pos_of hnotmem
    have hcnt_gt : 2 ^ (s ^ 3) < primesInAPCount M b ((2 : ℝ) ^ (3 * s ^ 3)) :=
      hpi_gt hs3_le hM_pos hM_le hcop_bM
    have hceil_eq : Nat.ceil ((2 : ℝ) ^ (3 * s ^ 3)) = 2 ^ (3 * s ^ 3) := by
      exact_mod_cast Nat.ceil_natCast (2 ^ (3 * s ^ 3))
    let Pset : Finset ℕ := (Finset.range (2 ^ (3 * s ^ 3))).filter
      fun p => p.Prime ∧ p ≡ b [MOD M]
    have hPset_card : 2 ^ (s ^ 3) < Pset.card := by
      simpa only [primesInAPCount_eq_card, hceil_eq] using hcnt_gt
    have hN_pf_le : N_val.primeFactors.card ≤ 2 ^ (s ^ 3) :=
      card_primeFactors_le_of_le_two_pow hN_pos hN_le
    have hdiff_ne : (Pset \ N_val.primeFactors).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨p, hp_mem⟩ := hdiff_ne
    obtain ⟨hp_in, hp_notN⟩ := Finset.mem_sdiff.mp hp_mem
    obtain ⟨hp_lt, hp_p, hp_mod⟩ := Finset.mem_filter.mp hp_in
    have hp_ndvd : ¬ p ∣ N_val := fun hdvd =>
      hp_notN (Nat.mem_primeFactors.mpr ⟨hp_p, hdvd, hN_pos.ne'⟩)
    obtain ⟨hp8, _, hroots_ok⟩ := hprime_prop p hp_p hp_mod
    refine ⟨p, ?_, ?_⟩
    · simp only [twoRITNonZeroCheck, Bool.and_eq_true, decide_eq_true_eq]
      have hmod_eq : p % M = b := by
        change p % M = b % M at hp_mod
        rwa [Nat.mod_eq_of_lt hb_lt_M] at hp_mod
      refine ⟨⟨(hisPrime_iff p).mp hp_p, hmod_eq⟩, fun hzero => ?_⟩
      exact hp_ndvd ((hdedup p q hp_p hp8 hroots_ok).2 hzero)
    · rw [length_encNat_eq_size]
      have hp_bits : p.size ≤ 3 * s ^ 3 :=
        Nat.size_le.mpr (Finset.mem_range.mp hp_lt)
      refine hp_bits.trans ?_
      dsimp only [p_wit, s]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      have : (encTwoRITInstance inst).length + s₃ + 4 =
        (encTwoRITInstance inst).length + (s₃ + 4) :=
        by omega
      rw [this]

/-! ### 7. Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Unconditional non-degenerate witnesses establishing that `ritLanguage`, `ritLanguageᶜ`,
`CoprimeRITSpec`, `twoRITLanguage`, and `twoRITLanguageᶜ` are all inhabited by genuine multi-input
radical circuits (with `k = 2` distinct coprime primes `2` and `3`). -/
theorem rit_and_twoRIT_nondegenerate_witnesses :
    (∃ inst : RITInstance, inst.numVars = 2 ∧ CoprimeRITSpec inst ∧ inst ∈ ritLanguage) ∧
    (∃ inst : RITInstance, inst.numVars = 2 ∧ CoprimeRITSpec inst ∧ inst ∉ ritLanguage) ∧
    (∃ inst : TwoRITInstance, inst.numVars = 2 ∧ inst ∈ twoRITLanguage) ∧
    (∃ inst : TwoRITInstance, inst.numVars = 2 ∧ inst ∉ twoRITLanguage) := by
  -- Circuits computing `x₀^2 + x₁^2 - 5` (vanishes at `(√2, √3)`) and `x₀^2 + x₁^2 - 7` (`= -2 ≠
  -- 0`).
  let I : Interpretation (arithSignature ℤ) ℝ := arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)
  let p0 : Program (arithSignature ℤ) 2 0 := .empty
  let p1 := p0.gate ⟨(ArithOp.mul : ArithOp ℤ), ![Wire.input 0, Wire.input 0]⟩
  let p2 := p1.gate ⟨(ArithOp.mul : ArithOp ℤ), ![Wire.input 1, Wire.input 1]⟩
  let p3 := p2.gate ⟨(ArithOp.add : ArithOp ℤ), ![Wire.gate 0, Wire.gate 1]⟩
  let p4z := p3.gate ⟨(ArithOp.const (-5) : ArithOp ℤ), Fin.elim0⟩
  let pZero : Program (arithSignature ℤ) 2 5 :=
    p4z.gate ⟨(ArithOp.add : ArithOp ℤ), ![Wire.gate 2, Wire.gate 3]⟩
  let cZero : AlgebraicCircuit 2 := ⟨pZero, fun _ => Wire.gate 4⟩
  let p4n := p3.gate ⟨(ArithOp.const (-7) : ArithOp ℤ), Fin.elim0⟩
  let pNonZero : Program (arithSignature ℤ) 2 5 :=
    p4n.gate ⟨(ArithOp.add : ArithOp ℤ), ![Wire.gate 2, Wire.gate 3]⟩
  let cNonZero : AlgebraicCircuit 2 := ⟨pNonZero, fun _ => Wire.gate 4⟩
  let primes23 : Fin 2 → ℕ := ![2, 3]
  have hpr : ∀ i : Fin 2, (primes23 i).Prime := fun i => by
    fin_cases i <;> [exact Nat.prime_two; exact Nat.prime_three]
  let twoZero : TwoRITInstance := ⟨2, cZero, primes23, hpr⟩
  let twoNonZero : TwoRITInstance := ⟨2, cNonZero, primes23, hpr⟩
  have hcop23 : CoprimeRITSpec twoZero.toRITInstance := by
    refine ⟨fun i => (hpr i).pos, fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change Nat.Coprime 2 3; decide
      · change Nat.Coprime 3 2; decide
      · exact absurd rfl hij
    · exact irreducible_X_sq_sub_prime_rat (hpr i)
  have hcop23' : CoprimeRITSpec twoNonZero.toRITInstance := hcop23
  let x : Fin 2 → ℝ := fun i => Real.sqrt (primes23 i)
  have hg0 : p1.eval I x 0 = x 0 * x 0 := by
    change p1.eval I x (Fin.last 0) = _; rw [Program.eval_gate_last]; rfl
  have hg1 : p2.eval I x 1 = x 1 * x 1 := by
    change p2.eval I x (Fin.last 1) = _; rw [Program.eval_gate_last]; rfl
  have hg20 : p2.eval I x 0 = x 0 * x 0 := by
    change p2.eval I x (0 : Fin 1).castSucc = _; rw [Program.eval_gate_castSucc]; exact hg0
  have hg3 : p3.eval I x 2 = x 0 * x 0 + x 1 * x 1 := by
    change p3.eval I x (Fin.last 2) = _; rw [Program.eval_gate_last]
    change p2.eval I x 0 + p2.eval I x 1 = _; rw [hg20, hg1]
  have h2 : x 0 * x 0 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : x 1 * x 1 = 3 := Real.mul_self_sqrt (by norm_num)
  have heval_zero : circuitEval cZero x = 0 := by
    have h42 : p4z.eval I x 2 = x 0 * x 0 + x 1 * x 1 := by
      change p4z.eval I x (2 : Fin 3).castSucc = _; rw [Program.eval_gate_castSucc]; exact hg3
    have h43 : p4z.eval I x 3 = ((-5 : ℤ) : ℝ) := by
      change p4z.eval I x (Fin.last 3) = _; rw [Program.eval_gate_last]; rfl
    have h5 : pZero.eval I x 4 = x 0 * x 0 + x 1 * x 1 + ((-5 : ℤ) : ℝ) := by
      change pZero.eval I x (Fin.last 4) = _; rw [Program.eval_gate_last]
      change p4z.eval I x 2 + p4z.eval I x 3 = _; rw [h42, h43]
    change pZero.eval I x 4 = 0
    rw [h5, h2, h3]; norm_num
  have heval_nz : circuitEval cNonZero x ≠ 0 := by
    have h42 : p4n.eval I x 2 = x 0 * x 0 + x 1 * x 1 := by
      change p4n.eval I x (2 : Fin 3).castSucc = _; rw [Program.eval_gate_castSucc]; exact hg3
    have h43 : p4n.eval I x 3 = ((-7 : ℤ) : ℝ) := by
      change p4n.eval I x (Fin.last 3) = _; rw [Program.eval_gate_last]; rfl
    have h5 : pNonZero.eval I x 4 = x 0 * x 0 + x 1 * x 1 + ((-7 : ℤ) : ℝ) := by
      change pNonZero.eval I x (Fin.last 4) = _; rw [Program.eval_gate_last]
      change p4n.eval I x 2 + p4n.eval I x 3 = _; rw [h42, h43]
    change pNonZero.eval I x 4 ≠ 0
    rw [h5, h2, h3]; norm_num
  refine ⟨⟨twoZero.toRITInstance, rfl, hcop23, (mem_twoRITLanguage_iff twoZero).mp heval_zero⟩,
    ⟨twoNonZero.toRITInstance, rfl, hcop23', fun h => heval_nz ((mem_twoRITLanguage_iff _).mpr h)⟩,
    ⟨twoZero, rfl, heval_zero⟩,
    ⟨twoNonZero, rfl, heval_nz⟩⟩

end Papers.arxiv_2202_07961

end
