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
public import Papers.arxiv_2202_07961.Defs
public import Papers.arxiv_2202_07961.Algorithms

import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2202_07961.Bounds
import Papers.arxiv_2202_07961.EffectiveChebotarev
import Papers.arxiv_2202_07961.GaloisRadical
import Papers.arxiv_2202_07961.Reduction
import Papers.arxiv_2202_07961.ReductionPolyTime
import Papers.arxiv_2202_07961.SplittingPrimes
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Complexity Bound `RIT ∈ coNP` under ERH (`arXiv:2202.07961`)

This module proves the headline `coNP` theorem for general Radical Identity Testing from Section 3
of N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical
Expressions"* (`arXiv:2202.07961`), together with shared encoding-length and modular-circuit
helpers reused by the `2-RIT` complexity proofs in `Complexity.lean`:

- `rit_mem_coNP_of_erh` (Theorem `th:rit-conp`, `overview.tex:253`, `conp.tex:328`):
  assuming `DedekindRiemannHypothesis K` for every number field `K` (the Extended Riemann
  Hypothesis for Dedekind zeta functions), `ritLanguage ∈ coNP encRITInstance`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`);
`DedekindRiemannHypothesis` is an explicit `Prop` hypothesis. All declarations live inside
`namespace Papers.arxiv_2202_07961`.
-/

public section

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM Polynomial NumberField
open scoped BigOperators NumberField

namespace Papers.arxiv_2202_07961

/-! ### 1. Encoding-length, circuit-renaming, and modular-evaluation helpers -/

private lemma size_programConstMax_le_length_encList {k m : ℕ}
    (p : Program (arithSignature ℤ) k m) :
    Nat.size (programConstMax p) ≤
      (encList (Circuit.encGate encArithOpInt) p.code).length + 1 := by
  induction p with
  | empty =>
      simp [programConstMax_empty]
  | gate p' line ih =>
      rw [Program.code_gate, encList_append, List.length_append]
      have hgate_len : (encList (Circuit.encGate encArithOpInt) [line.code]).length =
          2 * (Circuit.encGate encArithOpInt line.code).length + 1 := by
        simp [encList_cons, encList_nil, length_frame]
      rw [programConstMax_gate]
      cases h : line.op with
      | add =>
          dsimp only; omega
      | mul =>
          dsimp only; omega
      | const c =>
          dsimp only
          have hop_len : c.natAbs.size + 2 ≤
              (Circuit.encGate encArithOpInt line.code).length := by
            have h1 : (encArithOpInt line.code.1).length ≤
                (Circuit.encGate encArithOpInt line.code).length :=
              length_le_encPair_left encArithOpInt (encList encNat) line.code
            have h2 : line.code.1 = ArithOp.const c := by simp [Line.code_fst, h]
            rw [h2, encArithOpInt_const, List.length_cons, length_encIntBin] at h1
            omega
          rcases max_choice (programConstMax p') c.natAbs with hmax | hmax <;> rw [hmax]
          · omega
          · omega

private lemma size_circuitConstMax_le_length_encAlgebraicCircuit {k : ℕ} (C : AlgebraicCircuit k) :
    Nat.size (circuitConstMax C) ≤ (encAlgebraicCircuit ⟨k, C⟩).length := by
  have h1 := size_programConstMax_le_length_encList C.program
  have h2 : (encList (Circuit.encGate encArithOpInt) C.program.code).length + 1 ≤
      (encAlgebraicCircuit ⟨k, C⟩).length := by
    change _ ≤ (Circuit.encCircuit encArithOpInt 1 ⟨k, C⟩).length
    rw [Circuit.encCircuit_apply, length_encPair, Circuit.encCode, length_encPair]
    change _ ≤ 2 * (encUnary k).length + 1 +
      (2 * (encList (Circuit.encGate encArithOpInt) C.program.code).length + 1 +
        (encList encNat C.code.2).length)
    omega
  exact h1.trans h2

private lemma sup_size_le_length_encList {k : ℕ} (f : Fin k → ℕ) :
    (Finset.univ.sup fun i : Fin k => Nat.size (f i)) ≤ (encList encNat (List.ofFn f)).length := by
  refine Finset.sup_le fun i _ => ?_
  have hmem : (encNat (f i)).length ∈ (List.ofFn f).map (fun a => (encNat a).length) :=
    List.mem_map.mpr ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
  have hle_sum : (encNat (f i)).length ≤ ((List.ofFn f).map fun a => (encNat a).length).sum :=
    List.le_sum_of_mem hmem
  rw [← length_encNat_eq_size]
  exact hle_sum.trans (sum_length_le_length_encList encNat (List.ofFn f))

private lemma le_length_encAlgebraicCircuit {k : ℕ} (C : AlgebraicCircuit k) :
    k ≤ (encAlgebraicCircuit ⟨k, C⟩).length := by
  change k ≤ (Circuit.encCircuit encArithOpInt 1 ⟨k, C⟩).length
  rw [Circuit.encCircuit_apply, length_encPair]
  change k ≤ 2 * (encUnary k).length + 1 + (Circuit.encCode encArithOpInt C.code).length
  rw [encUnary_apply, List.length_replicate]
  omega

private lemma size_le_length_encAlgebraicCircuit {k : ℕ} (C : AlgebraicCircuit k) :
    C.size ≤ (encAlgebraicCircuit ⟨k, C⟩).length := by
  have h1 : C.code.1.length ≤ (encList (Circuit.encGate encArithOpInt) C.code.1).length :=
    SizedListEncoding.length_le (encA := Circuit.encGate encArithOpInt)
      (encL := encList (Circuit.encGate encArithOpInt)) _
  rw [Circuit.length_code_fst] at h1
  change C.size ≤ (Circuit.encCircuit encArithOpInt 1 ⟨k, C⟩).length
  rw [Circuit.encCircuit_apply, length_encPair, Circuit.encCode, length_encPair]
  change C.size ≤ 2 * (encUnary k).length + 1 +
    (2 * (encList (Circuit.encGate encArithOpInt) C.code.1).length + 1 +
      (encList encNat C.code.2).length)
  omega

/-- The size metric `ritSize inst` is bounded by the canonical binary encoding length
`(encRITInstance inst).length`. -/
lemma ritSize_le_length_encRITInstance (inst : RITInstance) :
    ritSize inst ≤ (encRITInstance inst).length := by
  have hlen_enc : (encRITInstance inst).length =
      2 * (encAlgebraicCircuit ⟨inst.numVars, inst.circuit⟩).length + 1 +
        (2 * (encList encNat (List.ofFn inst.radicands)).length + 1 +
          (encList encNat (List.ofFn fun i => (inst.exponents i : ℕ))).length) := by
    change (encPair encAlgebraicCircuit (encPair (encList encNat) (encList encNat))
      (⟨inst.numVars, inst.circuit⟩,
        (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))).length = _
    rw [length_encPair, length_encPair]
  have hcirc_le : (encAlgebraicCircuit ⟨inst.numVars, inst.circuit⟩).length ≤
      (encRITInstance inst).length := by
    rw [hlen_enc]
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hrad_le : (encList encNat (List.ofFn inst.radicands)).length ≤
      (encRITInstance inst).length := by
    rw [hlen_enc]
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
  have hexp_le : (encList encNat (List.ofFn fun i => (inst.exponents i : ℕ))).length ≤
      (encRITInstance inst).length := by
    rw [hlen_enc]
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have hk : inst.numVars ≤ (encRITInstance inst).length :=
    (le_length_encAlgebraicCircuit inst.circuit).trans hcirc_le
  have hsz : inst.circuit.size ≤ (encRITInstance inst).length :=
    (size_le_length_encAlgebraicCircuit inst.circuit).trans hcirc_le
  have hcm : Nat.size (circuitConstMax inst.circuit) ≤ (encRITInstance inst).length :=
    (size_circuitConstMax_le_length_encAlgebraicCircuit inst.circuit).trans hcirc_le
  have hr : (Finset.univ.sup fun i => Nat.size (inst.radicands i)) ≤ (encRITInstance inst).length :=
    (sup_size_le_length_encList inst.radicands).trans hrad_le
  have he : (Finset.univ.sup fun i => Nat.size (inst.exponents i : ℕ)) ≤
      (encRITInstance inst).length :=
    (sup_size_le_length_encList fun i => (inst.exponents i : ℕ)).trans hexp_le
  rw [ritSize_eq_max]
  exact max_le (max_le hk hsz) (max_le hcm (max_le hr he))

/-- The `RIT` size metric of `inst.toRITInstance` is bounded by
`(encTwoRITInstance inst).length + 2`. -/
lemma twoRIT_ritSize_le (inst : TwoRITInstance) :
    ritSize inst.toRITInstance ≤ (encTwoRITInstance inst).length + 2 := by
  have hlen_enc : (encTwoRITInstance inst).length =
      2 * (encAlgebraicCircuit ⟨inst.numVars, inst.circuit⟩).length + 1 +
        (encList encNat (List.ofFn inst.primes)).length := by
    change (encPair encAlgebraicCircuit (encList encNat)
      (⟨inst.numVars, inst.circuit⟩, List.ofFn inst.primes)).length = _
    rw [length_encPair]
  have hcirc_le : (encAlgebraicCircuit ⟨inst.numVars, inst.circuit⟩).length ≤
      (encTwoRITInstance inst).length := by
    rw [hlen_enc]
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hp_le : (encList encNat (List.ofFn inst.primes)).length ≤
      (encTwoRITInstance inst).length := by
    rw [hlen_enc]
    exact Nat.le_add_left _ _
  have hk : inst.numVars ≤ (encTwoRITInstance inst).length :=
    (le_length_encAlgebraicCircuit inst.circuit).trans hcirc_le
  have hsz : inst.circuit.size ≤ (encTwoRITInstance inst).length :=
    (size_le_length_encAlgebraicCircuit inst.circuit).trans hcirc_le
  have hcm : Nat.size (circuitConstMax inst.circuit) ≤ (encTwoRITInstance inst).length :=
    (size_circuitConstMax_le_length_encAlgebraicCircuit inst.circuit).trans hcirc_le
  have hr : (Finset.univ.sup fun i => Nat.size (inst.primes i)) ≤
      (encTwoRITInstance inst).length :=
    (sup_size_le_length_encList inst.primes).trans hp_le
  have he : (Finset.univ.sup fun _ : Fin inst.numVars => Nat.size (2 : ℕ)) ≤ 2 :=
    Finset.sup_le fun _ _ => by decide
  rw [ritSize_toRITInstance]
  exact max_le (max_le (Nat.le_add_right_of_le hk) (Nat.le_add_right_of_le hsz))
    (max_le (Nat.le_add_right_of_le hcm)
      (max_le (Nat.le_add_right_of_le hr) (he.trans (Nat.le_add_left 2 _))))

/-- Unpacks `ritSize inst ≤ s` into concrete bounds on `numVars`, circuit size, constant
magnitudes, radicands, and root exponents. -/
lemma ritSize_bounds {inst : RITInstance} {s : ℕ} (hs : ritSize inst ≤ s) :
    inst.numVars ≤ s ∧ inst.circuit.size ≤ s ∧ circuitConstMax inst.circuit ≤ 2 ^ s ∧
    (∀ i, inst.radicands i ≤ 2 ^ s) ∧ (∀ i, (inst.exponents i : ℕ) ≤ 2 ^ s) := by
  rw [ritSize_eq_max] at hs
  have hk : inst.numVars ≤ s := by omega
  have hsz : inst.circuit.size ≤ s := by omega
  have hcm_sz : Nat.size (circuitConstMax inst.circuit) ≤ s := by omega
  have hr_sz : ∀ i, Nat.size (inst.radicands i) ≤ s := fun i =>
    (Finset.le_sup (f := fun j => Nat.size (inst.radicands j)) (Finset.mem_univ i)).trans
      (by omega)
  have he_sz : ∀ i, Nat.size (inst.exponents i : ℕ) ≤ s := fun i =>
    (Finset.le_sup (f := fun j => Nat.size (inst.exponents j : ℕ)) (Finset.mem_univ i)).trans
      (by omega)
  refine ⟨hk, hsz,
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) hcm_sz),
    fun i => (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (hr_sz i)),
    fun i => (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (he_sz i))⟩

private lemma programConstMax_mapInputs {k k' m : ℕ} (f : Fin k → Fin k')
    (p : Program (arithSignature ℤ) k m) :
    programConstMax (p.mapInputs f) = programConstMax p := by
  induction p with
  | empty => rfl
  | gate p' line ih =>
      dsimp only [Program.mapInputs]
      rw [programConstMax_gate, programConstMax_gate]
      cases h : line.op <;> simp [h, ih]

/-- Renaming circuit inputs preserves `circuitConstMax`. -/
lemma circuitConstMax_mapInputs {k k' : ℕ} (f : Fin k → Fin k') (C : AlgebraicCircuit k) :
    circuitConstMax (C.mapInputs f) = circuitConstMax C :=
  programConstMax_mapInputs f C.program

/-- Evaluating `C.mapInputs f` at `x` equals evaluating `C` at `x ∘ f`. -/
lemma circuitEval_mapInputs {R : Type*} [CommRing R] {k k' : ℕ} (f : Fin k → Fin k')
    (C : AlgebraicCircuit k) (x : Fin k' → R) :
    circuitEval (C.mapInputs f) x = circuitEval C (x ∘ f) := by
  rw [circuitEval_eq_eval, circuitEval_eq_eval, Circuit.eval_mapInputs]

private lemma card_primeFactors_le_of_le_two_pow_conp {n k : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ k) :
    n.primeFactors.card ≤ k := by
  have hpow : 2 ^ n.primeFactors.card ≤ 2 ^ k := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
      _ ≤ 2 ^ k := hle
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

/-- For every prime `p`, the polynomial `X ^ 2 - p` is irreducible over `ℚ`. -/
lemma irreducible_X_sq_sub_prime_rat {p : ℕ} (hp : p.Prime) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (p : ℚ)) := by
  set f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (p : ℚ)
  have hdeg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
  have hmonic : f.Monic := Polynomial.monic_X_pow_sub_C (p : ℚ) (by norm_num)
  have hne0 : f ≠ 0 := hmonic.ne_zero
  have hnot_root : ∀ q : ℚ, f.eval q ≠ 0 := by
    intro q hq
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hq
    have hreal : ((q : ℝ)) ^ 2 = (p : ℝ) := by exact_mod_cast hq
    have hsq : Real.sqrt (p : ℝ) = |(q : ℝ)| := by rw [← hreal, Real.sqrt_sq_eq_abs]
    have hirr : Irrational (Real.sqrt p) := hp.irrational_sqrt
    rw [hsq] at hirr
    rcases le_or_gt 0 (q : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0] at hirr; exact hirr ⟨q, rfl⟩
    · rw [abs_of_neg h0] at hirr; exact hirr ⟨-q, by push_cast; rfl⟩
  have hdeg1_contra : ∀ g : Polynomial ℚ, g.natDegree = 1 → g ∣ f → False := by
    intro g hg1 hdvd
    have hroot : ∃ q : ℚ, g.eval q = 0 := by
      set c0 : ℚ := g.coeff 0
      set c1 : ℚ := g.coeff 1
      refine ⟨-(c0 / c1), ?_⟩
      have hg_eq : g = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 :=
        Polynomial.eq_X_add_C_of_degree_le_one (g.natDegree_le_iff_degree_le.mp (le_of_eq hg1))
      have hlc : c1 ≠ 0 := by
        dsimp only [c1]
        rw [← hg1]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hg1
      rw [hg_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C]
      field_simp [hlc]; ring
    obtain ⟨q, hq⟩ := hroot
    rcases hdvd with ⟨h, hfh⟩
    exact hnot_root q (by rw [hfh]; simp [hq])
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := fun h0 => hne0 (by simp [hab, h0])
    have hb0 : b ≠ 0 := fun h0 => hne0 (by simp [hab, h0])
    have hadd : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      have hc0 : a.coeff 0 ≠ 0 := fun h0 =>
        ha0 ((Polynomial.eq_C_of_natDegree_eq_zero ha).trans (by simp [h0]))
      exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0, isUnit_iff_ne_zero.mpr hc0,
        (Polynomial.eq_C_of_natDegree_eq_zero ha).symm⟩
    · by_cases hb : b.natDegree = 0
      · right
        have hc0 : b.coeff 0 ≠ 0 := fun h0 =>
          hb0 ((Polynomial.eq_C_of_natDegree_eq_zero hb).trans (by simp [h0]))
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0, isUnit_iff_ne_zero.mpr hc0,
          (Polynomial.eq_C_of_natDegree_eq_zero hb).symm⟩
      · exact absurd (hdeg1_contra a (by omega) ⟨b, hab⟩) id

/-! ### 2. Extracting modular roots and `d_i ∣ p - 1` from a completely split prime -/

/-- If a prime `p` splits completely in `K = radicalSplittingField d a` and `¬ p ∣ d_i` for every
`i`, then `d_i ∣ p - 1` and there exist residues `α_i < p` with `α_i ^ d_i ≡ a_i (mod p)`. -/
private lemma exists_roots_and_dvd_sub_one_of_splitsCompletely {k : ℕ} {d a : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) {p : ℕ}
    (hsplit :
      let _ := radicalSplittingField_numberField (a := a) hd
      SplitsCompletelyIn (radicalSplittingField d a) p)
    (hndvd_d : ∀ i, ¬ p ∣ d i) :
    ∃ roots : Fin k → ℕ,
      (∀ i, roots i < p) ∧
      (∀ i, d i ∣ p - 1) ∧
      (∀ i, ((roots i : ℕ) : ZMod p) ^ d i = (a i : ZMod p)) ∧
      (∀ i, powMod p (roots i) (d i) = a i % p) := by
  classical
  let _ := radicalSplittingField_numberField (a := a) hd
  have := radicalSplittingField_isGalois (a := a) hd
  let K := radicalSplittingField d a
  have hp : p.Prime := hsplit.1
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨Q, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) (Ideal.span {(p : ℤ)})
      (fun x hx => by
        rw [RingHom.mem_ker] at hx
        have h0 : x = 0 := FaithfulSMul.algebraMap_injective ℤ (𝓞 K) (by simpa using hx)
        rw [h0]; exact Ideal.zero_mem _)
  have hQ_over : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQ_under.symm⟩
  have : Q.IsPrime := hQ_prime
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ_over
  have hbij := Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank Q hsplit.2
  let eRes : ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* 𝓞 K ⧸ Q := RingEquiv.ofBijective _ hbij
  let eZMod : ZMod p ≃+* 𝓞 K ⧸ Q := (Int.quotientSpanNatEquivZMod p).symm.trans eRes
  let π : 𝓞 K →+* ZMod p := eZMod.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  let rInt : Fin k → 𝓞 K := fun i => ⟨radicalGen d a i, isIntegral_radicalGen (hd i)⟩
  refine ⟨fun i => (π (rInt i)).val, fun i => ZMod.val_lt _, ?_, ?_, ?_⟩
  · intro i
    let D := radicalLcm d
    have hD : 0 < D := radicalLcm_pos hd
    rcases dvd_radicalLcm d i with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hD.ne' hq
    have hq_mul : q * d i = D := by rw [mul_comm, ← hq]
    have hζ : IsPrimitiveRoot (zetaGen d a) D := isPrimitiveRoot_zetaGen hd
    have hζi : IsPrimitiveRoot ((zetaGen d a) ^ q) (d i) := by
      have h1 := hζ.pow_of_dvd hq0 (dvd_of_mul_right_eq (d i) hq_mul)
      have hdiv : D / q = d i := by
        rw [← hq_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq0)]
      rwa [hdiv] at h1
    let ζiInt : 𝓞 K := ⟨(zetaGen d a) ^ q, (isIntegral_zetaGen hd).pow q⟩
    have hfacK : (Polynomial.X ^ d i - 1 : Polynomial K) =
        ∏ j : Fin (d i), (Polynomial.X - Polynomial.C (((zetaGen d a) ^ q) ^ j.val)) := by
      simpa using X_pow_sub_C_eq_prod_of_isPrimitiveRoot (hd i) hζi (one_pow (d i))
    have hfacO : (Polynomial.X ^ d i - 1 : Polynomial (𝓞 K)) =
        ∏ j : Fin (d i), (Polynomial.X - Polynomial.C (ζiInt ^ j.val)) := by
      apply Polynomial.map_injective (algebraMap (𝓞 K) K) Subtype.val_injective
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_prod]
      refine hfacK.trans (Finset.prod_congr rfl fun j _ => ?_)
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
    have hfacZ : (Polynomial.X ^ d i - 1 : Polynomial (ZMod p)) =
        ∏ j : Fin (d i), (Polynomial.X - Polynomial.C ((π ζiInt) ^ j.val)) := by
      have h := congrArg (Polynomial.map π) hfacO
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_prod] at h
      refine h.trans (Finset.prod_congr rfl fun j _ => ?_)
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow]
    have hdi_ne : (d i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hndvd_d i
    have hsep : (Polynomial.X ^ d i - 1 : Polynomial (ZMod p)).Separable := by
      simpa using Polynomial.separable_X_pow_sub_C (F := ZMod p) (1 : ZMod p) hdi_ne one_ne_zero
    rw [hfacZ] at hsep
    have hpow_one : (π ζiInt) ^ d i = 1 := by
      rw [← map_pow]
      have h1 : ζiInt ^ d i = 1 := Subtype.ext hζi.pow_eq_one
      rw [h1, map_one]
    have hne_zero : π ζiInt ≠ 0 := fun h0 => by
      rw [h0, zero_pow (hd i).ne'] at hpow_one
      exact zero_ne_one hpow_one
    let u : (ZMod p)ˣ := Units.mk0 (π ζiInt) hne_zero
    have hu_pow : u ^ d i = 1 := Units.ext (by simpa [u] using hpow_one)
    have hord_dvd : orderOf u ∣ d i := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_eq : orderOf u = d i := by
      refine Nat.dvd_antisymm hord_dvd ?_
      have hlt_ne : ∀ j : ℕ, 0 < j → j < d i → u ^ j ≠ 1 := by
        intro j hj0 hjlt huj
        have hj_val : (π ζiInt) ^ j = 1 := by simpa [u] using congrArg Units.val huj
        have hnodup := Polynomial.nodup_roots hsep
        have hroots : (∏ t : Fin (d i),
            (Polynomial.X - Polynomial.C ((π ζiInt) ^ t.val))).roots =
            (Finset.univ : Finset (Fin (d i))).val.map fun t => (π ζiInt) ^ t.val := by
          rw [Polynomial.roots_prod _ (Finset.univ : Finset (Fin (d i)))
            (Finset.prod_ne_zero_iff.mpr fun t _ => Polynomial.X_sub_C_ne_zero _)]
          simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
        rw [hroots] at hnodup
        have hinj := (Multiset.nodup_map_iff_inj_on
          (Finset.univ : Finset (Fin (d i))).nodup).mp hnodup
        have heq_fin : (⟨j, hjlt⟩ : Fin (d i)) = ⟨0, hd i⟩ :=
          hinj ⟨j, hjlt⟩ (Finset.mem_val.mpr (Finset.mem_univ _))
            ⟨0, hd i⟩ (Finset.mem_val.mpr (Finset.mem_univ _)) (by simpa using hj_val)
        have : j = 0 := congrArg Fin.val heq_fin
        omega
      by_contra hne
      have hord_pos : 0 < orderOf u := orderOf_pos u
      have hord_lt : orderOf u < d i :=
        lt_of_le_of_ne (Nat.le_of_dvd (hd i) hord_dvd) fun h => hne (h ▸ dvd_rfl)
      exact hlt_ne (orderOf u) hord_pos hord_lt (pow_orderOf_eq_one u)
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    rw [← hord_eq, ← hcard]
    exact orderOf_dvd_card
  · intro i
    rw [ZMod.natCast_zmod_val, ← map_pow]
    have hpowO : (rInt i) ^ d i = (a i : 𝓞 K) := by
      apply Subtype.ext
      change (radicalGen d a i) ^ d i = (a i : K)
      exact radicalGen_pow (hd i)
    rw [hpowO, map_natCast]
  · intro i
    rw [powMod_of_ne_zero hp.ne_zero]
    have hpow : (((π (rInt i)).val : ℕ) : ZMod p) ^ d i = (a i : ZMod p) := by
      rw [ZMod.natCast_zmod_val, ← map_pow]
      have hpowO : (rInt i) ^ d i = (a i : 𝓞 K) := by
        apply Subtype.ext
        change (radicalGen d a i) ^ d i = (a i : K)
        exact radicalGen_pow (hd i)
      rw [hpowO, map_natCast]
    have hcast : (((π (rInt i)).val ^ d i : ℕ) : ZMod p) = (a i : ZMod p) := by
      simpa only [Nat.cast_pow] using hpow
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

/-! ### 3. Theorem `th:rit-conp`: `RIT ∈ coNP` under `ExtendedRiemannHypothesis` -/

/-- Nondeterministic polynomial-time checker for `ritLanguageᶜ`, parameterized by a
polynomial-time primality decider `isPrime` (supplied by `Cslib.Complexity.primes_mem_P`). -/
private def ritNonZeroCheck (isPrime : ℕ → Bool) (x : RITInstance × (ℕ × List ℕ)) : Bool :=
  let inst' := ritReduction x.1
  let p := x.2.1
  let roots := x.2.2
  let rads := List.ofFn inst'.radicands
  let exps := List.ofFn fun i => (inst'.exponents i : ℕ)
  isPrime p &&
    decide (roots.length = inst'.numVars) &&
    ((rads.zip exps).zip roots).all (fun t =>
      decide (t.1.1 % p ≠ 0) &&
      decide (t.1.2 % p ≠ 0) &&
      decide ((p - 1) % t.1.2 = 0) &&
      decide (powMod p t.2 t.1.2 = t.1.1 % p)) &&
    decide (evalArithCircuitMod p ⟨inst'.numVars, inst'.circuit⟩ roots % p ≠ 0)

private lemma computableInPolyTime_ritNonZeroCheck {isPrime : ℕ → Bool}
    (hisPrime : ComputableInPolyTime isPrime encNat encBool) :
    ComputableInPolyTime (ritNonZeroCheck isPrime)
      (encPair encRITInstance (encPair encNat (encList encNat))) encBool := by
  let encW := encPair encNat (encList encNat)
  let encIn := encPair encRITInstance encW
  have hinst' : ComputableInPolyTime (fun x : RITInstance × (ℕ × List ℕ) => ritReduction x.1)
      encIn encRITInstance :=
    computableInPolyTime_ritReduction.comp (ComputableInPolyTime.fst encRITInstance encW)
  have hp : ComputableInPolyTime (fun x : RITInstance × (ℕ × List ℕ) => x.2.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp
      (ComputableInPolyTime.snd encRITInstance encW)
  have hroots : ComputableInPolyTime (fun x : RITInstance × (ℕ × List ℕ) => x.2.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd encNat (encList encNat)).comp
      (ComputableInPolyTime.snd encRITInstance encW)
  let unpackRIT : RITInstance → (Σ k, AlgebraicCircuit k) × (List ℕ × List ℕ) :=
    fun inst => (⟨inst.numVars, inst.circuit⟩,
      (List.ofFn inst.radicands, List.ofFn fun i => (inst.exponents i : ℕ)))
  have hunpack : ComputableInPolyTime unpackRIT encRITInstance
      (encPair encAlgebraicCircuit (encPair (encList encNat) (encList encNat))) :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hcirc : ComputableInPolyTime
      (fun inst : RITInstance => (⟨inst.numVars, inst.circuit⟩ : Σ k, AlgebraicCircuit k))
      encRITInstance encAlgebraicCircuit :=
    (ComputableInPolyTime.fst encAlgebraicCircuit (encPair (encList encNat) (encList encNat))).comp
      hunpack
  have hrads_inst : ComputableInPolyTime (fun inst : RITInstance => List.ofFn inst.radicands)
      encRITInstance (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.snd encAlgebraicCircuit
        (encPair (encList encNat) (encList encNat))).comp hunpack)
  have hexps_inst : ComputableInPolyTime
      (fun inst : RITInstance => List.ofFn fun i => (inst.exponents i : ℕ))
      encRITInstance (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.snd encAlgebraicCircuit
        (encPair (encList encNat) (encList encNat))).comp hunpack)
  let unpackCirc : (Σ k, AlgebraicCircuit k) → ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ) :=
    fun c => (c.1, c.2.code)
  have hunpackCirc : ComputableInPolyTime unpackCirc encAlgebraicCircuit
      (encPair encUnary (Circuit.encCode encArithOpInt)) :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun c => by
      simp only [encAlgebraicCircuit_eq, Circuit.encCircuit_apply, unpackCirc]
  have hnumVars_inst : ComputableInPolyTime (fun inst : RITInstance => inst.numVars)
      encRITInstance encUnary :=
    (ComputableInPolyTime.fst encUnary (Circuit.encCode encArithOpInt)).comp
      (hunpackCirc.comp hcirc)
  have hcirc' := hcirc.comp hinst'
  have hrads := hrads_inst.comp hinst'
  have hexps := hexps_inst.comp hinst'
  have hnumVars := hnumVars_inst.comp hinst'
  have hc1 : ComputableInPolyTime (fun x : RITInstance × (ℕ × List ℕ) => isPrime x.2.1)
      encIn encBool := hisPrime.comp hp
  have hc2 : ComputableInPolyTime
      (fun x : RITInstance × (ℕ × List ℕ) => decide (x.2.2.length = (ritReduction x.1).numVars))
      encIn encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list encNat).comp hroots) hnumVars
  have hzip1 : ComputableInPolyTime
      (fun x : RITInstance × (ℕ × List ℕ) =>
        (List.ofFn (ritReduction x.1).radicands).zip
          (List.ofFn fun i => ((ritReduction x.1).exponents i : ℕ)))
      encIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (hrads.prod hexps)
  have hzip2 : ComputableInPolyTime
      (fun x : RITInstance × (ℕ × List ℕ) =>
        ((List.ofFn (ritReduction x.1).radicands).zip
          (List.ofFn fun i => ((ritReduction x.1).exponents i : ℕ))).zip x.2.2)
      encIn (encList (encPair (encPair encNat encNat) encNat)) :=
    (ComputableInPolyTime.zip (encPair encNat encNat) encNat).comp (hzip1.prod hroots)
  let encT := encPair (encPair encNat encNat) encNat
  have htest : ComputableInPolyTime
      (fun q : ℕ × ((ℕ × ℕ) × ℕ) =>
        decide (q.2.1.1 % q.1 ≠ 0) &&
        decide (q.2.1.2 % q.1 ≠ 0) &&
        decide ((q.1 - 1) % q.2.1.2 = 0) &&
        decide (powMod q.1 q.2.2 q.2.1.2 = q.2.1.1 % q.1))
      (encPair encNat encT) encBool := by
    have qp : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) => q.1) (encPair encNat encT)
        encNat := ComputableInPolyTime.fst _ _
    have qa : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) => q.2.1.1) (encPair encNat encT)
        encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp
          (ComputableInPolyTime.snd _ _))
    have qd : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) => q.2.1.2) (encPair encNat encT)
        encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp
          (ComputableInPolyTime.snd _ _))
    have qr : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) => q.2.2) (encPair encNat encT)
        encNat :=
      (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp
        (ComputableInPolyTime.snd _ _)
    have ht1 : ComputableInPolyTime
        (fun q : ℕ × ((ℕ × ℕ) × ℕ) => decide (q.2.1.1 % q.1 ≠
          0)) (encPair encNat encT) encBool := by
      have h := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' qa qp) (.const 0))
      convert h using 1; funext q; simp
    have ht2 : ComputableInPolyTime
        (fun q : ℕ × ((ℕ × ℕ) × ℕ) => decide (q.2.1.2 % q.1 ≠
          0)) (encPair encNat encT) encBool := by
      have h := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' qd qp) (.const 0))
      convert h using 1; funext q; simp
    have ht3 : ComputableInPolyTime
        (fun q : ℕ × ((ℕ × ℕ) × ℕ) => decide ((q.1 - 1) % q.2.1.2 = 0))
        (encPair encNat encT) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sub' qp (.const 1)) qd)
        (.const 0)
    have ht4 : ComputableInPolyTime
        (fun q : ℕ × ((ℕ × ℕ) × ℕ) => decide (powMod q.1 q.2.2 q.2.1.2 = q.2.1.1 % q.1))
        (encPair encNat encT) encBool :=
      ComputableInPolyTime.decide_eq'
        (computableInPolyTime_powMod qp qr qd)
        (ComputableInPolyTime.binary_mod' qa qp)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' ht1 ht2) ht3) ht4
  have hc3 := ComputableInPolyTime.allWith htest hp hzip2
  have heval := computableInPolyTime_evalArithCircuitMod.comp (hp.prod (hcirc'.prod hroots))
  have hc4 : ComputableInPolyTime
      (fun x : RITInstance × (ℕ × List ℕ) =>
        decide (evalArithCircuitMod x.2.1 ⟨(ritReduction x.1).numVars, (ritReduction x.1).circuit⟩
          x.2.2 % x.2.1 ≠ 0)) encIn encBool := by
    have h := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' heval hp) (.const 0))
    convert h using 1; funext x; simp
  unfold ritNonZeroCheck
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4

/-- **Theorem `th:rit-conp` (`overview.tex:253-255`, `conp.tex:328-385`)**:
assuming `DedekindRiemannHypothesis K` for every number field `K` (the Extended Riemann
Hypothesis for Dedekind zeta functions), the Radical Identity Testing problem `ritLanguage` belongs
to `coNP` under the canonical binary encoding `encRITInstance`. -/
theorem rit_mem_coNP_of_erh
    (hERH : ∀ (K : Type) [Field K] [NumberField K], DedekindRiemannHypothesis K) :
    ritLanguage ∈ coNP encRITInstance := by
  classical
  obtain ⟨isPrime, hisPrime_poly, hisPrime_iff⟩ := mem_P.mp primes_mem_P
  obtain ⟨s₀, hs₀4, hbound_p⟩ := bound_p_conp
  obtain ⟨q_red, hq_poly, hq_red⟩ := computableInPolyTime_ritReduction.polyBounded_length
  obtain ⟨c_red, d_red, hc_red⟩ := polynomiallyBounded_iff_le.mp hq_poly
  let S_poly : Polynomial ℕ :=
    Polynomial.C c_red * (Polynomial.X + 1) ^ d_red + Polynomial.C (s₀ + 5)
  let p_wit : Polynomial ℕ :=
    Polynomial.C 2 * (Polynomial.C 4 * (S_poly + 1) ^ 3 + Polynomial.C 2) + Polynomial.C 1 +
      S_poly * (Polynomial.C 2 * (Polynomial.C 4 * (S_poly + 1) ^ 3 + Polynomial.C 2) +
        Polynomial.C 1)
  rw [mem_coNP]
  refine mem_NP_of_check (p := p_wit)
    (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))
    (computableInPolyTime_ritNonZeroCheck hisPrime_poly) ?_ ?_
  · -- Soundness: accepted `(p, roots)` certifies `inst ∉ ritLanguage`.
    intro inst ⟨p, roots⟩ hacc
    simp only [ritNonZeroCheck, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hp_b, hlen⟩, hall⟩, heval_ne⟩ := hacc
    have hp : p.Prime := (hisPrime_iff p).mpr hp_b
    set inst' := ritReduction inst
    have hcop_spec : CoprimeRITSpec inst' := ritReduction_coprime inst
    obtain ⟨ha_pos, hcop, hirr⟩ := hcop_spec
    let d : Fin inst'.numVars → ℕ := fun i => (inst'.exponents i : ℕ)
    let a : Fin inst'.numVars → ℕ := inst'.radicands
    have hd_pos : ∀ i, 0 < d i := fun i => (inst'.exponents i).pos
    let rFn : Fin inst'.numVars → ℕ := fun i => roots[i.val]'(by omega)
    have hroots_eq : List.ofFn rFn = roots :=
      List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [rFn]
    have hforall : ∀ i : Fin inst'.numVars,
        a i % p ≠ 0 ∧ d i % p ≠ 0 ∧ (p - 1) % d i = 0 ∧ powMod p (rFn i) (d i) = a i % p := by
      intro i
      have hmem : ((a i, d i), rFn i) ∈
          ((List.ofFn a).zip (List.ofFn d)).zip roots := by
        refine List.mem_iff_getElem.mpr ⟨i.val, by simp [hlen], ?_⟩
        simp [rFn]
      have hcond := List.all_eq_true.mp hall _ hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2⟩
    have hndvd_a : ∀ i, ¬ p ∣ a i := fun i h => (hforall i).1 (Nat.mod_eq_zero_of_dvd h)
    have hdvd_p1 : ∀ i, d i ∣ p - 1 := fun i => Nat.dvd_of_mod_eq_zero (hforall i).2.2.1
    have hroot_zmod : ∀ i, ((rFn i : ℕ) : ZMod p) ^ d i = (a i : ZMod p) := by
      intro i
      have hpm := (hforall i).2.2.2
      rw [powMod_of_ne_zero hp.ne_zero] at hpm
      have hcast := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hpm
      simpa only [Nat.cast_pow] using hcast
    let _ := radicalSplittingField_numberField (a := a) hd_pos
    have hsplit : SplitsCompletelyIn (radicalSplittingField d a) p :=
      splitsCompletely_radicalSplittingField_of_roots hd_pos hp hdvd_p1 hndvd_a
        fun i => ⟨(rFn i : ZMod p), hroot_zmod i⟩
    have hsound := (rit_soundness hd_pos ha_pos hcop hirr hsplit hroot_zmod
      (circuitPoly inst'.circuit)).1
    intro hmem
    have hmem' : inst' ∈ ritLanguage := (ritReduction_iff inst).mpr hmem
    have hf0 : MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => realRadical (d i) (a i))
        (circuitPoly inst'.circuit) = 0 := by
      rw [eval₂_circuitPoly]; exact hmem'
    have hmod0 : MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) (fun i => (rFn i : ZMod p))
        (circuitPoly inst'.circuit) = 0 := hsound hf0
    rw [eval₂_circuitPoly, ← evalArithCircuitMod_zmod hp.pos inst'.circuit rFn, hroots_eq] at hmod0
    have hdvd_out : p ∣ evalArithCircuitMod p ⟨inst'.numVars, inst'.circuit⟩ roots :=
      (ZMod.natCast_eq_zero_iff _ _).mp hmod0
    exact heval_ne (Nat.mod_eq_zero_of_dvd hdvd_out)
  · -- Completeness: for `inst ∉ ritLanguage`, `bound_p_conp` at `s + 1` yields a short witness.
    intro inst hnotmem
    set inst' := ritReduction inst
    have hnotmem' : inst' ∉ ritLanguage := fun h => hnotmem ((ritReduction_iff inst).mp h)
    have hcop_spec : CoprimeRITSpec inst' := ritReduction_coprime inst
    obtain ⟨ha_pos, hcop, hirr⟩ := hcop_spec
    let k := inst'.numVars
    let d : Fin k → ℕ := fun i => (inst'.exponents i : ℕ)
    let a : Fin k → ℕ := inst'.radicands
    have hd_pos : ∀ i, 0 < d i := fun i => (inst'.exponents i).pos
    set s : ℕ := max s₀ (max 4 (ritSize inst'))
    have hs₀_le : s₀ ≤ s := le_max_left _ _
    have hs4 : 4 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
    have hs_rit : ritSize inst' ≤ s := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨hk_le, hC_sz, hC_const, ha_le, hd_le⟩ := ritSize_bounds hs_rit
    let _ := radicalSplittingField_numberField (a := a) hd_pos
    let K := radicalSplittingField d a
    let rInt : Fin k → 𝓞 K := fun i => ⟨radicalGen d a i, isIntegral_radicalGen (hd_pos i)⟩
    let αInt : 𝓞 K := circuitEval inst'.circuit rInt
    have hα_ne : αInt ≠ 0 := by
      intro h0
      have hC_zero : ((αInt : K) : ℂ) = 0 := by simp [h0]
      let embKC : 𝓞 K →+* ℂ := (IntermediateField.val K).toRingHom.comp (algebraMap (𝓞 K) K)
      have hL : embKC αInt = circuitEval inst'.circuit (fun i => radicalComplex (d i) (a i)) :=
        map_circuitEval embKC inst'.circuit rInt
      have hR : Complex.ofRealHom (circuitEval inst'.circuit
          (fun i => realRadical (d i) (a i))) =
          circuitEval inst'.circuit (fun i => radicalComplex (d i) (a i)) :=
        map_circuitEval Complex.ofRealHom inst'.circuit (fun i => realRadical (d i) (a i))
      have hreal0 : circuitEval inst'.circuit (fun i => realRadical (d i) (a i)) = 0 := by
        apply Complex.ofReal_injective
        change Complex.ofRealHom _ = 0
        rw [hR, ← hL]; exact hC_zero
      exact hnotmem' hreal0
    have hnorm_ne : Algebra.norm ℤ αInt ≠ 0 := by
      intro h0
      have hQ : Algebra.norm ℚ (αInt : K) = 0 := by
        rw [← Algebra.coe_norm_int αInt, h0, Int.cast_zero]
      have hαK0 : (αInt : K) = 0 := (Algebra.norm_eq_zero_iff (R := ℚ)).mp hQ
      exact hα_ne (Subtype.ext hαK0)
    set N_val : ℕ := (Algebra.norm ℤ αInt).natAbs
    have hN_pos : 0 < N_val := Int.natAbs_pos.mpr hnorm_ne
    have hN_le : N_val ≤ 2 ^ (2 ^ (s ^ 3)) :=
      bound_norm hs4 hk_le inst'.circuit hC_sz hC_const hd_pos hd_le ha_le
    have hsplit_cnt : 2 ^ ((s + 1) ^ 3) + 1 ≤
        splitPrimeCount K ((2 : ℝ) ^ (4 * (s + 1) ^ 3)) :=
      hbound_p k (s + 1) d a (by omega) (by omega) hd_pos
        (fun i => (hd_le i).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        ha_pos
        (fun i => (ha_le i).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        (hERH K)
    let Bad : Finset ℕ := N_val.primeFactors ∪
      ((Finset.univ : Finset (Fin k)).biUnion fun i => (a i).primeFactors) ∪
      ((Finset.univ : Finset (Fin k)).biUnion fun i => (d i).primeFactors)
    have hBad_card : Bad.card ≤ 2 ^ (s ^ 3) + 2 * s ^ 2 := by
      have h1 : N_val.primeFactors.card ≤ 2 ^ (s ^ 3) :=
        card_primeFactors_le_of_le_two_pow_conp hN_pos hN_le
      have h2 : ((Finset.univ : Finset (Fin k)).biUnion fun i => (a i).primeFactors).card ≤
          s ^ 2 := by
        calc _ ≤ ∑ i : Fin k, (a i).primeFactors.card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, s := Finset.sum_le_sum fun i _ =>
                card_primeFactors_le_of_le_two_pow_conp (ha_pos i) (ha_le i)
          _ = k * s := by simp
          _ ≤ s * s := Nat.mul_le_mul_right s hk_le
          _ = s ^ 2 := (sq s).symm
      have h3 : ((Finset.univ : Finset (Fin k)).biUnion fun i => (d i).primeFactors).card ≤
          s ^ 2 := by
        calc _ ≤ ∑ i : Fin k, (d i).primeFactors.card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, s := Finset.sum_le_sum fun i _ =>
                card_primeFactors_le_of_le_two_pow_conp (hd_pos i) (hd_le i)
          _ = k * s := by simp
          _ ≤ s * s := Nat.mul_le_mul_right s hk_le
          _ = s ^ 2 := (sq s).symm
      have hu1 := Finset.card_union_le
        (N_val.primeFactors ∪ ((Finset.univ : Finset (Fin k)).biUnion fun i => (a i).primeFactors))
        ((Finset.univ : Finset (Fin k)).biUnion fun i => (d i).primeFactors)
      have hu2 := Finset.card_union_le N_val.primeFactors
        ((Finset.univ : Finset (Fin k)).biUnion fun i => (a i).primeFactors)
      dsimp only [Bad]
      omega
    have hBad_lt : Bad.card <
        ((Finset.Icc 1 ⌊((2 : ℝ) ^ (4 * (s + 1) ^ 3))⌋₊).filter (SplitsCompletelyIn K)).card := by
      have h2s2 : 2 * s ^ 2 ≤ 2 ^ (s ^ 3) := by
        have hsp : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
        have hpow : 2 * s + 1 ≤ s ^ 3 := by nlinarith
        calc 2 * s ^ 2 = 2 * (s * s) := by ring
          _ ≤ 2 * (2 ^ s * 2 ^ s) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hsp hsp)
          _ = 2 ^ (2 * s + 1) := by rw [← pow_add, ← pow_succ']; ring_nf
          _ ≤ 2 ^ (s ^ 3) := Nat.pow_le_pow_right (by omega) hpow
      have hpow_step : 2 ^ (s ^ 3 + 1) < 2 ^ ((s + 1) ^ 3) + 1 := by
        have hexp : s ^ 3 + 1 ≤ (s + 1) ^ 3 := by nlinarith
        exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) hexp)
      have h2eq : 2 ^ (s ^ 3) + 2 ^ (s ^ 3) = 2 ^ (s ^ 3 + 1) := by rw [pow_succ]; ring
      rw [splitPrimeCount_eq_card] at hsplit_cnt
      omega
    have hdiff_ne : (((Finset.Icc 1 ⌊((2 : ℝ) ^ (4 * (s + 1) ^ 3))⌋₊).filter
        (SplitsCompletelyIn K)) \ Bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨p, hp_mem⟩ := hdiff_ne
    obtain ⟨hp_filt, hp_notBad⟩ := Finset.mem_sdiff.mp hp_mem
    obtain ⟨hp_Icc, hsplit_p⟩ := Finset.mem_filter.mp hp_filt
    have hp : p.Prime := hsplit_p.1
    have hp_le : p ≤ 2 ^ (4 * (s + 1) ^ 3) := by
      have hfl : ⌊((2 : ℝ) ^ (4 * (s + 1) ^ 3))⌋₊ = 2 ^ (4 * (s + 1) ^ 3) := by
        exact_mod_cast Nat.floor_natCast (2 ^ (4 * (s + 1) ^ 3))
      exact hfl ▸ (Finset.mem_Icc.mp hp_Icc).2
    have hp_ndvd_N : ¬ p ∣ N_val := fun hdvd =>
      hp_notBad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN_pos.ne'⟩)))
    have hp_ndvd_a : ∀ i, ¬ p ∣ a i := fun i hdvd =>
      hp_notBad (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Nat.mem_primeFactors.mpr ⟨hp, hdvd, (ha_pos i).ne'⟩⟩)))
    have hp_ndvd_d : ∀ i, ¬ p ∣ d i := fun i hdvd =>
      hp_notBad (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Nat.mem_primeFactors.mpr ⟨hp, hdvd, (hd_pos i).ne'⟩⟩))
    obtain ⟨rFn, hr_lt, hdvd_p1, hr_zmod, hr_powMod⟩ :=
      exists_roots_and_dvd_sub_one_of_splitsCompletely hd_pos hsplit_p hp_ndvd_d
    let roots : List ℕ := List.ofFn rFn
    refine ⟨(p, roots), ?_, ?_⟩
    · simp only [ritNonZeroCheck, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨(hisPrime_iff p).mp hp, by simp [roots, k, inst']⟩, ?_⟩, ?_⟩
      · rw [List.all_eq_true]
        intro t ht
        rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, rfl⟩
        have hidx_k : idx < k := by
          have : (((List.ofFn (ritReduction inst).radicands).zip
              (List.ofFn fun i => ((ritReduction inst).exponents i : ℕ))).zip roots).length =
              k := by simp [roots, k, inst']
          omega
        let i : Fin k := ⟨idx, hidx_k⟩
        have hget : (((List.ofFn (ritReduction inst).radicands).zip
            (List.ofFn fun i => ((ritReduction inst).exponents i : ℕ))).zip roots)[idx]'hidx =
            ((a i, d i), rFn i) := by simp [roots, i, a, d, inst']
        rw [hget]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨fun h0 => hp_ndvd_a i (Nat.dvd_of_mod_eq_zero h0),
          fun h0 => hp_ndvd_d i (Nat.dvd_of_mod_eq_zero h0)⟩,
          Nat.mod_eq_zero_of_dvd (hdvd_p1 i)⟩, hr_powMod i⟩
      · intro hzero
        have hdvd_eval : p ∣ evalArithCircuitMod p ⟨k, inst'.circuit⟩ roots :=
          Nat.dvd_of_mod_eq_zero hzero
        have hmod0 : MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) (fun i => (rFn i : ZMod p))
            (circuitPoly inst'.circuit) = 0 := by
          rw [eval₂_circuitPoly, ← evalArithCircuitMod_zmod hp.pos inst'.circuit rFn]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_eval
        have hdvd_int : (p : ℤ) ∣ Algebra.norm ℤ αInt := by
          have h2 := (rit_soundness hd_pos ha_pos hcop hirr hsplit_p hr_zmod
            (circuitPoly inst'.circuit)).2 hmod0
          have hev : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) rInt (circuitPoly inst'.circuit) =
              αInt := eval₂_circuitPoly (R := 𝓞 K) inst'.circuit rInt
          exact hev ▸ h2
        exact hp_ndvd_N (Int.natCast_dvd.mp hdvd_int)
    · have hs_le_S : s ≤ S_poly.eval (encRITInstance inst).length := by
        have hred := hq_red inst
        dsimp only at hred
        have hpoly := hc_red (encRITInstance inst).length
        have hrit_red := ritSize_le_length_encRITInstance inst'
        dsimp only [S_poly, s, inst'] at hrit_red ⊢
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        omega
      have hp_bits : (encNat p).length ≤ 4 * (s + 1) ^ 3 + 2 := by
        rw [length_encNat_eq_size]
        have h1 : p.size ≤ (2 ^ (4 * (s + 1) ^ 3)).size := Nat.size_le_size hp_le
        have h2 : (2 ^ (4 * (s + 1) ^ 3)).size = 4 * (s + 1) ^ 3 + 1 := Nat.size_pow
        omega
      have hroots_bits : ∀ r ∈ roots, (encNat r).length ≤ 4 * (s + 1) ^ 3 + 2 := by
        intro r hr
        rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
        have h1 : (rFn i).size ≤ p.size := Nat.size_le_size (hr_lt i).le
        rw [← length_encNat_eq_size, ← length_encNat_eq_size] at h1
        omega
      have hlist_len : (encList encNat roots).length ≤
          s * (2 * (4 * (s + 1) ^ 3 + 2) + 1) := by
        have h1 := length_encList_le encNat roots hroots_bits
        have hlen_r : roots.length ≤ s := by simpa [roots, k] using hk_le
        exact h1.trans (Nat.mul_le_mul_right _ hlen_r)
      have hpair_len : (encPair encNat (encList encNat) (p, roots)).length ≤
          2 * (4 * (s + 1) ^ 3 + 2) + 1 + s * (2 * (4 * (s + 1) ^ 3 + 2) + 1) := by
        rw [length_encPair]
        dsimp only
        omega
      refine hpair_len.trans ?_
      dsimp only [p_wit]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_one]
      have hcube : (s + 1) ^ 3 ≤ (S_poly.eval (encRITInstance inst).length + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have hterm : 4 * (s + 1) ^ 3 + 2 ≤
          4 * (S_poly.eval (encRITInstance inst).length + 1) ^ 3 + 2 := by omega
      have hmul : s * (2 * (4 * (s + 1) ^ 3 + 2) + 1) ≤
          S_poly.eval (encRITInstance inst).length *
            (2 * (4 * (S_poly.eval (encRITInstance inst).length + 1) ^ 3 + 2) + 1) :=
        Nat.mul_le_mul hs_le_S (by omega)
      omega

end Papers.arxiv_2202_07961

end
