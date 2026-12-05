module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2209_05391.Defs

/-!
# Small Purification Circuits, Composition, Juxtaposition, and Classical-Code Constructions

This module formalizes the small-circuit lower bounds and explicit constructions, circuit
composition, juxtaposition and qubit-overlapping constructions, and classical-code decoder
connections for $(n, k, e)$ purification circuits under standard Lean axioms:

1. **Space bounds and small circuits**: the general packing bound
   `TauCeti.hammingBallVolume 2 n e ≤ 2 ^ (n - k)`, lower bounds `3 ≤ n` for `(n, 1, 1)` and
   `5 ≤ n` for `(n, 1, 2)`, the `(3, 1, 1)` circuits `circuit311` and `circuit311Alt` with full
   8-state behavior and length-`≤ 2` impossibility `no_short_311_purification`, and the two
   inequivalent length-9 `(5, 1, 2)` circuits `circuit512a` and `circuit512b`.
2. **Composition**: single-output composition `composeSingleOut` realizing `(n₁ * n₂, 1,
   (e₁ + 1) * (e₂ + 1) - 1)` with `n₂ * g₁ + g₂` gates, heterogeneous composition `composeHetero`,
   the interpolated `(5, 1, 1)`, `(7, 1, 2)`, and `(9, 1, 3)` circuits of greedy depth `6`, and
   the `(15, 1, 5)` compositions (`5`-into-`3` with `30` gates and `3`-into-`5` with `24` gates).
3. **Juxtaposition and overlapping**: `m`-fold parallel juxtaposition `juxtapose` realizing
   `(m * n, m * k, e)`, and the overlapped 18-gate `(8, 2, 2)` circuit `circuit822` of greedy
   depth `13`.
4. **Classical codes and Hamming `(7, 4, 1)`**: `purification_of_classical_code_decoder` linking
   linear-code decoders to `(n, k, e)` purification and `2 * e + 1 ≤ hammingMinDist`,
   `circuit741Legible` (`(7, 4, 1)` on `{0, 1, 2, 3}`, depth `9`), `circuit741Scheduled`
   (greedy depth `8`), and non-equivalence/partial-decoding witnesses relative to
   `TauCeti.binaryHammingCode 3`.

## Main declarations

- `Papers.«arxiv-2209.05391».space_bound_of_isNKEPurification`,
  `Papers.«arxiv-2209.05391».purification_three_le_of_one_one`,
  `Papers.«arxiv-2209.05391».purification_five_le_of_one_two`.
- `Papers.«arxiv-2209.05391».circuit311`, `Papers.«arxiv-2209.05391».circuit311Alt`,
  `Papers.«arxiv-2209.05391».no_short_311_purification`,
  `Papers.«arxiv-2209.05391».circuit512a`, `Papers.«arxiv-2209.05391».circuit512b`,
  `Papers.«arxiv-2209.05391».circuitPerm_circuit512a_ne_circuit512b`.
- `Papers.«arxiv-2209.05391».composeSingleOut`,
  `Papers.«arxiv-2209.05391».composeSingleOut_isPurification`,
  `Papers.«arxiv-2209.05391».composeHetero`,
  `Papers.«arxiv-2209.05391».composeHetero_isPurification`,
  `Papers.«arxiv-2209.05391».circuit511`, `Papers.«arxiv-2209.05391».circuit712`,
  `Papers.«arxiv-2209.05391».circuit913`, `Papers.«arxiv-2209.05391».circuit15FiveIntoThree`,
  `Papers.«arxiv-2209.05391».circuit15ThreeIntoFive`.
- `Papers.«arxiv-2209.05391».juxtapose`, `Papers.«arxiv-2209.05391».juxtapose_isPurification`,
  `Papers.«arxiv-2209.05391».circuit822`, `Papers.«arxiv-2209.05391».circuit822_isPurification`.
- `Papers.«arxiv-2209.05391».purification_of_classical_code_decoder`,
  `Papers.«arxiv-2209.05391».two_mul_add_one_le_hammingMinDist_of_decoder`,
  `Papers.«arxiv-2209.05391».unique_decoding_of_two_mul_add_one_le_hammingMinDist`,
  `Papers.«arxiv-2209.05391».circuit741Legible`,
  `Papers.«arxiv-2209.05391».circuit741Scheduled`,
  `Papers.«arxiv-2209.05391».circuitPerm_circuit741Legible_ne_circuit741Scheduled`,
  `Papers.«arxiv-2209.05391».not_isNKEPurification_circuit741Scheduled`,
  `Papers.«arxiv-2209.05391».circuit741_not_full_hamming_decoder`.

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Introduction & Table 1 (`lines 129–145`) and `yquant/3-1-1`: `circuit311`.
  - Section 2.2 (`sec:small-circuits`, `lines 281–311`) and `yquant/{5-1-2a,5-1-2b}`:
    lower bounds, `circuit311Alt`, `no_short_311_purification`, `circuit512a`, `circuit512b`,
    and `lines 1068`: `circuitPerm_circuit512a_ne_circuit512b`.
  - Section 2.3.1 (`prop:composition`, `lines 318–356`) and `yquant/{5-1-1,7-1-2,9-1-3}`:
    `composeSingleOut`, `composeHetero`, `circuit511`, `circuit712`, `circuit913`, and
    `(15, 1, 5)` compositions.
  - Section 2.3.2 (`sec:juxtaposition`, `lines 358–374`) and `yquant/8-2-2`:
    `juxtapose`, `circuit822`.
  - Section 2.4 (`lines 376–427`) and `yquant/7-4-1`:
    `purification_of_classical_code_decoder`, `circuit741Legible`, `circuit741Scheduled`,
    and `circuit741_not_full_hamming_decoder`.

## Source notes

- At `purification.tex:338`, composing $(3, 1, 1)$ circuits into a $(5, 1, 2)$ circuit is
  stated to use $20$ gates, whereas Proposition 2 gives $5 \cdot 3 + 9 = 24$ gates.
- At `purification.tex:423` and `yquant/7-4-1` (`fig:hamming-scheduled`), the listed 8-round
  reordering commutes CNOTs (`cnot q[4]|q[3]`, `cnot q[5]|q[3]`, `cnot q[6]|q[1]`,
  `cnot q[6]|q[2]`) past non-commuting Toffoli gates (`cnot q[0]|q[3],q[6]`,
  `cnot q[1]|q[4],q[6]`, `cnot q[2]|q[5],q[6]`). Consequently, `circuit741Scheduled` is not
  logically equivalent to `circuit741Legible`, is not a `(7, 4, 1)` purification circuit on
  `{0, 1, 2, 3}` (it only purifies `{0, 3}`, failing on `Pi.single 0 1` at wires `1, 2`,
  matching the linear `2 p_0` term in Table 2 at `purification.tex:683`), and has greedy
  depth `8` while `circuit741Legible` has greedy depth `9`.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Bitmask circuit evaluator for fast decidable verification -/

private def maskToVec (n m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

private def stepMask {n : ℕ} (m : ℕ) : Gate (Fin n) → ℕ
  | .cnot c t _ => if m.testBit c.1 then m ^^^ (1 <<< t.1) else m
  | .toffoli c₁ c₂ t _ _ _ =>
      if m.testBit c₁.1 && m.testBit c₂.1 then m ^^^ (1 <<< t.1) else m

private def runMask {n : ℕ} (circ : List (Gate (Fin n))) (m : ℕ) : ℕ :=
  circ.foldl stepMask m

private lemma testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma maskToVec_xor_shift (n m t : ℕ) :
    maskToVec n (m ^^^ (1 <<< t)) =
      fun i ↦ if i.1 = t then maskToVec n m i + 1 else maskToVec n m i := by
  ext i
  by_cases hi : i.1 = t
  · simp only [maskToVec, Nat.testBit_xor, testBit_one_shiftLeft, hi, decide_true, ↓reduceIte]
    cases m.testBit t <;> decide
  · have hne : ¬ t = i.1 := fun h ↦ hi h.symm
    simp only [maskToVec, Nat.testBit_xor, testBit_one_shiftLeft, hi, ↓reduceIte, hne,
      decide_false]
    cases m.testBit i.1 <;> decide

private lemma maskToVec_stepMask {n : ℕ} (m : ℕ) (g : Gate (Fin n)) :
    maskToVec n (stepMask m g) = gatePerm g (maskToVec n m) := by
  cases g with
  | cnot c t hct =>
    ext i
    simp only [stepMask]
    by_cases hc : m.testBit c.1 = true
    · simp only [hc, ↓reduceIte, maskToVec_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hc]
      · have hvi : i.1 ≠ t.1 := Fin.val_ne_of_ne hi
        simp only [hvi, ↓reduceIte, gatePerm_cnot_apply, Function.update_of_ne hi]
    · have hcf : m.testBit c.1 = false := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hcf]
      · rw [gatePerm_cnot_apply, Function.update_of_ne hi]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    ext i
    simp only [stepMask]
    by_cases hc : (m.testBit c₁.1 && m.testBit c₂.1) = true
    · obtain ⟨hc₁, hc₂⟩ := Bool.and_eq_true_iff.mp hc
      simp only [hc, ↓reduceIte, maskToVec_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hc₁, hc₂]
      · have hvi : i.1 ≠ t.1 := Fin.val_ne_of_ne hi
        simp only [hvi, ↓reduceIte, gatePerm_toffoli_apply, Function.update_of_ne hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp only [gatePerm_toffoli_apply_target, maskToVec]
        cases h1 : m.testBit c₁.1 <;> cases h2 : m.testBit c₂.1 <;> simp_all
      · rw [gatePerm_toffoli_apply, Function.update_of_ne hi]

private lemma maskToVec_runMask {n : ℕ} (circ : List (Gate (Fin n))) (m : ℕ) :
    maskToVec n (runMask circ m) = circuitPerm circ (maskToVec n m) := by
  induction circ generalizing m with
  | nil => rfl
  | cons g gs ih =>
    simp only [runMask, List.foldl_cons, circuitPerm_cons_apply]
    rw [← runMask, ih, maskToVec_stepMask]

private lemma maskToVec_shiftLeft_one {n : ℕ} (a : Fin n) :
    maskToVec n (1 <<< a.1) = Pi.single a (1 : ZMod 2) := by
  ext i
  rw [maskToVec, testBit_one_shiftLeft]
  by_cases hi : i = a
  · subst hi; simp
  · have hne : a.1 ≠ i.1 := (Fin.val_ne_of_ne hi).symm
    simp [hne, hi]

private lemma maskToVec_or_shift {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    maskToVec n ((1 <<< a.1) ||| (1 <<< b.1)) =
      Pi.single a (1 : ZMod 2) + Pi.single b (1 : ZMod 2) := by
  ext i
  rw [maskToVec, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft, Pi.add_apply]
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact False.elim (hab (ha.trans hb.symm))
  · subst ha; simp [Fin.val_ne_of_ne hb, Ne.symm hb]
  · subst hb; simp [Fin.val_ne_of_ne ha, Ne.symm ha]
  · simp [Fin.val_ne_of_ne ha, Fin.val_ne_of_ne hb, Ne.symm ha, Ne.symm hb]

/-! ### Space bounds and small purification circuits -/

private lemma card_vanishing_on_subset (n : ℕ) (K : Finset (Fin n)) :
    (Finset.univ.filter fun y : Fin n → ZMod 2 ↦ ∀ i ∈ K, y i = 0).card =
      2 ^ (n - K.card) := by
  classical
  let e : {y : Fin n → ZMod 2 // ∀ i ∈ K, y i = 0} ≃ ({i : Fin n // i ∉ K} → ZMod 2) :=
    { toFun := fun y i ↦ y.1 i.1
      invFun := fun z ↦ ⟨fun i ↦ if hi : i ∈ K then 0 else z ⟨i, hi⟩, fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ K <;> simp [hi, hy]
      right_inv := fun z ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Necessary sphere-packing volume bound for any `(n, k, e)` purification circuit:
`k ≤ n` and `TauCeti.hammingBallVolume 2 n e ≤ 2 ^ (n - k)`. -/
theorem space_bound_of_isNKEPurification {n k e : ℕ} {K : Finset (Fin n)}
    {circ : List (Gate (Fin n))} (h : IsNKEPurification n k e K circ) :
    k ≤ n ∧ TauCeti.hammingBallVolume 2 n e ≤ 2 ^ (n - k) := by
  classical
  rw [isNKEPurification_def, isPurificationPerm_def] at h
  rcases h with ⟨hk, hperm⟩
  refine ⟨hk ▸ K.card_le_univ.trans_eq (Fintype.card_fin n), ?_⟩
  let B : Finset (Fin n → ZMod 2) := TauCeti.hammingBall (0 : Fin n → ZMod 2) e
  let T : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun y : Fin n → ZMod 2 ↦ ∀ i ∈ K, y i = 0
  have hB : B.card = TauCeti.hammingBallVolume 2 n e := by
    simp [B, ZMod.card, Fintype.card_fin]
  have hT : T.card = 2 ^ (n - k) := by simpa [T, hk] using card_vanishing_on_subset n K
  rw [← hB, ← hT]
  refine Finset.card_le_card_of_injOn (circuitPerm circ) (fun x hx ↦ ?_)
    (circuitPerm circ).injective.injOn
  have hnorm : hammingNorm x ≤ e := by
    simpa [B, TauCeti.mem_hammingBall, hammingDist_zero_left] using hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperm x hnorm⟩

/-- Any `(n, 1, 1)` purification circuit uses at least `3` qubits (`3 ≤ n`). -/
theorem purification_three_le_of_one_one {n : ℕ} {K : Finset (Fin n)}
    {circ : List (Gate (Fin n))} (h : IsNKEPurification n 1 1 K circ) : 3 ≤ n := by
  obtain ⟨_, hbound⟩ := space_bound_of_isNKEPurification h
  have hvol : TauCeti.hammingBallVolume 2 n 1 = 1 + n := by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def]
  rw [hvol] at hbound
  by_contra hlt
  have hlt' : n < 3 := Nat.lt_of_not_ge hlt
  interval_cases n <;> omega

/-- Any `(n, 1, 2)` purification circuit uses at least `5` qubits (`5 ≤ n`). -/
theorem purification_five_le_of_one_two {n : ℕ} {K : Finset (Fin n)}
    {circ : List (Gate (Fin n))} (h : IsNKEPurification n 1 2 K circ) : 5 ≤ n := by
  obtain ⟨_, hbound⟩ := space_bound_of_isNKEPurification h
  have hvol : TauCeti.hammingBallVolume 2 n 2 = 1 + n + n.choose 2 := by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def, add_assoc]
  rw [hvol] at hbound
  by_contra hlt
  have hlt' : n < 5 := Nat.lt_of_not_ge hlt
  interval_cases n <;> simp_all [Nat.choose]

/-- The canonical 3-qubit `(3, 1, 1)` purification circuit: CNOT(0→1), CNOT(0→2),
Toffoli(1,2→0). -/
@[expose] def circuit311 : List (Gate (Fin 3)) :=
  [Gate.cnot 0 1 (by decide), Gate.cnot 0 2 (by decide),
    Gate.toffoli 1 2 0 (by decide) (by decide) (by decide)]

theorem circuit311_def :
    circuit311 = [Gate.cnot 0 1 (by decide), Gate.cnot 0 2 (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide)] := rfl

@[simp] theorem circuit311_length : circuit311.length = 3 := rfl
@[simp] theorem circuit311_depth : (greedySchedule circuit311).depth = 3 := rfl

/-- Closed-form action of `circuit311` on any 3-qubit basis vector `x`. -/
theorem circuitPerm_circuit311_apply (x : Fin 3 → ZMod 2) :
    circuitPerm circuit311 x =
      ![x 0 + (x 1 + x 0) * (x 2 + x 0), x 1 + x 0, x 2 + x 0] := by
  ext i
  fin_cases i <;> simp [circuit311, gatePerm_cnot_apply, gatePerm_toffoli_apply]

/-- `circuit311` outputs `0` on wire `0` if and only if the input has weight at most `1`. -/
theorem circuitPerm_circuit311_zero_iff (x : Fin 3 → ZMod 2) :
    circuitPerm circuit311 x 0 = 0 ↔ hammingNorm x ≤ 1 := by
  rw [circuitPerm_circuit311_apply]
  simp only [Matrix.cons_val_zero]
  have hsum : hammingNorm x =
      (if x 0 ≠ 0 then 1 else 0) + (if x 1 ≠ 0 then 1 else 0) +
        (if x 2 ≠ 0 then 1 else 0) := by
    simp [hammingNorm, Fin.sum_univ_three, Finset.card_filter]
  rw [hsum]
  generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Explicit action of `circuit311` on all 8 computational basis states of 3 qubits. -/
theorem circuit311_basis_states :
    circuitPerm circuit311 ![0, 0, 0] = ![0, 0, 0] ∧
    circuitPerm circuit311 ![0, 0, 1] = ![0, 0, 1] ∧
    circuitPerm circuit311 ![0, 1, 0] = ![0, 1, 0] ∧
    circuitPerm circuit311 ![0, 1, 1] = ![1, 1, 1] ∧
    circuitPerm circuit311 ![1, 0, 0] = ![0, 1, 1] ∧
    circuitPerm circuit311 ![1, 0, 1] = ![1, 1, 0] ∧
    circuitPerm circuit311 ![1, 1, 0] = ![1, 0, 1] ∧
    circuitPerm circuit311 ![1, 1, 1] = ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [circuitPerm_circuit311_apply]; ext i; fin_cases i <;> decide)

/-- `circuit311` is a `(3, 1, 1)` purification circuit outputting on wire `0`. -/
theorem circuit311_isPurification : IsNKEPurification 3 1 1 {0} circuit311 := by
  rw [isNKEPurification_def, isPurificationPerm_def]
  refine ⟨Finset.card_singleton 0, fun x hx i hi ↦ ?_⟩
  rw [Finset.mem_singleton.mp hi]
  exact (circuitPerm_circuit311_zero_iff x).mpr hx

/-- Alternative 3-gate `(3, 1, 1)` purification circuit obtained by replacing the second CNOT of
`circuit311` with a Toffoli gate `0, 1 → 2`. -/
@[expose] def circuit311Alt : List (Gate (Fin 3)) :=
  [Gate.cnot 0 1 (by decide), Gate.toffoli 0 1 2 (by decide) (by decide) (by decide),
    Gate.toffoli 1 2 0 (by decide) (by decide) (by decide)]

theorem circuit311Alt_def :
    circuit311Alt = [Gate.cnot 0 1 (by decide),
      Gate.toffoli 0 1 2 (by decide) (by decide) (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide)] := rfl

@[simp]
theorem circuit311Alt_length : circuit311Alt.length = 3 := rfl

/-- Closed-form action of `circuit311Alt` on any 3-qubit basis vector `x`. -/
theorem circuitPerm_circuit311Alt_apply (x : Fin 3 → ZMod 2) :
    circuitPerm circuit311Alt x =
      ![x 0 + (x 1 + x 0) * (x 2 + x 0 * (x 1 + x 0)), x 1 + x 0, x 2 + x 0 * (x 1 + x 0)] := by
  ext i
  fin_cases i <;> simp [circuit311Alt, gatePerm_cnot_apply, gatePerm_toffoli_apply]

/-- `circuit311Alt` is a `(3, 1, 1)` purification circuit outputting on wire `0`. -/
theorem circuit311Alt_isPurification : IsNKEPurification 3 1 1 {0} circuit311Alt := by
  rw [isNKEPurification_def, isPurificationPerm_def]
  refine ⟨Finset.card_singleton 0, fun x hx i hi ↦ ?_⟩
  rw [Finset.mem_singleton.mp hi, circuitPerm_circuit311Alt_apply]
  simp only [Matrix.cons_val_zero]
  have hsum : hammingNorm x =
      (if x 0 ≠ 0 then 1 else 0) + (if x 1 ≠ 0 then 1 else 0) +
        (if x 2 ≠ 0 then 1 else 0) := by
    simp [hammingNorm, Fin.sum_univ_three, Finset.card_filter]
  rw [hsum] at hx
  generalize x 0 = a at hx ⊢; generalize x 1 = b at hx ⊢; generalize x 2 = c at hx ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> (revert hx; decide)

/-- `circuit311` and `circuit311Alt` realize distinct permutations of `Fin 3 → ZMod 2`. -/
theorem circuitPerm_circuit311_ne_circuit311Alt :
    circuitPerm circuit311 ≠ circuitPerm circuit311Alt := by
  intro h
  have h1 := congrFun (congrArg (fun σ ↦ σ ![1, 1, 0]) h) 2
  rw [circuitPerm_circuit311_apply, circuitPerm_circuit311Alt_apply] at h1
  revert h1; decide

private lemma hammingNorm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
  rw [hammingNorm]
  have hfilt : (Finset.univ.filter fun j : ι ↦ (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j ≠ 0) =
      {i} := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hfilt, Finset.card_singleton]

private lemma gatePerm_toffoli_eq_self_of_single {ι : Type*} [DecidableEq ι]
    (c₁ c₂ t : ι) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (o : ι) :
    gatePerm (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂) (Pi.single o 1) = Pi.single o 1 := by
  ext i
  rw [gatePerm_toffoli_apply]
  by_cases hi : i = t
  · subst hi
    rw [Function.update_self]
    by_cases ho : c₁ = o
    · subst ho; simp [Pi.single_apply, h₁₂]
    · simp [Pi.single_apply, Ne.symm ho]
  · rw [Function.update_of_ne hi]

/-- No 3-qubit circuit of at most `2` gates is a `(3, 1, 1)` purification circuit for any
single nominated output wire. -/
theorem no_short_311_purification (K : Finset (Fin 3)) (circ : List (Gate (Fin 3)))
    (hK : K.card = 1) (hlen : circ.length ≤ 2) :
    ¬ IsNKEPurification 3 1 1 K circ := by
  rw [isNKEPurification_def, isPurificationPerm_def]
  rintro ⟨_, hperm⟩
  obtain ⟨o, rfl⟩ := Finset.card_eq_one.mp hK
  have ho_mem : o ∈ ({o} : Finset (Fin 3)) := Finset.mem_singleton_self o
  have hsingle : ∀ a : Fin 3, circuitPerm circ (Pi.single a 1) o = 0 := fun a ↦
    hperm (Pi.single a 1) (by rw [hammingNorm_single_one]) o ho_mem
  have one_gate_fail : ∀ g : Gate (Fin 3), gatePerm g (Pi.single o 1) o ≠ 0 := fun g ↦ by
    cases g with
    | cnot c t hct =>
      rw [gatePerm_cnot_apply]
      by_cases hot : o = t
      · subst hot; simp [hct]
      · rw [Function.update_of_ne hot, Pi.single_eq_same]; exact one_ne_zero
    | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
      rw [gatePerm_toffoli_eq_self_of_single]; simp
  match circ with
  | [] => have h0 := hsingle o; simp at h0
  | [g] =>
    have h0 := hsingle o
    simp only [circuitPerm_singleton] at h0
    exact one_gate_fail g h0
  | [g₁, g₂] =>
    have h0 := hsingle o
    simp only [circuitPerm_cons_apply, circuitPerm_singleton] at h0
    cases g₁ with
    | toffoli a b c hab ha hb =>
      rw [gatePerm_toffoli_eq_self_of_single] at h0
      exact one_gate_fail g₂ h0
    | cnot c₁ t₁ hc₁t₁ =>
      by_cases hc₁ : c₁ = o
      · obtain rfl := hc₁
        let y : Fin 3 → ZMod 2 := gatePerm (Gate.cnot c₁ t₁ hc₁t₁) (Pi.single c₁ 1)
        change gatePerm g₂ y c₁ = 0 at h0
        have hy_o : y c₁ = 1 := by simp [y, hc₁t₁]
        have hy_other : ∀ r : Fin 3, r ≠ c₁ → r ≠ t₁ → y r = 0 := fun r hrc hrt ↦ by
          simp [y, hrt, hrc]
        cases g₂ with
        | cnot c₂ t₂ hc₂t₂ =>
          have ht₂ : t₂ = c₁ := by_contra fun hne ↦ by
            simp [hy_o, Function.update_of_ne (Ne.symm hne)] at h0
          obtain rfl := ht₂
          have hc₂ : c₂ = t₁ := by_contra fun hne ↦ by
            simp [hy_o, hy_other c₂ hc₂t₂ hne] at h0
          obtain rfl := hc₂
          have h1 := hsingle c₂
          simp only [circuitPerm_cons_apply, circuitPerm_singleton] at h1
          have hg1 : gatePerm (Gate.cnot t₂ c₂ hc₁t₁) (Pi.single c₂ 1) = Pi.single c₂ 1 := by
            ext i; rw [gatePerm_cnot_apply]
            by_cases hit : i = c₂
            · subst hit; simp [hc₁t₁]
            · rw [Function.update_of_ne hit]
          rw [hg1, gatePerm_cnot_apply_target, Pi.single_eq_same,
            Pi.single_eq_of_ne hc₁t₁, zero_add] at h1
          exact one_ne_zero h1
        | toffoli a b t₂ hab ha hb =>
          have ht₂ : t₂ = c₁ := by_contra fun hne ↦ by
            simp [hy_o, Function.update_of_ne (Ne.symm hne)] at h0
          obtain rfl := ht₂
          have hprod : y a * y b = 0 := by
            by_cases ha1 : a = t₁
            · subst ha1; simp [hy_other b hb hab.symm]
            · simp [hy_other a ha ha1]
          simp [hy_o, hprod] at h0
      · have hg1 : gatePerm (Gate.cnot c₁ t₁ hc₁t₁) (Pi.single o 1) = Pi.single o 1 := by
          ext i; rw [gatePerm_cnot_apply]
          by_cases hit : i = t₁
          · subst hit; simp [Pi.single_apply, Ne.symm hc₁]
          · rw [Function.update_of_ne hit]
        rw [hg1] at h0
        exact one_gate_fail g₂ h0
  | _ :: _ :: _ :: _ => simp at hlen

/-- First length-9 `(5, 1, 2)` purification circuit (`yquant/5-1-2a`). -/
@[expose] def circuit512a : List (Gate (Fin 5)) :=
  [ Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
    Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
    Gate.cnot 0 1 (by decide), Gate.cnot 0 2 (by decide),
    Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
    Gate.toffoli 3 4 0 (by decide) (by decide) (by decide),
    Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
    Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
    Gate.toffoli 3 4 0 (by decide) (by decide) (by decide) ]

theorem circuit512a_def : circuit512a =
    [ Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
      Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
      Gate.cnot 0 1 (by decide), Gate.cnot 0 2 (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
      Gate.toffoli 3 4 0 (by decide) (by decide) (by decide),
      Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
      Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
      Gate.toffoli 3 4 0 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit512a_length : circuit512a.length = 9 := rfl
@[simp] theorem circuit512a_depth : (greedySchedule circuit512a).depth = 9 := rfl

/-- Second length-9 `(5, 1, 2)` purification circuit (`yquant/5-1-2b`). -/
@[expose] def circuit512b : List (Gate (Fin 5)) :=
  [ Gate.toffoli 1 2 3 (by decide) (by decide) (by decide), Gate.cnot 0 1 (by decide),
    Gate.cnot 0 2 (by decide), Gate.toffoli 2 1 0 (by decide) (by decide) (by decide),
    Gate.cnot 0 4 (by decide), Gate.toffoli 3 2 0 (by decide) (by decide) (by decide),
    Gate.toffoli 1 4 2 (by decide) (by decide) (by decide),
    Gate.toffoli 0 4 3 (by decide) (by decide) (by decide),
    Gate.toffoli 3 2 0 (by decide) (by decide) (by decide) ]

theorem circuit512b_def : circuit512b =
    [ Gate.toffoli 1 2 3 (by decide) (by decide) (by decide), Gate.cnot 0 1 (by decide),
      Gate.cnot 0 2 (by decide), Gate.toffoli 2 1 0 (by decide) (by decide) (by decide),
      Gate.cnot 0 4 (by decide), Gate.toffoli 3 2 0 (by decide) (by decide) (by decide),
      Gate.toffoli 1 4 2 (by decide) (by decide) (by decide),
      Gate.toffoli 0 4 3 (by decide) (by decide) (by decide),
      Gate.toffoli 3 2 0 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit512b_length : circuit512b.length = 9 := rfl
@[simp] theorem circuit512b_depth : (greedySchedule circuit512b).depth = 9 := rfl

private lemma vector_eq_zero_of_hammingNorm_eq_zero {ι : Type*} [Fintype ι]
    {x : ι → ZMod 2} (hx : hammingNorm x = 0) : x = 0 := by
  classical
  ext i
  by_contra hne
  have hmem : i ∈ Finset.univ.filter fun j : ι ↦ x j ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
  have hpos : 0 < hammingNorm x := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

private lemma isPurificationPerm_of_mask_le_one {n : ℕ} {K : Finset (Fin n)}
    {circ : List (Gate (Fin n))}
    (h1 : ∀ a : Fin n, ∀ k ∈ K, (runMask circ (1 <<< a.1)).testBit k.1 = false) :
    IsPurificationPerm K 1 (circuitPerm circ) := by
  rw [isPurificationPerm_def]
  intro x hx k hk
  have hcases : hammingNorm x = 0 ∨ hammingNorm x = 1 := by omega
  rcases hcases with h0 | h1'
  · rw [vector_eq_zero_of_hammingNorm_eq_zero h0, circuitPerm_zero]; rfl
  · obtain ⟨a, rfl⟩ := TauCeti.eq_single_of_hammingNorm_eq_one h1'
    rw [← maskToVec_shiftLeft_one, ← maskToVec_runMask]
    simp [maskToVec, h1 a k hk]

private lemma isPurificationPerm_of_mask_le_two {n : ℕ} {K : Finset (Fin n)}
    {circ : List (Gate (Fin n))}
    (h1 : ∀ a : Fin n, ∀ k ∈ K, (runMask circ (1 <<< a.1)).testBit k.1 = false)
    (h2 : ∀ a b : Fin n, a ≠ b →
      ∀ k ∈ K, (runMask circ ((1 <<< a.1) ||| (1 <<< b.1))).testBit k.1 = false) :
    IsPurificationPerm K 2 (circuitPerm circ) := by
  rw [isPurificationPerm_def]
  intro x hx k hk
  have hcases : hammingNorm x = 0 ∨ hammingNorm x = 1 ∨ hammingNorm x = 2 := by omega
  rcases hcases with h0 | h1' | h2'
  · rw [vector_eq_zero_of_hammingNorm_eq_zero h0, circuitPerm_zero]; rfl
  · obtain ⟨a, rfl⟩ := TauCeti.eq_single_of_hammingNorm_eq_one h1'
    rw [← maskToVec_shiftLeft_one, ← maskToVec_runMask]
    simp [maskToVec, h1 a k hk]
  · obtain ⟨a, b, hab, rfl⟩ := TauCeti.eq_single_add_single_of_hammingNorm_eq_two h2'
    rw [← maskToVec_or_shift hab, ← maskToVec_runMask]
    simp [maskToVec, h2 a b hab k hk]

/-- `circuit512a` is a `(5, 1, 2)` purification circuit outputting on wire `0`. -/
theorem circuit512a_isPurification : IsNKEPurification 5 1 2 {0} circuit512a := by
  rw [isNKEPurification_def]
  exact ⟨Finset.card_singleton 0, isPurificationPerm_of_mask_le_two (by decide) (by decide)⟩

/-- `circuit512b` is a `(5, 1, 2)` purification circuit outputting on wire `0`. -/
theorem circuit512b_isPurification : IsNKEPurification 5 1 2 {0} circuit512b := by
  rw [isNKEPurification_def]
  exact ⟨Finset.card_singleton 0, isPurificationPerm_of_mask_le_two (by decide) (by decide)⟩

/-- `circuit512a` and `circuit512b` realize distinct permutations on `Fin 5 → ZMod 2`. -/
theorem circuitPerm_circuit512a_ne_circuit512b :
    circuitPerm circuit512a ≠ circuitPerm circuit512b := by
  intro h
  have hvec : maskToVec 5 6 = ![0, 1, 1, 0, 0] := by ext i; fin_cases i <;> decide
  have h1 := congrFun (congrArg (fun σ ↦ σ (maskToVec 5 6)) h) 2
  rw [← maskToVec_runMask, ← maskToVec_runMask] at h1
  revert h1; decide

/-! ### Composition of purification circuits -/

private lemma circuitPerm_flatMap_disjoint_list {ι β : Type*} [DecidableEq β]
    {n_fn : ι → Type*} [∀ j, DecidableEq (n_fn j)]
    (f : ∀ j, n_fn j ↪ β)
    (hdisj : ∀ j₁ j₂ a₁ a₂, j₁ ≠ j₂ → f j₁ a₁ ≠ f j₂ a₂)
    (cs : ∀ j, List (Gate (n_fn j))) (ls : List ι) (hl : ls.Nodup)
    (x : β → ZMod 2) :
    (∀ j ∈ ls, (circuitPerm (ls.flatMap fun k ↦ mapCircuit (f k) (cs k)) x) ∘ f j =
      circuitPerm (cs j) (x ∘ f j)) ∧
    (∀ j, j ∉ ls → (circuitPerm (ls.flatMap fun k ↦ mapCircuit (f k) (cs k)) x) ∘ f j =
      x ∘ f j) := by
  classical
  induction ls generalizing x with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hk_not, hks_nodup⟩
    simp only [List.flatMap_cons, circuitPerm_append]
    let y : β → ZMod 2 := circuitPerm (mapCircuit (f k) (cs k)) x
    have hy_k : y ∘ f k = circuitPerm (cs k) (x ∘ f k) :=
      circuitPerm_mapCircuit_apply_comp (f k) (cs k) x
    have hy_ne : ∀ j, j ≠ k → y ∘ f j = x ∘ f j := fun j hjk ↦ by
      ext a
      exact circuitPerm_mapCircuit_apply_of_notMem_range (f k) (cs k) x
        (by rintro ⟨a', ha'⟩; exact hdisj k j a' a hjk.symm ha')
    obtain ⟨ih_in, ih_out⟩ := ih hks_nodup y
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj'
      · rw [Equiv.Perm.mul_apply, ih_out j hk_not, hy_k]
      · have hne : j ≠ k := fun heq ↦ hk_not (heq ▸ hj')
        rw [Equiv.Perm.mul_apply, ih_in j hj', hy_ne j hne]
    · have hjk : j ≠ k := fun heq ↦ hj (heq ▸ List.mem_cons_self)
      have hjks : j ∉ ks := fun hmem ↦ hj (List.mem_cons_of_mem k hmem)
      rw [Equiv.Perm.mul_apply, ih_out j hjks, hy_ne j hjk]

private lemma circuitPerm_flatMap_disjoint {m : ℕ} {β : Type*} [DecidableEq β]
    {n_fn : Fin m → Type*} [∀ j, DecidableEq (n_fn j)]
    (f : ∀ j, n_fn j ↪ β)
    (hdisj : ∀ j₁ j₂ a₁ a₂, j₁ ≠ j₂ → f j₁ a₁ ≠ f j₂ a₂)
    (cs : ∀ j, List (Gate (n_fn j))) (x : β → ZMod 2) (j : Fin m) :
    (circuitPerm ((List.finRange m).flatMap fun k ↦ mapCircuit (f k) (cs k)) x) ∘ f j =
      circuitPerm (cs j) (x ∘ f j) :=
  (circuitPerm_flatMap_disjoint_list f hdisj cs (List.finRange m)
    (List.nodup_finRange m) x).1 j (List.mem_finRange j)

private lemma commute_gatePerm_circuitPerm_of_disjoint {ι : Type*} [DecidableEq ι]
    (g : Gate ι) (gs : List (Gate ι))
    (hd : ∀ g' ∈ gs, Disjoint g.support g'.support) :
    Commute (gatePerm g) (circuitPerm gs) := by
  induction gs with
  | nil => simp
  | cons g' gs' ih =>
    rw [circuitPerm_cons]
    refine Commute.mul_right (ih fun h hh ↦ hd h (List.mem_cons_of_mem _ hh)) ?_
    exact gatePerm_commute_of_disjoint (hd g' List.mem_cons_self)

private lemma circuitPerm_filter_commute {ι : Type*} [DecidableEq ι]
    (p : Gate ι → Bool) (gs : List (Gate ι))
    (hd : ∀ g₁ ∈ gs, ∀ g₂ ∈ gs, p g₁ = true → p g₂ = false → Disjoint g₁.support g₂.support) :
    circuitPerm gs = circuitPerm (gs.filter fun g ↦ !p g) * circuitPerm (gs.filter p) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hd' : ∀ g₁ ∈ gs, ∀ g₂ ∈ gs, p g₁ = true → p g₂ = false →
        Disjoint g₁.support g₂.support :=
      fun g₁ hg₁ g₂ hg₂ ↦ hd g₁ (List.mem_cons_of_mem _ hg₁) g₂ (List.mem_cons_of_mem _ hg₂)
    rw [circuitPerm_cons, ih hd', List.filter_cons, List.filter_cons]
    cases hp : p g
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, circuitPerm_cons]
      have hcomm : Commute (circuitPerm (gs.filter p)) (gatePerm g) := by
        refine (commute_gatePerm_circuitPerm_of_disjoint g (gs.filter p) fun g₁ hg₁ ↦ ?_).symm
        rw [List.mem_filter] at hg₁
        exact (hd g₁ (List.mem_cons_of_mem _ hg₁.1) g List.mem_cons_self hg₁.2 hp).symm
      rw [mul_assoc, hcomm.eq, ← mul_assoc]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, circuitPerm_cons, mul_assoc]

private lemma hammingNorm_eq_sum_sigma {m : ℕ} {n : Fin m → ℕ}
    (x : Fin (∑ j, n j) → ZMod 2) :
    hammingNorm x =
      ∑ j : Fin m, hammingNorm (fun i : Fin (n j) ↦ x (finSigmaFinEquiv ⟨j, i⟩)) := by
  classical
  rw [← finSigmaFinEquiv.hammingNorm_comp x]
  simp [hammingNorm, Finset.card_filter, Fintype.sum_sigma]

private lemma hammingNorm_eq_sum_prod {n₁ n₂ : ℕ} (x : Fin (n₁ * n₂) → ZMod 2) :
    hammingNorm x = ∑ j : Fin n₂, hammingNorm
      (fun i : Fin n₁ ↦ x (Fin.cast (Nat.mul_comm n₂ n₁) (finProdFinEquiv (j, i)))) := by
  classical
  let e : Fin n₂ × Fin n₁ ≃ Fin (n₁ * n₂) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n₂ n₁))
  rw [← e.hammingNorm_comp x]
  simp [hammingNorm, Finset.card_filter, Fintype.sum_prod_type, e]

/-- Qubit embedding of the `j`-th first-stage `n₁`-qubit block into `Fin (n₁ * n₂)`. -/
@[expose] def composeBlockEmbed (n₁ n₂ : ℕ) (j : Fin n₂) : Fin n₁ ↪ Fin (n₁ * n₂) where
  toFun i := Fin.cast (Nat.mul_comm n₂ n₁) (finProdFinEquiv (j, i))
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective (Fin.cast_injective _ h))

theorem composeBlockEmbed_def (n₁ n₂ : ℕ) (j : Fin n₂) :
    composeBlockEmbed n₁ n₂ j =
      ⟨fun i ↦ Fin.cast (Nat.mul_comm n₂ n₁) (finProdFinEquiv (j, i)),
        (composeBlockEmbed n₁ n₂ j).injective⟩ := rfl

@[simp]
theorem composeBlockEmbed_apply (n₁ n₂ : ℕ) (j : Fin n₂) (i : Fin n₁) :
    composeBlockEmbed n₁ n₂ j i = Fin.cast (Nat.mul_comm n₂ n₁) (finProdFinEquiv (j, i)) := rfl

/-- Second-stage qubit embedding mapping wire `j : Fin n₂` to the output `o₁` of block `j`. -/
@[expose] def composeOutEmbed (n₁ n₂ : ℕ) (o₁ : Fin n₁) : Fin n₂ ↪ Fin (n₁ * n₂) where
  toFun j := composeBlockEmbed n₁ n₂ j o₁
  inj' _ _ h := by_contra fun hne ↦
    hne (congrArg Prod.fst
      (finProdFinEquiv.injective (Fin.cast_injective (Nat.mul_comm n₂ n₁) h)))

theorem composeOutEmbed_def (n₁ n₂ : ℕ) (o₁ : Fin n₁) :
    composeOutEmbed n₁ n₂ o₁ =
      ⟨fun j ↦ composeBlockEmbed n₁ n₂ j o₁, (composeOutEmbed n₁ n₂ o₁).injective⟩ := rfl

@[simp]
theorem composeOutEmbed_apply (n₁ n₂ : ℕ) (o₁ : Fin n₁) (j : Fin n₂) :
    composeOutEmbed n₁ n₂ o₁ j = composeBlockEmbed n₁ n₂ j o₁ := rfl

private lemma composeBlockEmbed_disjoint {n₁ n₂ : ℕ} {j₁ j₂ : Fin n₂} (i₁ i₂ : Fin n₁)
    (hne : j₁ ≠ j₂) : composeBlockEmbed n₁ n₂ j₁ i₁ ≠ composeBlockEmbed n₁ n₂ j₂ i₂ := fun h ↦
  hne (congrArg Prod.fst (finProdFinEquiv.injective (Fin.cast_injective (Nat.mul_comm n₂ n₁) h)))

private lemma composeBlockEmbed_val {n₁ n₂ : ℕ} (j : Fin n₂) (i : Fin n₁) :
    (composeBlockEmbed n₁ n₂ j i).1 = i.1 + n₁ * j.1 := by
  simp [composeBlockEmbed_apply]

private lemma map_singleton_zero_composeOutEmbed (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] :
    ({0} : Finset (Fin n₂)).map (composeOutEmbed n₁ n₂ 0) = {0} := by
  rw [Finset.map_singleton]; rfl

/-- Single-output circuit composition: places `n₂` disjoint copies of `c₁` on `n₂` blocks of
`n₁` qubits (each outputting on `o₁`), then applies `c₂` to the `n₂` block outputs. -/
@[expose] def composeSingleOut {n₁ n₂ : ℕ} (o₁ : Fin n₁)
    (c₁ : List (Gate (Fin n₁))) (c₂ : List (Gate (Fin n₂))) : List (Gate (Fin (n₁ * n₂))) :=
  (List.finRange n₂).flatMap (fun j ↦ mapCircuit (composeBlockEmbed n₁ n₂ j) c₁) ++
    mapCircuit (composeOutEmbed n₁ n₂ o₁) c₂

theorem composeSingleOut_def {n₁ n₂ : ℕ} (o₁ : Fin n₁)
    (c₁ : List (Gate (Fin n₁))) (c₂ : List (Gate (Fin n₂))) :
    composeSingleOut o₁ c₁ c₂ =
      (List.finRange n₂).flatMap (fun j ↦ mapCircuit (composeBlockEmbed n₁ n₂ j) c₁) ++
        mapCircuit (composeOutEmbed n₁ n₂ o₁) c₂ := rfl

@[simp]
theorem composeSingleOut_length {n₁ n₂ : ℕ} (o₁ : Fin n₁)
    (c₁ : List (Gate (Fin n₁))) (c₂ : List (Gate (Fin n₂))) :
    (composeSingleOut o₁ c₁ c₂).length = n₂ * c₁.length + c₂.length := by
  rw [composeSingleOut_def, List.length_append, List.length_flatMap, mapCircuit_length]; simp

/-- Feeding the outputs of `n₂` copies of an `(n₁, 1, e₁)` purification circuit (`g₁` gates)
into an `(n₂, 1, e₂)` purification circuit (`g₂` gates) yields an
`(n₁ * n₂, 1, (e₁ + 1) * (e₂ + 1) - 1)` purification circuit with `n₂ * g₁ + g₂` gates. -/
theorem composeSingleOut_isPurification {n₁ n₂ e₁ e₂ : ℕ}
    {o₁ : Fin n₁} {K₂ : Finset (Fin n₂)}
    {c₁ : List (Gate (Fin n₁))} {c₂ : List (Gate (Fin n₂))}
    (hc₁ : IsNKEPurification n₁ 1 e₁ {o₁} c₁)
    (hc₂ : IsNKEPurification n₂ 1 e₂ K₂ c₂) :
    IsNKEPurification (n₁ * n₂) 1 ((e₁ + 1) * (e₂ + 1) - 1)
      (K₂.map (composeOutEmbed n₁ n₂ o₁)) (composeSingleOut o₁ c₁ c₂) ∧
      (composeSingleOut o₁ c₁ c₂).length = n₂ * c₁.length + c₂.length := by
  rw [isNKEPurification_def, isPurificationPerm_def] at hc₁ hc₂ ⊢
  refine ⟨⟨?_, ?_⟩, composeSingleOut_length o₁ c₁ c₂⟩
  · rw [Finset.card_map, hc₂.1]
  · intro x hx q hq
    rw [Finset.mem_map] at hq
    obtain ⟨o₂, ho₂, rfl⟩ := hq
    rw [composeSingleOut_def, circuitPerm_append, Equiv.Perm.mul_apply]
    let y := circuitPerm
      ((List.finRange n₂).flatMap fun j ↦ mapCircuit (composeBlockEmbed n₁ n₂ j) c₁) x
    have hval := congrFun (circuitPerm_mapCircuit_apply_comp (composeOutEmbed n₁ n₂ o₁) c₂ y) o₂
    dsimp only [Function.comp_apply] at hval
    change (circuitPerm (mapCircuit (composeOutEmbed n₁ n₂ o₁) c₂) y)
      (composeOutEmbed n₁ n₂ o₁ o₂) = 0
    rw [hval]
    refine hc₂.2 (y ∘ composeOutEmbed n₁ n₂ o₁) ?_ o₂ ho₂
    have hblock : ∀ j : Fin n₂,
        y (composeOutEmbed n₁ n₂ o₁ j) = circuitPerm c₁ (x ∘ composeBlockEmbed n₁ n₂ j) o₁ :=
      fun j ↦ congrFun (circuitPerm_flatMap_disjoint (composeBlockEmbed n₁ n₂)
        (fun _ _ a₁ a₂ hne ↦ composeBlockEmbed_disjoint a₁ a₂ hne) (fun _ ↦ c₁) x j) o₁
    have hgt : ∀ j : Fin n₂, y (composeOutEmbed n₁ n₂ o₁ j) ≠ 0 →
        e₁ + 1 ≤ hammingNorm (x ∘ composeBlockEmbed n₁ n₂ j) := fun j hne ↦ by
      by_contra hle
      exact hne ((hblock j).trans
        (hc₁.2 _ (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)) o₁ (Finset.mem_singleton_self o₁)))
    let S : Finset (Fin n₂) := Finset.univ.filter fun j ↦ y (composeOutEmbed n₁ n₂ o₁ j) ≠ 0
    have hmul : S.card * (e₁ + 1) ≤ ∑ j ∈ S, hammingNorm (x ∘ composeBlockEmbed n₁ n₂ j) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦ hgt j (Finset.mem_filter.mp hj).2
    have hsum_le : ∑ j ∈ S, hammingNorm (x ∘ composeBlockEmbed n₁ n₂ j) ≤ hammingNorm x := by
      rw [hammingNorm_eq_sum_prod x]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hpos : 1 ≤ (e₁ + 1) * (e₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hlt_card : S.card * (e₁ + 1) < (e₂ + 1) * (e₁ + 1) :=
      (hmul.trans hsum_le).trans_lt ((by omega : hammingNorm x < (e₁ + 1) * (e₂ + 1)).trans_eq
        (mul_comm _ _))
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_card)

/-- Qubit embedding of the `j`-th heterogeneous first-stage `n j`-qubit block into
`Fin (∑ k, n k)`. -/
@[expose] def heteroBlockEmbed {m : ℕ} (n : Fin m → ℕ) (j : Fin m) :
    Fin (n j) ↪ Fin (∑ k, n k) where
  toFun i := finSigmaFinEquiv ⟨j, i⟩
  inj' _ _ h := eq_of_heq (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).2

theorem heteroBlockEmbed_def {m : ℕ} (n : Fin m → ℕ) (j : Fin m) :
    heteroBlockEmbed n j =
      ⟨fun i ↦ finSigmaFinEquiv ⟨j, i⟩, (heteroBlockEmbed n j).injective⟩ := rfl

@[simp]
theorem heteroBlockEmbed_apply {m : ℕ} (n : Fin m → ℕ) (j : Fin m) (i : Fin (n j)) :
    heteroBlockEmbed n j i = finSigmaFinEquiv ⟨j, i⟩ := rfl

/-- Second-stage qubit embedding mapping wire `j : Fin m` to the output `o j` of block `j`. -/
@[expose] def heteroOutEmbed {m : ℕ} (n : Fin m → ℕ) (o : ∀ j, Fin (n j)) :
    Fin m ↪ Fin (∑ k, n k) where
  toFun j := heteroBlockEmbed n j (o j)
  inj' _ _ h := by_contra fun hne ↦
    hne (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).1

theorem heteroOutEmbed_def {m : ℕ} (n : Fin m → ℕ) (o : ∀ j, Fin (n j)) :
    heteroOutEmbed n o =
      ⟨fun j ↦ heteroBlockEmbed n j (o j), (heteroOutEmbed n o).injective⟩ := rfl

@[simp]
theorem heteroOutEmbed_apply {m : ℕ} (n : Fin m → ℕ) (o : ∀ j, Fin (n j)) (j : Fin m) :
    heteroOutEmbed n o j = heteroBlockEmbed n j (o j) := rfl

private lemma heteroBlockEmbed_disjoint {m : ℕ} {n : Fin m → ℕ} {j₁ j₂ : Fin m}
    (i₁ : Fin (n j₁)) (i₂ : Fin (n j₂)) (hne : j₁ ≠ j₂) :
    heteroBlockEmbed n j₁ i₁ ≠ heteroBlockEmbed n j₂ i₂ := fun h ↦
  hne (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).1

/-- Heterogeneous circuit composition: places disjoint first-stage circuits `c₁ j` on
blocks of sizes `n j` and feeds their nominated outputs `o j` into `c₂`. -/
@[expose] def composeHetero {m : ℕ} {n : Fin m → ℕ} (o : ∀ j, Fin (n j))
    (c₁ : ∀ j, List (Gate (Fin (n j)))) (c₂ : List (Gate (Fin m))) :
    List (Gate (Fin (∑ k, n k))) :=
  (List.finRange m).flatMap (fun j ↦ mapCircuit (heteroBlockEmbed n j) (c₁ j)) ++
    mapCircuit (heteroOutEmbed n o) c₂

theorem composeHetero_def {m : ℕ} {n : Fin m → ℕ} (o : ∀ j, Fin (n j))
    (c₁ : ∀ j, List (Gate (Fin (n j)))) (c₂ : List (Gate (Fin m))) :
    composeHetero o c₁ c₂ =
      (List.finRange m).flatMap (fun j ↦ mapCircuit (heteroBlockEmbed n j) (c₁ j)) ++
        mapCircuit (heteroOutEmbed n o) c₂ := rfl

@[simp]
theorem composeHetero_length {m : ℕ} {n : Fin m → ℕ} (o : ∀ j, Fin (n j))
    (c₁ : ∀ j, List (Gate (Fin (n j)))) (c₂ : List (Gate (Fin m))) :
    (composeHetero o c₁ c₂).length = (∑ j : Fin m, (c₁ j).length) + c₂.length := by
  rw [composeHetero_def, List.length_append, List.length_flatMap]; simp [Fin.sum_univ_def]

/-- General heterogeneous composition theorem: if each first-stage circuit `c₁ j` is
`(n j, 1, e₁ j)`, `c₂` is `(m, 1, e₂)`, and every subset `S` of size `≥ e₂ + 1` satisfies
`e < ∑ j ∈ S, (e₁ j + 1)`, then `composeHetero o c₁ c₂` is `(∑ k, n k, 1, e)`. -/
theorem composeHetero_isPurification {m : ℕ} {n e₁ : Fin m → ℕ} {e₂ e : ℕ}
    {o : ∀ j, Fin (n j)} {K₂ : Finset (Fin m)}
    {c₁ : ∀ j, List (Gate (Fin (n j)))} {c₂ : List (Gate (Fin m))}
    (hc₁ : ∀ j, IsNKEPurification (n j) 1 (e₁ j) {o j} (c₁ j))
    (hc₂ : IsNKEPurification m 1 e₂ K₂ c₂)
    (he : ∀ S : Finset (Fin m), e₂ + 1 ≤ S.card → e < ∑ j ∈ S, (e₁ j + 1)) :
    IsNKEPurification (∑ k, n k) 1 e (K₂.map (heteroOutEmbed n o)) (composeHetero o c₁ c₂) := by
  simp only [isNKEPurification_def, isPurificationPerm_def] at hc₁ hc₂ ⊢
  refine ⟨by rw [Finset.card_map, hc₂.1], fun x hx q hq ↦ ?_⟩
  rw [Finset.mem_map] at hq
  obtain ⟨o₂, ho₂, rfl⟩ := hq
  rw [composeHetero_def, circuitPerm_append, Equiv.Perm.mul_apply]
  let y := circuitPerm
    ((List.finRange m).flatMap fun j ↦ mapCircuit (heteroBlockEmbed n j) (c₁ j)) x
  have hval := congrFun (circuitPerm_mapCircuit_apply_comp (heteroOutEmbed n o) c₂ y) o₂
  dsimp only [Function.comp_apply] at hval
  change (circuitPerm (mapCircuit (heteroOutEmbed n o) c₂) y) (heteroOutEmbed n o o₂) = 0
  rw [hval]
  refine hc₂.2 (y ∘ heteroOutEmbed n o) ?_ o₂ ho₂
  have hblock : ∀ j : Fin m,
      y (heteroOutEmbed n o j) = circuitPerm (c₁ j) (x ∘ heteroBlockEmbed n j) (o j) :=
    fun j ↦ congrFun (circuitPerm_flatMap_disjoint (heteroBlockEmbed n)
      (fun _ _ a₁ a₂ hne ↦ heteroBlockEmbed_disjoint a₁ a₂ hne) c₁ x j) (o j)
  have hgt : ∀ j : Fin m, y (heteroOutEmbed n o j) ≠ 0 →
      e₁ j + 1 ≤ hammingNorm (x ∘ heteroBlockEmbed n j) := fun j hne ↦ by
    by_contra hle
    exact hne ((hblock j).trans
      ((hc₁ j).2 _ (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)) (o j)
        (Finset.mem_singleton_self _)))
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ y (heteroOutEmbed n o j) ≠ 0
  by_contra hbig
  have hge : e₂ + 1 ≤ S.card := Nat.lt_of_not_ge hbig
  have hsum1 : ∑ j ∈ S, (e₁ j + 1) ≤ ∑ j ∈ S, hammingNorm (x ∘ heteroBlockEmbed n j) :=
    Finset.sum_le_sum fun j hj ↦ hgt j (Finset.mem_filter.mp hj).2
  have hsum2 : ∑ j ∈ S, hammingNorm (x ∘ heteroBlockEmbed n j) ≤ hammingNorm x := by
    rw [hammingNorm_eq_sum_sigma x]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hstrict := he S hge
  omega

/-- Interpolated `(5, 1, 1)` circuit combining one `(3, 1, 1)` block and two naive wires
(`yquant/5-1-1`). -/
@[expose] def circuit511 : List (Gate (Fin 5)) :=
  [ Gate.cnot 0 1 (by decide), Gate.cnot 0 2 (by decide),
    Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
    Gate.cnot 0 3 (by decide), Gate.cnot 0 4 (by decide),
    Gate.toffoli 3 4 0 (by decide) (by decide) (by decide) ]

theorem circuit511_def : circuit511 =
    [ Gate.cnot 0 1 (by decide), Gate.cnot 0 2 (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
      Gate.cnot 0 3 (by decide), Gate.cnot 0 4 (by decide),
      Gate.toffoli 3 4 0 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit511_length : circuit511.length = 6 := rfl
@[simp] theorem circuit511_depth : (greedySchedule circuit511).depth = 6 := rfl

/-- `circuit511` is a `(5, 1, 1)` purification circuit outputting on wire `0`. -/
theorem circuit511_isPurification : IsNKEPurification 5 1 1 {0} circuit511 := by
  rw [isNKEPurification_def]
  exact ⟨Finset.card_singleton 0, isPurificationPerm_of_mask_le_one (by decide)⟩

/-- Interpolated `(7, 1, 2)` circuit combining two `(3, 1, 1)` blocks and one naive wire
(`yquant/7-1-2`). -/
@[expose] def circuit712 : List (Gate (Fin 7)) :=
  [ Gate.cnot 3 4 (by decide), Gate.cnot 0 1 (by decide), Gate.cnot 3 5 (by decide),
    Gate.cnot 0 2 (by decide), Gate.toffoli 4 5 3 (by decide) (by decide) (by decide),
    Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
    Gate.cnot 0 3 (by decide), Gate.cnot 0 6 (by decide),
    Gate.toffoli 3 6 0 (by decide) (by decide) (by decide) ]

theorem circuit712_def : circuit712 =
    [ Gate.cnot 3 4 (by decide), Gate.cnot 0 1 (by decide), Gate.cnot 3 5 (by decide),
      Gate.cnot 0 2 (by decide), Gate.toffoli 4 5 3 (by decide) (by decide) (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
      Gate.cnot 0 3 (by decide), Gate.cnot 0 6 (by decide),
      Gate.toffoli 3 6 0 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit712_length : circuit712.length = 9 := rfl
@[simp] theorem circuit712_depth : (greedySchedule circuit712).depth = 6 := rfl

/-- `circuit712` is a `(7, 1, 2)` purification circuit outputting on wire `0`. -/
theorem circuit712_isPurification : IsNKEPurification 7 1 2 {0} circuit712 := by
  rw [isNKEPurification_def]
  exact ⟨Finset.card_singleton 0, isPurificationPerm_of_mask_le_two (by decide) (by decide)⟩

/-- Composed `(9, 1, 3)` circuit combining four `(3, 1, 1)` circuits (`yquant/9-1-3`). -/
@[expose] def circuit913 : List (Gate (Fin 9)) :=
  [ Gate.cnot 6 7 (by decide), Gate.cnot 3 4 (by decide), Gate.cnot 0 1 (by decide),
    Gate.cnot 6 8 (by decide), Gate.cnot 3 5 (by decide), Gate.cnot 0 2 (by decide),
    Gate.toffoli 7 8 6 (by decide) (by decide) (by decide),
    Gate.toffoli 4 5 3 (by decide) (by decide) (by decide),
    Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
    Gate.cnot 0 3 (by decide), Gate.cnot 0 6 (by decide),
    Gate.toffoli 3 6 0 (by decide) (by decide) (by decide) ]

theorem circuit913_def : circuit913 =
    [ Gate.cnot 6 7 (by decide), Gate.cnot 3 4 (by decide), Gate.cnot 0 1 (by decide),
      Gate.cnot 6 8 (by decide), Gate.cnot 3 5 (by decide), Gate.cnot 0 2 (by decide),
      Gate.toffoli 7 8 6 (by decide) (by decide) (by decide),
      Gate.toffoli 4 5 3 (by decide) (by decide) (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
      Gate.cnot 0 3 (by decide), Gate.cnot 0 6 (by decide),
      Gate.toffoli 3 6 0 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit913_length : circuit913.length = 12 := rfl
@[simp] theorem circuit913_depth : (greedySchedule circuit913).depth = 6 := rfl

private lemma composeBlockEmbed_three_three (j i : Fin 3) :
    composeBlockEmbed 3 3 j i = ⟨i.1 + 3 * j.1, by omega⟩ :=
  Fin.ext (composeBlockEmbed_val j i)

/-- `circuit913` realizes the same permutation as `composeSingleOut 0 circuit311 circuit311`
and is a `(9, 1, 3)` purification circuit outputting on wire `0`. -/
theorem circuit913_isPurification : IsNKEPurification 9 1 3 {0} circuit913 := by
  have hcomp := (composeSingleOut_isPurification circuit311_isPurification
    circuit311_isPurification).1
  rw [isNKEPurification_def, isPurificationPerm_def] at hcomp ⊢
  have hK := map_singleton_zero_composeOutEmbed 3 3
  let stage1 : List (Gate (Fin 9)) :=
    [ Gate.cnot 6 7 (by decide), Gate.cnot 3 4 (by decide), Gate.cnot 0 1 (by decide),
      Gate.cnot 6 8 (by decide), Gate.cnot 3 5 (by decide), Gate.cnot 0 2 (by decide),
      Gate.toffoli 7 8 6 (by decide) (by decide) (by decide),
      Gate.toffoli 4 5 3 (by decide) (by decide) (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide) ]
  let stage2 : List (Gate (Fin 9)) :=
    [ Gate.cnot 0 3 (by decide), Gate.cnot 0 6 (by decide),
      Gate.toffoli 3 6 0 (by decide) (by decide) (by decide) ]
  have h913_eq : circuit913 = stage1 ++ stage2 := rfl
  let p0 : Gate (Fin 9) → Bool := fun g ↦ decide (g.target < 3)
  let p1 : Gate (Fin 9) → Bool := fun g ↦ decide (g.target < 6)
  have hp0 : circuitPerm stage1 =
      circuitPerm (stage1.filter fun g ↦ !p0 g) * circuitPerm (stage1.filter p0) :=
    circuitPerm_filter_commute p0 stage1 (by decide)
  have hp1 : circuitPerm (stage1.filter fun g ↦ !p0 g) =
      circuitPerm ((stage1.filter fun g ↦ !p0 g).filter fun g ↦ !p1 g) *
        circuitPerm ((stage1.filter fun g ↦ !p0 g).filter p1) :=
    circuitPerm_filter_commute p1 (stage1.filter fun g ↦ !p0 g) (by decide)
  have hf0 : stage1.filter p0 = [Gate.cnot 0 1 (by decide), Gate.cnot 0 2 (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide)] := rfl
  have hf1 : (stage1.filter fun g ↦ !p0 g).filter p1 = [Gate.cnot 3 4 (by decide),
      Gate.cnot 3 5 (by decide), Gate.toffoli 4 5 3 (by decide) (by decide) (by decide)] := rfl
  have hf2 : (stage1.filter fun g ↦ !p0 g).filter (fun g ↦ !p1 g) = [Gate.cnot 6 7 (by decide),
      Gate.cnot 6 8 (by decide), Gate.toffoli 7 8 6 (by decide) (by decide) (by decide)] := rfl
  have hseq : composeSingleOut (0 : Fin 3) circuit311 circuit311 =
      ((stage1.filter p0) ++ ((stage1.filter fun g ↦ !p0 g).filter p1)) ++
        ((stage1.filter fun g ↦ !p0 g).filter fun g ↦ !p1 g) ++ stage2 := by
    rw [hf0, hf1, hf2]
    simp only [composeSingleOut_def, List.finRange_succ, List.finRange_zero,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, circuit311_def,
      mapCircuit_cons, mapCircuit_nil, mapGate_cnot, mapGate_toffoli,
      List.map_cons, List.map_nil, composeOutEmbed_apply, composeBlockEmbed_three_three,
      List.cons_append, List.nil_append, stage2,
      List.cons.injEq, Gate.cnot.injEq, Gate.toffoli.injEq, Fin.ext_iff]
    decide
  have hperm_eq : circuitPerm circuit913 =
      circuitPerm (composeSingleOut (0 : Fin 3) circuit311 circuit311) := by
    rw [h913_eq, hseq, circuitPerm_append, circuitPerm_append, circuitPerm_append,
      circuitPerm_append, hp0, hp1, mul_assoc]
  refine ⟨Finset.card_singleton 0, ?_⟩
  rw [hperm_eq]
  simpa [hK] using hcomp.2

/-- `(15, 1, 5)` purification circuit obtained by feeding three `(5, 1, 2)` circuits into a
`(3, 1, 1)` circuit (`5`-into-`3`, 30 gates). -/
@[expose] def circuit15FiveIntoThree : List (Gate (Fin (5 * 3))) :=
  composeSingleOut (0 : Fin 5) circuit512a circuit311

theorem circuit15FiveIntoThree_def :
    circuit15FiveIntoThree = composeSingleOut (0 : Fin 5) circuit512a circuit311 := rfl

/-- `(15, 1, 5)` purification circuit obtained by feeding five `(3, 1, 1)` circuits into a
`(5, 1, 2)` circuit (`3`-into-`5`, 24 gates). -/
@[expose] def circuit15ThreeIntoFive : List (Gate (Fin (3 * 5))) :=
  composeSingleOut (0 : Fin 3) circuit311 circuit512a

theorem circuit15ThreeIntoFive_def :
    circuit15ThreeIntoFive = composeSingleOut (0 : Fin 3) circuit311 circuit512a := rfl

/-- `5`-into-`3` composition gives a `(15, 1, 5)` purification circuit with `30` gates. -/
theorem circuit15FiveIntoThree_isPurification :
    IsNKEPurification 15 1 5 {0} circuit15FiveIntoThree ∧
      circuit15FiveIntoThree.length = 30 := by
  have h := composeSingleOut_isPurification circuit512a_isPurification circuit311_isPurification
  rw [map_singleton_zero_composeOutEmbed 5 3] at h
  simpa [circuit15FiveIntoThree_def] using h

/-- `3`-into-`5` composition gives a `(15, 1, 5)` purification circuit with `24` gates (rather
than the `20` stated in `purification.tex:338`). -/
theorem circuit15ThreeIntoFive_isPurification :
    IsNKEPurification 15 1 5 {0} circuit15ThreeIntoFive ∧
      circuit15ThreeIntoFive.length = 24 := by
  have h := composeSingleOut_isPurification circuit311_isPurification circuit512a_isPurification
  rw [map_singleton_zero_composeOutEmbed 3 5] at h
  simpa [circuit15ThreeIntoFive_def] using h

/-- Formalization note (`purification.tex:338`): `3`-into-`5` composition uses `24` gates,
not `20`. -/
theorem circuit15ThreeIntoFive_length_ne_twenty :
    circuit15ThreeIntoFive.length = 24 ∧ circuit15ThreeIntoFive.length ≠ 20 :=
  ⟨circuit15ThreeIntoFive_isPurification.2, by rw [circuit15ThreeIntoFive_isPurification.2]; decide⟩

/-! ### Juxtaposition and overlapping circuits -/

/-- Qubit embedding of the `j`-th copy of `Fin n` into `Fin (m * n)` for parallel
juxtaposition. -/
@[expose] def juxtaposeEmbed (m n : ℕ) (j : Fin m) : Fin n ↪ Fin (m * n) where
  toFun i := finProdFinEquiv (j, i)
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective h)

theorem juxtaposeEmbed_def (m n : ℕ) (j : Fin m) :
    juxtaposeEmbed m n j =
      ⟨fun i ↦ finProdFinEquiv (j, i), (juxtaposeEmbed m n j).injective⟩ := rfl

@[simp]
theorem juxtaposeEmbed_apply (m n : ℕ) (j : Fin m) (i : Fin n) :
    juxtaposeEmbed m n j i = finProdFinEquiv (j, i) := rfl

private lemma juxtaposeEmbed_disjoint {m n : ℕ} {j₁ j₂ : Fin m} (i₁ i₂ : Fin n)
    (hne : j₁ ≠ j₂) : juxtaposeEmbed m n j₁ i₁ ≠ juxtaposeEmbed m n j₂ i₂ := fun h ↦
  hne (congrArg Prod.fst (finProdFinEquiv.injective h))

/-- Nominated output wires of `m`-fold parallel juxtaposition of a circuit with outputs `K`. -/
@[expose] def juxtaposeOutputs (m n : ℕ) (K : Finset (Fin n)) : Finset (Fin (m * n)) :=
  (Finset.univ : Finset (Fin m)).biUnion fun j ↦ K.map (juxtaposeEmbed m n j)

theorem juxtaposeOutputs_def (m n : ℕ) (K : Finset (Fin n)) :
    juxtaposeOutputs m n K =
      (Finset.univ : Finset (Fin m)).biUnion fun j ↦ K.map (juxtaposeEmbed m n j) := rfl

@[simp]
theorem juxtaposeOutputs_card (m n : ℕ) (K : Finset (Fin n)) :
    (juxtaposeOutputs m n K).card = m * K.card := by
  rw [juxtaposeOutputs_def, Finset.card_biUnion]
  · simp
  · intro j₁ _ j₂ _ hne
    apply Finset.disjoint_left.mpr
    intro q h₁ h₂
    rw [Finset.mem_map] at h₁ h₂
    obtain ⟨i₁, _, rfl⟩ := h₁
    obtain ⟨i₂, _, heq⟩ := h₂
    exact juxtaposeEmbed_disjoint i₂ i₁ hne.symm heq

/-- `m` parallel disjoint copies of an `n`-qubit circuit. -/
@[expose] def juxtapose (m : ℕ) {n : ℕ} (circ : List (Gate (Fin n))) :
    List (Gate (Fin (m * n))) :=
  (List.finRange m).flatMap fun j ↦ mapCircuit (juxtaposeEmbed m n j) circ

theorem juxtapose_def (m : ℕ) {n : ℕ} (circ : List (Gate (Fin n))) :
    juxtapose m circ =
      (List.finRange m).flatMap fun j ↦ mapCircuit (juxtaposeEmbed m n j) circ := rfl

@[simp]
theorem juxtapose_length (m : ℕ) {n : ℕ} (circ : List (Gate (Fin n))) :
    (juxtapose m circ).length = m * circ.length := by
  rw [juxtapose_def, List.length_flatMap]; simp

private lemma hammingNorm_comp_embedding_le {α β : Type*} [Fintype α] [Fintype β]
    (f : α ↪ β) (x : β → ZMod 2) : hammingNorm (x ∘ f) ≤ hammingNorm x := by
  classical
  have hsub : (Finset.univ.filter fun a : α ↦ x (f a) ≠ 0).map f ⊆
      Finset.univ.filter fun b : β ↦ x b ≠ 0 := by
    intro b hb
    rw [Finset.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  simpa [hammingNorm] using Finset.card_le_card hsub

/-- Placing `m` disjoint copies of an `(n, k, e)` purification circuit in parallel produces an
`(m * n, m * k, e)` purification circuit. -/
theorem juxtapose_isPurification (m : ℕ) {n k e : ℕ} {K : Finset (Fin n)}
    {circ : List (Gate (Fin n))} (h : IsNKEPurification n k e K circ) :
    IsNKEPurification (m * n) (m * k) e (juxtaposeOutputs m n K) (juxtapose m circ) := by
  rw [isNKEPurification_def, isPurificationPerm_def] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [juxtaposeOutputs_card, h.1]
  · intro x hx q hq
    rw [juxtaposeOutputs_def, Finset.mem_biUnion] at hq
    obtain ⟨j, _, hqj⟩ := hq
    rw [Finset.mem_map] at hqj
    obtain ⟨i, hiK, rfl⟩ := hqj
    have hcomp := circuitPerm_flatMap_disjoint (juxtaposeEmbed m n)
      (fun j₁ j₂ a₁ a₂ hne ↦ juxtaposeEmbed_disjoint a₁ a₂ hne) (fun _ ↦ circ) x j
    have hval := congrFun hcomp i
    dsimp only [Function.comp_apply] at hval
    rw [juxtapose_def, hval]
    exact h.2 (x ∘ juxtaposeEmbed m n j)
      ((hammingNorm_comp_embedding_le (juxtaposeEmbed m n j) x).trans hx) i hiK

/-- 18-gate `(8, 2, 2)` circuit obtained by overlapping two `(5, 1, 2)` circuits on wires
`{3, 4}`, outputting on `{0, 7}` (`yquant/8-2-2`). -/
@[expose] def circuit822 : List (Gate (Fin 8)) :=
  [ Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
    Gate.toffoli 7 6 3 (by decide) (by decide) (by decide),
    Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
    Gate.toffoli 7 5 4 (by decide) (by decide) (by decide),
    Gate.cnot 7 6 (by decide), Gate.cnot 0 1 (by decide), Gate.cnot 7 5 (by decide),
    Gate.cnot 0 2 (by decide), Gate.toffoli 6 5 7 (by decide) (by decide) (by decide),
    Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
    Gate.toffoli 3 4 0 (by decide) (by decide) (by decide),
    Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
    Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
    Gate.toffoli 3 4 0 (by decide) (by decide) (by decide),
    Gate.toffoli 3 4 7 (by decide) (by decide) (by decide),
    Gate.toffoli 7 6 3 (by decide) (by decide) (by decide),
    Gate.toffoli 7 5 4 (by decide) (by decide) (by decide),
    Gate.toffoli 3 4 7 (by decide) (by decide) (by decide) ]

theorem circuit822_def : circuit822 =
    [ Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
      Gate.toffoli 7 6 3 (by decide) (by decide) (by decide),
      Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
      Gate.toffoli 7 5 4 (by decide) (by decide) (by decide),
      Gate.cnot 7 6 (by decide), Gate.cnot 0 1 (by decide), Gate.cnot 7 5 (by decide),
      Gate.cnot 0 2 (by decide), Gate.toffoli 6 5 7 (by decide) (by decide) (by decide),
      Gate.toffoli 1 2 0 (by decide) (by decide) (by decide),
      Gate.toffoli 3 4 0 (by decide) (by decide) (by decide),
      Gate.toffoli 0 1 3 (by decide) (by decide) (by decide),
      Gate.toffoli 0 2 4 (by decide) (by decide) (by decide),
      Gate.toffoli 3 4 0 (by decide) (by decide) (by decide),
      Gate.toffoli 3 4 7 (by decide) (by decide) (by decide),
      Gate.toffoli 7 6 3 (by decide) (by decide) (by decide),
      Gate.toffoli 7 5 4 (by decide) (by decide) (by decide),
      Gate.toffoli 3 4 7 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit822_length : circuit822.length = 18 := rfl
@[simp] theorem circuit822_depth : (greedySchedule circuit822).depth = 13 := rfl

/-- `circuit822` is an `(8, 2, 2)` purification circuit outputting on `{0, 7}`. -/
theorem circuit822_isPurification : IsNKEPurification 8 2 2 {0, 7} circuit822 := by
  rw [isNKEPurification_def]
  exact ⟨by decide, isPurificationPerm_of_mask_le_two (by decide) (by decide)⟩

/-! ### Classical codes and Hamming `(7, 4, 1)` circuits -/

/-- Any CNOT/Toffoli circuit decoding a classical linear code `C : TauCeti.LinearCode (ZMod 2)
(Fin n)` of dimension `k` up to radius `e` onto `k` nominated message wires `K` is an
`(n, k, e)` purification circuit. -/
theorem purification_of_classical_code_decoder {n k e : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n))
    (K : Finset (Fin n)) (hk : K.card = k)
    (enc : (↥K → ZMod 2) ≃ₗ[ZMod 2] C)
    (circ : List (Gate (Fin n)))
    (hdec : ∀ (m : ↥K → ZMod 2) (y : Fin n → ZMod 2),
      y ∈ TauCeti.hammingBall (enc m : Fin n → ZMod 2) e →
      ∀ i : ↥K, circuitPerm circ y i.1 = m i) :
    IsNKEPurification n k e K circ := by
  rw [isNKEPurification_def, isPurificationPerm_def]
  refine ⟨hk, fun x hx i hi ↦ ?_⟩
  have hmem : x ∈ TauCeti.hammingBall (enc 0 : Fin n → ZMod 2) e := by
    rw [map_zero, Submodule.coe_zero, TauCeti.mem_hammingBall, hammingDist_zero_left]
    exact hx
  simpa using hdec 0 x hmem ⟨i, hi⟩

/-- Any CNOT/Toffoli circuit mapping every radius-`e` perturbation of each codeword `c ∈ C` to
agree with `circuitPerm circ c` on `K` (`K.card = k`) is an `(n, k, e)` purification
circuit. -/
theorem purification_of_code_decoder_map {n k e : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n))
    (K : Finset (Fin n)) (hk : K.card = k)
    (circ : List (Gate (Fin n)))
    (hdec : ∀ c ∈ C, ∀ y ∈ TauCeti.hammingBall c e,
      ∀ i ∈ K, circuitPerm circ y i = circuitPerm circ c i) :
    IsNKEPurification n k e K circ := by
  rw [isNKEPurification_def, isPurificationPerm_def]
  refine ⟨hk, fun x hx i hi ↦ ?_⟩
  have hx' : x ∈ TauCeti.hammingBall (0 : Fin n → ZMod 2) e := by
    simpa [TauCeti.mem_hammingBall, hammingDist_zero_left] using hx
  simpa [circuitPerm_zero] using hdec 0 C.zero_mem x hx' i hi

/-- A nontrivial linear code admitting a radius-`e` decoder circuit onto `K` must have minimum
distance at least `2 * e + 1`. -/
theorem two_mul_add_one_le_hammingMinDist_of_decoder {n e : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C ≠ ⊥)
    (K : Finset (Fin n)) (enc : (↥K → ZMod 2) ≃ₗ[ZMod 2] C)
    (circ : List (Gate (Fin n)))
    (hdec : ∀ (m : ↥K → ZMod 2) (y : Fin n → ZMod 2),
      y ∈ TauCeti.hammingBall (enc m : Fin n → ZMod 2) e →
      ∀ i : ↥K, circuitPerm circ y i.1 = m i) :
    2 * e + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist := by
  have hnt : (C : Set (Fin n → ZMod 2)).Nontrivial := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hC
    exact ⟨x, hx, 0, C.zero_mem, hx0⟩
  rw [TauCeti.two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hnt e]
  intro c₁ hc₁ c₂ hc₂ hne
  apply Finset.disjoint_left.mpr
  intro y hy₁ hy₂
  let m₁ : ↥K → ZMod 2 := enc.symm ⟨c₁, hc₁⟩
  let m₂ : ↥K → ZMod 2 := enc.symm ⟨c₂, hc₂⟩
  have hc₁_eq : (enc m₁ : Fin n → ZMod 2) = c₁ := congrArg Subtype.val (enc.apply_symm_apply _)
  have hc₂_eq : (enc m₂ : Fin n → ZMod 2) = c₂ := congrArg Subtype.val (enc.apply_symm_apply _)
  have hm_eq : m₁ = m₂ := funext fun i ↦
    (hdec m₁ y (hc₁_eq ▸ hy₁) i).symm.trans (hdec m₂ y (hc₂_eq ▸ hy₂) i)
  exact hne (hc₁_eq.symm.trans
    ((congrArg (fun m ↦ (enc m : Fin n → ZMod 2)) hm_eq).trans hc₂_eq))

/-- When `2 * e + 1 ≤ C.hammingMinDist`, every word lies in at most one closed radius-`e`
Hamming ball around a codeword of `C`. -/
theorem unique_decoding_of_two_mul_add_one_le_hammingMinDist {n e : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n))
    (hd : 2 * e + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {c₁ c₂ y : Fin n → ZMod 2} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hy₁ : y ∈ TauCeti.hammingBall c₁ e) (hy₂ : y ∈ TauCeti.hammingBall c₂ e) :
    c₁ = c₂ :=
  TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd hc₁ hc₂ hy₁ hy₂

/-- Legible 12-gate `(7, 4, 1)` purification circuit consisting of four `(3, 1, 1)` circuits
on `{0, 3, 6}`, `{1, 4, 6}`, `{2, 5, 6}`, and `{3, 4, 5}` (`fig:hamming-legible`). -/
@[expose] def circuit741Legible : List (Gate (Fin 7)) :=
  [ Gate.cnot 0 3 (by decide), Gate.cnot 0 6 (by decide),
    Gate.toffoli 3 6 0 (by decide) (by decide) (by decide), Gate.cnot 1 4 (by decide),
    Gate.cnot 1 6 (by decide), Gate.toffoli 4 6 1 (by decide) (by decide) (by decide),
    Gate.cnot 2 5 (by decide), Gate.cnot 2 6 (by decide),
    Gate.toffoli 5 6 2 (by decide) (by decide) (by decide), Gate.cnot 3 4 (by decide),
    Gate.cnot 3 5 (by decide), Gate.toffoli 4 5 3 (by decide) (by decide) (by decide) ]

theorem circuit741Legible_def : circuit741Legible =
    [ Gate.cnot 0 3 (by decide), Gate.cnot 0 6 (by decide),
      Gate.toffoli 3 6 0 (by decide) (by decide) (by decide), Gate.cnot 1 4 (by decide),
      Gate.cnot 1 6 (by decide), Gate.toffoli 4 6 1 (by decide) (by decide) (by decide),
      Gate.cnot 2 5 (by decide), Gate.cnot 2 6 (by decide),
      Gate.toffoli 5 6 2 (by decide) (by decide) (by decide), Gate.cnot 3 4 (by decide),
      Gate.cnot 3 5 (by decide), Gate.toffoli 4 5 3 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit741Legible_length : circuit741Legible.length = 12 := rfl
@[simp] theorem circuit741Legible_depth : (greedySchedule circuit741Legible).depth = 9 := rfl

/-- `circuit741Legible` is a `(7, 4, 1)` purification circuit outputting on `{0, 1, 2, 3}`. -/
theorem circuit741Legible_isPurification :
    IsNKEPurification 7 4 1 {0, 1, 2, 3} circuit741Legible := by
  rw [isNKEPurification_def]
  exact ⟨by decide, isPurificationPerm_of_mask_le_one (by decide)⟩

/-- Scheduled 12-gate circuit from `yquant/7-4-1` (`fig:hamming-scheduled`). -/
@[expose] def circuit741Scheduled : List (Gate (Fin 7)) :=
  [ Gate.cnot 2 5 (by decide), Gate.cnot 1 4 (by decide), Gate.cnot 0 3 (by decide),
    Gate.cnot 3 4 (by decide), Gate.cnot 0 6 (by decide), Gate.cnot 3 5 (by decide),
    Gate.cnot 1 6 (by decide), Gate.cnot 2 6 (by decide),
    Gate.toffoli 3 6 0 (by decide) (by decide) (by decide),
    Gate.toffoli 4 6 1 (by decide) (by decide) (by decide),
    Gate.toffoli 5 6 2 (by decide) (by decide) (by decide),
    Gate.toffoli 4 5 3 (by decide) (by decide) (by decide) ]

theorem circuit741Scheduled_def : circuit741Scheduled =
    [ Gate.cnot 2 5 (by decide), Gate.cnot 1 4 (by decide), Gate.cnot 0 3 (by decide),
      Gate.cnot 3 4 (by decide), Gate.cnot 0 6 (by decide), Gate.cnot 3 5 (by decide),
      Gate.cnot 1 6 (by decide), Gate.cnot 2 6 (by decide),
      Gate.toffoli 3 6 0 (by decide) (by decide) (by decide),
      Gate.toffoli 4 6 1 (by decide) (by decide) (by decide),
      Gate.toffoli 5 6 2 (by decide) (by decide) (by decide),
      Gate.toffoli 4 5 3 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem circuit741Scheduled_length : circuit741Scheduled.length = 12 := rfl
@[simp] theorem circuit741Scheduled_depth : (greedySchedule circuit741Scheduled).depth = 8 := rfl

/-- `circuit741Scheduled` realizes a strictly different permutation from `circuit741Legible`
(disproving the logical-equivalence claim at `purification.tex:423`). -/
theorem circuitPerm_circuit741Legible_ne_circuit741Scheduled :
    circuitPerm circuit741Legible ≠ circuitPerm circuit741Scheduled := by
  intro h
  have h1 := congrFun (congrArg (fun σ ↦ σ (maskToVec 7 1)) h) 1
  rw [← maskToVec_runMask, ← maskToVec_runMask] at h1
  revert h1; decide

/-- `circuit741Scheduled` fails to purify wire `1` on input `Pi.single 0 1` and is therefore not
a `(7, 4, 1)` purification circuit on `{0, 1, 2, 3}`. -/
theorem not_isNKEPurification_circuit741Scheduled :
    ¬ IsNKEPurification 7 4 1 {0, 1, 2, 3} circuit741Scheduled := by
  rw [isNKEPurification_def, isPurificationPerm_def]
  rintro ⟨_, hperm⟩
  have h1 := hperm (maskToVec 7 (1 <<< (0 : Fin 7).1))
    (by rw [maskToVec_shiftLeft_one]; exact (hammingNorm_single_one _).le) 1 (by decide)
  rw [← maskToVec_runMask] at h1
  revert h1; decide

/-- `circuit741Scheduled` fails `(7, k, 1)` purification for every output set `K` of size at
least `3`. -/
theorem not_isPurificationPerm_three_le_card_circuit741Scheduled (K : Finset (Fin 7))
    (hK : 3 ≤ K.card) : ¬ IsPurificationPerm K 1 (circuitPerm circuit741Scheduled) := by
  rw [isPurificationPerm_def]
  intro hperm
  have hfail : ∀ (a q : Fin 7),
      (runMask circuit741Scheduled (1 <<< a.1)).testBit q.1 = true → q ∉ K := by
    intro a q hbit hq
    have h := hperm (maskToVec 7 (1 <<< a.1))
      (by rw [maskToVec_shiftLeft_one]; exact (hammingNorm_single_one _).le) q hq
    rw [← maskToVec_runMask] at h
    simp [maskToVec, hbit] at h
  have hsub : K ⊆ ({0, 3} : Finset (Fin 7)) := by
    intro q hq
    fin_cases q
    · simp
    · exact absurd hq (hfail 0 1 (by decide))
    · exact absurd hq (hfail 0 2 (by decide))
    · simp
    · exact absurd hq (hfail 4 4 (by decide))
    · exact absurd hq (hfail 5 5 (by decide))
    · exact absurd hq (hfail 6 6 (by decide))
  have hcard : K.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
  omega

/-- Positive purification property of `circuit741Scheduled`: it is a `(7, 2, 1)` purification
circuit on `{0, 3}`. -/
theorem circuit741Scheduled_isPurification_two :
    IsNKEPurification 7 2 1 {0, 3} circuit741Scheduled := by
  rw [isNKEPurification_def]
  exact ⟨by decide, isPurificationPerm_of_mask_le_one (by decide)⟩

/-- Explicit canonical bijection between `Fin 7` and `TauCeti.NonzeroBitVec 3` (inhabitancy
witness for coordinate reindexings of the `[7, 4, 3]` binary Hamming code). -/
@[expose] def finSevenEquivNonzeroBitVecThree : Fin 7 ≃ TauCeti.NonzeroBitVec 3 where
  toFun
    | 0 => ⟨![1, 0, 0], by decide⟩ | 1 => ⟨![0, 1, 0], by decide⟩
    | 2 => ⟨![0, 0, 1], by decide⟩ | 3 => ⟨![1, 1, 0], by decide⟩
    | 4 => ⟨![1, 0, 1], by decide⟩ | 5 => ⟨![0, 1, 1], by decide⟩
    | 6 => ⟨![1, 1, 1], by decide⟩
  invFun v :=
    if v.1 = ![1, 0, 0] then 0 else if v.1 = ![0, 1, 0] then 1 else
    if v.1 = ![0, 0, 1] then 2 else if v.1 = ![1, 1, 0] then 3 else
    if v.1 = ![1, 0, 1] then 4 else if v.1 = ![0, 1, 1] then 5 else 6
  left_inv i := by fin_cases i <;> decide
  right_inv v := by
    apply Subtype.ext
    have hv_eq : v.1 = ![v.1 0, v.1 1, v.1 2] := by ext i; fin_cases i <;> rfl
    have hc : ∀ a b c : ZMod 2, ![a, b, c] ≠ (0 : Fin 3 → ZMod 2) →
        ![a, b, c] = ![1, 0, 0] ∨ ![a, b, c] = ![0, 1, 0] ∨ ![a, b, c] = ![0, 0, 1] ∨
        ![a, b, c] = ![1, 1, 0] ∨ ![a, b, c] = ![1, 0, 1] ∨ ![a, b, c] = ![0, 1, 1] ∨
        ![a, b, c] = ![1, 1, 1] := by
      intro a b c h; fin_cases a <;> fin_cases b <;> fin_cases c
      · exact False.elim (h (by decide))
      all_goals decide
    have h7 := hc (v.1 0) (v.1 1) (v.1 2) (hv_eq ▸ v.2)
    rw [← hv_eq] at h7
    dsimp only
    rcases h7 with h | h | h | h | h | h | h <;> · simp only [h]; decide

/-- Under any coordinate bijection `e : Fin 7 ≃ TauCeti.NonzeroBitVec 3`, the all-ones word
belongs to the reindexed `[7, 4, 3]` binary Hamming code `TauCeti.binaryHammingCode 3`. -/
theorem allOnes_mem_reindex_binaryHammingCode_three (e : Fin 7 ≃ TauCeti.NonzeroBitVec 3) :
    (fun _ : Fin 7 ↦ (1 : ZMod 2)) ∈ TauCeti.reindex (TauCeti.binaryHammingCode 3) e := by
  rw [TauCeti.mem_reindex]
  refine ⟨fun _ ↦ 1, ?_, fun _ ↦ rfl⟩
  rw [TauCeti.mem_binaryHammingCode_iff]
  ext i
  simp only [Finset.sum_apply, one_smul, Pi.zero_apply]
  fin_cases i <;> decide

/-- `circuit741Legible` is NOT a full radius-`1` decoder for `TauCeti.binaryHammingCode 3`
under any coordinate bijection `e : Fin 7 ≃ TauCeti.NonzeroBitVec 3`: the codeword `1111111`
and its distance-`1` neighbor `1011111` disagree on output wire `1 ∈ {0, 1, 2, 3}`. -/
theorem circuit741_not_full_hamming_decoder (e : Fin 7 ≃ TauCeti.NonzeroBitVec 3) :
    let H₇ := TauCeti.reindex (TauCeti.binaryHammingCode 3) e
    ∃ c : Fin 7 → ZMod 2, c ∈ H₇ ∧ ∃ y : Fin 7 → ZMod 2,
      y ∈ TauCeti.hammingBall c 1 ∧
      ¬ ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)),
        circuitPerm circuit741Legible y i = circuitPerm circuit741Legible c i := by
  intro H₇
  let ones : Fin 7 → ZMod 2 := fun _ ↦ 1
  let y : Fin 7 → ZMod 2 := ones + Pi.single 1 1
  have hones_mask : ones = maskToVec 7 127 := by ext i; fin_cases i <;> decide
  have hy_mask : y = maskToVec 7 125 := by ext i; fin_cases i <;> decide
  refine ⟨ones, allOnes_mem_reindex_binaryHammingCode_three e, y, ?_, ?_⟩
  · rw [TauCeti.mem_hammingBall]
    have hfilt : (Finset.univ.filter fun i : Fin 7 ↦ ones i ≠ y i) = {1} := by
      ext i; fin_cases i <;> simp [ones, y]
    simp [hammingDist, hfilt]
  · intro hagree
    have h1 := hagree 1 (by decide)
    rw [hones_mask, hy_mask, ← maskToVec_runMask, ← maskToVec_runMask] at h1
    revert h1; decide

/-- No linear encoding of `TauCeti.binaryHammingCode 3` onto `{0, 1, 2, 3}` is decoded up to
radius `1` by `circuit741Legible`, and `TauCeti.binaryHammingCode 3` indeed has parameters
`[7, 4, 3]_2`. -/
theorem circuit741_not_full_hamming_decoder_linear (e : Fin 7 ≃ TauCeti.NonzeroBitVec 3)
    (enc : (↥({0, 1, 2, 3} : Finset (Fin 7)) → ZMod 2) ≃ₗ[ZMod 2]
      TauCeti.reindex (TauCeti.binaryHammingCode 3) e) :
    (Module.finrank (ZMod 2) (TauCeti.reindex (TauCeti.binaryHammingCode 3) e) = 4 ∧
      (TauCeti.reindex (TauCeti.binaryHammingCode 3) e : Set (Fin 7 → ZMod 2)).hammingMinDist =
        3) ∧
    ¬ (∀ (m : ↥({0, 1, 2, 3} : Finset (Fin 7)) → ZMod 2) (y : Fin 7 → ZMod 2),
        y ∈ TauCeti.hammingBall (enc m : Fin 7 → ZMod 2) 1 →
        ∀ i : ↥({0, 1, 2, 3} : Finset (Fin 7)),
          circuitPerm circuit741Legible y i.1 = m i) := by
  refine ⟨⟨?_, ?_⟩, fun hdec ↦ ?_⟩
  · rw [TauCeti.finrank_reindex]
    exact TauCeti.parameters_binaryHammingCode_three.2.1
  · rw [TauCeti.hammingMinDist_reindex]
    exact TauCeti.parameters_binaryHammingCode_three.2.2.1
  · obtain ⟨c, hc, y, hy, hdis⟩ := circuit741_not_full_hamming_decoder e
    let m : ↥({0, 1, 2, 3} : Finset (Fin 7)) → ZMod 2 := enc.symm ⟨c, hc⟩
    have hcm : (enc m : Fin 7 → ZMod 2) = c := congrArg Subtype.val (enc.apply_symm_apply _)
    have hself : c ∈ TauCeti.hammingBall (enc m : Fin 7 → ZMod 2) 1 := by
      rw [hcm]; exact TauCeti.self_mem_hammingBall c 1
    apply hdis
    intro i hi
    exact (hdec m y (hcm ▸ hy) ⟨i, hi⟩).trans (hdec m c hself ⟨i, hi⟩).symm

end Papers.arxiv_2209_05391
