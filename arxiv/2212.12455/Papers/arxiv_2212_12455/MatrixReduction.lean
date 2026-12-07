module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Decoupled
   Fitness Criteria for Reactive Systems", arXiv:2212.12455, https://arxiv.org/abs/2212.12455.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2212_12455.Syntactic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Decoupled Fitness Criteria: Reduction to Matrix Analysis

This module formalizes Section 4.1 and Appendix A.4 of Derek Egolf and Stavros Tripakis,
*Decoupled Fitness Criteria for Reactive Systems* (`arXiv:2212.12455`).

## Main definitions

- `Papers.arxiv_2212_12455.ltsDfaProduct`: synchronous product automaton `P = M | f_i` as a
  `Cslib.Automata.NA.FinAcc (Q × Q_f) Sym` (Section 4, Step 1).
- `Papers.arxiv_2212_12455.betaVec`, `Papers.arxiv_2212_12455.alphaVec`, and
  `Papers.arxiv_2212_12455.alphaTotal`: length-`n` path counts `β̂_n`, accepting-state visit
  counts `α̂_n`, and total accepting-state visits `α_n` (Section 4.1).
- `Papers.arxiv_2212_12455.predecessorMatrix`, `Papers.arxiv_2212_12455.acceptingMatrix`,
  `Papers.arxiv_2212_12455.recurrenceMatrix`, and
  `Papers.arxiv_2212_12455.recurrenceInitVec`: the matrices `D`, `A`, `ξ`, and initial vector
  `v = (0, α̂_0, β̂_0)^T` (Section 4.1).
- `Papers.arxiv_2212_12455.recurrenceMatrixFin` and
  `Papers.arxiv_2212_12455.recurrenceInitVecFin`: exact `(2N + 1) × (2N + 1)` `Fin`-indexed
  versions matching Problem 2 (`prob2`).

## Main results

- `Papers.arxiv_2212_12455.betaVec_succ_eq_mulVec`: Lemma 3 (`lemma:beta-D`),
  `β̂_{n+1} = D β̂_n`.
- `Papers.arxiv_2212_12455.alphaVec_succ_eq_mulVec`: Lemma 4 (`lemma:alpha-AD`),
  `α̂_{n+1} = D α̂_n + A β̂_n`.
- `Papers.arxiv_2212_12455.recurrenceMatrix_pow_succ_mulVec` and
  `Papers.arxiv_2212_12455.recurrenceMatrix_pow_succ_mulVec_zero_eq_coordSum`: Theorem 1
  (`thm:main-correctness`), `ξ_i^{n+1} v_i = (α_n, α̂_{n+1}, β̂_{n+1})^T` and
  `(ξ_i^{n+1} v_i)_0 = α_n = sum(f ⊙ M_n, i)`.
- `Papers.arxiv_2212_12455.fitnessScore_eq_limit_recurrenceMatrix` and
  `Papers.arxiv_2212_12455.fitnessScore_eq_limit_recurrenceMatrixFin`: Corollary 1
  (`cor:main-correctness`), reducing `@_f(M)` to Problem 2 (`prob2`).
-/

public section

open Cslib Cslib.Automata Matrix

namespace Papers.arxiv_2212_12455

/-! ### Step 1: Synchronous Product Automaton `M | f_i` -/

/-- Synchronous product automaton `P = M | A` of a finite LTS `M` and a DFA `A`
(Section 4, Step 1): states are `Q × Q_f`, initial states are `M.start × {A.start}`, accepting
states are `Q × A.accept`, and transitions advance `M` and `A` synchronously on the same label. -/
def ltsDfaProduct {Q Q_f Sym : Type*} (M : NA Q Sym) (A : DA.FinAcc Q_f Sym) :
    NA.FinAcc (Q × Q_f) Sym where
  Tr s a t := M.Tr s.1 a t.1 ∧ A.tr s.2 a = t.2
  start := {s | s.1 ∈ M.start ∧ s.2 = A.start}
  accept := {s | s.2 ∈ A.accept}

@[simp]
theorem ltsDfaProduct_tr {Q Q_f Sym : Type*} (M : NA Q Sym) (A : DA.FinAcc Q_f Sym)
    (s t : Q × Q_f) (a : Sym) :
    (ltsDfaProduct M A).Tr s a t ↔ M.Tr s.1 a t.1 ∧ A.tr s.2 a = t.2 :=
  Iff.rfl

@[simp]
theorem ltsDfaProduct_mem_start {Q Q_f Sym : Type*} (M : NA Q Sym) (A : DA.FinAcc Q_f Sym)
    (s : Q × Q_f) :
    s ∈ (ltsDfaProduct M A).start ↔ s.1 ∈ M.start ∧ s.2 = A.start :=
  Iff.rfl

@[simp]
theorem ltsDfaProduct_mem_accept {Q Q_f Sym : Type*} (M : NA Q Sym) (A : DA.FinAcc Q_f Sym)
    (s : Q × Q_f) :
    s ∈ (ltsDfaProduct M A).accept ↔ s.2 ∈ A.accept :=
  Iff.rfl

/-- Number of accepting states visited along a length-`n` run `r` of an accepting automaton
`P : NA.FinAcc S Sym` (including initial and final states). -/
noncomputable def runAcceptCount {S Sym : Type*} (P : NA.FinAcc S Sym) {n : ℕ}
    (r : LtsRun P.toNA n) : ℕ :=
  let _ : DecidablePred (· ∈ P.accept) := Classical.decPred (· ∈ P.accept)
  ((Finset.univ : Finset (Fin (n + 1))).filter (fun k => r.states k ∈ P.accept)).card

/-- For a length-`n` run `r` of `M | A`, the DFA component at step `k` is uniquely determined as
`A.mtr A.start ((List.ofFn r.word).take k)`. -/
private theorem productRun_snd_eq_mtr {Q Q_f Sym : Type*} {M : NA Q Sym} {A : DA.FinAcc Q_f Sym}
    {n : ℕ} (r : LtsRun (ltsDfaProduct M A).toNA n) (k : ℕ) (hk : k < n + 1) :
    (r.states ⟨k, hk⟩).2 = A.mtr A.start ((List.ofFn r.word).take k) := by
  induction k with
  | zero =>
    have h0 := r.start_mem
    exact h0.2
  | succ k ih =>
    have hlt : k < n := by omega
    have hstep := (r.step_tr ⟨k, hlt⟩).2
    have htake : (List.ofFn r.word).take (k + 1) =
        (List.ofFn r.word).take k ++ [r.word ⟨k, hlt⟩] := by
      have hlen : k < (List.ofFn r.word).length := by simp [hlt]
      rw [List.take_succ_eq_append_getElem hlen]
      simp [List.getElem_ofFn]
    rw [htake, FLTS.mtr_concat_eq, ← ih (by omega)]
    exact hstep.symm

/-- Explicit bijection between length-`n` runs of `M` and length-`n` runs of the synchronous
product `M | A` (Section 4). -/
def ltsRunProductEquiv {Q Q_f Sym : Type*} (M : NA Q Sym) (A : DA.FinAcc Q_f Sym) (n : ℕ) :
    LtsRun M n ≃ LtsRun (ltsDfaProduct M A).toNA n where
  toFun r :=
    { word := r.word
      states := fun k => (r.states k, A.mtr A.start ((List.ofFn r.word).take k.val))
      start_mem := ⟨r.start_mem, rfl⟩
      step_tr := fun i => by
        refine ⟨r.step_tr i, ?_⟩
        have hlen : i.val < (List.ofFn r.word).length := by simp [i.isLt]
        have htake : (List.ofFn r.word).take (i.val + 1) =
            (List.ofFn r.word).take i.val ++ [r.word i] := by
          rw [List.take_succ_eq_append_getElem hlen]
          simp [List.getElem_ofFn]
        simpa only [Fin.val_castSucc, Fin.val_succ, htake] using
          (FLTS.mtr_concat_eq (flts := A.toFLTS) (s := A.start)
            (μs := (List.ofFn r.word).take i.val) (μ := r.word i)).symm }
  invFun r' :=
    { word := r'.word
      states := fun k => (r'.states k).1
      start_mem := r'.start_mem.1
      step_tr := fun i => (r'.step_tr i).1 }
  left_inv r := by
    ext i <;> rfl
  right_inv r' := by
    ext i
    · rfl
    · rfl
    · exact (productRun_snd_eq_mtr r' i.val i.isLt).symm

/-- Along the run bijection `ltsRunProductEquiv`, the number of accepting states visited in
`M | A` equals the DFA fitness value `dfaFitness A (List.ofFn r.word)`. -/
theorem runAcceptCount_ltsRunProductEquiv {Q Q_f Sym : Type*} (M : NA Q Sym)
    (A : DA.FinAcc Q_f Sym) (n : ℕ) (r : LtsRun M n) :
    runAcceptCount (ltsDfaProduct M A) (ltsRunProductEquiv M A n r) =
      dfaFitness A (List.ofFn r.word) := by
  classical
  rw [dfaFitness_eq_card_fin]
  unfold runAcceptCount
  refine Finset.card_bij (fun k _ => ⟨k.val, by simp [k.isLt]⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hlt : k.val < n + 1 := by
      have hklt := k.isLt
      simp only [List.length_ofFn] at hklt
      exact hklt
    refine ⟨⟨k.val, hlt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk

/-! ### Recurrence Quantities `β̂_n`, `α̂_n`, `α_n` and Matrices `D`, `A`, `ξ`, `v` -/

/-- `β_n^s`: the number of length-`n` runs of `P` terminating in state `s` (Section 4.1). -/
noncomputable def betaVec {S Sym : Type*}
    (P : NA.FinAcc S Sym) (n : ℕ) (s : S) : ℕ :=
  Nat.card { r : LtsRun P.toNA n // r.states (Fin.last n) = s }

/-- `α_n^s`: total number of accepting states visited along all length-`n` runs of `P` terminating
in state `s` (Section 4.1). -/
noncomputable def alphaVec {S Sym : Type*} [Finite S] [Finite Sym]
    (P : NA.FinAcc S Sym) (n : ℕ) (s : S) : ℕ :=
  let _ : Fintype (LtsRun P.toNA n) := Fintype.ofFinite (LtsRun P.toNA n)
  let _ : DecidableEq S := Classical.decEq S
  ∑ r ∈ (Finset.univ : Finset (LtsRun P.toNA n)).filter (fun r => r.states (Fin.last n) = s),
    runAcceptCount P r

/-- `α_n = ∑_s α_n^s`: total number of accepting states visited along all length-`n` runs of `P`
(Section 4.1, Eq. `eqn:rec4`). -/
noncomputable def alphaTotal {S Sym : Type*} [Fintype S] [Finite Sym]
    (P : NA.FinAcc S Sym) (n : ℕ) : ℕ :=
  ∑ s : S, alphaVec P n s

/-- Explicit formula for `alphaTotal P n` as the sum over states of `alphaVec P n`. -/
theorem alphaTotal_eq_sum {S Sym : Type*} [Fintype S] [Finite Sym]
    (P : NA.FinAcc S Sym) (n : ℕ) :
    alphaTotal P n = ∑ s : S, alphaVec P n s := by
  simp [alphaTotal]

/-- Partitioning length-`n` runs by their final state shows `α_n = ∑ r, runAcceptCount P r`. -/
theorem alphaTotal_eq_sum_runs {S Sym : Type*} [Fintype S] [Finite Sym]
    (P : NA.FinAcc S Sym) (n : ℕ) [Fintype (LtsRun P.toNA n)] :
    alphaTotal P n = ∑ r : LtsRun P.toNA n, runAcceptCount P r := by
  classical
  unfold alphaTotal alphaVec
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (@Finset.univ (LtsRun P.toNA n) (Fintype.ofFinite (LtsRun P.toNA n))))
    (t := (Finset.univ : Finset S))
    (g := fun r : LtsRun P.toNA n => r.states (Fin.last n))
    (f := fun r : LtsRun P.toNA n => runAcceptCount P r)
    (fun _ _ => Finset.mem_univ _)
  have heq :
      ∑ s : S, ∑ r ∈ (@Finset.univ (LtsRun P.toNA n) (Fintype.ofFinite _)).filter
          (fun r => r.states (Fin.last n) = s), runAcceptCount P r =
        ∑ r ∈ (@Finset.univ (LtsRun P.toNA n) (Fintype.ofFinite _)), runAcceptCount P r := by
    convert hpart using 2
  rw [heq]
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ => rfl

/-- Bridge theorem connecting `α_n(M | f_i)` to the coordinate sum `sum(f ⊙ M_n, i)`
(Section 4, Proof of Corollary `cor:main-correctness`). -/
theorem alphaTotal_ltsDfaProduct_eq_coordSum {Q Sym : Type*} [Fintype Q] [Finite Sym]
    {d : ℕ} {Q_f : Fin d → Type*} [∀ i, Fintype (Q_f i)]
    (M : NA Q Sym) (fs : ∀ i : Fin d, DA.FinAcc (Q_f i) Sym) (i : Fin d) (n : ℕ) :
    alphaTotal (ltsDfaProduct M (fs i)) n =
      multisetCoordSum ((ltsDenotation M n).map (dfaTupleFitness fs)) i := by
  let _ : Fintype (LtsRun M n) := Fintype.ofFinite (LtsRun M n)
  let _ : Fintype (LtsRun (ltsDfaProduct M (fs i)).toNA n) :=
    Fintype.ofFinite (LtsRun (ltsDfaProduct M (fs i)).toNA n)
  rw [alphaTotal_eq_sum_runs, multisetCoordSum_map_ltsDenotation]
  refine (Fintype.sum_equiv (ltsRunProductEquiv M (fs i) n) _ _ fun r => ?_).symm
  rw [dfaTupleFitness_apply]
  exact (runAcceptCount_ltsRunProductEquiv M (fs i) n r).symm

/-- The predecessor matrix `D` of `P` (Section 4.1): `D i j` is the number of transition labels
`a ∈ Sym` taking state `j` to state `i`. -/
noncomputable def predecessorMatrix {S Sym : Type*}
    (P : NA.FinAcc S Sym) : Matrix S S ℕ :=
  fun i j => Nat.card { a : Sym // P.Tr j a i }

/-- Entry `(i, j)` of `predecessorMatrix P` is `Nat.card { a : Sym // P.Tr j a i }`. -/
theorem predecessorMatrix_apply {S Sym : Type*}
    (P : NA.FinAcc S Sym) (i j : S) :
    predecessorMatrix P i j = Nat.card { a : Sym // P.Tr j a i } := by
  simp [predecessorMatrix]

/-- The accepting matrix `A` of `P` (Section 4.1): `A i j = D i j` if `i ∈ P.accept`, and `0`
otherwise. -/
noncomputable def acceptingMatrix {S Sym : Type*}
    (P : NA.FinAcc S Sym) : Matrix S S ℕ :=
  let _ : DecidablePred (· ∈ P.accept) := Classical.decPred (· ∈ P.accept)
  fun i j => if i ∈ P.accept then predecessorMatrix P i j else 0

/-- Entry `(i, j)` of `acceptingMatrix P` when `i ∈ P.accept`. -/
theorem acceptingMatrix_apply_of_mem {S Sym : Type*}
    (P : NA.FinAcc S Sym) {i : S} (hi : i ∈ P.accept) (j : S) :
    acceptingMatrix P i j = predecessorMatrix P i j := by
  unfold acceptingMatrix
  simp [hi]

/-- Entry `(i, j)` of `acceptingMatrix P` when `i ∉ P.accept`. -/
theorem acceptingMatrix_apply_of_notMem {S Sym : Type*}
    (P : NA.FinAcc S Sym) {i : S} (hi : i ∉ P.accept) (j : S) :
    acceptingMatrix P i j = 0 := by
  unfold acceptingMatrix
  simp [hi]

/-- The `(2N + 1) × (2N + 1)` recurrence matrix `ξ` of `P` (Section 4.1), indexed by
`Unit ⊕ (S ⊕ S)`:
```
  [ 0   1ᵀ  0ᵀ ]
  [ 0   D   A  ]
  [ 0   0   D  ]
```
-/
noncomputable def recurrenceMatrix {S Sym : Type*}
    (P : NA.FinAcc S Sym) : Matrix (Unit ⊕ (S ⊕ S)) (Unit ⊕ (S ⊕ S)) ℕ :=
  Matrix.fromBlocks
    (0 : Matrix Unit Unit ℕ)
    (Matrix.of fun (_ : Unit) (x : S ⊕ S) => Sum.elim (fun _ => (1 : ℕ)) (fun _ => (0 : ℕ)) x)
    (0 : Matrix (S ⊕ S) Unit ℕ)
    (Matrix.fromBlocks (predecessorMatrix P) (acceptingMatrix P) 0 (predecessorMatrix P))

/-- Block-entry characterization of `recurrenceMatrix P`. -/
theorem recurrenceMatrix_eq_fromBlocks {S Sym : Type*} (P : NA.FinAcc S Sym) :
    recurrenceMatrix P =
      Matrix.fromBlocks
        (0 : Matrix Unit Unit ℕ)
        (Matrix.of fun (_ : Unit) (x : S ⊕ S) => Sum.elim (fun _ => (1 : ℕ)) (fun _ => (0 : ℕ)) x)
        (0 : Matrix (S ⊕ S) Unit ℕ)
        (Matrix.fromBlocks (predecessorMatrix P) (acceptingMatrix P) 0 (predecessorMatrix P)) := by
  simp [recurrenceMatrix]

/-- The initial condition vector `v = (0, α̂_0, β̂_0)^T` of `P` (Section 4.1), indexed by
`Unit ⊕ (S ⊕ S)`. -/
noncomputable def recurrenceInitVec {S Sym : Type*} [Finite S] [Finite Sym]
    (P : NA.FinAcc S Sym) : (Unit ⊕ (S ⊕ S)) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (alphaVec P 0) (betaVec P 0))

/-- Block-vector characterization of `recurrenceInitVec P`. -/
theorem recurrenceInitVec_eq {S Sym : Type*} [Finite S] [Finite Sym] (P : NA.FinAcc S Sym) :
    recurrenceInitVec P = Sum.elim (fun _ => 0) (Sum.elim (alphaVec P 0) (betaVec P 0)) := by
  simp [recurrenceInitVec]

/-! ### Initial Conditions and One-Step Run Decomposition -/

/-- Equivalence between length-0 runs of `M` ending at `s` and proofs `s ∈ M.start`. -/
private def ltsRunZeroEquiv {S Sym : Type*} (M : NA S Sym) (s : S) :
    { r : LtsRun M 0 // r.states (Fin.last 0) = s } ≃ PLift (s ∈ M.start) where
  toFun r := ⟨r.2 ▸ r.1.start_mem⟩
  invFun hs :=
    ⟨{ word := Fin.elim0
       states := fun _ => s
       start_mem := hs.down
       step_tr := fun i => Fin.elim0 i }, rfl⟩
  left_inv r := by
    apply Subtype.ext
    ext i
    · exact Fin.elim0 i
    · have hi : i = Fin.last 0 := Fin.eq_zero i
      rw [hi, r.2]
  right_inv _ := rfl

/-- Initial condition (2) of Section 4.1: `β_0^s = 1` if `s` is an initial state. -/
theorem betaVec_zero_of_mem_start {S Sym : Type*}
    (P : NA.FinAcc S Sym) {s : S} (hs : s ∈ P.start) :
    betaVec P 0 s = 1 := by
  unfold betaVec
  rw [Nat.card_congr (ltsRunZeroEquiv P.toNA s)]
  have : Unique (PLift (s ∈ P.start)) :=
    { default := ⟨hs⟩, uniq := fun _ => rfl }
  exact Nat.card_unique

/-- Initial condition (2) of Section 4.1: `β_0^s = 0` if `s` is not an initial state. -/
theorem betaVec_zero_of_notMem_start {S Sym : Type*}
    (P : NA.FinAcc S Sym) {s : S} (hs : s ∉ P.start) :
    betaVec P 0 s = 0 := by
  unfold betaVec
  rw [Nat.card_congr (ltsRunZeroEquiv P.toNA s)]
  have : IsEmpty (PLift (s ∈ P.start)) := ⟨fun h => hs h.down⟩
  simp

/-- On a length-0 run, `runAcceptCount` is `1` if the unique state is accepting and `0` otherwise.
-/
private theorem runAcceptCount_zero {S Sym : Type*} (P : NA.FinAcc S Sym) (r : LtsRun P.toNA 0) :
    runAcceptCount P r =
      let _ : DecidablePred (· ∈ P.accept) := Classical.decPred (· ∈ P.accept)
      if r.states 0 ∈ P.accept then 1 else 0 := by
  unfold runAcceptCount
  dsimp only
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext x
    simp [Fin.eq_zero x]
  rw [huniv, Finset.filter_singleton]
  split_ifs <;> simp

/-- Initial condition (1) of Section 4.1: `α_0^s = 1` if `s` is both initial and accepting. -/
theorem alphaVec_zero_of_mem_start_accept {S Sym : Type*} [Finite S] [Finite Sym]
    (P : NA.FinAcc S Sym) {s : S} (hs : s ∈ P.start) (ha : s ∈ P.accept) :
    alphaVec P 0 s = 1 := by
  classical
  unfold alphaVec
  dsimp only
  let r₀ : LtsRun P.toNA 0 :=
    { word := Fin.elim0
      states := fun _ => s
      start_mem := hs
      step_tr := fun i => Fin.elim0 i }
  have hfilt :
      ((@Finset.univ (LtsRun P.toNA 0) (Fintype.ofFinite _)).filter
        (fun r => r.states (Fin.last 0) = s)) = {r₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr
      ext i
      · exact Fin.elim0 i
      · have hi : i = Fin.last 0 := Fin.eq_zero i
        rw [hi, hr]
    · rintro rfl
      rfl
  rw [hfilt, Finset.sum_singleton, runAcceptCount_zero]
  simp [r₀, ha]

/-- Initial condition (1) of Section 4.1: `α_0^s = 0` if `s` is not both initial and accepting. -/
theorem alphaVec_zero_of_not_mem_start_accept {S Sym : Type*} [Finite S] [Finite Sym]
    (P : NA.FinAcc S Sym) {s : S} (h : ¬ (s ∈ P.start ∧ s ∈ P.accept)) :
    alphaVec P 0 s = 0 := by
  classical
  unfold alphaVec
  refine Finset.sum_eq_zero fun r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have hs0 : r.states 0 = s := hr
  have hstart : s ∈ P.start := hs0 ▸ r.start_mem
  have hna : s ∉ P.accept := fun ha => h ⟨hstart, ha⟩
  rw [runAcceptCount_zero, hs0]
  simp [hna]

/-- Extending a length-`n` run by a single transition from its final state `r.states (Fin.last n)`
to `s'` via label `a` gives a length-`(n + 1)` run ending at `s'`. -/
private def extendLtsRun {S Sym : Type*} {M : NA S Sym} {n : ℕ} {s' : S}
    (r : LtsRun M n) (a : Sym) (htr : M.Tr (r.states (Fin.last n)) a s') :
    LtsRun M (n + 1) where
  word := Fin.snoc r.word a
  states := Fin.snoc r.states s'
  start_mem := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact r.start_mem
  step_tr := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [Fin.snoc_castSucc, hlast, Fin.snoc_last, Fin.snoc_last]
      exact htr
    · intro j
      have hcast : j.castSucc.succ = j.succ.castSucc := rfl
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcast, Fin.snoc_castSucc]
      exact r.step_tr j

/-- Bijection decomposing length-`(n + 1)` runs ending at `s'` into a pair `(r, a)` consisting of
a length-`n` run `r` and a label `a` taking `r.states (Fin.last n)` to `s'`. -/
private def ltsRunSuccEquiv {S Sym : Type*} (M : NA S Sym) (n : ℕ) (s' : S) :
    { r : LtsRun M (n + 1) // r.states (Fin.last (n + 1)) = s' } ≃
      { p : LtsRun M n × Sym // M.Tr (p.1.states (Fin.last n)) p.2 s' } where
  toFun r :=
    ⟨({ word := Fin.init r.1.word
        states := Fin.init r.1.states
        start_mem := r.1.start_mem
        step_tr := fun i => r.1.step_tr i.castSucc },
      r.1.word (Fin.last n)),
      by
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
        have ht := r.1.step_tr (Fin.last n)
        rwa [hlast, r.2] at ht⟩
  invFun p :=
    ⟨extendLtsRun p.1.1 p.1.2 p.2, by simp [extendLtsRun]⟩
  left_inv r := by
    apply Subtype.ext
    ext i
    · dsimp only [extendLtsRun]
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp [Fin.init]
    · dsimp only [extendLtsRun]
      refine Fin.lastCases ?_ ?_ i
      · simpa using r.2.symm
      · intro j
        simp [Fin.init]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · ext i
      · simp [extendLtsRun, Fin.init]
      · simp [extendLtsRun, Fin.init]
    · simp [extendLtsRun]

/-- Extending a run by one step ending at `s'` increases `runAcceptCount` by `1` if `s' ∈ P.accept`
and by `0` otherwise. -/
private theorem runAcceptCount_extendLtsRun {S Sym : Type*} (P : NA.FinAcc S Sym)
    {n : ℕ} {s' : S} (r : LtsRun P.toNA n) (a : Sym) (htr : P.Tr (r.states (Fin.last n)) a s') :
    runAcceptCount P (extendLtsRun r a htr) =
      runAcceptCount P r +
        (let _ : DecidablePred (· ∈ P.accept) := Classical.decPred (· ∈ P.accept)
         if s' ∈ P.accept then 1 else 0) := by
  classical
  unfold runAcceptCount
  dsimp only
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [extendLtsRun]
  · simp [extendLtsRun]

/-! ### Lemmas 3 and 4 (`lemma:beta-D` and `lemma:alpha-AD`) -/

/-- **Lemma 3 (`lemma:beta-D`)**: For all `n ≥ 0`, `β̂_{n+1} = D β̂_n`. -/
theorem betaVec_succ_eq_mulVec {S Sym : Type*} [Fintype S] [Finite Sym]
    (P : NA.FinAcc S Sym) (n : ℕ) :
    betaVec P (n + 1) = predecessorMatrix P *ᵥ betaVec P n := by
  classical
  funext s'
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype (LtsRun P.toNA n) := Fintype.ofFinite (LtsRun P.toNA n)
  unfold betaVec
  rw [Nat.card_congr (ltsRunSuccEquiv P.toNA n s'), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (LtsRun P.toNA n × Sym)).filter
      (fun p => P.Tr (p.1.states (Fin.last n)) p.2 s'))
    (t := (Finset.univ : Finset S))
    (g := fun p : LtsRun P.toNA n × Sym => p.1.states (Fin.last n))
    (f := fun _ => (1 : ℕ))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hpart
  rw [← hpart]
  simp only [mulVec, dotProduct, predecessorMatrix]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt :
      ((Finset.univ : Finset (LtsRun P.toNA n × Sym)).filter
          (fun p => P.Tr (p.1.states (Fin.last n)) p.2 s')).filter
        (fun p => p.1.states (Fin.last n) = s) =
      ((Finset.univ : Finset (LtsRun P.toNA n)).filter (fun r => r.states (Fin.last n) = s)) ×ˢ
        ((Finset.univ : Finset Sym).filter (fun a => P.Tr s a s')) := by
    ext ⟨r, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨htr, rfl⟩
      exact ⟨rfl, htr⟩
    · rintro ⟨rfl, htr⟩
      exact ⟨htr, rfl⟩
  rw [hfilt, Finset.card_product, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, mul_comm]

/-- **Lemma 4 (`lemma:alpha-AD`)**: For all `n ≥ 0`, `α̂_{n+1} = D α̂_n + A β̂_n`. -/
theorem alphaVec_succ_eq_mulVec {S Sym : Type*} [Fintype S] [Finite Sym]
    (P : NA.FinAcc S Sym) (n : ℕ) :
    alphaVec P (n + 1) =
      predecessorMatrix P *ᵥ alphaVec P n + acceptingMatrix P *ᵥ betaVec P n := by
  classical
  funext s'
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype (LtsRun P.toNA n) := Fintype.ofFinite (LtsRun P.toNA n)
  let _ : Fintype (LtsRun P.toNA (n + 1)) := Fintype.ofFinite (LtsRun P.toNA (n + 1))
  have hLHS : alphaVec P (n + 1) s' =
      ∑ r : { r : LtsRun P.toNA (n + 1) // r.states (Fin.last (n + 1)) = s' },
        runAcceptCount P r.1 := by
    unfold alphaVec
    exact Finset.sum_subtype _
      (p := fun r : LtsRun P.toNA (n + 1) => r.states (Fin.last (n + 1)) = s')
      (fun r => by simp) (fun r => runAcceptCount P r)
  rw [hLHS]
  rw [Fintype.sum_equiv (ltsRunSuccEquiv P.toNA n s') _
    (fun p => runAcceptCount P ((ltsRunSuccEquiv P.toNA n s').symm p).1)
    (fun r => by simp)]
  have hterm :
      ∑ p : { p : LtsRun P.toNA n × Sym // P.Tr (p.1.states (Fin.last n)) p.2 s' },
        runAcceptCount P ((ltsRunSuccEquiv P.toNA n s').symm p).1 =
      ∑ p ∈ (Finset.univ : Finset (LtsRun P.toNA n × Sym)).filter
          (fun p => P.Tr (p.1.states (Fin.last n)) p.2 s'),
        (runAcceptCount P p.1 + if s' ∈ P.accept then 1 else 0) := by
    calc
      ∑ p : { p : LtsRun P.toNA n × Sym // P.Tr (p.1.states (Fin.last n)) p.2 s' },
          runAcceptCount P ((ltsRunSuccEquiv P.toNA n s').symm p).1
        = ∑ p : { p : LtsRun P.toNA n × Sym // P.Tr (p.1.states (Fin.last n)) p.2 s' },
            (runAcceptCount P p.1.1 + if s' ∈ P.accept then 1 else 0) :=
          Finset.sum_congr rfl fun p _ => runAcceptCount_extendLtsRun P p.1.1 p.1.2 p.2
      _ = ∑ p ∈ (Finset.univ : Finset (LtsRun P.toNA n × Sym)).filter
            (fun p => P.Tr (p.1.states (Fin.last n)) p.2 s'),
          (runAcceptCount P p.1 + if s' ∈ P.accept then 1 else 0) :=
          (Finset.sum_subtype
            ((Finset.univ : Finset (LtsRun P.toNA n × Sym)).filter
              (fun p => P.Tr (p.1.states (Fin.last n)) p.2 s'))
            (p := fun p : LtsRun P.toNA n × Sym => P.Tr (p.1.states (Fin.last n)) p.2 s')
            (fun p => by simp)
            (fun p => runAcceptCount P p.1 + if s' ∈ P.accept then 1 else 0)).symm
  rw [hterm]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (LtsRun P.toNA n × Sym)).filter
      (fun p => P.Tr (p.1.states (Fin.last n)) p.2 s'))
    (t := (Finset.univ : Finset S))
    (g := fun p : LtsRun P.toNA n × Sym => p.1.states (Fin.last n))
    (f := fun p : LtsRun P.toNA n × Sym => runAcceptCount P p.1 + if s' ∈ P.accept then 1 else 0)
    (fun _ _ => Finset.mem_univ _)
  rw [← hpart]
  simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfilt :
      ((Finset.univ : Finset (LtsRun P.toNA n × Sym)).filter
          (fun p => P.Tr (p.1.states (Fin.last n)) p.2 s')).filter
        (fun p => p.1.states (Fin.last n) = s) =
      ((Finset.univ : Finset (LtsRun P.toNA n)).filter (fun r => r.states (Fin.last n) = s)) ×ˢ
        ((Finset.univ : Finset Sym).filter (fun a => P.Tr s a s')) := by
    ext ⟨r, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨htr, rfl⟩
      exact ⟨rfl, htr⟩
    · rintro ⟨rfl, htr⟩
      exact ⟨htr, rfl⟩
  rw [hfilt, Finset.sum_product]
  simp only [Finset.sum_const, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hD : predecessorMatrix P s' s =
      ((Finset.univ : Finset Sym).filter (fun a => P.Tr s a s')).card := by
    unfold predecessorMatrix
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : betaVec P n s =
      ((Finset.univ : Finset (LtsRun P.toNA n)).filter
        (fun r => r.states (Fin.last n) = s)).card := by
    unfold betaVec
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hA_sum : alphaVec P n s =
      ∑ r ∈ (Finset.univ : Finset (LtsRun P.toNA n)).filter
        (fun r => r.states (Fin.last n) = s), runAcceptCount P r := by
    unfold alphaVec
    rfl
  rw [← hA_sum, ← hB, ← hD]
  have hAcc : acceptingMatrix P s' s = if s' ∈ P.accept then predecessorMatrix P s' s else 0 := by
    unfold acceptingMatrix
    rfl
  rw [hAcc]
  by_cases ha : s' ∈ P.accept
  · simp only [ha, ↓reduceIte]
    ring
  · simp only [ha, ↓reduceIte, mul_zero, zero_mul, add_zero]

/-! ### Theorem 1 (`thm:main-correctness`) and Corollary 1 (`cor:main-correctness`) -/

/-- One-step action of `recurrenceMatrix P` on any block vector `(c, α, β)^T`. -/
private theorem recurrenceMatrix_mulVec {S Sym : Type*} [Fintype S]
    (P : NA.FinAcc S Sym) (c : ℕ) (α β : S → ℕ) :
    recurrenceMatrix P *ᵥ Sum.elim (fun _ => c) (Sum.elim α β) =
      Sum.elim (fun _ => ∑ s : S, α s)
        (Sum.elim (predecessorMatrix P *ᵥ α + acceptingMatrix P *ᵥ β)
          (predecessorMatrix P *ᵥ β)) := by
  unfold recurrenceMatrix
  rw [Matrix.fromBlocks_mulVec]
  ext x
  rcases x with u | (s | s)
  · simp [dotProduct, mulVec]
  · simp [Matrix.fromBlocks_mulVec, mulVec, dotProduct]
  · simp [Matrix.fromBlocks_mulVec, mulVec, dotProduct]

/-- **Theorem 1 (`thm:main-correctness`, block-vector form)**:
For all `n ≥ 0`, `ξ^{n+1} v = (α_n, α̂_{n+1}, β̂_{n+1})^T`. -/
theorem recurrenceMatrix_pow_succ_mulVec {S Sym : Type*} [Fintype S] [DecidableEq S] [Finite Sym]
    (P : NA.FinAcc S Sym) (n : ℕ) :
    (recurrenceMatrix P) ^ (n + 1) *ᵥ recurrenceInitVec P =
      Sum.elim (fun _ => alphaTotal P n)
        (Sum.elim (alphaVec P (n + 1)) (betaVec P (n + 1))) := by
  induction n with
  | zero =>
    rw [pow_one]
    unfold recurrenceInitVec
    rw [recurrenceMatrix_mulVec, ← betaVec_succ_eq_mulVec P 0, ← alphaVec_succ_eq_mulVec P 0]
    rfl
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, recurrenceMatrix_mulVec,
      ← betaVec_succ_eq_mulVec P (n + 1), ← alphaVec_succ_eq_mulVec P (n + 1)]
    rfl

/-- **Theorem 1 (`thm:main-correctness`, first-entry equality for any product `P`)**:
For all `n ≥ 0`, `(ξ^{n+1} v)_0 = α_n`. -/
theorem recurrenceMatrix_pow_succ_mulVec_zero {S Sym : Type*} [Fintype S] [DecidableEq S]
    [Finite Sym] (P : NA.FinAcc S Sym) (n : ℕ) :
    ((recurrenceMatrix P) ^ (n + 1) *ᵥ recurrenceInitVec P) (Sum.inl ()) = alphaTotal P n := by
  rw [recurrenceMatrix_pow_succ_mulVec]
  rfl

/-- **Theorem 1 (`thm:main-correctness`, coordinate-sum form)**:
For any finite LTS `M`, `d`-tuple of DFAs `fs`, index `i : Fin d`, and `n ≥ 0`,
`(ξ_i^{n+1} v_i)_0 = α_n = sum(f ⊙ M_n, i)`. -/
theorem recurrenceMatrix_pow_succ_mulVec_zero_eq_coordSum
    {Q Sym : Type*} [Fintype Q] [DecidableEq Q] [Finite Sym]
    {d : ℕ} {Q_f : Fin d → Type*} [∀ i, Fintype (Q_f i)] [∀ i, DecidableEq (Q_f i)]
    (M : NA Q Sym) (fs : ∀ i : Fin d, DA.FinAcc (Q_f i) Sym) (i : Fin d) (n : ℕ) :
    ((recurrenceMatrix (ltsDfaProduct M (fs i))) ^ (n + 1) *ᵥ
      recurrenceInitVec (ltsDfaProduct M (fs i))) (Sum.inl ()) =
      multisetCoordSum ((ltsDenotation M n).map (dfaTupleFitness fs)) i := by
  rw [recurrenceMatrix_pow_succ_mulVec_zero, alphaTotal_ltsDfaProduct_eq_coordSum]

/-- **Corollary 1 (`cor:main-correctness`)**:
Under the hypotheses of Problem 1 (compatibility of `h`, representing `agg` subject to `Ψ`,
with the DFA fitness function `f = ⟨f_1, ..., f_d⟩`), the fitness score `@_f(M)` equals
`lim_{n → ∞} h((ξ_1^{n+1} v_1)_0, ..., (ξ_d^{n+1} v_d)_0)`. -/
theorem fitnessScore_eq_limit_recurrenceMatrix.{u, v, w}
    {Q : Type u} {Sym : Type v} [Fintype Q] [DecidableEq Q] [Finite Sym]
    {d d' : ℕ} {Q_f : Fin d → Type w} [∀ i, Fintype (Q_f i)] [∀ i, DecidableEq (Q_f i)]
    (M : NA Q Sym)
    (fs : ∀ i : Fin d, DA.FinAcc (Q_f i) Sym)
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (Ψ : Multiset (Fin d → ℕ) → Prop)
    (h : (Fin d → ℕ) → (Fin d' → ℚ))
    (hcompat : IsCompatible.{u} Ψ agg h (dfaTupleFitness fs)) :
    fitnessScore (ltsDenotation M) (dfaTupleFitness fs) agg =
      seqLimitVec (fun n => h (fun i =>
        ((recurrenceMatrix (ltsDfaProduct M (fs i))) ^ (n + 1) *ᵥ
          recurrenceInitVec (ltsDfaProduct M (fs i))) (Sum.inl ()))) := by
  rw [fitnessScore_eq_seqLimitVec]
  apply seqLimitVec_congr
  intro n
  have ⟨hrepr, hpsi⟩ := (isCompatible_iff Ψ agg h (dfaTupleFitness fs)).mp hcompat
  rw [((isConditionalRepr_iff Ψ agg h).mp hrepr).2 _ (hpsi Q M n)]
  congr 1
  funext i
  exact (recurrenceMatrix_pow_succ_mulVec_zero_eq_coordSum M fs i n).symm

/-! ### Exact `(2N + 1) × (2N + 1)` Matrix Indexing (`Fin (2 * N + 1)`) for Problem 2 -/

/-- Equivalence `(Unit ⊕ (S ⊕ S)) ≃ Fin (2 * N + 1)` induced by a state numbering `e : S ≃ Fin N`,
sending `Sum.inl () ↦ 0`, `Sum.inr (Sum.inl s) ↦ (e s) + 1`, and
`Sum.inr (Sum.inr s) ↦ N + 1 + (e s)` (Section 4.1). -/
def blockEquivFin {S : Type*} {N : ℕ} (e : S ≃ Fin N) :
    (Unit ⊕ (S ⊕ S)) ≃ Fin (2 * N + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl s) => ⟨(e s).val + 1, by have := (e s).isLt; omega⟩
    | Sum.inr (Sum.inr s) => ⟨N + 1 + (e s).val, by have := (e s).isLt; omega⟩
  invFun k :=
    if h0 : k.val = 0 then Sum.inl ()
    else if h1 : k.val < N + 1 then
      Sum.inr (Sum.inl (e.symm ⟨k.val - 1, by omega⟩))
    else
      Sum.inr (Sum.inr (e.symm ⟨k.val - (N + 1), by have := k.isLt; omega⟩))
  left_inv x := by
    rcases x with ⟨⟩ | (s | s)
    · simp
    · have hlt : (e s).val < N := (e s).isLt
      have hlt' : (e s).val + 1 < N + 1 := by omega
      simp [hlt']
    · have hlt : (e s).val < N := (e s).isLt
      have hnot : ¬ (N + 1 + (e s).val < N + 1) := by omega
      simp [hnot]
  right_inv k := by
    by_cases h0 : k.val = 0
    · ext
      simp [h0]
    · by_cases h1 : k.val < N + 1
      · ext
        simp only [h0, ↓reduceDIte, h1, Equiv.apply_symm_apply]
        omega
      · ext
        simp only [h0, ↓reduceDIte, h1, Equiv.apply_symm_apply]
        omega

@[simp]
theorem blockEquivFin_inl {S : Type*} {N : ℕ} (e : S ≃ Fin N) :
    blockEquivFin e (Sum.inl ()) = (0 : Fin (2 * N + 1)) := by
  simp [blockEquivFin]

/-- The `(2N + 1) × (2N + 1)` recurrence matrix `ξ` indexed by `Fin (2 * N + 1)` under state
numbering `e : S ≃ Fin N` (Section 4.1 & Problem 2 `prob2`). -/
noncomputable def recurrenceMatrixFin {S Sym : Type*} {N : ℕ}
    (P : NA.FinAcc S Sym) (e : S ≃ Fin N) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℕ :=
  Matrix.reindex (blockEquivFin e) (blockEquivFin e) (recurrenceMatrix P)

/-- Entry `(i, j)` of `recurrenceMatrixFin P e`. -/
theorem recurrenceMatrixFin_apply {S Sym : Type*} {N : ℕ}
    (P : NA.FinAcc S Sym) (e : S ≃ Fin N) (i j : Fin (2 * N + 1)) :
    recurrenceMatrixFin P e i j =
      recurrenceMatrix P ((blockEquivFin e).symm i) ((blockEquivFin e).symm j) := by
  simp [recurrenceMatrixFin]

/-- The `(2N + 1)`-dimensional initial condition vector `v` indexed by `Fin (2 * N + 1)` under
state numbering `e : S ≃ Fin N` (Section 4.1 & Problem 2 `prob2`). -/
noncomputable def recurrenceInitVecFin {S Sym : Type*} [Finite S] [Finite Sym] {N : ℕ}
    (P : NA.FinAcc S Sym) (e : S ≃ Fin N) : Fin (2 * N + 1) → ℕ :=
  recurrenceInitVec P ∘ (blockEquivFin e).symm

/-- Entry `i` of `recurrenceInitVecFin P e`. -/
theorem recurrenceInitVecFin_apply {S Sym : Type*} [Finite S] [Finite Sym] {N : ℕ}
    (P : NA.FinAcc S Sym) (e : S ≃ Fin N) (i : Fin (2 * N + 1)) :
    recurrenceInitVecFin P e i = recurrenceInitVec P ((blockEquivFin e).symm i) := by
  simp [recurrenceInitVecFin]

/-- Inverse of `blockEquivFin e` at `0` is `Sum.inl ()`. -/
@[simp]
theorem blockEquivFin_symm_zero {S : Type*} {N : ℕ} (e : S ≃ Fin N) :
    (blockEquivFin e).symm (0 : Fin (2 * N + 1)) = Sum.inl () := by
  rw [← blockEquivFin_inl e, Equiv.symm_apply_apply]

/-- Value of `blockEquivFin e` on the first state block `Sum.inr (Sum.inl s)`. -/
theorem blockEquivFin_inr_inl {S : Type*} {N : ℕ} (e : S ≃ Fin N) (s : S) :
    blockEquivFin e (Sum.inr (Sum.inl s)) = ⟨(e s).val + 1, by have := (e s).isLt; omega⟩ := by
  simp [blockEquivFin]

/-- Value of `blockEquivFin e` on the second state block `Sum.inr (Sum.inr s)`. -/
theorem blockEquivFin_inr_inr {S : Type*} {N : ℕ} (e : S ≃ Fin N) (s : S) :
    blockEquivFin e (Sum.inr (Sum.inr s)) =
      ⟨N + 1 + (e s).val, by have := (e s).isLt; omega⟩ := by
  simp [blockEquivFin]

/-- Inverse of `blockEquivFin e` on an index in `{1, ..., N}` lies in the first state block. -/
theorem blockEquivFin_symm_firstBlock {S : Type*} {N : ℕ} (e : S ≃ Fin N) (k : Fin (2 * N + 1))
    (h0 : k.val ≠ 0) (h1 : k.val < N + 1) :
    (blockEquivFin e).symm k = Sum.inr (Sum.inl (e.symm ⟨k.val - 1, by omega⟩)) := by
  unfold blockEquivFin
  simp only [Equiv.coe_fn_symm_mk, h0, h1, ↓reduceDIte]

/-- Inverse of `blockEquivFin e` on an index `≥ N + 1` lies in the second state block. -/
theorem blockEquivFin_symm_secondBlock {S : Type*} {N : ℕ} (e : S ≃ Fin N) (k : Fin (2 * N + 1))
    (h1 : N + 1 ≤ k.val) :
    (blockEquivFin e).symm k =
      Sum.inr (Sum.inr (e.symm ⟨k.val - (N + 1), by have := k.isLt; omega⟩)) := by
  have h0 : k.val ≠ 0 := by omega
  have hnot : ¬ (k.val < N + 1) := by omega
  unfold blockEquivFin
  simp only [Equiv.coe_fn_symm_mk, h0, hnot, ↓reduceDIte]

/-- Reindexing commutes with matrix powers and matrix-vector multiplication, so entry `0` of
`ξ_Fin^{n+1} v_Fin` equals `α_n` (Theorem 1 in `Fin (2 * N + 1)` coordinates). -/
theorem recurrenceMatrixFin_pow_succ_mulVec_zero {S Sym : Type*} [Fintype S] [Finite Sym] {N : ℕ}
    (P : NA.FinAcc S Sym) (e : S ≃ Fin N) (n : ℕ) :
    ((recurrenceMatrixFin P e) ^ (n + 1) *ᵥ recurrenceInitVecFin P e) 0 = alphaTotal P n := by
  classical
  unfold recurrenceMatrixFin recurrenceInitVecFin
  have hpow :
      (Matrix.reindex (blockEquivFin e) (blockEquivFin e) (recurrenceMatrix P)) ^ (n + 1) =
        Matrix.reindex (blockEquivFin e) (blockEquivFin e) ((recurrenceMatrix P) ^ (n + 1)) :=
    ((Matrix.reindexAlgEquiv ℕ ℕ (blockEquivFin e)).map_pow (recurrenceMatrix P) (n + 1)).symm
  rw [hpow, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have h0 : (blockEquivFin e).symm (0 : Fin (2 * N + 1)) = Sum.inl () := by
    rw [← blockEquivFin_inl e, Equiv.symm_apply_apply]
  have hcomp :
      (recurrenceInitVec P ∘ (blockEquivFin e).symm) ∘ (blockEquivFin e).symm.symm =
        recurrenceInitVec P := by
    funext x
    simp
  simp only [Function.comp_apply, hcomp, h0]
  exact recurrenceMatrix_pow_succ_mulVec_zero P n

/-- **Corollary 1 (`cor:main-correctness`, `Fin (2 * N + 1)` form for Problem 2 `prob2`)**:
Given state numberings `e_i : Q × Q_i ≃ Fin (N i)`, the fitness score `@_f(M)` equals
`lim_{n → ∞} h((ξ_1^{n+1} v_1)_0, ..., (ξ_d^{n+1} v_d)_0)` where each `ξ_i` is a
`(2 N_i + 1) × (2 N_i + 1)` non-negative integer matrix and `v_i` is a `(2 N_i + 1)`-vector. -/
theorem fitnessScore_eq_limit_recurrenceMatrixFin.{u, v, w}
    {Q : Type u} {Sym : Type v} [Finite Q] [Finite Sym]
    {d d' : ℕ} {Q_f : Fin d → Type w} [∀ i, Finite (Q_f i)]
    (M : NA Q Sym)
    (fs : ∀ i : Fin d, DA.FinAcc (Q_f i) Sym)
    (N : Fin d → ℕ)
    (es : ∀ i : Fin d, (Q × Q_f i) ≃ Fin (N i))
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (Ψ : Multiset (Fin d → ℕ) → Prop)
    (h : (Fin d → ℕ) → (Fin d' → ℚ))
    (hcompat : IsCompatible.{u} Ψ agg h (dfaTupleFitness fs)) :
    fitnessScore (ltsDenotation M) (dfaTupleFitness fs) agg =
      seqLimitVec (fun n => h (fun i =>
        ((recurrenceMatrixFin (ltsDfaProduct M (fs i)) (es i)) ^ (n + 1) *ᵥ
          recurrenceInitVecFin (ltsDfaProduct M (fs i)) (es i)) 0)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i, Fintype (Q_f i) := fun i => Fintype.ofFinite (Q_f i)
  rw [fitnessScore_eq_limit_recurrenceMatrix M fs agg Ψ h hcompat]
  apply seqLimitVec_congr
  intro n
  congr 1
  funext i
  rw [recurrenceMatrix_pow_succ_mulVec_zero, recurrenceMatrixFin_pow_succ_mulVec_zero]

end Papers.arxiv_2212_12455
