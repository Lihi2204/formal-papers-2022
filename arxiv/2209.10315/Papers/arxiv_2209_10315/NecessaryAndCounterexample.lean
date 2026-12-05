module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Khmelnitsky, Serge Haddad, Lina Ye,
   Benoît Barbot, Benedikt Bollig, Martin Leucker, Daniel Neider, Rajarshi Roy, "Analyzing
   Robustness of Angluin's L* Algorithm in Presence of Noise", arXiv:2209.10315,
   https://arxiv.org/abs/2209.10315, DOI: https://doi.org/10.4204/EPTCS.370.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2209_10315.Defs

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Papers.arxiv_2209_10315.NonRE
import Papers.arxiv_2209_10315.NoisyInputMarkov

/-!
# Necessity Under Acyclic Transients (Proposition 1), Counterexample (Proposition 2), and Witnesses

Formalization of Proposition 1 (`main.tex:974–985`), Figure `fig:counter-example`
(`main.tex:986–1016`), and Proposition 2 (`main.tex:1018–1045`) of Khmelnitsky et al.
(`arXiv:2209.10315`, Section 5), together with non-degenerate joint-hypothesis witnesses for the
main theorems:

- `proposition_one_of_support`, `proposition_one_of_length_preserving`, and `proposition_one_ae`
  (Proposition 1): if `|α| > 1`, `A` is not equal-length-distinguishing, and every circuit of `A`
  lies in a BSCC, then every realized/support-compatible sampling `L'` of `L(A^{← p})` (and
  almost every sample under `(noisyInputDFA hα A hp0 hp1).measure`) is regular.
- `CounterAlphabet`, `CounterState`, and `counterExampleDFA`: the 3-state DFA over `{a, b, c}` of
  Figure `fig:counter-example` with language `(a + b)* a`.
- `proposition_two_countable` and `proposition_two` (Proposition 2): `counterExampleDFA` is not
  equal-length-distinguishing, yet almost surely `L(counterExampleDFA^{← 2/3})` is not
  recursively enumerable.
- Non-vacuity witnesses inhabiting the joint hypotheses of Theorem 2 and Proposition 1 on
  concrete non-degenerate DFAs.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2209_10315

section RegularityHelpers

variable {α : Type*}

/-- The language `{w : List α | n₀ ≤ w.length}` of words of length at least `n₀` is regular. -/
theorem isRegular_length_ge (n₀ : ℕ) :
    Language.IsRegular ({w : List α | n₀ ≤ w.length} : Language α) := by
  let M : DFA α (Fin (n₀ + 1)) :=
    { step := fun q _ ↦ ⟨min (q.1 + 1) n₀, by omega⟩
      start := ⟨0, Nat.zero_lt_succ n₀⟩
      accept := {⟨n₀, Nat.lt_succ_self n₀⟩} }
  have heval : ∀ (w : List α) (q : Fin (n₀ + 1)),
      (M.evalFrom q w).1 = min (q.1 + w.length) n₀ := by
    intro w
    induction w with
    | nil =>
      intro q
      simp [M, Nat.min_eq_left (Nat.le_of_lt_succ q.2)]
    | cons a w ih =>
      intro q
      rw [DFA.evalFrom_cons, ih]
      dsimp only [M]
      simp only [List.length_cons]
      omega
  refine Language.isRegular_iff.mpr ⟨Fin (n₀ + 1), inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change M.evalFrom M.start w = ⟨n₀, Nat.lt_succ_self n₀⟩ ↔ n₀ ≤ w.length
  rw [Fin.ext_iff, heval]
  dsimp only [M]
  simp only [Nat.zero_add]
  omega

/-- Every singleton language `{u}` is regular. -/
theorem isRegular_singleton (u : List α) :
    Language.IsRegular ({u} : Language α) := by
  induction u with
  | nil =>
    exact Cslib.Language.IsRegular.one
  | cons a u ih =>
    have hmul : ({a :: u} : Language α) = ({[a]} : Language α) * ({u} : Language α) := by
      ext w
      simp [Language.mem_mul, eq_comm]
    rw [hmul]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a) ih

/-- Every finite language is regular. -/
theorem isRegular_of_finite {L : Language α} (hL : Set.Finite {w | w ∈ L}) :
    L.IsRegular := by
  classical
  let finLang : Finset (List α) → Language α := fun s ↦ {w | w ∈ s}
  have hfin : ∀ s : Finset (List α), (finLang s).IsRegular := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hemp : finLang ∅ = (0 : Language α) := by
        ext w
        change w ∈ (∅ : Finset (List α)) ↔ w ∈ (0 : Language α)
        simp
      rw [hemp]
      exact Cslib.Language.IsRegular.zero
    | insert u s hu ih =>
      have hins : finLang (insert u s) = ({u} : Language α) + finLang s := by
        ext w
        change w ∈ insert u s ↔ w ∈ ({u} : Language α) + finLang s
        rw [Language.mem_add]
        simp only [finLang, Finset.mem_insert]
        rfl
      rw [hins]
      exact Language.IsRegular.add (isRegular_singleton u) ih
  have heq : L = finLang hL.toFinset := by
    ext w
    change w ∈ L ↔ w ∈ hL.toFinset
    simp
  rw [heq]
  exact hfin hL.toFinset

/-- Over a finite alphabet, the set of words of length strictly less than `n₀` is finite. -/
theorem finite_length_lt [Finite α] (n₀ : ℕ) :
    Set.Finite {w : List α | w.length < n₀} := by
  have hsub : {w : List α | w.length < n₀} ⊆
      ⋃ k ∈ Finset.range n₀, Set.range (List.ofFn : (Fin k → α) → List α) := by
    intro w hw
    rw [Set.mem_iUnion₂]
    exact ⟨w.length, Finset.mem_range.mpr hw, fun i ↦ w[i], List.ofFn_getElem⟩
  refine ((Finset.finite_toSet (Finset.range n₀)).biUnion fun k _ ↦ ?_).subset hsub
  exact Set.finite_range _

end RegularityHelpers

section PropositionOne

variable {α Q : Type*}

/-- If every circuit of a finite DFA `A` belongs to a BSCC, then every word of length at least
`|Q|` reaches a state belonging to some BSCC (Section 5, proof of Proposition 1). -/
theorem eval_mem_bscc_of_card_le [Fintype Q] (A : DFA α Q)
    (hcirc : EveryCircuitInBSCC A) {w : List α} (hw : Fintype.card Q ≤ w.length) :
    ∃ C : Set Q, IsBSCC A C ∧ A.eval w ∈ C := by
  let f : Fin (w.length + 1) → Q := fun i ↦ A.eval (w.take i.1)
  have hlt : Fintype.card Q < Fintype.card (Fin (w.length + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hlt_ord : ∃ a b : Fin (w.length + 1), a.1 < b.1 ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, hfeq⟩
    · exact ⟨j, i, h, hfeq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hlt_ord
  let u : List α := (w.take b.1).drop a.1
  have htake_eq : w.take b.1 = w.take a.1 ++ u := by
    have hmin : min a.1 b.1 = a.1 := Nat.min_eq_left (le_of_lt hab)
    have hpre : (w.take b.1).take a.1 = w.take a.1 := by
      rw [List.take_take, hmin]
    calc
      w.take b.1 = (w.take b.1).take a.1 ++ (w.take b.1).drop a.1 :=
        (List.take_append_drop a.1 (w.take b.1)).symm
      _ = w.take a.1 ++ u := by rw [hpre]
  have hu_ne : u ≠ [] := by
    intro hnil
    have hlen : u.length = 0 := by simp [hnil]
    have hbl : b.1 ≤ w.length := Nat.le_of_lt_succ b.2
    have hlen' : u.length = b.1 - a.1 := by
      simp [u, List.length_drop, List.length_take, Nat.min_eq_left hbl]
    omega
  have hloop : A.evalFrom (A.eval (w.take a.1)) u = A.eval (w.take a.1) := by
    have h1 : A.eval (w.take b.1) = A.evalFrom (A.eval (w.take a.1)) u := by
      rw [htake_eq, DFA.eval, DFA.evalFrom_of_append]
    exact h1.symm.trans hfab.symm
  obtain ⟨C, hC, haC⟩ := (everyCircuitInBSCC_iff A).mp hcirc (A.eval (w.take a.1)) ⟨u, hu_ne, hloop⟩
  refine ⟨C, hC, ?_⟩
  have hw_split : w = w.take a.1 ++ w.drop a.1 := (List.take_append_drop a.1 w).symm
  rw [hw_split, DFA.eval, DFA.evalFrom_of_append]
  exact hC.evalFrom_mem haC (w.drop a.1)

/-- Under the hypotheses of Proposition 1, words of equal length `≥ |Q|` have identical
acceptance status in `A` (`main.tex:981–982`). -/
theorem mem_accepts_iff_of_length_eq [Fintype Q] (A : DFA α Q)
    (hnot : ¬ EqualLengthDistinguishing A) (hcirc : EveryCircuitInBSCC A)
    {w w' : List α} (hlen : w.length = w'.length) (hw : Fintype.card Q ≤ w.length) :
    w ∈ A.accepts ↔ w' ∈ A.accepts := by
  obtain ⟨C, hC, hwC⟩ := eval_mem_bscc_of_card_le A hcirc hw
  obtain ⟨C', hC', hw'C'⟩ := eval_mem_bscc_of_card_le A hcirc (hlen ▸ hw)
  constructor
  · intro hwA
    by_contra hw'A
    exact hnot ((equalLengthDistinguishing_iff A).mpr
      ⟨C, C', A.eval w, A.eval w', w, w', hC, hC', ⟨hwC, hwA⟩, ⟨hw'C', hw'A⟩,
        rfl, rfl, hlen⟩)
  · intro hw'A
    by_contra hwA
    exact hnot ((equalLengthDistinguishing_iff A).mpr
      ⟨C', C, A.eval w', A.eval w, w', w, hC', hC, ⟨hw'C', hw'A⟩, ⟨hwC, hwA⟩,
        rfl, rfl, hlen.symm⟩)

/-- Under the hypotheses of Proposition 1, every word of length `≥ |Q|` has deterministic noisy
input probability `1` (if accepted by `A`) or `0` (if rejected by `A`). -/
theorem noisyInputProb_eq_ite_of_card_le [Fintype α] [Fintype Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    (hnot : ¬ EqualLengthDistinguishing A) (hcirc : EveryCircuitInBSCC A)
    (p : ℝ) {w : List α} (hw : Fintype.card Q ≤ w.length) :
    noisyInputProb A.accepts p w =
      let _ := Classical.dec (w ∈ A.accepts)
      if w ∈ A.accepts then 1 else 0 := by
  classical
  rw [noisyInputProb_eq_sum]
  have hiff : ∀ f : Fin w.length → α, List.ofFn f ∈ A.accepts ↔ w ∈ A.accepts := fun f ↦
    mem_accepts_iff_of_length_eq A hnot hcirc (by simp) (by simpa using hw)
  by_cases hwA : w ∈ A.accepts
  · simp only [hwA, ↓reduceIte]
    have hsum : ∀ f : Fin w.length → α,
        (if List.ofFn f ∈ A.accepts then noisyWordProb p w (List.ofFn f) else 0) =
          noisyWordProb p w (List.ofFn f) := fun f ↦ by
      have hf : List.ofFn f ∈ A.accepts := (hiff f).mpr hwA
      simp only [hf, ↓reduceIte]
    simp_rw [hsum]
    exact sum_noisyWordProb_ofFn hα p w
  · simp only [hwA, ↓reduceIte]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hf : List.ofFn f ∉ A.accepts := fun h ↦ hwA ((hiff f).mp h)
    simp only [hf, ↓reduceIte]

/-- A language `L'` agreeing with `A.accepts` on all words of length `≥ |Q|` decomposes as
`(L' ∩ Σ^{< |Q|}) ∪ (L(A) ∩ Σ^{≥ |Q|})` and is regular. -/
theorem isRegular_of_agree_ge [Finite α] [Fintype Q] (A : DFA α Q) (L' : Language α)
    (hagree : ∀ w : List α, Fintype.card Q ≤ w.length → (w ∈ L' ↔ w ∈ A.accepts)) :
    L' = (L' ⊓ {w | w.length < Fintype.card Q}) ⊔ (A.accepts ⊓ {w | Fintype.card Q ≤ w.length}) ∧
      L'.IsRegular := by
  have hdecomp : L' =
      (L' ⊓ {w | w.length < Fintype.card Q}) ⊔ (A.accepts ⊓ {w | Fintype.card Q ≤ w.length}) := by
    ext w
    change w ∈ L' ↔
      (w ∈ L' ∧ w.length < Fintype.card Q) ∨ (w ∈ A.accepts ∧ Fintype.card Q ≤ w.length)
    by_cases hlen : Fintype.card Q ≤ w.length
    · have hnotlt : ¬ w.length < Fintype.card Q := Nat.not_lt.mpr hlen
      simp [hlen, hnotlt, hagree w hlen]
    · have hlt : w.length < Fintype.card Q := Nat.lt_of_not_ge hlen
      simp [hlen, hlt]
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp]
  have hfin : Set.Finite {w | w ∈ L' ⊓ ({w : List α | w.length < Fintype.card Q} : Language α)} :=
    (finite_length_lt (α := α) (Fintype.card Q)).subset (fun w hw ↦ hw.2)
  have hreg1 : Language.IsRegular (L' ⊓ ({w : List α | w.length < Fintype.card Q} : Language α)) :=
    isRegular_of_finite hfin
  have hregA : A.accepts.IsRegular := Language.isRegular_iff.mpr ⟨Q, inferInstance, A, rfl⟩
  have hreg2 : Language.IsRegular
      (A.accepts ⊓ ({w : List α | Fintype.card Q ≤ w.length} : Language α)) :=
    hregA.inf (isRegular_length_ge (Fintype.card Q))
  have hsup : (L' ⊓ {w | w.length < Fintype.card Q}) ⊔
      (A.accepts ⊓ {w | Fintype.card Q ≤ w.length}) =
      (L' ⊓ {w | w.length < Fintype.card Q}) + (A.accepts ⊓ {w | Fintype.card Q ≤ w.length}) := rfl
  rw [hsup]
  exact hreg1.add hreg2

/-- **Proposition 1, support-realization form** (`main.tex:974–985`):
let `|α| > 1` and let `A` be a finite DFA that is not equal-length-distinguishing and whose every
circuit belongs to a BSCC. Then every support-compatible sampling `L'` of `L(A^{← p})` equals
`(L' ∩ α^{< |Q|}) ∪ (L(A) ∩ α^{≥ |Q|})` and is regular. -/
theorem proposition_one_of_support [Fintype α] [Fintype Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q) (p : ℝ)
    (hnot : ¬ EqualLengthDistinguishing A) (hcirc : EveryCircuitInBSCC A)
    (L' : Language α)
    (hsupp : ∀ w : List α,
      (w ∈ L' → noisyInputProb A.accepts p w ≠ 0) ∧
      (w ∉ L' → noisyInputProb A.accepts p w ≠ 1)) :
    L' = (L' ⊓ {w | w.length < Fintype.card Q}) ⊔ (A.accepts ⊓ {w | Fintype.card Q ≤ w.length}) ∧
      L'.IsRegular := by
  refine isRegular_of_agree_ge A L' fun w hw ↦ ?_
  have hprob := noisyInputProb_eq_ite_of_card_le hα A hnot hcirc p hw
  constructor
  · intro hw'
    by_contra hwA
    have h0 : noisyInputProb A.accepts p w = 0 := by simpa [hwA] using hprob
    exact (hsupp w).1 hw' h0
  · intro hwA
    by_contra hw'
    have h1 : noisyInputProb A.accepts p w = 1 := by simpa [hwA] using hprob
    exact (hsupp w).2 hw' h1

/-- **Proposition 1, word-perturbation form** (`main.tex:974–985`):
under the hypotheses of Proposition 1, for every length-preserving word perturbation
`f : List α → List α`, the resulting sampled language `L' = {w | f w ∈ L(A)}` is regular. -/
theorem proposition_one_of_length_preserving [Finite α] [Finite Q]
    (A : DFA α Q) (hnot : ¬ EqualLengthDistinguishing A) (hcirc : EveryCircuitInBSCC A)
    (f : List α → List α) (hf : ∀ w, (f w).length = w.length) :
    Language.IsRegular ({w | f w ∈ A.accepts} : Language α) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  refine (isRegular_of_agree_ge A {w | f w ∈ A.accepts} fun w hw ↦ ?_).2
  exact mem_accepts_iff_of_length_eq A hnot hcirc (hf w) (by rw [hf w]; exact hw)

/-- **Proposition 1, almost-sure form** (`main.tex:974–985`):
under the hypotheses of Proposition 1, almost surely `L(A^{← p})` is a regular language. -/
theorem proposition_one_ae [Fintype α] [Finite Q]
    (hα : 1 < Fintype.card α) (A : DFA α Q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnot : ¬ EqualLengthDistinguishing A) (hcirc : EveryCircuitInBSCC A) :
    ∀ᵐ ω ∂(noisyInputDFA hα A hp0 hp1).measure, (toLanguage ω).IsRegular := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let R := noisyInputDFA hα A hp0 hp1
  have hword : ∀ w : List α, Fintype.card Q ≤ w.length →
      ∀ᵐ ω ∂R.measure, (w ∈ toLanguage ω ↔ w ∈ A.accepts) := by
    intro w hw
    have hprob := noisyInputProb_eq_ite_of_card_le hα A hnot hcirc p hw
    by_cases hwA : w ∈ A.accepts
    · have h1 : R.prob w = 1 := by simpa [R, noisyInputDFA_prob, hwA] using hprob
      rw [ae_iff]
      have hsub : {ω | ¬ (w ∈ toLanguage ω ↔ w ∈ A.accepts)} ⊆ {ω | w ∉ toLanguage ω} := by
        intro ω hω
        simpa [hwA] using hω
      refine measure_mono_null hsub ?_
      rw [R.measure_notMem_word w, h1, sub_self, ENNReal.ofReal_zero]
    · have h0 : R.prob w = 0 := by simpa [R, noisyInputDFA_prob, hwA] using hprob
      rw [ae_iff]
      have hsub : {ω | ¬ (w ∈ toLanguage ω ↔ w ∈ A.accepts)} ⊆ {ω | w ∈ toLanguage ω} := by
        intro ω hω
        simpa [hwA] using hω
      refine measure_mono_null hsub ?_
      rw [R.measure_mem_word w, h0, ENNReal.ofReal_zero]
  have hall : ∀ᵐ ω ∂R.measure, ∀ w : List α, Fintype.card Q ≤ w.length →
      (w ∈ toLanguage ω ↔ w ∈ A.accepts) := by
    rw [ae_all_iff]
    intro w
    by_cases hw : Fintype.card Q ≤ w.length
    · filter_upwards [hword w hw] with ω hω _ using hω
    · exact ae_of_all _ fun _ h ↦ (hw h).elim
  filter_upwards [hall] with ω hω
  exact (isRegular_of_agree_ge A (toLanguage ω) hω).2

end PropositionOne

section CounterExamplePropositionTwo

/-- The three-letter alphabet `{a, b, c}` of Figure `fig:counter-example`
(`main.tex:986–1016`). -/
inductive CounterAlphabet : Type
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
  deriving DecidableEq, Repr

/-- Equivalence between `CounterAlphabet` and `Fin 3`. -/
def counterAlphabetEquivFin3 : CounterAlphabet ≃ Fin 3 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance for `CounterAlphabet`. -/
instance : Fintype CounterAlphabet :=
  Fintype.ofEquiv (Fin 3) counterAlphabetEquivFin3.symm

/-- `Primcodable` instance for `CounterAlphabet`. -/
instance : Primcodable CounterAlphabet :=
  Primcodable.ofEquiv (Fin 3) counterAlphabetEquivFin3

/-- Cardinality of `CounterAlphabet` is `3`. -/
@[simp]
theorem card_counterAlphabet : Fintype.card CounterAlphabet = 3 := by
  rw [Fintype.card_congr counterAlphabetEquivFin3, Fintype.card_fin]

/-- The three states `{q₀, q_f, q_r}` of the DFA in Figure `fig:counter-example`
(`main.tex:986–1016`). -/
inductive CounterState : Type
  /-- Initial (non-accepting) state `q₀`. -/
  | q0
  /-- Accepting state `q_f`. -/
  | qf
  /-- Rejecting sink state `q_r`. -/
  | qr
  deriving DecidableEq, Repr

/-- Equivalence between `CounterState` and `Fin 3`. -/
def counterStateEquivFin3 : CounterState ≃ Fin 3 where
  toFun
    | .q0 => 0
    | .qf => 1
    | .qr => 2
  invFun
    | ⟨0, _⟩ => .q0
    | ⟨1, _⟩ => .qf
    | ⟨2, _⟩ => .qr
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance for `CounterState`. -/
instance : Fintype CounterState :=
  Fintype.ofEquiv (Fin 3) counterStateEquivFin3.symm

/-- The DFA `A` of Figure `fig:counter-example` (`main.tex:986–1016`) recognizing `(a + b)* a`
over `{a, b, c}`. -/
def counterExampleDFA : DFA CounterAlphabet CounterState where
  step
    | .q0, .a => .qf
    | .q0, .b => .q0
    | .q0, .c => .qr
    | .qf, .a => .qf
    | .qf, .b => .q0
    | .qf, .c => .qr
    | .qr, _ => .qr
  start := .q0
  accept := {.qf}

/-- Once `counterExampleDFA` reaches `q_r`, it remains in `q_r`. -/
theorem counterExampleDFA_evalFrom_qr (w : List CounterAlphabet) :
    counterExampleDFA.evalFrom .qr w = .qr := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [DFA.evalFrom_cons]
    exact ih

/-- Evaluating `counterExampleDFA` from any state on a word containing `c` ends in `q_r`. -/
theorem counterExampleDFA_evalFrom_eq_qr_of_mem_c (q : CounterState) {w : List CounterAlphabet}
    (hc : CounterAlphabet.c ∈ w) :
    counterExampleDFA.evalFrom q w = .qr := by
  induction w generalizing q with
  | nil => cases hc
  | cons x w ih =>
    rw [DFA.evalFrom_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · cases q <;> exact counterExampleDFA_evalFrom_qr w
    · exact ih _ hmem

private lemma counterExampleDFA_eval_ne_qr_of_notMem_c {w : List CounterAlphabet}
    (hnotc : CounterAlphabet.c ∉ w) :
    counterExampleDFA.eval w ≠ .qr := by
  induction w using List.reverseRecOn with
  | nil => simp [counterExampleDFA]
  | append_singleton v y ih =>
    rw [DFA.eval_append_singleton]
    have hv : counterExampleDFA.eval v ≠ .qr := ih (fun hc ↦ hnotc (by simp [hc]))
    have hy : y ≠ .c := fun h ↦ hnotc (by simp [h])
    cases y with
    | c => exact (hy rfl).elim
    | a => cases h : counterExampleDFA.eval v <;> simp_all [counterExampleDFA]
    | b => cases h : counterExampleDFA.eval v <;> simp_all [counterExampleDFA]

/-- Acceptance criterion for `counterExampleDFA`: `A.eval w = q_f` iff `w` contains no `c` and
ends in `a`. -/
theorem counterExampleDFA_eval_eq_qf_iff (w : List CounterAlphabet) :
    counterExampleDFA.eval w = .qf ↔
      (CounterAlphabet.c ∉ w ∧ ∃ u : List CounterAlphabet, w = u ++ [.a]) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [counterExampleDFA]
  | append_singleton u x _ =>
    rw [DFA.eval_append_singleton]
    cases x with
    | a =>
      constructor
      · intro hqf
        have hnotqr : counterExampleDFA.eval u ≠ .qr := by
          intro hqr
          rw [hqr] at hqf
          cases hqf
        have hnotc : CounterAlphabet.c ∉ u := fun hc ↦
          hnotqr (counterExampleDFA_evalFrom_eq_qr_of_mem_c .q0 hc)
        refine ⟨?_, ⟨u, rfl⟩⟩
        simp [hnotc]
      · rintro ⟨hnotc, _⟩
        have hnotqr : counterExampleDFA.eval u ≠ .qr :=
          counterExampleDFA_eval_ne_qr_of_notMem_c (fun hc ↦ hnotc (by simp [hc]))
        cases h : counterExampleDFA.eval u
        · rfl
        · rfl
        · exact (hnotqr h).elim
    | b =>
      constructor
      · intro hqf
        cases h : counterExampleDFA.eval u <;> rw [h] at hqf <;> cases hqf
      · rintro ⟨_, v, hv⟩
        have hlast := congrArg List.getLast? hv
        simp at hlast
    | c =>
      constructor
      · intro hqf
        cases h : counterExampleDFA.eval u <;> rw [h] at hqf <;> cases hqf
      · rintro ⟨hnotc, _⟩
        exact (hnotc (by simp)).elim

/-- Exact language characterization for Figure `fig:counter-example` (`main.tex:1014`):
`L(counterExampleDFA) = (a + b)* a`. -/
theorem counterExampleDFA_accepts_eq_regex :
    counterExampleDFA.accepts =
      ((RegularExpression.char CounterAlphabet.a + RegularExpression.char CounterAlphabet.b).star *
        RegularExpression.char CounterAlphabet.a).matches' := by
  ext w
  rw [DFA.mem_accepts]
  change counterExampleDFA.eval w = .qf ↔ _
  rw [counterExampleDFA_eval_eq_qf_iff]
  rw [RegularExpression.matches'_mul, RegularExpression.matches'_star,
    RegularExpression.matches'_add, RegularExpression.matches'_char,
    RegularExpression.matches'_char, Language.mem_mul]
  constructor
  · rintro ⟨hnotc, u, rfl⟩
    refine ⟨u, ?_, [CounterAlphabet.a], rfl, rfl⟩
    have hnotcu : CounterAlphabet.c ∉ u := fun hc ↦ hnotc (by simp [hc])
    rw [Language.mem_kstar]
    refine ⟨u.map (fun x ↦ [x]), ?_, ?_⟩
    · have hflat : ∀ l : List CounterAlphabet, l = (l.map (fun x ↦ [x])).flatten := by
        intro l
        induction l with
        | nil => rfl
        | cons x v ih => simp [← ih]
      exact hflat u
    · intro s hs
      obtain ⟨x, hxu, rfl⟩ := List.mem_map.mp hs
      rw [Language.mem_add]
      cases x with
      | a => exact Or.inl rfl
      | b => exact Or.inr rfl
      | c => exact (hnotcu hxu).elim
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hv' : v = [.a] := hv
    subst hv'
    refine ⟨?_, u, rfl⟩
    have hnotcu : CounterAlphabet.c ∉ u := by
      rw [Language.mem_kstar] at hu
      obtain ⟨L, rfl, hL⟩ := hu
      intro hc
      obtain ⟨s, hsL, hcs⟩ := List.mem_flatten.mp hc
      have hs := hL s hsL
      rw [Language.mem_add] at hs
      rcases hs with rfl | rfl <;> simp at hcs
    simp [hnotcu]

/-- The unique BSCC of `counterExampleDFA` is `{q_r}` (`main.tex:1023`). -/
theorem counterExampleDFA_isBSCC_iff (C : Set CounterState) :
    IsBSCC counterExampleDFA C ↔ C = {.qr} := by
  rw [isBSCC_iff]
  constructor
  · rintro ⟨⟨q, hqC⟩, hclosed, hsc⟩
    have hqrC : CounterState.qr ∈ C := by
      have hstep : counterExampleDFA.step q .c = .qr := by cases q <;> rfl
      rw [← hstep]
      exact hclosed q hqC .c
    ext s
    constructor
    · intro hsC
      obtain ⟨u, hu⟩ := (dfaReaches_iff _ _ _).mp (hsc .qr hqrC s hsC)
      rw [counterExampleDFA_evalFrom_qr] at hu
      exact hu.symm
    · intro hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact hqrC
  · rintro rfl
    refine ⟨⟨.qr, rfl⟩, ?_, ?_⟩
    · intro q hq _
      rw [Set.mem_singleton_iff] at hq
      subst hq
      rfl
    · intro q₁ hq₁ q₂ hq₂
      rw [Set.mem_singleton_iff] at hq₁ hq₂
      subst hq₁; subst hq₂
      exact DFAReaches.refl _ _

/-- `counterExampleDFA` is not equal-length-distinguishing (`main.tex:1020, 1023`). -/
theorem counterExampleDFA_not_equalLengthDistinguishing :
    ¬ EqualLengthDistinguishing counterExampleDFA := by
  rw [equalLengthDistinguishing_iff]
  rintro ⟨C, _, q₁, _, _, _, hC, _, ⟨hq₁C, hq₁F⟩, _, _, _, _⟩
  rw [counterExampleDFA_isBSCC_iff] at hC
  subst hC
  rw [Set.mem_singleton_iff] at hq₁C
  subst hq₁C
  cases hq₁F

/-- At `p = 2/3` over `CounterAlphabet` (`|Σ| = 3`), every single-letter transition has uniform
probability `1/3` (`main.tex:1025`). -/
theorem counterExample_noisyLetterProb_two_thirds (x y : CounterAlphabet) :
    noisyLetterProb (2 / 3 : ℝ) x y = 1 / 3 := by
  by_cases hxy : x = y
  · subst hxy; rw [noisyLetterProb_self]; norm_num
  · rw [noisyLetterProb_ne _ hxy, card_counterAlphabet]; norm_num

/-- At `p = 2/3`, every equal-length word perturbation on `CounterAlphabet` has probability
`(1/3) ^ |w|`. -/
theorem counterExample_noisyWordProb_two_thirds (w : List CounterAlphabet)
    (f : Fin w.length → CounterAlphabet) :
    noisyWordProb (2 / 3 : ℝ) w (List.ofFn f) = (1 / 3 : ℝ) ^ w.length := by
  rw [noisyWordProb_ofFn]
  simp_rw [counterExample_noisyLetterProb_two_thirds]
  simp

/-- Exact noisy-input membership probability for every nonempty word `w` under
`counterExampleDFA^{← 2/3}` (`main.tex:1026–1027`): `Pr(w ∈ L(A^{← 2/3})) = (1/2) * (2/3)^|w|`. -/
theorem counterExampleDFA_noisyInputProb_two_thirds {w : List CounterAlphabet} (hw : w ≠ []) :
    noisyInputProb counterExampleDFA.accepts (2 / 3 : ℝ) w =
      (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ w.length := by
  classical
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hw
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos.ne'
  rw [noisyInputProb_eq_sum]
  simp_rw [counterExample_noisyWordProb_two_thirds]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  let S : Finset (Fin w.length → CounterAlphabet) :=
    Finset.univ.filter fun f ↦ List.ofFn f ∈ counterExampleDFA.accepts
  have hcard : S.card = 2 ^ m := by
    let e : (Fin m → Bool) ≃ {f : Fin w.length → CounterAlphabet // f ∈ S} :=
      { toFun := fun g ↦
          ⟨fun i ↦
              if hi : i.1 < m then
                if g ⟨i.1, hi⟩ then .a else .b
              else .a,
            by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [DFA.mem_accepts]
              change counterExampleDFA.eval _ = .qf
              rw [counterExampleDFA_eval_eq_qf_iff]
              constructor
              · intro hc
                rw [List.mem_ofFn] at hc
                obtain ⟨i, hi⟩ := hc
                split_ifs at hi
              · refine ⟨List.ofFn (fun i : Fin m ↦ if g i then CounterAlphabet.a else .b), ?_⟩
                apply List.ext_getElem (by simp [hm])
                intro i hi1 hi2
                rw [List.getElem_ofFn]
                by_cases hlt : i < m
                · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
                  simp [hlt]
                · have hi1' : i < w.length := by simpa using hi1
                  have him : i = m := by omega
                  subst him
                  rw [List.getElem_append_right (by simp)]
                  simp⟩
        invFun := fun f i ↦ decide (f.1 ⟨i.1, by omega⟩ = .a)
        left_inv := fun g ↦ by
          ext i
          simp [i.2]
        right_inv := fun ⟨f, hf⟩ ↦ by
          apply Subtype.ext
          ext i
          rw [Finset.mem_filter] at hf
          have hacc : counterExampleDFA.eval (List.ofFn f) = .qf := hf.2
          rw [counterExampleDFA_eval_eq_qf_iff] at hacc
          obtain ⟨hnotc, u, hu⟩ := hacc
          by_cases hlt : i.1 < m
          · simp only [hlt, ↓reduceDIte]
            have hne_c : f i ≠ .c := by
              intro hc
              apply hnotc
              rw [List.mem_ofFn]
              exact ⟨i, hc⟩
            have hi_idx : (⟨i.1, by omega⟩ : Fin w.length) = i := Fin.ext rfl
            simp only [hi_idx]
            by_cases hfa : f i = .a
            · simp [hfa]
            · simp only [hfa, decide_false, Bool.false_eq_true, ↓reduceIte]
              cases hfi : f i with
              | a => exact (hfa hfi).elim
              | b => rfl
              | c => exact (hne_c hfi).elim
          · simp only [hlt, ↓reduceDIte]
            have him : i.1 = m := by omega
            have hulen : u.length = m := by
              have hlen := congrArg List.length hu
              simp only [List.length_ofFn, List.length_append, List.length_singleton] at hlen
              omega
            have hget := congrArg (fun l ↦ l[m]?) hu
            rw [List.getElem?_ofFn, List.getElem?_append_right (by omega), hulen] at hget
            have hltw : m < w.length := by omega
            simp only [hltw, ↓reduceDIte, Nat.sub_self, List.getElem?_cons_zero] at hget
            have hfm : f ⟨m, hltw⟩ = .a := Option.some.inj hget
            have hi_eq : i = ⟨m, hltw⟩ := Fin.ext him
            rw [hi_eq, hfm] }
    have hcard_sub : Fintype.card {f : Fin w.length → CounterAlphabet // f ∈ S} = 2 ^ m := by
      rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simpa [Fintype.card_coe] using hcard_sub
  change (S.card : ℝ) * (1 / 3 : ℝ) ^ w.length = (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ w.length
  rw [hcard, hm, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_succ]
  have hmul : (2 : ℝ) ^ m * (1 / 3 : ℝ) ^ m = (2 / 3 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  linarith [hmul]

/-- The paper's exponential tail estimate (`main.tex:1030–1031`):
`(1 - (2/3)^n) ^ (3^n) ≤ exp(-(2^n))` for every `n : ℕ`. -/
theorem counterExample_all_have_c_le_exp (n : ℕ) :
    (1 - (2 / 3 : ℝ) ^ n) ^ (3 ^ n) ≤ Real.exp (-(2 : ℝ) ^ n) := by
  have hbase_nn : 0 ≤ 1 - (2 / 3 : ℝ) ^ n := by
    have hle : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc
    (1 - (2 / 3 : ℝ) ^ n) ^ (3 ^ n)
      ≤ (Real.exp (-((2 / 3 : ℝ) ^ n))) ^ (3 ^ n) := by
        gcongr
        linarith [Real.add_one_le_exp (-((2 / 3 : ℝ) ^ n))]
    _ = Real.exp (((3 ^ n : ℕ) : ℝ) * (-((2 / 3 : ℝ) ^ n))) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp (-(2 : ℝ) ^ n) := by
        congr 1
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_neg, ← mul_pow]
        norm_num

/-- **Proposition 2, countable-family form** (`main.tex:1018–1045`):
`counterExampleDFA` is not equal-length-distinguishing, yet for every countable family `F` of
languages, almost surely `L(counterExampleDFA^{← 2/3}) ∉ F`. -/
theorem proposition_two_countable (F : Set (Language CounterAlphabet)) (hF : F.Countable) :
    ¬ EqualLengthDistinguishing counterExampleDFA ∧
      ∀ᵐ ω ∂(noisyInputDFA (by simp : 1 < Fintype.card CounterAlphabet) counterExampleDFA
        (p := 2 / 3) (by norm_num) (by norm_num)).measure, toLanguage ω ∉ F := by
  refine ⟨counterExampleDFA_not_equalLengthDistinguishing, ?_⟩
  let hα : 1 < Fintype.card CounterAlphabet := by simp
  let R := noisyInputDFA hα counterExampleDFA (p := 2 / 3) (by norm_num) (by norm_num)
  have hsingle : ∀ L : Language CounterAlphabet, R.measure {ω | toLanguage ω = L} = 0 := by
    intro L
    have hle : ∀ n : ℕ, 1 ≤ n →
        R.measure.real {ω | toLanguage ω = L} ≤ Real.exp (-((2 : ℝ) ^ n / 2)) := by
      intro n hn
      let W₀ : Finset (List CounterAlphabet) :=
        Finset.univ.image (List.ofFn : (Fin n → CounterAlphabet) → List CounterAlphabet)
      have hcardW₀ : W₀.card = 3 ^ n := by
        rw [Finset.card_image_of_injective _ (fun f g h ↦ by
          ext i
          have hget := congrArg (fun l ↦ l[i.1]?) h
          rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
          simp only [i.2, ↓reduceDIte] at hget
          exact Option.some.inj hget)]
        simp
      classical
      let WL : Finset (List CounterAlphabet) := W₀.filter (· ∈ L)
      have hsub : {ω : List CounterAlphabet → Bool | toLanguage ω = L} ⊆
          {ω | {u | u ∈ toLanguage ω} ∩ (W₀ : Set (List CounterAlphabet)) =
            (WL : Set (List CounterAlphabet))} := by
        intro ω hω
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, WL, Finset.mem_filter]
        rw [hω]
        exact and_comm
      let c : ℝ := 1 - (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ n
      have hc : ∀ u ∈ W₀, R.prob u ≤ c ∧ 1 - R.prob u ≤ c := by
        intro u hu
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu
        have hne : List.ofFn f ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp at this
          omega
        have hprob : R.prob (List.ofFn f) = (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ n := by
          rw [noisyInputDFA_prob, counterExampleDFA_noisyInputProb_two_thirds hne, List.length_ofFn]
        have hpow_le : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [hprob]
        exact ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
      have hcyl := R.measureReal_inter_finset_le_pow W₀ WL (Finset.filter_subset _ _) hc
      rw [hcardW₀] at hcyl
      have hc_nn : 0 ≤ c := by
        have hpow_le : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        dsimp only [c]
        linarith
      calc
        R.measure.real {ω | toLanguage ω = L}
          ≤ R.measure.real {ω | {u | u ∈ toLanguage ω} ∩ (W₀ : Set (List CounterAlphabet)) =
              (WL : Set (List CounterAlphabet))} := measureReal_mono hsub
        _ ≤ c ^ (3 ^ n) := hcyl
        _ ≤ (Real.exp (-((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ n))) ^ (3 ^ n) := by
            gcongr
            dsimp only [c]
            linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ n))]
        _ = Real.exp (((3 ^ n : ℕ) : ℝ) * (-((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ n))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-((2 : ℝ) ^ n / 2)) := by
            congr 1
            rw [Nat.cast_pow, Nat.cast_ofNat]
            have h32 : (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = (2 : ℝ) ^ n := by
              rw [← mul_pow]
              norm_num
            linarith [h32]
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-((2 : ℝ) ^ n / 2))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n / 2) atTop atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num) hpow
      have hneg : Tendsto (fun n : ℕ ↦ -((2 : ℝ) ^ n / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hdiv
      exact Real.tendsto_exp_atBot.comp hneg
    have hreal_le : R.measure.real {ω | toLanguage ω = L} ≤ 0 :=
      ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hle⟩)
    exact (measureReal_eq_zero_iff (μ := R.measure)).mp (le_antisymm hreal_le measureReal_nonneg)
  rw [ae_iff]
  have heq : {ω : List CounterAlphabet → Bool | ¬ toLanguage ω ∉ F} =
      ⋃ L ∈ F, {ω : List CounterAlphabet → Bool | toLanguage ω = L} := by
    ext ω; simp
  rw [heq]
  exact (measure_biUnion_null_iff hF).mpr fun L _ ↦ hsingle L

/-- **Proposition 2** (`main.tex:1018–1045`):
let `A` be the DFA of Figure `fig:counter-example` (`counterExampleDFA`). Then `A` is not
equal-length-distinguishing, and almost surely `L(A^{← 2/3})` is not a recursively enumerable
language. -/
theorem proposition_two :
    ¬ EqualLengthDistinguishing counterExampleDFA ∧
      ∀ᵐ ω ∂(noisyInputDFA (by simp : 1 < Fintype.card CounterAlphabet) counterExampleDFA
        (p := 2 / 3) (by norm_num) (by norm_num)).measure,
        ¬ REPred (· ∈ toLanguage ω) :=
  proposition_two_countable {L : Language CounterAlphabet | REPred (· ∈ L)}
    countable_rePred_languages

end CounterExamplePropositionTwo

section NonVacuityWitnesses

/-- Concrete 2-state equal-length-distinguishing DFA over `Bool` accepting words ending in `true`,
whose single BSCC is `Set.univ` containing both accepting and rejecting states. -/
def endsWithTrueDFA : DFA Bool Bool where
  step _ b := b
  start := false
  accept := {true}

/-- Non-vacuity witness for **Theorem 2** (`theorem_deux`): `endsWithTrueDFA` over `Bool`
(`|Bool| = 2 > 1`) is equal-length-distinguishing and satisfies the hypotheses of Theorem 2 at
`p = 1/4`. -/
theorem theorem_deux_witness :
    1 < Fintype.card Bool ∧
      EqualLengthDistinguishing endsWithTrueDFA ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 := by
  refine ⟨by decide, ?_, by norm_num, by norm_num⟩
  have hbscc : IsBSCC endsWithTrueDFA Set.univ := (isBSCC_iff _ _).mpr
    ⟨⟨false, trivial⟩, fun _ _ _ ↦ trivial,
      fun _ _ q₂ _ ↦ (dfaReaches_iff _ _ _).mpr ⟨[q₂], rfl⟩⟩
  exact (equalLengthDistinguishing_iff _).mpr
    ⟨Set.univ, Set.univ, true, false, [true], [false], hbscc, hbscc,
      ⟨trivial, rfl⟩, ⟨trivial, by simp [endsWithTrueDFA]⟩, rfl, rfl, rfl⟩

/-- Concrete 3-state DFA over `Bool` with a transient start state (`0`) entering a 2-cycle BSCC
`{1, 2}` accepting words of positive odd length. -/
def posOddLengthDFA : DFA Bool (Fin 3) where
  step q _ :=
    match q with
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨1, by omega⟩}

/-- Non-vacuity witness for **Proposition 1** (`proposition_one_of_support` / `proposition_one_ae`):
`posOddLengthDFA` has a nontrivial transient prefix and a 2-state BSCC `{1, 2}`, is not
equal-length-distinguishing, and every circuit lies in its BSCC. -/
theorem proposition_one_witness :
    1 < Fintype.card Bool ∧
      ¬ EqualLengthDistinguishing posOddLengthDFA ∧
      EveryCircuitInBSCC posOddLengthDFA := by
  have heval_pos : ∀ (w : List Bool), w ≠ [] →
      posOddLengthDFA.eval w = if Odd w.length then ⟨1, by omega⟩ else ⟨2, by omega⟩ := by
    intro w hw
    induction w using List.reverseRecOn with
    | nil => exact (hw rfl).elim
    | append_singleton u a ih =>
      rw [DFA.eval_append_singleton]
      by_cases hu : u = []
      · subst hu
        simp [posOddLengthDFA]
      · rw [ih hu]
        simp only [List.length_append, List.length_singleton, Nat.odd_add_one]
        by_cases hodd : Odd u.length <;> simp [hodd, posOddLengthDFA]
  have hbscc_set : IsBSCC posOddLengthDFA ({⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin 3)) := by
    rw [isBSCC_iff]
    refine ⟨⟨⟨1, by omega⟩, Or.inl rfl⟩, ?_, ?_⟩
    · intro q hq _
      rcases hq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro q₁ hq₁ q₂ hq₂
      rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
      · exact DFAReaches.refl _ _
      · exact (dfaReaches_iff _ _ _).mpr ⟨[false], rfl⟩
      · exact (dfaReaches_iff _ _ _).mpr ⟨[false], rfl⟩
      · exact DFAReaches.refl _ _
  have hnot_zero : ∀ C : Set (Fin 3), IsBSCC posOddLengthDFA C → ⟨0, by omega⟩ ∉ C := by
    intro C hC h0
    have h1 : ⟨1, by omega⟩ ∈ C := hC.step_mem h0 false
    obtain ⟨u, hu⟩ := (dfaReaches_iff _ _ _).mp (hC.reaches h1 h0)
    have hmem := hbscc_set.evalFrom_mem (Or.inl rfl) u
    rw [hu] at hmem
    rcases hmem with h | h <;> simp at h
  refine ⟨by decide, ?_, ?_⟩
  · rw [equalLengthDistinguishing_iff]
    rintro ⟨C, C', q₁, q₁', w, w', hC, hC', ⟨hq₁C, hq₁F⟩, ⟨hq₁'C', hq₁'F⟩, hw, hw', hlen⟩
    have hw_ne : w ≠ [] := by
      intro hnil
      subst hnil
      have hq0 : q₁ = ⟨0, by omega⟩ := hw.symm
      rw [hq0] at hq₁C
      exact hnot_zero C hC hq₁C
    have hw'_ne : w' ≠ [] := by
      intro hnil
      subst hnil
      have : w.length = 0 := by simpa using hlen
      exact hw_ne (List.eq_nil_of_length_eq_zero this)
    have h1 := heval_pos w hw_ne
    have h2 := heval_pos w' hw'_ne
    rw [hw] at h1
    rw [hw', ← hlen] at h2
    have hqeq : q₁ = q₁' := h1.trans h2.symm
    exact hq₁'F (hqeq ▸ hq₁F)
  · rw [everyCircuitInBSCC_iff]
    intro q ⟨u, hu_ne, hu⟩
    fin_cases q
    · cases u with
      | nil => exact (hu_ne rfl).elim
      | cons a v =>
        rw [DFA.evalFrom_cons] at hu
        have hmem := hbscc_set.evalFrom_mem (Or.inl rfl) v
        change posOddLengthDFA.evalFrom ⟨1, by omega⟩ v = ⟨0, by omega⟩ at hu
        rw [hu] at hmem
        rcases hmem with h | h <;> simp at h
    · exact ⟨{⟨1, by omega⟩, ⟨2, by omega⟩}, hbscc_set, Or.inl rfl⟩
    · exact ⟨{⟨1, by omega⟩, ⟨2, by omega⟩}, hbscc_set, Or.inr rfl⟩

end NonVacuityWitnesses

end Papers.arxiv_2209_10315
