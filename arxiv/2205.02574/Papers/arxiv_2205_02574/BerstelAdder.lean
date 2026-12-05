module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová, "A Fibonacci
   analogue of the two's complement numeration system", arXiv:2205.02574 (v5),
   https://arxiv.org/abs/2205.02574, DOI: https://doi.org/10.1051/ita/2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02574.CanonicalTranslation
public import PaperLib.Computability.Automata.MealyTransducer
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# The Quotient Transducer $\mathcal{Z}$ and the 10-State Berstel Adder $\mathcal{B}$

This module formalizes deterministic Mealy machines with terminal extra output (wrapping
`Computability.SequentialTransducer` and `Computability.MealyTransducer` from
`PaperLib.Computability.Automata.MealyTransducer`), the folded quotient Mealy machine
$\mathcal{Z}$ on $\Delta^* / {\equiv}$, the 10-state Berstel adder $\mathcal{B}$, the state-space
bijection and Mealy-machine isomorphism $\mathcal{Z} \simeq \mathcal{B}$ (including the 10
radix-minimal representatives and all 30 edges of Figure 3), the sharp bound
$0 \le \Delta(u) \le 7$, and the correctness of $\mathcal{B}$ for unsigned Fibonacci addition
(Theorem 3.1, Examples 3.2–3.3, and all 39 rows of Table 3) from Sections 3 and 6 of Labbé and
Lepšová's paper (`arXiv:2205.02574v5`).

## Main declarations

* `Papers.arxiv_2205_02574.MealyMachine`: deterministic Mealy machine wrapping
  `Computability.SequentialTransducer S A B` together with terminal extra output `phi : S → List B`,
  exposing `init`, `delta`, `eta`, `outputFrom`, `lastStateFrom`, `extraOutputFrom`,
  `fullOutputFrom`, `output`, `lastState`, `extraOutput`, and `fullOutput`.
* `Papers.arxiv_2205_02574.quotientBerstelDelta`,
  `Papers.arxiv_2205_02574.quotientBerstelEtaDigit`,
  `Papers.arxiv_2205_02574.quotientBerstelPhi`,
  `Papers.arxiv_2205_02574.quotientBerstelMealyTransducer`,
  `Papers.arxiv_2205_02574.quotientBerstelAdder`,
  `Papers.arxiv_2205_02574.valF_quotientBerstelAdder`: the folded quotient Mealy machine
  $\mathcal{Z}$ on `Quotient berstelWordSetoid` and its unsigned Fibonacci valuation invariance.
* `Papers.arxiv_2205_02574.BerstelState`, `Papers.arxiv_2205_02574.BerstelState.deltaVal`,
  `Papers.arxiv_2205_02574.berstelMealyTransducer`,
  `Papers.arxiv_2205_02574.berstelAdder`,
  `Papers.arxiv_2205_02574.berstelMealyTransducer_toSequentialTransducer`,
  `Papers.arxiv_2205_02574.berstelAdder_lastState_deltaVal_eq_deltaMap`,
  `Papers.arxiv_2205_02574.deltaMap_bounds`,
  `Papers.arxiv_2205_02574.BerstelState.minRep`,
  `Papers.arxiv_2205_02574.BerstelState.minRep_minimal`,
  `Papers.arxiv_2205_02574.figTreeEdgeList`,
  `Papers.arxiv_2205_02574.fig_tree_edges`,
  `Papers.arxiv_2205_02574.quotientBerstelEquiv`,
  `Papers.arxiv_2205_02574.card_quotientBerstelWordSetoid`: the 10-state Berstel adder
  $\mathcal{B}$, Figure 3's radix-minimal representatives and 30 exploration-graph edges, the
  sharp defect-map bound $0 \le \Delta(u) \le 7$, and the isomorphism $\mathcal{Z} \simeq
  \mathcal{B}$.
* `Papers.arxiv_2205_02574.thm_Berstel`,
  `Papers.arxiv_2205_02574.example_berstel_addition`,
  `Papers.arxiv_2205_02574.example_berstel_addition_trace`,
  `Papers.arxiv_2205_02574.example_berstel_addition_2`,
  `Papers.arxiv_2205_02574.example_berstel_addition_2_trace`,
  `Papers.arxiv_2205_02574.table3BerstelRows`,
  `Papers.arxiv_2205_02574.table3_berstelAdder_all`,
  `Papers.arxiv_2205_02574.table_berstelAdder_le_three`: Theorem 3.1, Examples 3.2 & 3.3, and
  explicit 39-row Table 3 verification for $\mathcal{B}$.

## Source correspondence

* `main.tex` (`arXiv:2205.02574v5`):
  * Section 3 (`\label{sec:addtion-Zeck-N}`, `main.tex:1075–1113`) & Section 4 Equations (4)–(5)
    — `MealyMachine`,
    `MealyMachine.outputFrom_append`, `MealyMachine.lastStateFrom_append`
  * Section 3, Figure 1 (`\label{fig:berstel_transducer}`, `SAGEOUTPUTS/Berstel_adder.pdf`),
    Theorem 3.1, Table 3,
    Example 3.2 & Example 3.3 — `BerstelState`, `berstelDelta`, `berstelEtaDigit`,
    `berstelMealyTransducer`, `berstelAdder`, `thm_Berstel`, `table3BerstelRows`,
    `table3_berstelAdder_all`, `table_berstelAdder_le_three`, `table3_berstelAdder_spot_checks`,
    `example_berstel_addition`, `example_berstel_addition_trace`, `example_berstel_addition_2`,
    `example_berstel_addition_2_trace`
  * Section 6, Definition 6.6,
    Lemma 6.8, Equation (9), Lemma 6.9,
    Figure 3, and proof of Theorem 3.1 (`\label{thm:Berstel}`,
    `main.tex:2826–3009`) — `quotientBerstelAdder`, `valF_quotientBerstelAdder`,
    `BerstelState.deltaVal`, `berstelAdder_canonical_invariant`, `deltaMap_bounds`,
    `berstelWordEquiv_iff_lastState_eq`, `BerstelState.minRep`, `BerstelState.minRep_minimal`,
    `figTreeEdgeList`, `fig_tree_edges`, `quotientBerstelEquiv`, `card_quotientBerstelWordSetoid`
-/

public section

namespace Papers.arxiv_2205_02574

open PaperLib

/-! ### 1. Deterministic Mealy machines with terminal extra output -/

/-- A deterministic Mealy machine $M = (S, S_0, A, B, \delta, \eta, \phi)$ with state type `S`,
input alphabet `A`, output alphabet `B`, underlying sequential transducer `transducer`, and terminal
extra output word function `phi`. -/
@[ext]
structure MealyMachine (S A B : Type*) where
  /-- The underlying deterministic sequential transducer $(S, S_0, A, B, \delta, \eta)$. -/
  transducer : Computability.SequentialTransducer S A B
  /-- The terminal extra output word function $\phi : S \to B^*$. -/
  phi : S → List B

namespace MealyMachine

variable {S A B : Type*} (M : MealyMachine S A B)

/-- Initial state $S_0 \in S$ of the Mealy machine `M`. -/
@[expose] def init : S := M.transducer.start

/-- State transition function $\delta : S \times A \to S$ of the Mealy machine `M`. -/
@[expose] def delta (s : S) (a : A) : S := M.transducer.step s a

/-- Transition output word function $\eta : S \times A \to B^*$ of the Mealy machine `M`. -/
@[expose] def eta (s : S) (a : A) : List B := M.transducer.output s a

/-- Sequential output word $M^s(u) \in B^*$ produced when reading input word $u \in A^*$ starting
from state $s \in S$. -/
@[expose] def outputFrom (s : S) (u : List A) : List B := M.transducer.transduceFrom s u

/-- Last state $M^s_{\mathrm{last}}(u) \in S$ reached after reading input word $u \in A^*$ starting
from state $s \in S$. -/
@[expose] def lastStateFrom (s : S) (u : List A) : S := M.transducer.evalStateFrom s u

/-- Terminal extra output word $M^s_{\downarrow}(u) = \phi(M^s_{\mathrm{last}}(u)) \in B^*$ when
starting from state $s \in S$. -/
@[expose] def extraOutputFrom (s : S) (u : List A) : List B :=
  M.phi (M.lastStateFrom s u)

/-- Full concatenated output word $M^s(u) \cdot M^s_{\downarrow}(u) \in B^*$ starting from $s$. -/
@[expose] def fullOutputFrom (s : S) (u : List A) : List B :=
  M.outputFrom s u ++ M.extraOutputFrom s u

/-- Sequential output word $M(u) = M^{S_0}(u) \in B^*$ from the initial state $S_0$. -/
@[expose] def output (u : List A) : List B := M.transducer.transduce u

/-- Last state $M_{\mathrm{last}}(u) = M^{S_0}_{\mathrm{last}}(u) \in S$ from $S_0$. -/
@[expose] def lastState (u : List A) : S := M.transducer.evalState u

/-- Terminal extra output word $M_{\downarrow}(u) = \phi(M_{\mathrm{last}}(u)) \in B^*$ from
$S_0$. -/
@[expose] def extraOutput (u : List A) : List B := M.extraOutputFrom M.init u

/-- Full concatenated output word $M(u) \cdot M_{\downarrow}(u) \in B^*$ from $S_0$. -/
@[expose] def fullOutput (u : List A) : List B := M.output u ++ M.extraOutput u

/-- Sequential output on the empty word is empty. -/
@[simp, grind =] theorem outputFrom_nil (s : S) : M.outputFrom s [] = [] := rfl

/-- Sequential output on `a :: u`. -/
@[simp, grind =] theorem outputFrom_cons (s : S) (a : A) (u : List A) :
    M.outputFrom s (a :: u) = M.eta s a ++ M.outputFrom (M.delta s a) u := rfl

/-- Last state on the empty word is the starting state `s`. -/
@[simp, grind =] theorem lastStateFrom_nil (s : S) : M.lastStateFrom s [] = s := rfl

/-- Last state on `a :: u`. -/
@[simp, grind =] theorem lastStateFrom_cons (s : S) (a : A) (u : List A) :
    M.lastStateFrom s (a :: u) = M.lastStateFrom (M.delta s a) u := rfl

/-- Concatenation splitting formula $M^s(u v) = M^s(u) \cdot M^t(v)$ where
$t = M^s_{\mathrm{last}}(u)$. -/
@[simp] theorem outputFrom_append (s : S) (u v : List A) :
    M.outputFrom s (u ++ v) = M.outputFrom s u ++ M.outputFrom (M.lastStateFrom s u) v :=
  M.transducer.transduceFrom_append s u v

/-- Concatenation splitting formula $M^s_{\mathrm{last}}(u v) = M^t_{\mathrm{last}}(v)$ where
$t = M^s_{\mathrm{last}}(u)$. -/
@[simp] theorem lastStateFrom_append (s : S) (u v : List A) :
    M.lastStateFrom s (u ++ v) = M.lastStateFrom (M.lastStateFrom s u) v :=
  M.transducer.evalStateFrom_append s u v

/-- Concatenation splitting formula $M^s_{\downarrow}(u v) = M^t_{\downarrow}(v)$ where
$t = M^s_{\mathrm{last}}(u)$. -/
@[simp] theorem extraOutputFrom_append (s : S) (u v : List A) :
    M.extraOutputFrom s (u ++ v) = M.extraOutputFrom (M.lastStateFrom s u) v := by
  simp [extraOutputFrom]

/-- Concatenation splitting formula $M^s(u v) \cdot M^s_{\downarrow}(u v) =
M^s(u) \cdot (M^t(v) \cdot M^t_{\downarrow}(v))$ where $t = M^s_{\mathrm{last}}(u)$. -/
theorem fullOutputFrom_append (s : S) (u v : List A) :
    M.fullOutputFrom s (u ++ v) =
      M.outputFrom s u ++ M.fullOutputFrom (M.lastStateFrom s u) v := by
  simp [fullOutputFrom, List.append_assoc]

/-- Concatenation splitting formula $M(u v) = M(u) \cdot M^{M_{\mathrm{last}}(u)}(v)$. -/
theorem output_append (u v : List A) :
    M.output (u ++ v) = M.output u ++ M.outputFrom (M.lastState u) v :=
  M.outputFrom_append M.init u v

/-- Concatenation splitting formula
$M_{\mathrm{last}}(u v) = M^{M_{\mathrm{last}}(u)}_{\mathrm{last}}(v)$. -/
theorem lastState_append (u v : List A) :
    M.lastState (u ++ v) = M.lastStateFrom (M.lastState u) v :=
  M.lastStateFrom_append M.init u v

/-- Concatenation splitting formula
$M_{\downarrow}(u v) = M^{M_{\mathrm{last}}(u)}_{\downarrow}(v)$. -/
theorem extraOutput_append (u v : List A) :
    M.extraOutput (u ++ v) = M.extraOutputFrom (M.lastState u) v :=
  M.extraOutputFrom_append M.init u v

end MealyMachine

/-! ### 2. The folded quotient Mealy machine $\mathcal{Z}$ on $\Delta^* / {\equiv}$ -/

/-- Transition function $\delta_{\mathcal{Z}}([u]_{\equiv}, a) = [u a]_{\equiv}$ of the folded
quotient Mealy machine $\mathcal{Z}$, well-defined by `lem_children_inherit_equivalence`. -/
def quotientBerstelDelta (q : Quotient berstelWordSetoid) (a : Fin 3) :
    Quotient berstelWordSetoid :=
  Quotient.lift (fun u ↦ Quotient.mk berstelWordSetoid (u ++ [a]))
    (fun u v huv ↦ quotient_berstelWordSetoid_eq_iff.mpr
      (lem_children_inherit_equivalence
        (quotient_berstelWordSetoid_eq_iff.mp (@Quotient.sound _ berstelWordSetoid u v huv)) a)) q

/-- Evaluation of `quotientBerstelDelta` on a representative word `u`. -/
@[simp] theorem quotientBerstelDelta_mk (u : List (Fin 3)) (a : Fin 3) :
    quotientBerstelDelta (Quotient.mk berstelWordSetoid u) a =
      Quotient.mk berstelWordSetoid (u ++ [a]) := by rfl

/-- Single-digit output function $\eta_{\mathcal{Z}}([u]_{\equiv}, a) = \lambda_{ua}$ of
$\mathcal{Z}$, well-defined directly by `berstelWordEquiv`. -/
def quotientBerstelEtaDigit (q : Quotient berstelWordSetoid) (a : Fin 3) : Fin 2 :=
  Quotient.lift (fun u ↦ canonicalLambda u a)
    (fun u v huv ↦ (((berstelWordEquiv_iff u v).mp
      (quotient_berstelWordSetoid_eq_iff.mp
        (@Quotient.sound _ berstelWordSetoid u v huv))).2 a).1) q

/-- Evaluation of `quotientBerstelEtaDigit` on a representative word `u`. -/
@[simp] theorem quotientBerstelEtaDigit_mk (u : List (Fin 3)) (a : Fin 3) :
    quotientBerstelEtaDigit (Quotient.mk berstelWordSetoid u) a = canonicalLambda u a := by rfl

/-- Terminal extra output function $\phi_{\mathcal{Z}}([u]_{\equiv}) = s_u$ of $\mathcal{Z}$,
well-defined directly by `berstelWordEquiv`. -/
def quotientBerstelPhi (q : Quotient berstelWordSetoid) : List (Fin 2) :=
  Quotient.lift canonicalS
    (fun u v huv ↦ ((berstelWordEquiv_iff u v).mp
      (quotient_berstelWordSetoid_eq_iff.mp
        (@Quotient.sound _ berstelWordSetoid u v huv))).1) q

/-- Evaluation of `quotientBerstelPhi` on a representative word `u`. -/
@[simp] theorem quotientBerstelPhi_mk (u : List (Fin 3)) :
    quotientBerstelPhi (Quotient.mk berstelWordSetoid u) = canonicalS u := by rfl

/-- Underlying single-digit deterministic Mealy transducer of the folded quotient machine
$\mathcal{Z}$ on $\Delta^* / {\equiv}$. -/
def quotientBerstelMealyTransducer :
    Computability.MealyTransducer (Quotient berstelWordSetoid) (Fin 3) (Fin 2) where
  step := quotientBerstelDelta
  start := Quotient.mk berstelWordSetoid []
  output := quotientBerstelEtaDigit

/-- The folded quotient Mealy machine $\mathcal{Z}$ with state space $\Delta^* / {\equiv}$ and
initial state $[\varepsilon]_{\equiv}$. -/
def quotientBerstelAdder : MealyMachine (Quotient berstelWordSetoid) (Fin 3) (Fin 2) where
  transducer := quotientBerstelMealyTransducer.toSequentialTransducer
  phi := quotientBerstelPhi

/-- Reading $u \in \Delta^*$ in $\mathcal{Z}$ reaches the equivalence class $[u]_{\equiv}$. -/
theorem quotientBerstelAdder_lastState (u : List (Fin 3)) :
    quotientBerstelAdder.lastState u = Quotient.mk berstelWordSetoid u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih => rw [quotientBerstelAdder.lastState_append, ih]; rfl

/-- The sequential output $\mathcal{Z}(u)$ equals the canonical word $w_u$. -/
theorem quotientBerstelAdder_output_eq_canonicalW (u : List (Fin 3)) :
    quotientBerstelAdder.output u = canonicalW u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    rw [quotientBerstelAdder.output_append, ih, quotientBerstelAdder_lastState, canonicalW_snoc]
    rfl

/-- The terminal extra output $\mathcal{Z}_{\downarrow}(u)$ equals the canonical state word
$s_u$. -/
theorem quotientBerstelAdder_extraOutput_eq_canonicalS (u : List (Fin 3)) :
    quotientBerstelAdder.extraOutput u = canonicalS u := by
  change quotientBerstelPhi (quotientBerstelAdder.lastState u) = canonicalS u
  rw [quotientBerstelAdder_lastState, quotientBerstelPhi_mk]

/-- Correctness of the folded quotient Mealy machine $\mathcal{Z}$: for every ternary word
$u \in \Delta^*$, $\mathrm{val}_{\mathcal{F}}(u) =
\mathrm{val}_{\mathcal{F}}(\mathcal{Z}(u) \cdot \mathcal{Z}_{\downarrow}(u))$. -/
theorem valF_quotientBerstelAdder (u : List (Fin 3)) :
    valF u = valF (quotientBerstelAdder.output u ++ quotientBerstelAdder.extraOutput u) := by
  rw [quotientBerstelAdder_output_eq_canonicalW, quotientBerstelAdder_extraOutput_eq_canonicalS]
  exact valF_canonicalW_append_canonicalS u

/-! ### 3. The 10-state Berstel adder $\mathcal{B}$, representatives, and
$\mathcal{Z} \simeq \mathcal{B}$ -/

/-- The 10 states $Q \subset \mathcal{S} \times \{0, \dots, 7\}$ of the Berstel adder
$\mathcal{B}$: `000.0`, `001.1`, `010.3`, `100.5`, `101.6`, `000.1`, `001.2`, `010.4`, `100.6`,
and `101.7`. -/
inductive BerstelState : Type
  | s000_0 | s001_1 | s010_3 | s100_5 | s101_6
  | s000_1 | s001_2 | s010_4 | s100_6 | s101_7
  deriving DecidableEq, Repr

/-- Finite state-set enumeration for `BerstelState`. -/
instance instFintypeBerstelState : Fintype BerstelState where
  elems :=
    {.s000_0, .s001_1, .s010_3, .s100_5, .s101_6, .s000_1, .s001_2, .s010_4, .s100_6, .s101_7}
  complete q := by cases q <;> decide

/-- The Berstel adder $\mathcal{B}$ has exactly $10$ states. -/
theorem card_berstelState : Fintype.card BerstelState = 10 := by decide

/-- The three-letter terminal state word $\phi_{\mathcal{B}}(q) \in \mathcal{S}$ of $q \in Q$. -/
@[expose] def BerstelState.word : BerstelState → List (Fin 2)
  | .s000_0 | .s000_1 => [0, 0, 0]
  | .s001_1 | .s001_2 => [0, 0, 1]
  | .s010_3 | .s010_4 => [0, 1, 0]
  | .s100_5 | .s100_6 => [1, 0, 0]
  | .s101_6 | .s101_7 => [1, 0, 1]

/-- The integer defect parameter $\Delta(q) \in \{0, \dots, 7\}$ of $q \in Q$. -/
@[expose] def BerstelState.deltaVal : BerstelState → ℤ
  | .s000_0 => 0 | .s001_1 => 1 | .s010_3 => 3 | .s100_5 => 5 | .s101_6 => 6
  | .s000_1 => 1 | .s001_2 => 2 | .s010_4 => 4 | .s100_6 => 6 | .s101_7 => 7

/-- Every Berstel state word $\phi_{\mathcal{B}}(q)$ belongs to $\mathcal{S}$. -/
theorem BerstelState.word_mem_berstelStateWords (q : BerstelState) :
    q.word ∈ berstelStateWords := by
  cases q <;> decide

/-- Every Berstel state word $\phi_{\mathcal{B}}(q)$ has length $3$. -/
@[simp] theorem BerstelState.length_word (q : BerstelState) : q.word.length = 3 := by
  cases q <;> rfl

/-- Every Berstel state defect value $\Delta(q)$ satisfies $0 \le \Delta(q) \le 7$. -/
theorem BerstelState.deltaVal_bounds (q : BerstelState) :
    0 ≤ q.deltaVal ∧ q.deltaVal ≤ 7 := by
  cases q <;> decide

/-- A Berstel state $q \in Q$ is uniquely determined by its pair `(q.word, q.deltaVal)`. -/
theorem BerstelState.ext_word_deltaVal {p q : BerstelState} (hw : p.word = q.word)
    (hΔ : p.deltaVal = q.deltaVal) : p = q := by
  cases p <;> cases q <;> first | rfl | (revert hw hΔ; decide)

/-- Transition function $\delta_{\mathcal{B}} : Q \times \Delta \to Q$ of $\mathcal{B}$. -/
@[expose] def berstelDelta : BerstelState → Fin 3 → BerstelState
  | .s000_0, 0 => .s000_0 | .s000_0, 1 => .s001_2 | .s000_0, _ => .s010_4
  | .s001_2, 0 => .s010_3 | .s001_2, 1 => .s100_5 | .s001_2, _ => .s101_7
  | .s010_4, 0 => .s101_6 | .s010_4, 1 => .s000_0 | .s010_4, _ => .s001_2
  | .s010_3, 0 => .s100_5 | .s010_3, 1 => .s101_7 | .s010_3, _ => .s000_1
  | .s100_5, 0 => .s000_0 | .s100_5, 1 => .s001_2 | .s100_5, _ => .s010_4
  | .s101_7, 0 => .s010_3 | .s101_7, 1 => .s100_5 | .s101_7, _ => .s101_7
  | .s101_6, 0 => .s001_2 | .s101_6, 1 => .s010_4 | .s101_6, _ => .s100_6
  | .s000_1, 0 => .s001_1 | .s000_1, 1 => .s010_3 | .s000_1, _ => .s100_5
  | .s100_6, 0 => .s001_1 | .s100_6, 1 => .s010_3 | .s100_6, _ => .s100_5
  | .s001_1, 0 => .s001_2 | .s001_1, 1 => .s010_4 | .s001_1, _ => .s100_6

/-- Single-digit transition output function $\eta_{\mathcal{B}} : Q \times \Delta \to \Sigma$ of
$\mathcal{B}$. -/
@[expose] def berstelEtaDigit : BerstelState → Fin 3 → Fin 2
  | .s000_0, _ | .s001_2, _ | .s000_1, _ | .s001_1, _ => 0
  | .s010_4, 0 => 0
  | .s010_4, _ => 1
  | .s010_3, 0 | .s010_3, 1 => 0
  | .s010_3, _ => 1
  | .s100_5, _ | .s101_7, _ | .s101_6, _ | .s100_6, _ => 1

/-- The underlying single-digit deterministic Mealy transducer of the 10-state Berstel adder
$\mathcal{B}$. -/
@[expose] def berstelMealyTransducer :
    Computability.MealyTransducer BerstelState (Fin 3) (Fin 2) where
  step := berstelDelta
  start := .s000_0
  output := berstelEtaDigit

/-- The 10-state Berstel adder $\mathcal{B} = (Q, \mathtt{000}.0, \Delta, \Sigma,
\delta_{\mathcal{B}}, \eta_{\mathcal{B}}, \phi_{\mathcal{B}})$. -/
@[expose] def berstelAdder : MealyMachine BerstelState (Fin 3) (Fin 2) where
  transducer := berstelMealyTransducer.toSequentialTransducer
  phi := BerstelState.word

/-- The sequential transducer underlying `berstelAdder` is `berstelMealyTransducer` embedded
via `Computability.MealyTransducer.toSequentialTransducer`. -/
theorem berstelMealyTransducer_toSequentialTransducer :
    berstelMealyTransducer.toSequentialTransducer = berstelAdder.transducer := rfl

/-- The sequential output `berstelAdder.output u` equals `berstelMealyTransducer.transduce u`. -/
theorem berstelAdder_output_eq_transduce (u : List (Fin 3)) :
    berstelAdder.output u = berstelMealyTransducer.transduce u :=
  berstelMealyTransducer.toSequentialTransducer_transduce u

/-- The final state `berstelAdder.lastState u` equals `berstelMealyTransducer.evalState u`. -/
theorem berstelAdder_lastState_eq_evalState (u : List (Fin 3)) :
    berstelAdder.lastState u = berstelMealyTransducer.evalState u :=
  berstelMealyTransducer.toSequentialTransducer_evalStateFrom .s000_0 u

/-- For every $q \in Q$ and $u \in \Delta^*$, $|\mathcal{B}^q(u)| = |u|$. -/
@[simp] theorem length_berstelAdder_outputFrom (q : BerstelState) (u : List (Fin 3)) :
    (berstelAdder.outputFrom q u).length = u.length := by
  change (berstelMealyTransducer.toSequentialTransducer.transduceFrom q u).length = u.length
  rw [berstelMealyTransducer.toSequentialTransducer_transduceFrom,
    berstelMealyTransducer.length_transduceFrom]

/-- For every $u \in \Delta^*$, $|\mathcal{B}(u)| = |u|$. -/
@[simp] theorem length_berstelAdder_output (u : List (Fin 3)) :
    (berstelAdder.output u).length = u.length :=
  length_berstelAdder_outputFrom .s000_0 u

/-- For every $q \in Q$ and $u \in \Delta^*$, $|\mathcal{B}^q_{\downarrow}(u)| = 3$. -/
@[simp] theorem length_berstelAdder_extraOutputFrom (q : BerstelState) (u : List (Fin 3)) :
    (berstelAdder.extraOutputFrom q u).length = 3 :=
  BerstelState.length_word (berstelAdder.lastStateFrom q u)

/-- For every $u \in \Delta^*$, $|\mathcal{B}_{\downarrow}(u)| = 3$. -/
@[simp] theorem length_berstelAdder_extraOutput (u : List (Fin 3)) :
    (berstelAdder.extraOutput u).length = 3 :=
  length_berstelAdder_extraOutputFrom .s000_0 u

private theorem valF_berstelEtaDigit_cons_word (q : BerstelState) (a : Fin 3) :
    (valF (berstelEtaDigit q a :: (berstelDelta q a).word) : ℤ) = q.deltaVal + (a.val : ℤ) := by
  fin_cases q <;> fin_cases a <;> decide

private theorem berstelDelta_deltaVal_eq (q : BerstelState) (a : Fin 3) :
    (berstelDelta q a).deltaVal =
      (valF (berstelDelta q a).word : ℤ) + (valF q.word : ℤ) + (a.val : ℤ) -
        (valF [berstelEtaDigit q a, 0, 0] : ℤ) := by
  fin_cases q <;> fin_cases a <;> decide

/-- Joint inductive invariant showing that $\mathcal{B}$ computes $(w_u, s_u, \Delta(u))$ for every
ternary word $u \in \Delta^*$. -/
theorem berstelAdder_canonical_invariant (u : List (Fin 3)) :
    berstelAdder.output u = canonicalW u ∧
      (berstelAdder.lastState u).word = canonicalS u ∧
      (berstelAdder.lastState u).deltaVal = deltaMap u := by
  induction u using List.reverseRecOn with
  | nil => decide
  | append_singleton u a ih =>
    obtain ⟨hout, hword, hdelta⟩ := ih
    set q := berstelAdder.lastState u
    have hlast_snoc : berstelAdder.lastState (u ++ [a]) = berstelDelta q a :=
      berstelAdder.lastState_append u [a]
    have hout_snoc :
        berstelAdder.output (u ++ [a]) = berstelAdder.output u ++ [berstelEtaDigit q a] :=
      berstelAdder.output_append u [a]
    have hval_q := valF_berstelEtaDigit_cons_word q a
    have hval_can := valF_canonicalLambda_cons_canonicalS u a
    rw [hdelta] at hval_q
    have heq_val : valF (berstelEtaDigit q a :: (berstelDelta q a).word) =
        valF (canonicalLambda u a :: canonicalS (u ++ [a])) := by omega
    have hpair :
        (berstelEtaDigit q a, (berstelDelta q a).word) =
          (canonicalLambda u a, canonicalS (u ++ [a])) :=
      (decodeDigitAndState_valF (berstelEtaDigit q a)
        (BerstelState.word_mem_berstelStateWords (berstelDelta q a))).symm.trans
        (heq_val ▸ decodeDigitAndState_valF (canonicalLambda u a)
          (canonicalS_mem_berstelStateWords (u ++ [a])))
    injection hpair with heta hnext_word
    refine ⟨?_, ?_, ?_⟩
    · rw [hout_snoc, hout, heta, canonicalW_snoc]
    · rw [hlast_snoc, hnext_word]
    · rw [hlast_snoc, berstelDelta_deltaVal_eq, hword, hnext_word, heta,
        ← eq_identity_for_Delta_ua]

/-- Sequential output identity $\mathcal{B}(u) = w_u$. -/
theorem berstelAdder_output_eq_canonicalW (u : List (Fin 3)) :
    berstelAdder.output u = canonicalW u :=
  (berstelAdder_canonical_invariant u).1

/-- Terminal extra output identity $\mathcal{B}_{\downarrow}(u) = s_u$. -/
theorem berstelAdder_extraOutput_eq_canonicalS (u : List (Fin 3)) :
    berstelAdder.extraOutput u = canonicalS u :=
  (berstelAdder_canonical_invariant u).2.1

/-- State defect-map identity $\Delta(\mathcal{B}_{\mathrm{last}}(u)) = \Delta(u)$. -/
theorem berstelAdder_lastState_deltaVal_eq_deltaMap (u : List (Fin 3)) :
    (berstelAdder.lastState u).deltaVal = deltaMap u :=
  (berstelAdder_canonical_invariant u).2.2

/-- Sharp bounds on the defect map $\Delta$: for every ternary word $u \in \Delta^*$,
$0 \le \Delta(u) \le 7$. -/
theorem deltaMap_bounds (u : List (Fin 3)) : 0 ≤ deltaMap u ∧ deltaMap u ≤ 7 := by
  rw [← berstelAdder_lastState_deltaVal_eq_deltaMap u]
  exact (berstelAdder.lastState u).deltaVal_bounds

/-- The radix-minimal ternary word reaching each state $q \in Q$ of the Berstel adder
$\mathcal{B}$. -/
@[expose] def BerstelState.minRep : BerstelState → List (Fin 3)
  | .s000_0 => []
  | .s001_2 => [1]
  | .s010_4 => [2]
  | .s010_3 => [1, 0]
  | .s100_5 => [1, 1]
  | .s101_7 => [1, 2]
  | .s101_6 => [2, 0]
  | .s000_1 => [1, 0, 2]
  | .s100_6 => [2, 0, 2]
  | .s001_1 => [1, 0, 2, 0]

/-- Each representative `q.minRep` reaches state `q` in the Berstel adder $\mathcal{B}$. -/
@[simp] theorem berstelAdder_lastState_minRep (q : BerstelState) :
    berstelAdder.lastState q.minRep = q := by
  cases q <;> decide

/-- Two ternary words are $\equiv$-equivalent if and only if they reach the same state in
$\mathcal{B}$. -/
theorem berstelWordEquiv_iff_lastState_eq {u v : List (Fin 3)} :
    berstelWordEquiv u v ↔ berstelAdder.lastState u = berstelAdder.lastState v := by
  rw [lem_equivalence_vs_Delta]
  constructor
  · rintro ⟨hs, hΔ⟩
    refine BerstelState.ext_word_deltaVal ?_ ?_
    · rw [(berstelAdder_canonical_invariant u).2.1, (berstelAdder_canonical_invariant v).2.1, hs]
    · rw [(berstelAdder_canonical_invariant u).2.2, (berstelAdder_canonical_invariant v).2.2, hΔ]
  · intro h
    rw [← (berstelAdder_canonical_invariant u).2.1, ← (berstelAdder_canonical_invariant v).2.1,
      ← (berstelAdder_canonical_invariant u).2.2, ← (berstelAdder_canonical_invariant v).2.2, h]
    exact ⟨rfl, rfl⟩

/-- Explicit bijection between the quotient state space $\Delta^* / {\equiv}$ of $\mathcal{Z}$ and
the 10-element state type `BerstelState` of $\mathcal{B}$. -/
def quotientBerstelEquiv : Quotient berstelWordSetoid ≃ BerstelState where
  toFun := Quotient.lift berstelAdder.lastState
    (fun u v huv ↦ berstelWordEquiv_iff_lastState_eq.mp
      (quotient_berstelWordSetoid_eq_iff.mp (@Quotient.sound _ berstelWordSetoid u v huv)))
  invFun q := Quotient.mk berstelWordSetoid q.minRep
  left_inv := Quotient.ind fun u ↦
    quotient_berstelWordSetoid_eq_iff.mpr (berstelWordEquiv_iff_lastState_eq.mpr
      (berstelAdder_lastState_minRep (berstelAdder.lastState u)))
  right_inv := berstelAdder_lastState_minRep

/-- Action of `quotientBerstelEquiv` on an equivalence class `[u]`. -/
@[simp] theorem quotientBerstelEquiv_mk (u : List (Fin 3)) :
    quotientBerstelEquiv (Quotient.mk berstelWordSetoid u) = berstelAdder.lastState u := by rfl

/-- Action of `quotientBerstelEquiv.symm` on a state `q`. -/
@[simp] theorem quotientBerstelEquiv_symm (q : BerstelState) :
    quotientBerstelEquiv.symm q = Quotient.mk berstelWordSetoid q.minRep := by rfl

/-- Finite enumeration of the quotient state space $\Delta^* / {\equiv}$ via
`quotientBerstelEquiv`. -/
instance instFintypeQuotientBerstelWordSetoid : Fintype (Quotient berstelWordSetoid) :=
  Fintype.ofEquiv BerstelState quotientBerstelEquiv.symm

/-- The quotient state space $\Delta^* / {\equiv}$ has cardinality $10$. -/
theorem card_quotientBerstelWordSetoid : Fintype.card (Quotient berstelWordSetoid) = 10 := by
  rw [Fintype.card_congr quotientBerstelEquiv, card_berstelState]

private def wordsOfLength : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).flatMap fun w ↦ [(0 : Fin 3) :: w, 1 :: w, 2 :: w]

private theorem mem_wordsOfLength (u : List (Fin 3)) : u ∈ wordsOfLength u.length := by
  induction u with
  | nil => simp [wordsOfLength]
  | cons a u ih =>
    simp only [List.length_cons, wordsOfLength, List.mem_flatMap]
    exact ⟨u, ih, by fin_cases a <;> simp⟩

private theorem no_radixLt_minRep :
    ∀ q : BerstelState, ∀ k ∈ List.range 5, ∀ u ∈ wordsOfLength k,
      berstelAdder.lastState u = q → ¬ radixLt u q.minRep := by
  decide

/-- Radix-minimality of `BerstelState.minRep`: for every state $q \in Q$ and every word
$u \in \Delta^*$ reaching $q$, either $u = q.\mathrm{minRep}$ or
$q.\mathrm{minRep} <_{\mathrm{rad}} u$. -/
theorem BerstelState.minRep_minimal (q : BerstelState) (u : List (Fin 3))
    (hu : berstelAdder.lastState u = q) : u = q.minRep ∨ radixLt q.minRep u := by
  rcases radixLt_trichotomous q.minRep u with hlt | rfl | hgt
  · exact Or.inr hlt
  · exact Or.inl rfl
  · have hqlen : q.minRep.length ≤ 4 := by cases q <;> decide
    have hulen : u.length < 5 := by
      rw [radixLt_iff] at hgt
      rcases hgt with h | ⟨h, _⟩ <;> omega
    exact (no_radixLt_minRep q u.length (List.mem_range.mpr hulen) u
      (mem_wordsOfLength u) hu hgt).elim

/-- Explicit list of all $30$ labeled edges `(q, a, d, q', isEllipse)` of the exploration graph
$G$ starting from the $10$ radix-minimal representatives `q.minRep`, where `isEllipse` records
whether `q.minRep ++ [a]` is itself the radix-minimal representative of `q'`. -/
@[expose] def figTreeEdgeList :
    List (BerstelState × Fin 3 × Fin 2 × BerstelState × Bool) :=
  [ (.s000_0, 0, 0, .s000_0, false), (.s000_0, 1, 0, .s001_2, true),
    (.s000_0, 2, 0, .s010_4, true),
    (.s001_2, 0, 0, .s010_3, true),  (.s001_2, 1, 0, .s100_5, true),
    (.s001_2, 2, 0, .s101_7, true),
    (.s010_4, 0, 0, .s101_6, true),  (.s010_4, 1, 1, .s000_0, false),
    (.s010_4, 2, 1, .s001_2, false),
    (.s010_3, 0, 0, .s100_5, false), (.s010_3, 1, 0, .s101_7, false),
    (.s010_3, 2, 1, .s000_1, true),
    (.s100_5, 0, 1, .s000_0, false), (.s100_5, 1, 1, .s001_2, false),
    (.s100_5, 2, 1, .s010_4, false),
    (.s101_7, 0, 1, .s010_3, false), (.s101_7, 1, 1, .s100_5, false),
    (.s101_7, 2, 1, .s101_7, false),
    (.s101_6, 0, 1, .s001_2, false), (.s101_6, 1, 1, .s010_4, false),
    (.s101_6, 2, 1, .s100_6, true),
    (.s000_1, 0, 0, .s001_1, true),  (.s000_1, 1, 0, .s010_3, false),
    (.s000_1, 2, 0, .s100_5, false),
    (.s100_6, 0, 1, .s001_1, false), (.s100_6, 1, 1, .s010_3, false),
    (.s100_6, 2, 1, .s100_5, false),
    (.s001_1, 0, 0, .s001_2, false), (.s001_1, 1, 0, .s010_4, false),
    (.s001_1, 2, 0, .s100_6, false) ]

/-- Verification of all $30$ labeled edges of the exploration graph $G$ from the $10$ minimal
representatives `q.minRep`: each edge matches `berstelEtaDigit q a`, `berstelDelta q a`,
canonical translation `(canonicalLambda, canonicalS, deltaMap)`, word equivalence
`q.minRep ++ [a] ≡ (berstelDelta q a).minRep`, and the ellipse (new representative) vs.
rectangle (strictly radix-smaller folded representative) classification. -/
theorem fig_tree_edges :
    figTreeEdgeList.length = 30 ∧
      (∀ e ∈ figTreeEdgeList,
        berstelEtaDigit e.1 e.2.1 = e.2.2.1 ∧
          berstelDelta e.1 e.2.1 = e.2.2.2.1 ∧
          (if e.2.2.2.2 then e.2.2.2.1.minRep = e.1.minRep ++ [e.2.1]
            else radixLt e.2.2.2.1.minRep (e.1.minRep ++ [e.2.1]))) ∧
      (∀ (q : BerstelState) (a : Fin 3),
        (∃ e ∈ figTreeEdgeList, e.1 = q ∧ e.2.1 = a) ∧
          canonicalLambda q.minRep a = berstelEtaDigit q a ∧
          canonicalS (q.minRep ++ [a]) = (berstelDelta q a).word ∧
          deltaMap (q.minRep ++ [a]) = (berstelDelta q a).deltaVal ∧
          berstelWordEquiv (q.minRep ++ [a]) (berstelDelta q a).minRep) := by
  refine ⟨by decide, by decide, fun q a ↦ ?_⟩
  have hcov : ∀ q : BerstelState, ∀ a : Fin 3,
      ∃ e ∈ figTreeEdgeList, e.1 = q ∧ e.2.1 = a := by decide
  have hlast : berstelAdder.lastState (q.minRep ++ [a]) = berstelDelta q a := by
    rw [berstelAdder.lastState_append, berstelAdder_lastState_minRep]; rfl
  have hout : berstelAdder.output (q.minRep ++ [a]) =
      berstelAdder.output q.minRep ++ [berstelEtaDigit q a] := by
    rw [berstelAdder.output_append, berstelAdder_lastState_minRep]; rfl
  have hcan := berstelAdder_canonical_invariant (q.minRep ++ [a])
  have hcan0 := berstelAdder_canonical_invariant q.minRep
  have hlam : canonicalLambda q.minRep a = berstelEtaDigit q a := by
    have h1 := hcan.1
    rw [hout, hcan0.1, canonicalW_snoc, List.append_cancel_left_eq, List.cons.injEq] at h1
    exact h1.1.symm
  refine ⟨hcov q a, hlam, ?_, ?_, ?_⟩
  · simpa [hlast] using hcan.2.1.symm
  · simpa [hlast] using hcan.2.2.symm
  · exact berstelWordEquiv_iff_lastState_eq.mpr
      (hlast.trans (berstelAdder_lastState_minRep (berstelDelta q a)).symm)

/-- Mealy-machine isomorphism between $\mathcal{Z}$ and $\mathcal{B}$: preservation of initial
state. -/
theorem quotientBerstelEquiv_init :
    quotientBerstelEquiv quotientBerstelAdder.init = berstelAdder.init := by rfl

/-- Mealy-machine isomorphism between $\mathcal{Z}$ and $\mathcal{B}$: equivariance of state
transitions. -/
theorem quotientBerstelEquiv_delta (q : Quotient berstelWordSetoid) (a : Fin 3) :
    quotientBerstelEquiv (quotientBerstelAdder.delta q a) =
      berstelAdder.delta (quotientBerstelEquiv q) a := by
  rcases Quotient.exists_rep q with ⟨u, rfl⟩
  change berstelAdder.lastState (u ++ [a]) = berstelDelta (berstelAdder.lastState u) a
  exact berstelAdder.lastState_append u [a]

/-- Mealy-machine isomorphism between $\mathcal{Z}$ and $\mathcal{B}$: compatibility of transition
outputs. -/
theorem quotientBerstelAdder_eta_eq (q : Quotient berstelWordSetoid) (a : Fin 3) :
    quotientBerstelAdder.eta q a = berstelAdder.eta (quotientBerstelEquiv q) a := by
  rcases Quotient.exists_rep q with ⟨u, rfl⟩
  have h := berstelAdder_output_eq_canonicalW (u ++ [a])
  rw [berstelAdder.output_append, berstelAdder_output_eq_canonicalW u, canonicalW_snoc,
    List.append_cancel_left_eq] at h
  exact h.symm

/-- Mealy-machine isomorphism between $\mathcal{Z}$ and $\mathcal{B}$: compatibility of terminal
extra outputs. -/
theorem quotientBerstelAdder_phi_eq (q : Quotient berstelWordSetoid) :
    quotientBerstelAdder.phi q = berstelAdder.phi (quotientBerstelEquiv q) := by
  rcases Quotient.exists_rep q with ⟨u, rfl⟩
  exact (berstelAdder_extraOutput_eq_canonicalS u).symm

private theorem berstelAdder_outputFrom_eq_quotient (q : Quotient berstelWordSetoid)
    (u : List (Fin 3)) :
    berstelAdder.outputFrom (quotientBerstelEquiv q) u = quotientBerstelAdder.outputFrom q u := by
  change berstelMealyTransducer.toSequentialTransducer.transduceFrom (quotientBerstelEquiv q) u =
    quotientBerstelMealyTransducer.toSequentialTransducer.transduceFrom q u
  rw [berstelMealyTransducer.toSequentialTransducer_transduceFrom,
    quotientBerstelMealyTransducer.toSequentialTransducer_transduceFrom]
  refine Computability.MealyTransducer.transduceFrom_eq_of_sim
    berstelMealyTransducer quotientBerstelMealyTransducer
    (R := fun s q' ↦ s = quotientBerstelEquiv q') ?_ ?_ rfl u
  · rintro _ q' a rfl; exact (quotientBerstelEquiv_delta q' a).symm
  · rintro _ q' a rfl
    have h := (quotientBerstelAdder_eta_eq q' a).symm
    change [berstelEtaDigit (quotientBerstelEquiv q') a] = [quotientBerstelEtaDigit q' a] at h
    exact (List.cons.inj h).1

private theorem berstelAdder_lastStateFrom_eq_quotient (q : Quotient berstelWordSetoid)
    (u : List (Fin 3)) :
    berstelAdder.lastStateFrom (quotientBerstelEquiv q) u =
      quotientBerstelEquiv (quotientBerstelAdder.lastStateFrom q u) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [MealyMachine.lastStateFrom_cons]
    rw [← quotientBerstelEquiv_delta, ih]

/-- The sequential outputs of $\mathcal{B}$ and $\mathcal{Z}$ agree on every input word
$u \in \Delta^*$. -/
theorem berstelAdder_output_eq_quotientBerstelAdder (u : List (Fin 3)) :
    berstelAdder.output u = quotientBerstelAdder.output u := by
  change berstelAdder.outputFrom berstelAdder.init u =
    quotientBerstelAdder.outputFrom quotientBerstelAdder.init u
  rw [← quotientBerstelEquiv_init, berstelAdder_outputFrom_eq_quotient]

/-- The terminal extra outputs of $\mathcal{B}$ and $\mathcal{Z}$ agree on every input word
$u \in \Delta^*$. -/
theorem berstelAdder_extraOutput_eq_quotientBerstelAdder (u : List (Fin 3)) :
    berstelAdder.extraOutput u = quotientBerstelAdder.extraOutput u := by
  change berstelAdder.phi (berstelAdder.lastStateFrom berstelAdder.init u) =
    quotientBerstelAdder.phi (quotientBerstelAdder.lastStateFrom quotientBerstelAdder.init u)
  rw [← quotientBerstelEquiv_init, berstelAdder_lastStateFrom_eq_quotient,
    ← quotientBerstelAdder_phi_eq]

/-- Correctness of the 10-state Berstel adder $\mathcal{B}$: for every input word $u \in \Delta^*$,
the concatenated output $\mathcal{B}(u) \cdot \mathcal{B}_{\downarrow}(u) \in \Sigma^*$ preserves
the unsigned Fibonacci valuation:
$\mathrm{val}_{\mathcal{F}}(u) =
\mathrm{val}_{\mathcal{F}}(\mathcal{B}(u) \cdot \mathcal{B}_{\downarrow}(u))$. -/
theorem thm_Berstel (u : List (Fin 3)) :
    valF u = valF (berstelAdder.output u ++ berstelAdder.extraOutput u) := by
  rw [berstelAdder_output_eq_quotientBerstelAdder,
    berstelAdder_extraOutput_eq_quotientBerstelAdder]
  exact valF_quotientBerstelAdder u

/-! ### 4. Worked computations and short-word verification for $\mathcal{B}$ -/

/-- Feeding $u = 2220121$ into the Berstel adder $\mathcal{B}$ yields
$\mathcal{B}_{\mathrm{last}}(u) = \mathtt{100}.5$, $\mathcal{B}(u) = 0101011$,
$\mathcal{B}_{\downarrow}(u) = 100$, and
$\mathrm{val}_{\mathcal{F}}(2220121) = 92 = \mathrm{val}_{\mathcal{F}}(0101011100)$. -/
theorem example_berstel_addition :
    let u : List (Fin 3) := [2, 2, 2, 0, 1, 2, 1]
    berstelAdder.lastState u = .s100_5 ∧
      berstelAdder.output u = [0, 1, 0, 1, 0, 1, 1] ∧
      berstelAdder.extraOutput u = [1, 0, 0] ∧
      valF u = 92 ∧
      valF (berstelAdder.output u ++ berstelAdder.extraOutput u) = 92 := by
  decide

/-- Step-by-step state and digit-output trace of $\mathcal{B}$ on $u = 2220121$:
$000.0 \xrightarrow{2/0} 010.4 \xrightarrow{2/1} 001.2 \xrightarrow{2/0} 101.7
\xrightarrow{0/1} 010.3 \xrightarrow{1/0} 101.7 \xrightarrow{2/1} 101.7
\xrightarrow{1/1} 100.5$. -/
theorem example_berstel_addition_trace :
    (berstelDelta .s000_0 2, berstelEtaDigit .s000_0 2) = (.s010_4, 0) ∧
      (berstelDelta .s010_4 2, berstelEtaDigit .s010_4 2) = (.s001_2, 1) ∧
      (berstelDelta .s001_2 2, berstelEtaDigit .s001_2 2) = (.s101_7, 0) ∧
      (berstelDelta .s101_7 0, berstelEtaDigit .s101_7 0) = (.s010_3, 1) ∧
      (berstelDelta .s010_3 1, berstelEtaDigit .s010_3 1) = (.s101_7, 0) ∧
      (berstelDelta .s101_7 2, berstelEtaDigit .s101_7 2) = (.s101_7, 1) ∧
      (berstelDelta .s101_7 1, berstelEtaDigit .s101_7 1) = (.s100_5, 1) := by
  decide

/-- Computing $33 + 25 = 58$ in the Berstel adder $\mathcal{B}$ from $1010101$ and $1000101$ via
$u = 2010202$ yields $\mathcal{B}_{\mathrm{last}}(u) = \mathtt{100}.6$,
$\mathcal{B}(u) = 0010110$, $\mathcal{B}_{\downarrow}(u) = 100$, and
$\mathrm{val}_{\mathcal{F}}(2010202) = 58 = \mathrm{val}_{\mathcal{F}}(0010110100)$. -/
theorem example_berstel_addition_2 :
    let w1 : List (Fin 2) := [1, 0, 1, 0, 1, 0, 1]
    let w2 : List (Fin 2) := [1, 0, 0, 0, 1, 0, 1]
    let u : List (Fin 3) := [2, 0, 1, 0, 2, 0, 2]
    valF w1 = 33 ∧
      valF w2 = 25 ∧
      List.zipWith digitAdd w1 w2 = u ∧
      berstelAdder.lastState u = .s100_6 ∧
      berstelAdder.output u = [0, 0, 1, 0, 1, 1, 0] ∧
      berstelAdder.extraOutput u = [1, 0, 0] ∧
      valF u = 58 ∧
      valF (berstelAdder.output u ++ berstelAdder.extraOutput u) = 58 := by
  decide

/-- Step-by-step state and digit-output trace of $\mathcal{B}$ on $u = 2010202$:
$000.0 \xrightarrow{2/0} 010.4 \xrightarrow{0/0} 101.6 \xrightarrow{1/1} 010.4
\xrightarrow{0/0} 101.6 \xrightarrow{2/1} 100.6 \xrightarrow{0/1} 001.1
\xrightarrow{2/0} 100.6$. -/
theorem example_berstel_addition_2_trace :
    (berstelDelta .s000_0 2, berstelEtaDigit .s000_0 2) = (.s010_4, 0) ∧
      (berstelDelta .s010_4 0, berstelEtaDigit .s010_4 0) = (.s101_6, 0) ∧
      (berstelDelta .s101_6 1, berstelEtaDigit .s101_6 1) = (.s010_4, 1) ∧
      (berstelDelta .s010_4 0, berstelEtaDigit .s010_4 0) = (.s101_6, 0) ∧
      (berstelDelta .s101_6 2, berstelEtaDigit .s101_6 2) = (.s100_6, 1) ∧
      (berstelDelta .s100_6 0, berstelEtaDigit .s100_6 0) = (.s001_1, 1) ∧
      (berstelDelta .s001_1 2, berstelEtaDigit .s001_1 2) = (.s100_6, 0) := by
  decide

private theorem table_berstelAdder_le_three_aux :
    ∀ k ∈ List.range 4, ∀ u ∈ wordsOfLength k,
      valF u = valF (berstelAdder.output u ++ berstelAdder.extraOutput u) := by
  decide

/-- Exhaustive finite verification that $\mathcal{B}$ preserves $\mathrm{val}_{\mathcal{F}}$ across
all ternary words $u \in \Delta^*$ of length at most $3$. -/
theorem table_berstelAdder_le_three :
    ∀ u : List (Fin 3), u.length ≤ 3 →
      valF u = valF (berstelAdder.output u ++ berstelAdder.extraOutput u) :=
  fun u hu ↦ table_berstelAdder_le_three_aux u.length (List.mem_range.mpr (by omega)) u
    (mem_wordsOfLength u)

/-- Explicit 39-row specification `(u, B(u), B_↓(u), valF(u))` for all nonempty ternary words
$u \in \Delta^+$ of length at most $3$. -/
@[expose] def table3BerstelRows : List (List (Fin 3) × List (Fin 2) × List (Fin 2) × ℕ) :=
  [ ([0], [0], [0, 0, 0], 0),
    ([1], [0], [0, 0, 1], 1),
    ([2], [0], [0, 1, 0], 2),
    ([0, 0], [0, 0], [0, 0, 0], 0),
    ([0, 1], [0, 0], [0, 0, 1], 1),
    ([0, 2], [0, 0], [0, 1, 0], 2),
    ([1, 0], [0, 0], [0, 1, 0], 2),
    ([1, 1], [0, 0], [1, 0, 0], 3),
    ([1, 2], [0, 0], [1, 0, 1], 4),
    ([2, 0], [0, 0], [1, 0, 1], 4),
    ([2, 1], [0, 1], [0, 0, 0], 5),
    ([2, 2], [0, 1], [0, 0, 1], 6),
    ([0, 0, 0], [0, 0, 0], [0, 0, 0], 0),
    ([0, 0, 1], [0, 0, 0], [0, 0, 1], 1),
    ([0, 0, 2], [0, 0, 0], [0, 1, 0], 2),
    ([0, 1, 0], [0, 0, 0], [0, 1, 0], 2),
    ([0, 1, 1], [0, 0, 0], [1, 0, 0], 3),
    ([0, 1, 2], [0, 0, 0], [1, 0, 1], 4),
    ([0, 2, 0], [0, 0, 0], [1, 0, 1], 4),
    ([0, 2, 1], [0, 0, 1], [0, 0, 0], 5),
    ([0, 2, 2], [0, 0, 1], [0, 0, 1], 6),
    ([1, 0, 0], [0, 0, 0], [1, 0, 0], 3),
    ([1, 0, 1], [0, 0, 0], [1, 0, 1], 4),
    ([1, 0, 2], [0, 0, 1], [0, 0, 0], 5),
    ([1, 1, 0], [0, 0, 1], [0, 0, 0], 5),
    ([1, 1, 1], [0, 0, 1], [0, 0, 1], 6),
    ([1, 1, 2], [0, 0, 1], [0, 1, 0], 7),
    ([1, 2, 0], [0, 0, 1], [0, 1, 0], 7),
    ([1, 2, 1], [0, 0, 1], [1, 0, 0], 8),
    ([1, 2, 2], [0, 0, 1], [1, 0, 1], 9),
    ([2, 0, 0], [0, 0, 1], [0, 0, 1], 6),
    ([2, 0, 1], [0, 0, 1], [0, 1, 0], 7),
    ([2, 0, 2], [0, 0, 1], [1, 0, 0], 8),
    ([2, 1, 0], [0, 1, 0], [0, 0, 0], 8),
    ([2, 1, 1], [0, 1, 0], [0, 0, 1], 9),
    ([2, 1, 2], [0, 1, 0], [0, 1, 0], 10),
    ([2, 2, 0], [0, 1, 0], [0, 1, 0], 10),
    ([2, 2, 1], [0, 1, 0], [1, 0, 0], 11),
    ([2, 2, 2], [0, 1, 0], [1, 0, 1], 12) ]

/-- Exhaustive verification of all $39$ rows of the short-word table for $\mathcal{B}$:
every row `(u, out, extra, val)` satisfies `berstelAdder.output u = out`,
`berstelAdder.extraOutput u = extra`, `valF u = val`, and
`valF (berstelAdder.output u ++ berstelAdder.extraOutput u) = val`, and the $39$ rows cover all
nonempty ternary words `u` with `1 ≤ u.length ≤ 3`. -/
theorem table3_berstelAdder_all :
    table3BerstelRows.length = 39 ∧
      (∀ r ∈ table3BerstelRows,
        berstelAdder.output r.1 = r.2.1 ∧
          berstelAdder.extraOutput r.1 = r.2.2.1 ∧
          valF r.1 = r.2.2.2 ∧
          valF (berstelAdder.output r.1 ++ berstelAdder.extraOutput r.1) = r.2.2.2) ∧
      (∀ u : List (Fin 3), 1 ≤ u.length → u.length ≤ 3 →
        ∃ r ∈ table3BerstelRows, r.1 = u) := by
  refine ⟨by decide, by decide, fun u hu1 hu3 ↦ ?_⟩
  have hcov : ∀ k ∈ ([1, 2, 3] : List ℕ), ∀ w ∈ wordsOfLength k,
      w ∈ table3BerstelRows.map Prod.fst := by decide
  have hk : u.length ∈ ([1, 2, 3] : List ℕ) := by simp; omega
  rcases List.mem_map.mp (hcov u.length hk u (mem_wordsOfLength u)) with ⟨r, hr, hru⟩
  exact ⟨r, hr, hru⟩

/-- Explicit evaluation of $\mathcal{B}(u)$, $\mathcal{B}_{\downarrow}(u)$, and
$\mathrm{val}_{\mathcal{F}}(u)$ on representative ternary words of lengths $1$, $2$, and $3$. -/
theorem table3_berstelAdder_spot_checks :
    (berstelAdder.output [2], berstelAdder.extraOutput [2], valF ([2] : List (Fin 3))) =
        ([0], [0, 1, 0], 2) ∧
      (berstelAdder.output [2, 1], berstelAdder.extraOutput [2, 1],
          valF ([2, 1] : List (Fin 3))) =
        ([0, 1], [0, 0, 0], 5) ∧
      (berstelAdder.output [2, 2], berstelAdder.extraOutput [2, 2],
          valF ([2, 2] : List (Fin 3))) =
        ([0, 1], [0, 0, 1], 6) ∧
      (berstelAdder.output [1, 0, 2], berstelAdder.extraOutput [1, 0, 2],
          valF ([1, 0, 2] : List (Fin 3))) =
        ([0, 0, 1], [0, 0, 0], 5) ∧
      (berstelAdder.output [2, 1, 0], berstelAdder.extraOutput [2, 1, 0],
          valF ([2, 1, 0] : List (Fin 3))) =
        ([0, 1, 0], [0, 0, 0], 8) ∧
      (berstelAdder.output [2, 2, 2], berstelAdder.extraOutput [2, 2, 2],
          valF ([2, 2, 2] : List (Fin 3))) =
        ([0, 1, 0], [1, 0, 1], 12) := by
  decide

end Papers.arxiv_2205_02574
