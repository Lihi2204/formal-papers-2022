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

public import Papers.arxiv_2205_02574.BerstelAdder
public import Papers.arxiv_2205_02574.IncreasingBijection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 11-State Modified Berstel Adder $\mathcal{T}$ and Addition in $\mathcal{F}c$

This module formalizes Section 4 of Labbé and Lepšová's paper (`arXiv:2205.02574v5`): the 11-state
modified Berstel adder $\mathcal{T}$, its leading-digit output invariants (Lemma 4.1), its
prefix-shifting identities relating $\mathcal{T}$ to the 10-state Berstel adder $\mathcal{B}$
(Equation (6) and Lemma 4.2), the main theorem proving that $\mathcal{T}$ preserves the Fibonacci's
complement valuation $\mathrm{val}_{\mathcal{F}c}$ and outputs words of length $|u| + 2$ on all
nonempty ternary inputs (Theorem A), end-to-end addition of integers in $\mathbb{Z}$ via
$\mathrm{rep}_{\mathcal{F}c}$ and $\mathrm{sum}_{\mathcal{F}}$, Examples 4.3 and 4.4 (including
full step-by-step state and output traces), and explicit 39-row Table 3 verification for
$\mathcal{T}$.

## Main declarations

* `Papers.arxiv_2205_02574.ModifiedBerstelState`,
  `Papers.arxiv_2205_02574.card_modifiedBerstelState`,
  `Papers.arxiv_2205_02574.modifiedBerstelDelta`, `Papers.arxiv_2205_02574.modifiedBerstelEta`,
  `Papers.arxiv_2205_02574.modifiedBerstelPhi`, `Papers.arxiv_2205_02574.modifiedBerstelAdder`:
  the 11-state modified Berstel adder $\mathcal{T}$ obtained by adjoining `start` to $Q$,
  wrapping `Computability.SequentialTransducer` inside `MealyMachine`.
* `Papers.arxiv_2205_02574.lem_properties_of_T_one`,
  `Papers.arxiv_2205_02574.lem_properties_of_T_two`,
  `Papers.arxiv_2205_02574.lem_properties_of_T`: Lemma 4.1 characterizing the leading digit of
  $\mathcal{T}(a v) \cdot \mathcal{T}_{\downarrow}(a v)$.
* `Papers.arxiv_2205_02574.lem_relation_T_B_one`,
  `Papers.arxiv_2205_02574.lem_relation_T_B_two`,
  `Papers.arxiv_2205_02574.lem_relation_T_B_three`,
  `Papers.arxiv_2205_02574.lem_relation_T_B`: Lemma 4.2 relating outputs of $\mathcal{B}$ and
  $\mathcal{T}$ on $0 v$, $101 v$, and $202 v$.
* `Papers.arxiv_2205_02574.theorem_main`,
  `Papers.arxiv_2205_02574.valFc_modifiedBerstelAdder_sumF`,
  `Papers.arxiv_2205_02574.valFc_modifiedBerstelAdder_sumF_repFc`,
  `Papers.arxiv_2205_02574.valFc_modifiedBerstelAdder_repFcZ2`: Theorem A proving
  $|\mathcal{T}(u) \cdot \mathcal{T}_{\downarrow}(u)| = |u| + 2$ and
  $\mathrm{val}_{\mathcal{F}c}(u) =
  \mathrm{val}_{\mathcal{F}c}(\mathcal{T}(u) \cdot \mathcal{T}_{\downarrow}(u))$ for $u \in
  \Delta^+$, together with its corollaries for padded binary addition on $\mathcal{F}c$.
* `Papers.arxiv_2205_02574.example_Tcal_addition`,
  `Papers.arxiv_2205_02574.example_Tcal_addition_trace`,
  `Papers.arxiv_2205_02574.example_Tcal_addition_2`,
  `Papers.arxiv_2205_02574.example_Tcal_addition_2_trace`,
  `Papers.arxiv_2205_02574.table3ModifiedBerstelRows`,
  `Papers.arxiv_2205_02574.table3_modifiedBerstelAdder_all`,
  `Papers.arxiv_2205_02574.table_modifiedBerstelAdder_le_three`,
  `Papers.arxiv_2205_02574.example_table3_spot_checks`: Examples 4.3 & 4.4 with traces and
  complete 39-row Table 3 verification for $\mathcal{T}$.

## Source correspondence

* `main.tex` (`arXiv:2205.02574v5`):
  * Section 1 (`\label{theorem:main}`, `main.tex:556–605`), Section 4
    (`\label{sec:addtion-Fcal-Z}`, `main.tex:1343–1378`), and Equation (6)
    (`\label{eq:B-to-T}`, `main.tex:1435–1443`) — `ModifiedBerstelState`,
    `card_modifiedBerstelState`, `modifiedBerstelDelta`, `modifiedBerstelEta`, `modifiedBerstelPhi`,
    `modifiedBerstelAdder`, `modifiedBerstelAdder_outputFrom_berstel`,
    `modifiedBerstelAdder_lastStateFrom_berstel`, `modifiedBerstelAdder_extraOutputFrom_berstel`
  * Section 4, Lemma 4.1 (`\label{lem:properties_of_T}`, `main.tex:1390–1406`) —
    `lem_properties_of_T_one`, `lem_properties_of_T_two`, `lem_properties_of_T`
  * Section 4, Lemma 4.2 (`\label{lem:relation_T_B}`, `main.tex:1411–1469`) —
    `lem_relation_T_B_one`, `lem_relation_T_B_two`, `lem_relation_T_B_three`, `lem_relation_T_B`
  * Theorem A (`\label{theorem:main}`, `main.tex:592–601`, `1559–1609`) —
    `length_modifiedBerstelAdder_output`, `length_modifiedBerstelAdder_extraOutput`, `theorem_main`,
    `valFc_modifiedBerstelAdder_sumF`, `valFc_modifiedBerstelAdder_sumF_repFc`,
    `valFc_modifiedBerstelAdder_repFcZ2`
  * Section 3, Table 3 (`\label{table:Berstel-adder-length-3-word}`, `main.tex:1184–1245`),
    Section 4, Example 4.3 (`\label{example:Tcal_addition}`, `main.tex:1616–1629`), and
    Example 4.4 (`\label{example:Tcal_addition-2}`, `main.tex:1631–1677`) —
    `table3ModifiedBerstelRows`, `table3_modifiedBerstelAdder_all`,
    `table_modifiedBerstelAdder_le_three`, `example_table3_spot_checks`, `example_Tcal_addition`,
    `example_Tcal_addition_trace`, `example_Tcal_addition_2`, `example_Tcal_addition_2_trace`
-/

public section

namespace Papers.arxiv_2205_02574

/-! ### 1. Definition of the 11-state modified Berstel adder $\mathcal{T}$ -/

/-- The 11 states $Q \cup \{\mathtt{start}\}$ of the modified Berstel adder $\mathcal{T}$. -/
inductive ModifiedBerstelState : Type
  | start
  | berstel (q : BerstelState)
  deriving DecidableEq, Repr

/-- Finite state-set enumeration for `ModifiedBerstelState`. -/
instance instFintypeModifiedBerstelState : Fintype ModifiedBerstelState where
  elems := {.start} ∪ Finset.univ.map ⟨.berstel, fun _ _ h ↦ by injection h⟩
  complete s := by
    cases s with
    | start => exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    | berstel q => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩)

/-- The modified Berstel adder $\mathcal{T}$ has $11$ states. -/
theorem card_modifiedBerstelState : Fintype.card ModifiedBerstelState = 11 := by decide

/-- Transition function $\delta_{\mathcal{T}} : (Q \cup \{\mathtt{start}\}) \times \Delta \to
Q \cup \{\mathtt{start}\}$ of the modified Berstel adder $\mathcal{T}$. -/
@[expose] def modifiedBerstelDelta : ModifiedBerstelState → Fin 3 → ModifiedBerstelState
  | .berstel q, a => .berstel (berstelDelta q a)
  | .start, 0 => .berstel .s000_0
  | .start, 1 => .berstel .s101_7
  | .start, _ => .berstel .s100_6

/-- Transition output word function $\eta_{\mathcal{T}} : (Q \cup \{\mathtt{start}\}) \times
\Delta \to \Sigma^*$ of $\mathcal{T}$, outputting $\varepsilon$ from `start` and
$[\eta_{\mathcal{B}}(q, a)]$ from any $q \in Q$. -/
@[expose] def modifiedBerstelEta : ModifiedBerstelState → Fin 3 → List (Fin 2)
  | .berstel q, a => [berstelEtaDigit q a]
  | .start, _ => []

/-- Terminal extra output word function $\phi_{\mathcal{T}} : Q \cup \{\mathtt{start}\} \to
\mathcal{S}$ of $\mathcal{T}$. -/
@[expose] def modifiedBerstelPhi : ModifiedBerstelState → List (Fin 2)
  | .berstel q => q.word
  | .start => [0, 0, 0]

/-- The 11-state modified Berstel adder $\mathcal{T} = (Q \cup \{\mathtt{start}\}, \mathtt{start},
\Delta, \Sigma, \delta_{\mathcal{T}}, \eta_{\mathcal{T}}, \phi_{\mathcal{T}})$. -/
@[expose] def modifiedBerstelAdder : MealyMachine ModifiedBerstelState (Fin 3) (Fin 2) where
  transducer := ⟨modifiedBerstelDelta, .start, modifiedBerstelEta⟩
  phi := modifiedBerstelPhi

/-- Starting from any Berstel state $q \in Q$, the sequential output $\mathcal{T}^q(u)$ coincides
with $\mathcal{B}^q(u)$. -/
@[simp] theorem modifiedBerstelAdder_outputFrom_berstel (q : BerstelState) (u : List (Fin 3)) :
    modifiedBerstelAdder.outputFrom (.berstel q) u = berstelAdder.outputFrom q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change berstelEtaDigit q a ::
        modifiedBerstelAdder.outputFrom (.berstel (berstelDelta q a)) u =
      berstelEtaDigit q a :: berstelAdder.outputFrom (berstelDelta q a) u
    rw [ih (berstelDelta q a)]

/-- Starting from any Berstel state $q \in Q$, the terminal state $\mathcal{T}^q_{\mathrm{last}}(u)$
coincides with $\mathcal{B}^q_{\mathrm{last}}(u)$. -/
@[simp] theorem modifiedBerstelAdder_lastStateFrom_berstel (q : BerstelState) (u : List (Fin 3)) :
    modifiedBerstelAdder.lastStateFrom (.berstel q) u =
      .berstel (berstelAdder.lastStateFrom q u) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (berstelDelta q a)

/-- Starting from any Berstel state $q \in Q$, the terminal extra output
$\mathcal{T}^q_{\downarrow}(u)$ coincides with $\mathcal{B}^q_{\downarrow}(u)$. -/
@[simp] theorem modifiedBerstelAdder_extraOutputFrom_berstel (q : BerstelState) (u : List (Fin 3)) :
    modifiedBerstelAdder.extraOutputFrom (.berstel q) u = berstelAdder.extraOutputFrom q u := by
  change modifiedBerstelPhi (modifiedBerstelAdder.lastStateFrom (.berstel q) u) =
    (berstelAdder.lastStateFrom q u).word
  rw [modifiedBerstelAdder_lastStateFrom_berstel]; rfl

/-! ### 2. Leading-digit properties of $\mathcal{T}$ and relations between $\mathcal{T}$ and
$\mathcal{B}$ -/

/-- First leading-digit property of $\mathcal{T}$: for every $v \in \Delta^*$,
$\mathcal{T}(0 v) \cdot \mathcal{T}_{\downarrow}(0 v) \in 0 \Sigma^*$. -/
theorem lem_properties_of_T_one (v : List (Fin 3)) :
    [(0 : Fin 2)] <+:
      (modifiedBerstelAdder.output (0 :: v) ++ modifiedBerstelAdder.extraOutput (0 :: v)) := by
  cases v with
  | nil => exact ⟨[0, 0], rfl⟩
  | cons b u => fin_cases b <;> exact ⟨_, rfl⟩

/-- Second leading-digit property of $\mathcal{T}$: for every $v \in \Delta^*$ and
$a \in \{1, 2\}$, $\mathcal{T}(a v) \cdot \mathcal{T}_{\downarrow}(a v) \in 1 \Sigma^*$. -/
theorem lem_properties_of_T_two (v : List (Fin 3)) {a : Fin 3} (ha : a = 1 ∨ a = 2) :
    [(1 : Fin 2)] <+:
      (modifiedBerstelAdder.output (a :: v) ++ modifiedBerstelAdder.extraOutput (a :: v)) := by
  rcases ha with rfl | rfl <;> (
    cases v with
    | nil => exact ⟨_, rfl⟩
    | cons b u => fin_cases b <;> exact ⟨_, rfl⟩)

/-- Leading-digit characterization of the modified Berstel adder $\mathcal{T}$: for every
$v \in \Delta^*$, $\mathcal{T}(0 v) \cdot \mathcal{T}_{\downarrow}(0 v)$ starts with $0$, whereas
$\mathcal{T}(a v) \cdot \mathcal{T}_{\downarrow}(a v)$ starts with $1$ for $a \in \{1, 2\}$. -/
theorem lem_properties_of_T (v : List (Fin 3)) :
    [(0 : Fin 2)] <+:
        (modifiedBerstelAdder.output (0 :: v) ++ modifiedBerstelAdder.extraOutput (0 :: v)) ∧
      ∀ a : Fin 3, a = 1 ∨ a = 2 →
        [(1 : Fin 2)] <+:
          (modifiedBerstelAdder.output (a :: v) ++ modifiedBerstelAdder.extraOutput (a :: v)) :=
  ⟨lem_properties_of_T_one v, fun _ ha ↦ lem_properties_of_T_two v ha⟩

/-- First prefix-shift relation between $\mathcal{B}$ and $\mathcal{T}$: for every $v \in \Delta^*$,
$\mathcal{B}(0 v) \cdot \mathcal{B}_{\downarrow}(0 v) =
0 \cdot \mathcal{T}(0 v) \cdot \mathcal{T}_{\downarrow}(0 v)$. -/
theorem lem_relation_T_B_one (v : List (Fin 3)) :
    berstelAdder.output (0 :: v) ++ berstelAdder.extraOutput (0 :: v) =
      0 :: (modifiedBerstelAdder.output (0 :: v) ++ modifiedBerstelAdder.extraOutput (0 :: v)) := by
  change (0 :: berstelAdder.outputFrom .s000_0 v) ++ berstelAdder.extraOutputFrom .s000_0 v =
    0 :: (modifiedBerstelAdder.outputFrom (.berstel .s000_0) v ++
      modifiedBerstelAdder.extraOutputFrom (.berstel .s000_0) v)
  simp

/-- Second prefix-shift relation between $\mathcal{B}$ and $\mathcal{T}$: for every
$v \in \Delta^*$, $\mathcal{B}(101 v) \cdot \mathcal{B}_{\downarrow}(101 v) =
000 \cdot \mathcal{T}(1 v) \cdot \mathcal{T}_{\downarrow}(1 v)$. -/
theorem lem_relation_T_B_two (v : List (Fin 3)) :
    berstelAdder.output (1 :: 0 :: 1 :: v) ++ berstelAdder.extraOutput (1 :: 0 :: 1 :: v) =
      0 :: 0 :: 0 ::
        (modifiedBerstelAdder.output (1 :: v) ++ modifiedBerstelAdder.extraOutput (1 :: v)) := by
  change (0 :: 0 :: 0 :: berstelAdder.outputFrom .s101_7 v) ++
      berstelAdder.extraOutputFrom .s101_7 v =
    0 :: 0 :: 0 :: (modifiedBerstelAdder.outputFrom (.berstel .s101_7) v ++
      modifiedBerstelAdder.extraOutputFrom (.berstel .s101_7) v)
  simp

/-- Third prefix-shift relation between $\mathcal{B}$ and $\mathcal{T}$: for every
$v \in \Delta^*$, $\mathcal{B}(202 v) \cdot \mathcal{B}_{\downarrow}(202 v) =
001 \cdot \mathcal{T}(2 v) \cdot \mathcal{T}_{\downarrow}(2 v)$. -/
theorem lem_relation_T_B_three (v : List (Fin 3)) :
    berstelAdder.output (2 :: 0 :: 2 :: v) ++ berstelAdder.extraOutput (2 :: 0 :: 2 :: v) =
      0 :: 0 :: 1 ::
        (modifiedBerstelAdder.output (2 :: v) ++ modifiedBerstelAdder.extraOutput (2 :: v)) := by
  change (0 :: 0 :: 1 :: berstelAdder.outputFrom .s100_6 v) ++
      berstelAdder.extraOutputFrom .s100_6 v =
    0 :: 0 :: 1 :: (modifiedBerstelAdder.outputFrom (.berstel .s100_6) v ++
      modifiedBerstelAdder.extraOutputFrom (.berstel .s100_6) v)
  simp

/-- Combined prefix-shift identities relating the full outputs of $\mathcal{B}$ on $0 v$, $101 v$,
and $202 v$ to $0 \cdot \mathcal{T}(0 v) \cdot \mathcal{T}_{\downarrow}(0 v)$,
$000 \cdot \mathcal{T}(1 v) \cdot \mathcal{T}_{\downarrow}(1 v)$, and
$001 \cdot \mathcal{T}(2 v) \cdot \mathcal{T}_{\downarrow}(2 v)$. -/
theorem lem_relation_T_B (v : List (Fin 3)) :
    (berstelAdder.output (0 :: v) ++ berstelAdder.extraOutput (0 :: v) =
        0 :: (modifiedBerstelAdder.output (0 :: v) ++
          modifiedBerstelAdder.extraOutput (0 :: v))) ∧
      (berstelAdder.output (1 :: 0 :: 1 :: v) ++ berstelAdder.extraOutput (1 :: 0 :: 1 :: v) =
        0 :: 0 :: 0 ::
          (modifiedBerstelAdder.output (1 :: v) ++ modifiedBerstelAdder.extraOutput (1 :: v))) ∧
      (berstelAdder.output (2 :: 0 :: 2 :: v) ++ berstelAdder.extraOutput (2 :: 0 :: 2 :: v) =
        0 :: 0 :: 1 ::
          (modifiedBerstelAdder.output (2 :: v) ++ modifiedBerstelAdder.extraOutput (2 :: v))) :=
  ⟨lem_relation_T_B_one v, lem_relation_T_B_two v, lem_relation_T_B_three v⟩

/-! ### 3. Correctness of $\mathcal{T}$ for Fibonacci's complement addition -/

private theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

/-- For every nonempty input word $u \in \Delta^+$, $|\mathcal{T}(u)| = |u| - 1$. -/
@[simp] theorem length_modifiedBerstelAdder_output {u : List (Fin 3)} (hu : u ≠ []) :
    (modifiedBerstelAdder.output u).length = u.length - 1 := by
  cases u with
  | nil => contradiction
  | cons a v =>
    rcases fin3_cases a with rfl | rfl | rfl
    · change (modifiedBerstelAdder.outputFrom (.berstel .s000_0) v).length = v.length; simp
    · change (modifiedBerstelAdder.outputFrom (.berstel .s101_7) v).length = v.length; simp
    · change (modifiedBerstelAdder.outputFrom (.berstel .s100_6) v).length = v.length; simp

/-- For every input word $u \in \Delta^*$, $|\mathcal{T}_{\downarrow}(u)| = 3$. -/
@[simp] theorem length_modifiedBerstelAdder_extraOutput (u : List (Fin 3)) :
    (modifiedBerstelAdder.extraOutput u).length = 3 := by
  change (modifiedBerstelPhi (modifiedBerstelAdder.lastState u)).length = 3
  cases modifiedBerstelAdder.lastState u with
  | start => rfl
  | berstel q => exact q.length_word

/-- For every nonempty ternary word $u \in \Delta^k$, the concatenated output
$\mathcal{T}(u) \cdot \mathcal{T}_{\downarrow}(u) \in \Sigma^+$ of the modified Berstel adder
$\mathcal{T}$ has length $k + 2$ and preserves the Fibonacci's complement valuation:
$\mathrm{val}_{\mathcal{F}c}(u) =
\mathrm{val}_{\mathcal{F}c}(\mathcal{T}(u) \cdot \mathcal{T}_{\downarrow}(u))$. -/
theorem theorem_main {u : List (Fin 3)} (hu : u ≠ []) :
    (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u).length =
        u.length + 2 ∧
      valFc u = valFc (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have hlen :
        (modifiedBerstelAdder.output (a :: v) ++
            modifiedBerstelAdder.extraOutput (a :: v)).length = (a :: v).length + 2 := by
      rw [List.length_append, length_modifiedBerstelAdder_output (List.cons_ne_nil a v),
        length_modifiedBerstelAdder_extraOutput]
      simp
    refine ⟨hlen, ?_⟩
    rcases fin3_cases a with rfl | rfl | rfl
    · set t := modifiedBerstelAdder.output (0 :: v) ++ modifiedBerstelAdder.extraOutput (0 :: v)
      obtain ⟨t', ht'⟩ := lem_properties_of_T_one v
      change [0] ++ t' = t at ht'
      have hvalF_0v := thm_Berstel (0 :: v)
      rw [lem_relation_T_B_one v, valF_zero_cons, valF_zero_cons] at hvalF_0v
      rw [valFc_zero_cons, hvalF_0v]
      change (valF t : ℤ) = valFc t
      rw [← ht', List.singleton_append, valFc_zero_cons, valF_zero_cons]
    · set t := modifiedBerstelAdder.output (1 :: v) ++ modifiedBerstelAdder.extraOutput (1 :: v)
      obtain ⟨t', ht'⟩ := lem_properties_of_T_two v (Or.inl rfl)
      change [1] ++ t' = t at ht'; rw [List.singleton_append] at ht'
      have ht'_len : t'.length + 1 = v.length + 3 := by
        simpa using (ht'.symm ▸ hlen : (1 :: t').length = ((1 : Fin 3) :: v).length + 2)
      have hvalFc_t : valFc t = (valF t : ℤ) - (fibSeq (v.length + 3) : ℤ) := by
        rw [← ht']; change (valF ((1 : Fin 2) :: t') : ℤ) - 1 * (fibSeq (t'.length + 1) : ℤ) = _
        rw [one_mul, ht'_len]
      have hvalF_101v := thm_Berstel (1 :: 0 :: 1 :: v)
      rw [lem_relation_T_B_two v, valF_zero_cons, valF_zero_cons, valF_zero_cons] at hvalF_101v
      calc valFc ((1 : Fin 3) :: v)
          = valFc ((1 : Fin 3) :: 0 :: 1 :: v) := (lem_neutral_prefix_2 v 1).symm
        _ = (valF ((1 : Fin 3) :: 0 :: 1 :: v) : ℤ) - (fibSeq (v.length + 3) : ℤ) := by
          change (valF ((1 : Fin 3) :: 0 :: 1 :: v) : ℤ) - 1 * (fibSeq (v.length + 3) : ℤ) = _
          ring
        _ = (valF t : ℤ) - (fibSeq (v.length + 3) : ℤ) := by rw [hvalF_101v]
        _ = valFc t := hvalFc_t.symm
    · set t := modifiedBerstelAdder.output (2 :: v) ++ modifiedBerstelAdder.extraOutput (2 :: v)
      obtain ⟨t', ht'⟩ := lem_properties_of_T_two v (Or.inr rfl)
      change [1] ++ t' = t at ht'; rw [List.singleton_append] at ht'
      have ht'_len : t'.length + 1 = v.length + 3 := by
        simpa using (ht'.symm ▸ hlen : (1 :: t').length = ((2 : Fin 3) :: v).length + 2)
      have hvalFc_t : valFc t = (valF t : ℤ) - (fibSeq (v.length + 3) : ℤ) := by
        rw [← ht']; change (valF ((1 : Fin 2) :: t') : ℤ) - 1 * (fibSeq (t'.length + 1) : ℤ) = _
        rw [one_mul, ht'_len]
      have hvalF_202v := thm_Berstel (2 :: 0 :: 2 :: v)
      rw [lem_relation_T_B_three v, valF_zero_cons, valF_zero_cons] at hvalF_202v
      have h1t : valF ((1 : Fin 2) :: t) = fibSeq (v.length + 3) + valF t := by
        have ht_len : t.length = v.length + 3 := hlen
        simp [valF_cons, ht_len]
      change valF (2 :: 0 :: 2 :: v) = valF ((1 : Fin 2) :: t) at hvalF_202v
      rw [h1t] at hvalF_202v
      calc valFc ((2 : Fin 3) :: v)
          = valFc ((2 : Fin 3) :: 0 :: 2 :: v) := (lem_neutral_prefix_2 v 2).symm
        _ = (valF ((2 : Fin 3) :: 0 :: 2 :: v) : ℤ) - 2 * (fibSeq (v.length + 3) : ℤ) := rfl
        _ = ((fibSeq (v.length + 3) : ℤ) + (valF t : ℤ)) - 2 * (fibSeq (v.length + 3) : ℤ) := by
          exact_mod_cast congrArg (· - 2 * (fibSeq (v.length + 3) : ℤ))
            (congrArg (Nat.cast (R := ℤ)) hvalF_202v)
        _ = (valF t : ℤ) - (fibSeq (v.length + 3) : ℤ) := by ring
        _ = valFc t := hvalFc_t.symm

/-- For odd-length binary words $u, v \in \Sigma(\Sigma\Sigma)^*$, feeding
$\mathrm{sum}_{\mathcal{F}}(u, v)$ into $\mathcal{T}$ produces a binary word of Fibonacci's
complement value $\mathrm{val}_{\mathcal{F}c}(u) + \mathrm{val}_{\mathcal{F}c}(v)$. -/
theorem valFc_modifiedBerstelAdder_sumF {u v : List (Fin 2)}
    (hu : Odd u.length) (hv : Odd v.length) :
    valFc (modifiedBerstelAdder.output (sumF u v) ++
        modifiedBerstelAdder.extraOutput (sumF u v)) =
      valFc u + valFc v := by
  have hne : sumF u v ≠ [] := by
    intro hnil
    have hlen := length_sumF hu hv
    rw [hnil, List.length_nil] at hlen
    rcases hu with ⟨k, hk⟩; omega
  rw [← (theorem_main hne).2, valFc_sumF hu hv]

/-- End-to-end signed integer addition in the Fibonacci's complement numeration system
$\mathcal{F}c$: for any integers $m, n \in \mathbb{Z}$, feeding
$\mathrm{sum}_{\mathcal{F}}(\mathrm{rep}_{\mathcal{F}c}(m), \mathrm{rep}_{\mathcal{F}c}(n))$ into
the modified Berstel adder $\mathcal{T}$ outputs a binary word of $\mathcal{F}c$-value $m + n$. -/
theorem valFc_modifiedBerstelAdder_sumF_repFc (m n : ℤ) :
    valFc (modifiedBerstelAdder.output (sumF (repFc m) (repFc n)) ++
        modifiedBerstelAdder.extraOutput (sumF (repFc m) (repFc n))) =
      m + n := by
  rw [valFc_modifiedBerstelAdder_sumF (odd_length_repFc m) (odd_length_repFc n),
    valFc_repFc, valFc_repFc]

/-- End-to-end addition from the two-dimensional representation $\mathrm{rep}_{\mathcal{F}c}(m, n)$:
feeding the digitwise sum of the two rows of $\mathrm{rep}_{\mathcal{F}c}(m, n)$ into $\mathcal{T}$
outputs a binary word of $\mathcal{F}c$-value $m + n$. -/
theorem valFc_modifiedBerstelAdder_repFcZ2 (p : ℤ × ℤ) :
    valFc (modifiedBerstelAdder.output (List.zipWith digitAdd (repFcZ2 p).1 (repFcZ2 p).2) ++
        modifiedBerstelAdder.extraOutput (List.zipWith digitAdd (repFcZ2 p).1 (repFcZ2 p).2)) =
      p.1 + p.2 := by
  have hzip : List.zipWith digitAdd (repFcZ2 p).1 (repFcZ2 p).2 = sumF (repFc p.1) (repFc p.2) := by
    rw [repFcZ2_def]; rfl
  rw [hzip]
  exact valFc_modifiedBerstelAdder_sumF_repFc p.1 p.2

/-! ### 4. Worked computations and short-word verification for $\mathcal{T}$ -/

/-- Feeding $u = 2220121$ into the modified Berstel adder $\mathcal{T}$ yields
$\mathcal{T}_{\mathrm{last}}(u) = \mathtt{100}.5$, $\mathcal{T}(u) = 110110$,
$\mathcal{T}_{\downarrow}(u) = 100$, and
$\mathrm{val}_{\mathcal{F}c}(2220121) = 24 = \mathrm{val}_{\mathcal{F}c}(110110100)$. -/
theorem example_Tcal_addition :
    let u : List (Fin 3) := [2, 2, 2, 0, 1, 2, 1]
    modifiedBerstelAdder.lastState u = .berstel .s100_5 ∧
      modifiedBerstelAdder.output u = [1, 1, 0, 1, 1, 0] ∧
      modifiedBerstelAdder.extraOutput u = [1, 0, 0] ∧
      valFc u = 24 ∧
      valFc (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u) = 24 := by
  decide

/-- Step-by-step state and output trace of $\mathcal{T}$ on $u = 2220121$:
$\mathtt{start} \xrightarrow{2/\varepsilon} 100.6 \xrightarrow{2/1} 100.5 \xrightarrow{2/1} 010.4
\xrightarrow{0/0} 101.6 \xrightarrow{1/1} 010.4 \xrightarrow{2/1} 001.2
\xrightarrow{1/0} 100.5$. -/
theorem example_Tcal_addition_trace :
    modifiedBerstelAdder.init = .start ∧
      (modifiedBerstelDelta .start 2, modifiedBerstelEta .start 2) = (.berstel .s100_6, []) ∧
      (modifiedBerstelDelta (.berstel .s100_6) 2,
          modifiedBerstelEta (.berstel .s100_6) 2) = (.berstel .s100_5, [1]) ∧
      (modifiedBerstelDelta (.berstel .s100_5) 2,
          modifiedBerstelEta (.berstel .s100_5) 2) = (.berstel .s010_4, [1]) ∧
      (modifiedBerstelDelta (.berstel .s010_4) 0,
          modifiedBerstelEta (.berstel .s010_4) 0) = (.berstel .s101_6, [0]) ∧
      (modifiedBerstelDelta (.berstel .s101_6) 1,
          modifiedBerstelEta (.berstel .s101_6) 1) = (.berstel .s010_4, [1]) ∧
      (modifiedBerstelDelta (.berstel .s010_4) 2,
          modifiedBerstelEta (.berstel .s010_4) 2) = (.berstel .s001_2, [1]) ∧
      (modifiedBerstelDelta (.berstel .s001_2) 1,
          modifiedBerstelEta (.berstel .s001_2) 1) = (.berstel .s100_5, [0]) := by
  decide

/-- Computing $(-1) + (-9) = -10$ in the modified Berstel adder $\mathcal{T}$ from
$\mathrm{rep}_{\mathcal{F}c}(-1) = 1$ and $\mathrm{rep}_{\mathcal{F}c}(-9) = 1000101$ via padded
words $1010101$ and $1000101$ and digitwise sum $u = 2010202$ yields
$\mathcal{T}_{\mathrm{last}}(u) = \mathtt{100}.6$, $\mathcal{T}(u) = 100110$,
$\mathcal{T}_{\downarrow}(u) = 100$, and
$\mathrm{val}_{\mathcal{F}c}(2010202) = -10 = \mathrm{val}_{\mathcal{F}c}(100110100)$. -/
theorem example_Tcal_addition_2 :
    let w1 : List (Fin 2) := [1, 0, 1, 0, 1, 0, 1]
    let w2 : List (Fin 2) := [1, 0, 0, 0, 1, 0, 1]
    let u : List (Fin 3) := [2, 0, 1, 0, 2, 0, 2]
    repFc (-1) = [1] ∧
      repFc (-9) = w2 ∧
      repFcZ2 (-1, -9) = (w1, w2) ∧
      valFc w1 = -1 ∧
      valFc w2 = -9 ∧
      sumF [1] w2 = u ∧
      modifiedBerstelAdder.lastState u = .berstel .s100_6 ∧
      modifiedBerstelAdder.output u = [1, 0, 0, 1, 1, 0] ∧
      modifiedBerstelAdder.extraOutput u = [1, 0, 0] ∧
      valFc u = -10 ∧
      valFc (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u) = -10 := by
  have hm9 : repFc (-9) = [1, 0, 0, 0, 1, 0, 1] := by
    have hmem : ([1, 0, 0, 0, 1, 0, 1] : List (Fin 2)) ∈ fibComplLang := by decide
    simpa using repFc_valFc hmem
  refine ⟨repFc_neg_one, hm9, ?_, ?_⟩
  · rw [repFcZ2_def, repFc_neg_one, hm9]; decide
  · decide

/-- Step-by-step state and output trace of $\mathcal{T}$ on $u = 2010202$:
$\mathtt{start} \xrightarrow{2/\varepsilon} 100.6 \xrightarrow{0/1} 001.1 \xrightarrow{1/0} 010.4
\xrightarrow{0/0} 101.6 \xrightarrow{2/1} 100.6 \xrightarrow{0/1} 001.1
\xrightarrow{2/0} 100.6$. -/
theorem example_Tcal_addition_2_trace :
    modifiedBerstelAdder.init = .start ∧
      (modifiedBerstelDelta .start 2, modifiedBerstelEta .start 2) = (.berstel .s100_6, []) ∧
      (modifiedBerstelDelta (.berstel .s100_6) 0,
          modifiedBerstelEta (.berstel .s100_6) 0) = (.berstel .s001_1, [1]) ∧
      (modifiedBerstelDelta (.berstel .s001_1) 1,
          modifiedBerstelEta (.berstel .s001_1) 1) = (.berstel .s010_4, [0]) ∧
      (modifiedBerstelDelta (.berstel .s010_4) 0,
          modifiedBerstelEta (.berstel .s010_4) 0) = (.berstel .s101_6, [0]) ∧
      (modifiedBerstelDelta (.berstel .s101_6) 2,
          modifiedBerstelEta (.berstel .s101_6) 2) = (.berstel .s100_6, [1]) ∧
      (modifiedBerstelDelta (.berstel .s100_6) 0,
          modifiedBerstelEta (.berstel .s100_6) 0) = (.berstel .s001_1, [1]) ∧
      (modifiedBerstelDelta (.berstel .s001_1) 2,
          modifiedBerstelEta (.berstel .s001_1) 2) = (.berstel .s100_6, [0]) := by
  decide

private def ternaryWordsOfLen : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (ternaryWordsOfLen n).flatMap fun w ↦ [(0 : Fin 3) :: w, 1 :: w, 2 :: w]

private theorem mem_ternaryWordsOfLen (u : List (Fin 3)) : u ∈ ternaryWordsOfLen u.length := by
  induction u with
  | nil => simp [ternaryWordsOfLen]
  | cons a u ih =>
    simp only [List.length_cons, ternaryWordsOfLen, List.mem_flatMap]
    exact ⟨u, ih, by fin_cases a <;> simp⟩

private theorem table_modifiedBerstelAdder_aux :
    ∀ k ∈ ([1, 2, 3] : List ℕ), ∀ u ∈ ternaryWordsOfLen k,
      (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u).length =
          u.length + 2 ∧
        valFc u = valFc (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u) := by
  decide

/-- Exhaustive finite verification that the modified Berstel adder $\mathcal{T}$ outputs words of
length $|u| + 2$ and preserves $\mathrm{val}_{\mathcal{F}c}$ across all $39$ nonempty ternary words
of length at most $3$. -/
theorem table_modifiedBerstelAdder_le_three {u : List (Fin 3)} (hu1 : 1 ≤ u.length)
    (hu3 : u.length ≤ 3) :
    (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u).length =
        u.length + 2 ∧
      valFc u = valFc (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u) := by
  have hk : u.length ∈ ([1, 2, 3] : List ℕ) := by simp; omega
  exact table_modifiedBerstelAdder_aux u.length hk u (mem_ternaryWordsOfLen u)

/-- Explicit 39-row specification `(u, T(u), T_↓(u), valFc(u))` for all nonempty ternary words
$u \in \Delta^+$ of length at most $3$. -/
@[expose] def table3ModifiedBerstelRows :
    List (List (Fin 3) × List (Fin 2) × List (Fin 2) × ℤ) :=
  [ ([0], [], [0, 0, 0], 0),
    ([1], [], [1, 0, 1], -1),
    ([2], [], [1, 0, 0], -2),
    ([0, 0], [0], [0, 0, 0], 0),
    ([0, 1], [0], [0, 0, 1], 1),
    ([0, 2], [0], [0, 1, 0], 2),
    ([1, 0], [1], [0, 1, 0], -1),
    ([1, 1], [1], [1, 0, 0], 0),
    ([1, 2], [1], [1, 0, 1], 1),
    ([2, 0], [1], [0, 0, 1], -2),
    ([2, 1], [1], [0, 1, 0], -1),
    ([2, 2], [1], [1, 0, 0], 0),
    ([0, 0, 0], [0, 0], [0, 0, 0], 0),
    ([0, 0, 1], [0, 0], [0, 0, 1], 1),
    ([0, 0, 2], [0, 0], [0, 1, 0], 2),
    ([0, 1, 0], [0, 0], [0, 1, 0], 2),
    ([0, 1, 1], [0, 0], [1, 0, 0], 3),
    ([0, 1, 2], [0, 0], [1, 0, 1], 4),
    ([0, 2, 0], [0, 0], [1, 0, 1], 4),
    ([0, 2, 1], [0, 1], [0, 0, 0], 5),
    ([0, 2, 2], [0, 1], [0, 0, 1], 6),
    ([1, 0, 0], [1, 0], [1, 0, 0], -2),
    ([1, 0, 1], [1, 0], [1, 0, 1], -1),
    ([1, 0, 2], [1, 1], [0, 0, 0], 0),
    ([1, 1, 0], [1, 1], [0, 0, 0], 0),
    ([1, 1, 1], [1, 1], [0, 0, 1], 1),
    ([1, 1, 2], [1, 1], [0, 1, 0], 2),
    ([1, 2, 0], [1, 1], [0, 1, 0], 2),
    ([1, 2, 1], [1, 1], [1, 0, 0], 3),
    ([1, 2, 2], [1, 1], [1, 0, 1], 4),
    ([2, 0, 0], [1, 0], [0, 0, 1], -4),
    ([2, 0, 1], [1, 0], [0, 1, 0], -3),
    ([2, 0, 2], [1, 0], [1, 0, 0], -2),
    ([2, 1, 0], [1, 0], [1, 0, 0], -2),
    ([2, 1, 1], [1, 0], [1, 0, 1], -1),
    ([2, 1, 2], [1, 1], [0, 0, 0], 0),
    ([2, 2, 0], [1, 1], [0, 0, 0], 0),
    ([2, 2, 1], [1, 1], [0, 0, 1], 1),
    ([2, 2, 2], [1, 1], [0, 1, 0], 2) ]

/-- Exhaustive verification of all $39$ rows of Table 3 for $\mathcal{T}$: every row
`(u, out, extra, val)` satisfies `modifiedBerstelAdder.output u = out`,
`modifiedBerstelAdder.extraOutput u = extra`, `valFc u = val`, and
`valFc (modifiedBerstelAdder.output u ++ modifiedBerstelAdder.extraOutput u) = val`, and the $39$
rows cover all nonempty ternary words `u` with `1 ≤ u.length ≤ 3`. -/
theorem table3_modifiedBerstelAdder_all :
    table3ModifiedBerstelRows.length = 39 ∧
      (∀ r ∈ table3ModifiedBerstelRows,
        modifiedBerstelAdder.output r.1 = r.2.1 ∧
          modifiedBerstelAdder.extraOutput r.1 = r.2.2.1 ∧
          valFc r.1 = r.2.2.2 ∧
          valFc (modifiedBerstelAdder.output r.1 ++ modifiedBerstelAdder.extraOutput r.1) =
            r.2.2.2) ∧
      (∀ u : List (Fin 3), 1 ≤ u.length → u.length ≤ 3 →
        ∃ r ∈ table3ModifiedBerstelRows, r.1 = u) := by
  refine ⟨by decide, by decide, fun u hu1 hu3 ↦ ?_⟩
  have hcov : ∀ k ∈ ([1, 2, 3] : List ℕ), ∀ w ∈ ternaryWordsOfLen k,
      w ∈ table3ModifiedBerstelRows.map Prod.fst := by decide
  have hk : u.length ∈ ([1, 2, 3] : List ℕ) := by simp; omega
  rcases List.mem_map.mp (hcov u.length hk u (mem_ternaryWordsOfLen u)) with ⟨r, hr, hru⟩
  exact ⟨r, hr, hru⟩

/-- Explicit evaluation of $\mathcal{T}(u)$, $\mathcal{T}_{\downarrow}(u)$, and
$\mathrm{val}_{\mathcal{F}c}(u)$ on representative nonempty ternary words of lengths $1$, $2$, and
$3$. -/
theorem example_table3_spot_checks :
    (modifiedBerstelAdder.output [0], modifiedBerstelAdder.extraOutput [0],
        valFc ([0] : List (Fin 3))) = ([], [0, 0, 0], 0) ∧
      (modifiedBerstelAdder.output [1], modifiedBerstelAdder.extraOutput [1],
          valFc ([1] : List (Fin 3))) = ([], [1, 0, 1], -1) ∧
      (modifiedBerstelAdder.output [2], modifiedBerstelAdder.extraOutput [2],
          valFc ([2] : List (Fin 3))) = ([], [1, 0, 0], -2) ∧
      (modifiedBerstelAdder.output [1, 0], modifiedBerstelAdder.extraOutput [1, 0],
          valFc ([1, 0] : List (Fin 3))) = ([1], [0, 1, 0], -1) ∧
      (modifiedBerstelAdder.output [2, 0], modifiedBerstelAdder.extraOutput [2, 0],
          valFc ([2, 0] : List (Fin 3))) = ([1], [0, 0, 1], -2) ∧
      (modifiedBerstelAdder.output [1, 0, 2], modifiedBerstelAdder.extraOutput [1, 0, 2],
          valFc ([1, 0, 2] : List (Fin 3))) = ([1, 1], [0, 0, 0], 0) ∧
      (modifiedBerstelAdder.output [2, 0, 0], modifiedBerstelAdder.extraOutput [2, 0, 0],
          valFc ([2, 0, 0] : List (Fin 3))) = ([1, 0], [0, 0, 1], -4) ∧
      (modifiedBerstelAdder.output [2, 2, 2], modifiedBerstelAdder.extraOutput [2, 2, 2],
          valFc ([2, 2, 2] : List (Fin 3))) = ([1, 1], [0, 1, 0], 2) := by
  decide

end Papers.arxiv_2205_02574
