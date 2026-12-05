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

public import Papers.arxiv_2205_02574.Basic
public import Mathlib.Data.List.Shortlex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Valuations, Neutral Prefixes, Padding, Languages, and Orders for $\mathcal{F}c$

This module formalizes the Fibonacci valuation $\mathrm{val}_{\mathcal{F}}$, the Fibonacci
complement valuation $\mathrm{val}_{\mathcal{F}c}$, neutral prefixes $p_w \in \{00, 10\}$, the
length-equalizing padding operator $\mathrm{pad}$, digitwise word addition $\mathrm{sum}$, the
canonical languages $S$, $D$, and $\mathcal{S}$, and the total word orders $<_{\mathrm{rad}}$,
$<_{\mathrm{rev}}$, and $\prec$ from Labbé and Lepšová's paper (`arXiv:2205.02574v5`).

## Main declarations

* `Papers.arxiv_2205_02574.valF`, `Papers.arxiv_2205_02574.valFc`: unsigned Fibonacci valuation
  $\mathrm{val}_{\mathcal{F}}(w) = \sum_{i=0}^{k-1} w_i F_i$ and Fibonacci complement valuation
  $\mathrm{val}_{\mathcal{F}c}(w) = \sum_{i=0}^{k-1} w_i F_i - w_{k-1} F_k$, polymorphic over any
  digit alphabet `Fin n`, with explicit index-sum identities `valF_eq_sum_fin` and
  `valFc_eq_sum_fin`.
* `Papers.arxiv_2205_02574.lem_neutral_prefix`, `Papers.arxiv_2205_02574.lem_neutral_prefix_2`,
  `Papers.arxiv_2205_02574.neutralPrefix`, `Papers.arxiv_2205_02574.padTo`,
  `Papers.arxiv_2205_02574.pad`, `Papers.arxiv_2205_02574.sumF`: neutral-prefix invariance
  ($\mathrm{val}_{\mathcal{F}c}(a 0 a v) = \mathrm{val}_{\mathcal{F}c}(a v)$), length-equalizing
  padding on odd-length binary words, and digitwise word addition into $\Delta = \{0, 1, 2\}$.
* `Papers.arxiv_2205_02574.zeckendorfLang`, `Papers.arxiv_2205_02574.fibComplLang`,
  `Papers.arxiv_2205_02574.berstelStateWords`: the Zeckendorf language $S$, the Fibonacci
  complement language $D$, and the five-element state-word set $\mathcal{S}$.
* `Papers.arxiv_2205_02574.radixLt`, `Papers.arxiv_2205_02574.revRadixLt`,
  `Papers.arxiv_2205_02574.fibComplLt`: radix order $<_{\mathrm{rad}}$ (via `List.Shortlex`),
  reversed-radix order $<_{\mathrm{rev}}$, and the signed total order $\prec$ on nonempty binary
  words.

## Source correspondence

* `main.tex` (`arXiv:2205.02574v5`):
  * Section 1, Equation `\label{eq:val-Fcal}` & Section 2, Equation `\label{eq:valFc-vs-valF}` —
    `valF`, `valF_eq_sum_fin`, `valFc`, `valFc_eq_sum_fin`, `valFc_cons_simplified`,
    `eq_valFc_vs_valF`
  * Section 2, Lemma 2.1 — `valFc_zero_zero_zero_cons`,
    `valFc_one_zero_one_cons`, `lem_neutral_prefix`
  * Section 2, Definition 2.2 — `neutralPrefix`,
    `valFc_neutralPrefix_append`
  * Section 2, Definition 2.5 (Pad function) — `padTo`, `pad`, `valFc_padTo`, `length_padTo`,
    `length_pad_fst`, `length_pad_snd`
  * Section 2, Definition 2.7 — `digitAdd`, `sumF`, `valFc_sumF`,
    `length_sumF`
  * Section 2, Lemma 2.8 — `valFc_a_zero_a_cons`,
    `lem_neutral_prefix_2`
  * Section 1, Section 2, Section 3, Section 5, &
    Section 6 — `zeckendorfLang`, `fibComplLang`, `berstelStateWords`, `berstelStateWords_eq`
  * Section 5, Subsection 5.1 & Section 5, Definition 5.6 — `radixLt`,
    `revRadixLt`, `fibComplLt`
-/

public section

namespace Papers.arxiv_2205_02574

/-! ### 1. Fibonacci valuation `valF` and Fibonacci's complement valuation `valFc` -/

/-- Unsigned Fibonacci valuation $\mathrm{val}_{\mathcal{F}}(w) = \sum_{i=0}^{k-1} w_i F_i$ of a
most-significant-digit-first word $w = w_{k-1} \cdots w_0 \in \{0, \dots, n-1\}^k$. -/
@[expose] def valF {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | a :: w => a.val * fibSeq w.length + valF w

/-- Definitional unfolding of `valF`. -/
theorem valF_def {n : ℕ} (w : List (Fin n)) :
    valF w = match w with
      | [] => 0
      | a :: w => a.val * fibSeq w.length + valF w := by
  cases w <;> rfl

/-- Unsigned Fibonacci valuation of the empty word. -/
@[simp, grind =]
theorem valF_nil {n : ℕ} : valF ([] : List (Fin n)) = 0 :=
  rfl

/-- Unsigned Fibonacci valuation on `a :: w`. -/
@[simp, grind =]
theorem valF_cons {n : ℕ} (a : Fin n) (w : List (Fin n)) :
    valF (a :: w) = a.val * fibSeq w.length + valF w :=
  rfl

/-- Explicit index-sum formula $\mathrm{val}_{\mathcal{F}}(w) = \sum_{i=0}^{k-1} w_i F_i$ where
$w_i$ is entry `w[w.length - 1 - i]` from the right of $w = w_{k-1} \cdots w_0$. -/
theorem valF_eq_sum_fin {n : ℕ} (w : List (Fin n)) :
    valF w = ∑ i : Fin w.length, (w[w.length - 1 - (i : ℕ)]'(by omega)).val * fibSeq (i : ℕ) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [valF_cons, ih]
    change a.val * fibSeq u.length +
        ∑ i : Fin u.length, (u[u.length - 1 - (i : ℕ)]'(by omega)).val * fibSeq (i : ℕ) =
      ∑ i : Fin (u.length + 1),
        ((a :: u)[(a :: u).length - 1 - (i : ℕ)]'(by
          have := i.isLt; simp only [List.length_cons]; omega)).val * fibSeq (i : ℕ)
    rw [Fin.sum_univ_castSucc]
    have hlast :
        ((a :: u)[(a :: u).length - 1 - (Fin.last u.length : ℕ)]'(by simp)).val *
            fibSeq (Fin.last u.length : ℕ) =
          a.val * fibSeq u.length := by
      simp
    have hinit :
        (∑ i : Fin u.length,
            ((a :: u)[(a :: u).length - 1 - (i.castSucc : ℕ)]'(by
              have := i.isLt; simp only [List.length_cons, Fin.val_castSucc]; omega)).val *
              fibSeq (i.castSucc : ℕ)) =
          ∑ i : Fin u.length, (u[u.length - 1 - (i : ℕ)]'(by omega)).val * fibSeq (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (a :: u).length - 1 - (i : ℕ) = (u.length - 1 - (i : ℕ)) + 1 := by
        simp only [List.length_cons]
        omega
      simp only [Fin.val_castSucc, hidx, List.getElem_cons_succ]
    rw [hinit, hlast, Nat.add_comm]

/-- Prepending a leading zero leaves `valF` unchanged. -/
@[grind =]
theorem valF_zero_cons {n : ℕ} [NeZero n] (w : List (Fin n)) :
    valF ((0 : Fin n) :: w) = valF w := by
  simp [valF]

/-- Unsigned Fibonacci valuation of a single digit `[a]` is `a.val`. -/
@[grind =]
theorem valF_singleton {n : ℕ} (a : Fin n) : valF [a] = a.val := by
  simp [valF]

/-- A word of all zeros has unsigned Fibonacci valuation `0`. -/
@[simp]
theorem valF_replicate_zero {n : ℕ} [NeZero n] (m : ℕ) :
    valF (List.replicate m (0 : Fin n)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

/-- Prepending `m` leading zeros leaves `valF` unchanged. -/
@[simp]
theorem valF_replicate_zero_append {n : ℕ} [NeZero n] (m : ℕ) (w : List (Fin n)) :
    valF (List.replicate m (0 : Fin n) ++ w) = valF w := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

/-- Embedding a binary word into the ternary alphabet via `Fin.castSucc` preserves `valF`. -/
@[simp]
theorem valF_map_castSucc (w : List (Fin 2)) :
    valF (w.map Fin.castSucc) = valF w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [valF, ih]

/-- Splitting `valF (w ++ s)` into a zero-padded prefix contribution and the suffix valuation
`valF s`. -/
theorem valF_append_zeros_add {n : ℕ} [NeZero n] (w s : List (Fin n)) :
    valF (w ++ s) = valF (w ++ List.replicate s.length (0 : Fin n)) + valF s := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.cons_append, valF_cons, List.length_append, List.length_replicate, ih]
    omega

/-- Appending a single trailing digit `a` satisfies
`valF (w ++ [a]) = valF (w ++ [0]) + a.val`. -/
theorem valF_snoc {n : ℕ} [NeZero n] (w : List (Fin n)) (a : Fin n) :
    valF (w ++ [a]) = valF (w ++ [0]) + a.val := by
  simpa using valF_append_zeros_add w [a]

/-- Shifting a word left by two zero digits satisfies
`valF (w ++ [0, 0]) = valF (w ++ [0]) + valF w`. -/
theorem valF_snoc_zero_zero {n : ℕ} [NeZero n] (w : List (Fin n)) :
    valF (w ++ [0, 0]) = valF (w ++ [0]) + valF w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.cons_append, valF_cons, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add]
    rw [show w.length + (1 + 1) = w.length + 2 from rfl, fibSeq_add_two, Nat.left_distrib, ih]
    omega

/-- Recurrence for appending two trailing digits `b` and `a`:
`valF (w ++ [b, a]) = valF (w ++ [b]) + valF w + b.val + a.val`. -/
theorem valF_snoc_snoc {n : ℕ} [NeZero n] (w : List (Fin n)) (b a : Fin n) :
    valF (w ++ [b, a]) = valF (w ++ [b]) + valF w + b.val + a.val := by
  have h1 := valF_append_zeros_add w [b, a]
  have h2 := valF_snoc w b
  have h3 := valF_snoc_zero_zero w
  have hba : valF [b, a] = 2 * b.val + a.val := by
    simp [valF]
    omega
  simp only [List.length_cons, List.length_nil, List.replicate] at h1
  omega

/-- Fibonacci's complement valuation
$\mathrm{val}_{\mathcal{F}c}(w) = \sum_{i=0}^{k-1} w_i F_i - w_{k-1} F_k$ of a
most-significant-digit-first word $w = w_{k-1} \cdots w_0 \in \{0, \dots, n-1\}^k$. -/
@[expose] def valFc {n : ℕ} : List (Fin n) → ℤ
  | [] => 0
  | a :: w => (valF (a :: w) : ℤ) - (a.val : ℤ) * (fibSeq (w.length + 1) : ℤ)

/-- Definitional unfolding of `valFc`. -/
theorem valFc_def {n : ℕ} (w : List (Fin n)) :
    valFc w = match w with
      | [] => 0
      | a :: w => (valF (a :: w) : ℤ) - (a.val : ℤ) * (fibSeq (w.length + 1) : ℤ) := by
  cases w <;> rfl

/-- Fibonacci's complement valuation of the empty word. -/
@[simp, grind =]
theorem valFc_nil {n : ℕ} : valFc ([] : List (Fin n)) = 0 :=
  rfl

/-- Fibonacci's complement valuation on `a :: w`. -/
@[simp, grind =]
theorem valFc_cons {n : ℕ} (a : Fin n) (w : List (Fin n)) :
    valFc (a :: w) =
      (a.val : ℤ) * (fibSeq w.length : ℤ) + (valF w : ℤ) -
        (a.val : ℤ) * (fibSeq (w.length + 1) : ℤ) := by
  simp [valFc, valF_cons, add_sub_assoc]

/-- Explicit index-sum formula
$\mathrm{val}_{\mathcal{F}c}(w) = \sum_{i=0}^{k-1} w_i F_i - w_{k-1} F_k$ matching the defining
display for any nonempty word $w = w_{k-1} \cdots w_0$ of length $k = |w|$. -/
theorem valFc_eq_sum_fin {n : ℕ} {w : List (Fin n)} (hw : w ≠ []) :
    valFc w =
      (∑ i : Fin w.length,
          ((w[w.length - 1 - (i : ℕ)]'(by omega)).val : ℤ) * (fibSeq (i : ℕ) : ℤ)) -
        ((w[0]'(List.length_pos_iff.mpr hw)).val : ℤ) * (fibSeq w.length : ℤ) := by
  cases w with
  | nil => contradiction
  | cons a u =>
    simp only [valFc, valF_eq_sum_fin (a :: u), Nat.cast_sum, Nat.cast_mul, List.length_cons,
      List.getElem_cons_zero]

/-- For a word beginning with `0`, `valFc (0 :: w)` agrees with `(valF w : ℤ)`. -/
@[grind =]
theorem valFc_zero_cons {n : ℕ} [NeZero n] (w : List (Fin n)) :
    valFc ((0 : Fin n) :: w) = (valF w : ℤ) := by
  simp [valFc]

/-- Fibonacci's complement valuation of a single digit `[a]` is `-(a.val : ℤ)`. -/
@[grind =]
theorem valFc_singleton {n : ℕ} (a : Fin n) : valFc [a] = -(a.val : ℤ) := by
  simp only [valFc_cons, List.length_nil, Nat.zero_add, fibSeq_zero, valF_nil, fibSeq_one]
  push_cast
  ring

/-- Embedding a binary word into the ternary alphabet via `Fin.castSucc` preserves `valFc`. -/
@[simp]
theorem valFc_map_castSucc (w : List (Fin 2)) :
    valFc (w.map Fin.castSucc) = valFc w := by
  cases w with
  | nil => rfl
  | cons a w => simp [valFc, valF_cons, valF_map_castSucc]

/-- Simplified Fibonacci's complement formula
$\mathrm{val}_{\mathcal{F}c}(a w) = \mathrm{val}_{\mathcal{F}}(w) - a F_{|w|-1}$ using the
two-sided integer Fibonacci sequence `fibInt`. -/
theorem valFc_cons_simplified {n : ℕ} (a : Fin n) (w : List (Fin n)) :
    valFc (a :: w) = (valF w : ℤ) - (a.val : ℤ) * fibInt ((w.length : ℤ) - 1) := by
  have hrec := fibInt_add_two ((w.length : ℤ) - 1)
  rw [show (w.length : ℤ) - 1 + 2 = ((w.length + 1 : ℕ) : ℤ) by omega,
    show (w.length : ℤ) - 1 + 1 = (w.length : ℤ) by omega,
    fibInt_natCast (w.length + 1), fibInt_natCast w.length] at hrec
  rw [valFc_cons, hrec]
  ring

/-- Relation $\mathrm{val}_{\mathcal{F}c}(w) = \mathrm{val}_{\mathcal{F}}(w) - w_{k-1} F_k$ between
the Fibonacci's complement valuation and the unsigned Fibonacci valuation for any nonempty word
$w$ of length $k = |w|$. -/
theorem eq_valFc_vs_valF {n : ℕ} {w : List (Fin n)} (hw : w ≠ []) :
    valFc w = (valF w : ℤ) - ((w.head hw).val : ℤ) * (fibSeq w.length : ℤ) := by
  cases w with
  | nil => contradiction
  | cons a v => rfl

/-! ### 2. Neutral prefixes, padding, and word addition -/

/-- General neutral-prefix identity $\mathrm{val}_{\mathcal{F}c}(a 0 a v) =
\mathrm{val}_{\mathcal{F}c}(a v)$ over any digit alphabet `Fin n` with `NeZero n`. -/
theorem valFc_a_zero_a_cons {n : ℕ} [NeZero n] (v : List (Fin n)) (a : Fin n) :
    valFc (a :: (0 : Fin n) :: a :: v) = valFc (a :: v) := by
  have h1 : (fibSeq (v.length + 3) : ℤ) =
      (fibSeq (v.length + 2) : ℤ) + (fibSeq (v.length + 1) : ℤ) := by
    exact_mod_cast fibSeq_add_two (v.length + 1)
  simp only [valFc_cons, valF_cons, List.length_cons, Fin.val_zero, zero_mul, zero_add,
    Nat.cast_add, Nat.cast_mul]
  rw [show v.length + 1 + 1 + 1 = v.length + 3 from rfl,
    show v.length + 1 + 1 = v.length + 2 from rfl, h1]
  ring

/-- Binary neutral-prefix identity $\mathrm{val}_{\mathcal{F}c}(000w) =
\mathrm{val}_{\mathcal{F}c}(0w)$. -/
theorem valFc_zero_zero_zero_cons (w : List (Fin 2)) :
    valFc ((0 : Fin 2) :: 0 :: 0 :: w) = valFc (0 :: w) :=
  valFc_a_zero_a_cons w 0

/-- Binary neutral-prefix identity $\mathrm{val}_{\mathcal{F}c}(101w) =
\mathrm{val}_{\mathcal{F}c}(1w)$. -/
theorem valFc_one_zero_one_cons (w : List (Fin 2)) :
    valFc ((1 : Fin 2) :: 0 :: 1 :: w) = valFc (1 :: w) :=
  valFc_a_zero_a_cons w 1

/-- Both binary neutral prefixes $00$ (before $0w$) and $10$ (before $1w$) preserve the
Fibonacci's complement valuation $\mathrm{val}_{\mathcal{F}c}$. -/
theorem lem_neutral_prefix (w : List (Fin 2)) :
    valFc ((0 : Fin 2) :: 0 :: 0 :: w) = valFc (0 :: w) ∧
      valFc ((1 : Fin 2) :: 0 :: 1 :: w) = valFc (1 :: w) :=
  ⟨valFc_zero_zero_zero_cons w, valFc_one_zero_one_cons w⟩

/-- Ternary neutral-prefix identity $\mathrm{val}_{\mathcal{F}c}(a 0 a v) =
\mathrm{val}_{\mathcal{F}c}(a v)$ for all $v \in \Delta^*$ and $a \in \Delta = \{0, 1, 2\}$. -/
theorem lem_neutral_prefix_2 (v : List (Fin 3)) (a : Fin 3) :
    valFc (a :: 0 :: a :: v) = valFc (a :: v) :=
  valFc_a_zero_a_cons v a

/-- The neutral prefix $p_w \in \{00, 10\}$ of a binary word $w \in \Sigma^*$: $p_w = 00$ if
$w \in 0\Sigma^*$, $p_w = 10$ if $w \in 1\Sigma^*$, and $p_\varepsilon = \varepsilon$. -/
@[expose] def neutralPrefix : List (Fin 2) → List (Fin 2)
  | [] => []
  | a :: _ => if a = 0 then [0, 0] else [1, 0]

/-- Definitional unfolding of `neutralPrefix`. -/
theorem neutralPrefix_def (w : List (Fin 2)) :
    neutralPrefix w = match w with
      | [] => []
      | a :: _ => if a = 0 then [0, 0] else [1, 0] := by
  cases w <;> rfl

/-- Neutral prefix of the empty word. -/
@[simp]
theorem neutralPrefix_nil : neutralPrefix [] = [] :=
  rfl

/-- Neutral prefix of a word starting with `0` is `[0, 0]`. -/
@[simp]
theorem neutralPrefix_zero_cons (w : List (Fin 2)) :
    neutralPrefix ((0 : Fin 2) :: w) = [0, 0] :=
  rfl

/-- Neutral prefix of a word starting with `1` is `[1, 0]`. -/
@[simp]
theorem neutralPrefix_one_cons (w : List (Fin 2)) :
    neutralPrefix ((1 : Fin 2) :: w) = [1, 0] :=
  rfl

/-- The neutral prefix of any nonempty binary word has length `2`. -/
theorem length_neutralPrefix_of_ne_nil {w : List (Fin 2)} (hw : w ≠ []) :
    (neutralPrefix w).length = 2 := by
  cases w with
  | nil => contradiction
  | cons a _ => fin_cases a <;> rfl

/-- Prepending `neutralPrefix w` to a binary word `w` preserves its leading digit (and hence its
neutral prefix). -/
@[simp]
theorem neutralPrefix_append_self (w : List (Fin 2)) :
    neutralPrefix (neutralPrefix w ++ w) = neutralPrefix w := by
  cases w with
  | nil => rfl
  | cons a _ => fin_cases a <;> rfl

/-- Prepending `neutralPrefix w` to a binary word `w` preserves its Fibonacci's complement
valuation $\mathrm{val}_{\mathcal{F}c}$. -/
@[simp]
theorem valFc_neutralPrefix_append (w : List (Fin 2)) :
    valFc (neutralPrefix w ++ w) = valFc w := by
  cases w with
  | nil => rfl
  | cons a v =>
    fin_cases a
    · exact valFc_zero_zero_zero_cons v
    · exact valFc_one_zero_one_cons v

/-- Iterated neutral-prefix padding $\mathrm{pad}_k(w) = p_w^{(k - |w|)/2} w$ that pads a binary
word $w$ to target length $k$ when $k \ge |w|$ and $k \equiv |w| \pmod 2$. -/
@[expose] def padTo (k : ℕ) (w : List (Fin 2)) : List (Fin 2) :=
  (List.replicate ((k - w.length) / 2) (neutralPrefix w)).flatten ++ w

/-- Definitional unfolding of `padTo`. -/
theorem padTo_def (k : ℕ) (w : List (Fin 2)) :
    padTo k w = (List.replicate ((k - w.length) / 2) (neutralPrefix w)).flatten ++ w :=
  rfl

/-- Helper lemma: prepending `m` copies of `neutralPrefix w` preserves `neutralPrefix`. -/
private theorem neutralPrefix_replicate_flatten_append (m : ℕ) (w : List (Fin 2)) :
    neutralPrefix ((List.replicate m (neutralPrefix w)).flatten ++ w) = neutralPrefix w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := neutralPrefix_append_self ((List.replicate m (neutralPrefix w)).flatten ++ w)
    rw [ih] at hstep
    rwa [List.replicate_succ, List.flatten_cons, List.append_assoc]

/-- Helper lemma: prepending `m` copies of `neutralPrefix w` preserves `valFc`. -/
private theorem valFc_replicate_neutralPrefix_flatten_append (m : ℕ) (w : List (Fin 2)) :
    valFc ((List.replicate m (neutralPrefix w)).flatten ++ w) = valFc w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := valFc_neutralPrefix_append ((List.replicate m (neutralPrefix w)).flatten ++ w)
    rw [neutralPrefix_replicate_flatten_append] at hstep
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, hstep, ih]

/-- Padding a binary word $w$ to target length $k$ via `padTo k w` preserves its Fibonacci's
complement valuation $\mathrm{val}_{\mathcal{F}c}$. -/
@[simp]
theorem valFc_padTo (k : ℕ) (w : List (Fin 2)) :
    valFc (padTo k w) = valFc w :=
  valFc_replicate_neutralPrefix_flatten_append ((k - w.length) / 2) w

/-- When $w$ and $k$ have odd length and $|w| \le k$, `padTo k w` has length $k$. -/
theorem length_padTo {w : List (Fin 2)} {k : ℕ} (hw : Odd w.length) (hk : Odd k)
    (hle : w.length ≤ k) : (padTo k w).length = k := by
  have hne : w ≠ [] := by
    rintro rfl
    simp at hw
  simp only [padTo, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul, length_neutralPrefix_of_ne_nil hne]
  rcases hw with ⟨a, ha⟩
  rcases hk with ⟨b, hb⟩
  omega

/-- Simultaneous padding operator $\mathrm{pad}(u, v) = (\mathrm{pad}_k(u), \mathrm{pad}_k(v))$
with $k = \max(|u|, |v|)$. -/
@[expose] def pad (u v : List (Fin 2)) : List (Fin 2) × List (Fin 2) :=
  let k := max u.length v.length
  (padTo k u, padTo k v)

/-- Definitional unfolding of `pad`. -/
theorem pad_def (u v : List (Fin 2)) :
    pad u v = (padTo (max u.length v.length) u, padTo (max u.length v.length) v) :=
  rfl

/-- `valFc` of the first component of `pad u v` equals `valFc u`. -/
@[simp]
theorem valFc_pad_fst (u v : List (Fin 2)) : valFc (pad u v).1 = valFc u :=
  valFc_padTo _ u

/-- `valFc` of the second component of `pad u v` equals `valFc v`. -/
@[simp]
theorem valFc_pad_snd (u v : List (Fin 2)) : valFc (pad u v).2 = valFc v :=
  valFc_padTo _ v

/-- For odd-length binary words $u, v$, the first component of `pad u v` has length
$\max(|u|, |v|)$. -/
theorem length_pad_fst {u v : List (Fin 2)} (hu : Odd u.length) (hv : Odd v.length) :
    (pad u v).1.length = max u.length v.length := by
  have hmax : Odd (max u.length v.length) := by
    rcases le_total u.length v.length with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact length_padTo hu hmax (le_max_left _ _)

/-- For odd-length binary words $u, v$, the second component of `pad u v` has length
$\max(|u|, |v|)$. -/
theorem length_pad_snd {u v : List (Fin 2)} (hu : Odd u.length) (hv : Odd v.length) :
    (pad u v).2.length = max u.length v.length := by
  have hmax : Odd (max u.length v.length) := by
    rcases le_total u.length v.length with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact length_padTo hv hmax (le_max_right _ _)

/-- Digitwise addition of two binary digits in $\Sigma = \{0, 1\}$ into the ternary alphabet
$\Delta = \{0, 1, 2\}$. -/
@[expose] def digitAdd (a b : Fin 2) : Fin 3 :=
  ⟨a.val + b.val, by omega⟩

/-- The underlying value of `digitAdd a b` is `a.val + b.val`. -/
@[simp, grind =]
theorem val_digitAdd (a b : Fin 2) : (digitAdd a b).val = a.val + b.val :=
  rfl

/-- Padded digitwise addition $\mathrm{sum}_{\mathcal{F}}(u, v) \in \Delta^*$ of two binary words
$u, v \in \Sigma^*$. -/
@[expose] def sumF (u v : List (Fin 2)) : List (Fin 3) :=
  let p := pad u v
  List.zipWith digitAdd p.1 p.2

/-- Definitional unfolding of `sumF`. -/
theorem sumF_def (u v : List (Fin 2)) :
    sumF u v = List.zipWith digitAdd (pad u v).1 (pad u v).2 :=
  rfl

/-- For equal-length binary words $u, v$, digitwise addition via `List.zipWith digitAdd` is
additive under the unsigned Fibonacci valuation `valF`. -/
theorem valF_zipWith_digitAdd {u v : List (Fin 2)} (h : u.length = v.length) :
    valF (List.zipWith digitAdd u v) = valF u + valF v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, valF_cons, val_digitAdd, List.length_zipWith, h,
        min_self, ih h]
      ring

/-- For equal-length binary words $u, v$, digitwise addition via `List.zipWith digitAdd` is
additive under the Fibonacci's complement valuation `valFc`. -/
theorem valFc_zipWith_digitAdd {u v : List (Fin 2)} (h : u.length = v.length) :
    valFc (List.zipWith digitAdd u v) = valFc u + valFc v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a u =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have hlen : u.length = v.length := by simpa using h
      have hvalF := valF_zipWith_digitAdd h
      simp only [List.zipWith_cons_cons, valFc, List.length_zipWith, hlen, min_self]
      rw [← List.zipWith_cons_cons, hvalF]
      simp only [val_digitAdd]
      push_cast
      ring

/-- For odd-length binary words $u, v \in \Sigma(\Sigma\Sigma)^*$, the padded digitwise sum
$\mathrm{sum}_{\mathcal{F}}(u, v)$ satisfies
$\mathrm{val}_{\mathcal{F}c}(\mathrm{sum}_{\mathcal{F}}(u, v)) =
\mathrm{val}_{\mathcal{F}c}(u) + \mathrm{val}_{\mathcal{F}c}(v)$. -/
theorem valFc_sumF {u v : List (Fin 2)} (hu : Odd u.length) (hv : Odd v.length) :
    valFc (sumF u v) = valFc u + valFc v := by
  have hlen : (pad u v).1.length = (pad u v).2.length := by
    rw [length_pad_fst hu hv, length_pad_snd hu hv]
  rw [sumF_def, valFc_zipWith_digitAdd hlen, valFc_pad_fst, valFc_pad_snd]

/-- For odd-length binary words $u, v \in \Sigma(\Sigma\Sigma)^*$, the padded digitwise sum
$\mathrm{sum}_{\mathcal{F}}(u, v)$ has length $\max(|u|, |v|)$. -/
theorem length_sumF {u v : List (Fin 2)} (hu : Odd u.length) (hv : Odd v.length) :
    (sumF u v).length = max u.length v.length := by
  rw [sumF_def, List.length_zipWith, length_pad_fst hu hv, length_pad_snd hu hv, min_self]

/-! ### 3. Numeration languages ($S$, $D$, $\mathcal{S}$) and word orders ($<_{\mathrm{rad}}$,
$<_{\mathrm{rev}}$, $\prec$) -/

/-- The classical Zeckendorf language
$S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$ of binary words without consecutive
ones and without a leading zero. -/
def zeckendorfLang : Set (List (Fin 2)) :=
  {w | ¬ [(1 : Fin 2), 1] <:+: w ∧ ¬ [(0 : Fin 2)] <+: w}

/-- Membership characterization for `zeckendorfLang`. -/
@[simp, grind =]
theorem mem_zeckendorfLang_iff {w : List (Fin 2)} :
    w ∈ zeckendorfLang ↔ ¬ [(1 : Fin 2), 1] <:+: w ∧ ¬ [(0 : Fin 2)] <+: w := by
  rfl

/-- Decidability of membership in `zeckendorfLang`. -/
instance instDecidableMemZeckendorfLang (w : List (Fin 2)) :
    Decidable (w ∈ zeckendorfLang) :=
  decidable_of_iff _ mem_zeckendorfLang_iff.symm

/-- The Fibonacci's complement language
$D = \Sigma(\Sigma\Sigma)^* \setminus (\Sigma^* 11 \Sigma^* \cup 000 \Sigma^* \cup 101 \Sigma^*)$
of odd-length binary words avoiding the factor $11$ and the neutral prefixes $000$ and $101$. -/
def fibComplLang : Set (List (Fin 2)) :=
  {w | Odd w.length ∧ ¬ [(1 : Fin 2), 1] <:+: w ∧ ¬ [(0 : Fin 2), 0, 0] <+: w ∧
    ¬ [(1 : Fin 2), 0, 1] <+: w}

/-- Membership characterization for `fibComplLang`. -/
@[simp, grind =]
theorem mem_fibComplLang_iff {w : List (Fin 2)} :
    w ∈ fibComplLang ↔
      Odd w.length ∧ ¬ [(1 : Fin 2), 1] <:+: w ∧ ¬ [(0 : Fin 2), 0, 0] <+: w ∧
        ¬ [(1 : Fin 2), 0, 1] <+: w := by
  rfl

/-- Decidability of membership in `fibComplLang`. -/
instance instDecidableMemFibComplLang (w : List (Fin 2)) :
    Decidable (w ∈ fibComplLang) :=
  decidable_of_iff _ mem_fibComplLang_iff.symm

/-- Every word in `fibComplLang` is nonempty. -/
theorem ne_nil_of_mem_fibComplLang {w : List (Fin 2)} (hw : w ∈ fibComplLang) : w ≠ [] := by
  rintro rfl
  exact Nat.not_odd_zero hw.1

/-- The five-element set $\mathcal{S} = \Sigma^3 \setminus \Sigma^* 11 \Sigma^*$ of binary words of
length $3$ without consecutive ones, indexing the states of Berstel's transducer. -/
def berstelStateWords : Set (List (Fin 2)) :=
  {w | w.length = 3 ∧ ¬ [(1 : Fin 2), 1] <:+: w}

/-- Membership characterization for `berstelStateWords`. -/
@[simp, grind =]
theorem mem_berstelStateWords_iff {w : List (Fin 2)} :
    w ∈ berstelStateWords ↔ w.length = 3 ∧ ¬ [(1 : Fin 2), 1] <:+: w := by
  rfl

/-- Decidability of membership in `berstelStateWords`. -/
instance instDecidableMemBerstelStateWords (w : List (Fin 2)) :
    Decidable (w ∈ berstelStateWords) :=
  decidable_of_iff _ mem_berstelStateWords_iff.symm

/-- Explicit enumeration of the five state words
$\mathcal{S} = \{000, 001, 010, 100, 101\}$. -/
theorem berstelStateWords_eq :
    berstelStateWords =
      ({[0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0], [1, 0, 1]} : Set (List (Fin 2))) := by
  ext w
  simp only [mem_berstelStateWords_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlen, hno⟩
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | w⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · revert hno
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    · simp at hlen
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Radix order $u <_{\mathrm{rad}} v$ on finite words, defined via Mathlib's `List.Shortlex`:
$|u| < |v|$, or $|u| = |v|$ and $u < v$ lexicographically. -/
@[expose] def radixLt {n : ℕ} (u v : List (Fin n)) : Prop :=
  List.Shortlex (· < ·) u v

/-- Definitional unfolding of `radixLt`. -/
@[simp, grind =]
theorem radixLt_iff {n : ℕ} (u v : List (Fin n)) :
    radixLt u v ↔ u.length < v.length ∨ (u.length = v.length ∧ u < v) :=
  List.shortlex_def

/-- Decidability of `radixLt`. -/
instance instDecidableRadixLt {n : ℕ} (u v : List (Fin n)) : Decidable (radixLt u v) :=
  decidable_of_iff _ (radixLt_iff u v).symm

/-- Irreflexivity of `radixLt`. -/
theorem radixLt_irrefl {n : ℕ} (u : List (Fin n)) : ¬ radixLt u u :=
  fun h ↦ asymm (r := List.Shortlex (· < ·)) h h

/-- Transitivity of `radixLt`. -/
theorem radixLt_trans {n : ℕ} {u v w : List (Fin n)} (huv : radixLt u v) (hvw : radixLt v w) :
    radixLt u w := by
  rw [radixLt_iff] at huv hvw ⊢
  rcases huv with huv | ⟨huv_len, huv_lex⟩ <;> rcases hvw with hvw | ⟨hvw_len, hvw_lex⟩
  · exact Or.inl (lt_trans huv hvw)
  · exact Or.inl (hvw_len ▸ huv)
  · exact Or.inl (huv_len.symm ▸ hvw)
  · exact Or.inr ⟨huv_len.trans hvw_len, lt_trans huv_lex hvw_lex⟩

/-- Trichotomy of `radixLt`. -/
theorem radixLt_trichotomous {n : ℕ} (u v : List (Fin n)) :
    radixLt u v ∨ u = v ∨ radixLt v u := by
  by_cases huv : radixLt u v
  · exact Or.inl huv
  · by_cases hvu : radixLt v u
    · exact Or.inr (Or.inr hvu)
    · exact Or.inr (Or.inl (Std.Trichotomous.trichotomous (r := List.Shortlex (· < ·)) u v huv hvu))

/-- Reversed-radix order $u <_{\mathrm{rev}} v$ on finite words: $|u| > |v|$, or $|u| = |v|$ and
$u < v$ lexicographically. -/
def revRadixLt {n : ℕ} (u v : List (Fin n)) : Prop :=
  v.length < u.length ∨ (u.length = v.length ∧ u < v)

/-- Definitional unfolding of `revRadixLt`. -/
@[simp, grind =]
theorem revRadixLt_iff {n : ℕ} (u v : List (Fin n)) :
    revRadixLt u v ↔ v.length < u.length ∨ (u.length = v.length ∧ u < v) := by
  rfl

/-- Decidability of `revRadixLt`. -/
instance instDecidableRevRadixLt {n : ℕ} (u v : List (Fin n)) :
    Decidable (revRadixLt u v) :=
  decidable_of_iff _ (revRadixLt_iff u v).symm

/-- Irreflexivity of `revRadixLt`. -/
theorem revRadixLt_irrefl {n : ℕ} (u : List (Fin n)) : ¬ revRadixLt u u := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

/-- Transitivity of `revRadixLt`. -/
theorem revRadixLt_trans {n : ℕ} {u v w : List (Fin n)} (huv : revRadixLt u v)
    (hvw : revRadixLt v w) : revRadixLt u w := by
  rcases huv with huv | ⟨huv_len, huv_lex⟩ <;> rcases hvw with hvw | ⟨hvw_len, hvw_lex⟩
  · exact Or.inl (lt_trans hvw huv)
  · exact Or.inl (hvw_len.symm ▸ huv)
  · exact Or.inl (huv_len ▸ hvw)
  · exact Or.inr ⟨huv_len.trans hvw_len, lt_trans huv_lex hvw_lex⟩

/-- Trichotomy of `revRadixLt`. -/
theorem revRadixLt_trichotomous {n : ℕ} (u v : List (Fin n)) :
    revRadixLt u v ∨ u = v ∨ revRadixLt v u := by
  rcases lt_trichotomy v.length u.length with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy u v with hlex | rfl | hlex
    · exact Or.inl (Or.inr ⟨heq.symm, hlex⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq, hlex⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Total order $u \prec v$ on nonempty binary words in the Fibonacci's complement system:
* negative words ($1\Sigma^*$) precede nonnegative words ($0\Sigma^*$),
* nonnegative words ($0\Sigma^*$) are ordered by the radix order $<_{\mathrm{rad}}$,
* negative words ($1\Sigma^*$) are ordered by the reversed-radix order $<_{\mathrm{rev}}$. -/
def fibComplLt (u v : List (Fin 2)) : Prop :=
  ([(1 : Fin 2)] <+: u ∧ [(0 : Fin 2)] <+: v) ∨
    ([(0 : Fin 2)] <+: u ∧ [(0 : Fin 2)] <+: v ∧ radixLt u v) ∨
    ([(1 : Fin 2)] <+: u ∧ [(1 : Fin 2)] <+: v ∧ revRadixLt u v)

/-- Definitional unfolding of `fibComplLt`. -/
@[simp, grind =]
theorem fibComplLt_iff (u v : List (Fin 2)) :
    fibComplLt u v ↔
      ([(1 : Fin 2)] <+: u ∧ [(0 : Fin 2)] <+: v) ∨
        ([(0 : Fin 2)] <+: u ∧ [(0 : Fin 2)] <+: v ∧ radixLt u v) ∨
        ([(1 : Fin 2)] <+: u ∧ [(1 : Fin 2)] <+: v ∧ revRadixLt u v) := by
  rfl

/-- Decidability of `fibComplLt`. -/
instance instDecidableFibComplLt (u v : List (Fin 2)) : Decidable (fibComplLt u v) :=
  decidable_of_iff _ (fibComplLt_iff u v).symm

/-- No binary word begins with both `0` and `1`. -/
theorem not_zero_prefix_and_one_prefix (u : List (Fin 2)) :
    ¬ ([(0 : Fin 2)] <+: u ∧ [(1 : Fin 2)] <+: u) := by
  rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  rw [← ht₁] at ht₂
  injection ht₂ with h01
  exact Fin.zero_ne_one h01.symm

/-- Every nonempty binary word begins with either `0` or `1`. -/
theorem zero_prefix_or_one_prefix_of_ne_nil {u : List (Fin 2)} (hu : u ≠ []) :
    [(0 : Fin 2)] <+: u ∨ [(1 : Fin 2)] <+: u := by
  cases u with
  | nil => contradiction
  | cons a t =>
    fin_cases a
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr ⟨t, rfl⟩

/-- Irreflexivity of `fibComplLt`. -/
theorem fibComplLt_irrefl (u : List (Fin 2)) : ¬ fibComplLt u u := by
  rintro (⟨h1, h0⟩ | ⟨_, _, hrad⟩ | ⟨_, _, hrev⟩)
  · exact not_zero_prefix_and_one_prefix u ⟨h0, h1⟩
  · exact radixLt_irrefl u hrad
  · exact revRadixLt_irrefl u hrev

/-- Transitivity of `fibComplLt`. -/
theorem fibComplLt_trans {u v w : List (Fin 2)} (huv : fibComplLt u v) (hvw : fibComplLt v w) :
    fibComplLt u w := by
  rcases huv with ⟨hu1, hv0⟩ | ⟨hu0, hv0, hrad1⟩ | ⟨hu1, hv1, hrev1⟩ <;>
    rcases hvw with ⟨hv1', hw0⟩ | ⟨hv0', hw0, hrad2⟩ | ⟨hv1', hw1, hrev2⟩
  · exact (not_zero_prefix_and_one_prefix v ⟨hv0, hv1'⟩).elim
  · exact Or.inl ⟨hu1, hw0⟩
  · exact (not_zero_prefix_and_one_prefix v ⟨hv0, hv1'⟩).elim
  · exact (not_zero_prefix_and_one_prefix v ⟨hv0, hv1'⟩).elim
  · exact Or.inr (Or.inl ⟨hu0, hw0, radixLt_trans hrad1 hrad2⟩)
  · exact (not_zero_prefix_and_one_prefix v ⟨hv0, hv1'⟩).elim
  · exact Or.inl ⟨hu1, hw0⟩
  · exact (not_zero_prefix_and_one_prefix v ⟨hv0', hv1⟩).elim
  · exact Or.inr (Or.inr ⟨hu1, hw1, revRadixLt_trans hrev1 hrev2⟩)

/-- Trichotomy of `fibComplLt` on nonempty binary words. -/
theorem fibComplLt_trichotomous {u v : List (Fin 2)} (hu : u ≠ []) (hv : v ≠ []) :
    fibComplLt u v ∨ u = v ∨ fibComplLt v u := by
  rcases zero_prefix_or_one_prefix_of_ne_nil hu with hu0 | hu1 <;>
    rcases zero_prefix_or_one_prefix_of_ne_nil hv with hv0 | hv1
  · rcases radixLt_trichotomous u v with hlt | rfl | hgt
    · exact Or.inl (Or.inr (Or.inl ⟨hu0, hv0, hlt⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv0, hu0, hgt⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hv1, hu0⟩))
  · exact Or.inl (Or.inl ⟨hu1, hv0⟩)
  · rcases revRadixLt_trichotomous u v with hlt | rfl | hgt
    · exact Or.inl (Or.inr (Or.inr ⟨hu1, hv1, hlt⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv1, hu1, hgt⟩)))

/-- Trichotomy of `fibComplLt` on the Fibonacci's complement language $D$. -/
theorem fibComplLt_trichotomous_of_mem_fibComplLang {u v : List (Fin 2)}
    (hu : u ∈ fibComplLang) (hv : v ∈ fibComplLang) :
    fibComplLt u v ∨ u = v ∨ fibComplLt v u :=
  fibComplLt_trichotomous (ne_nil_of_mem_fibComplLang hu) (ne_nil_of_mem_fibComplLang hv)

end Papers.arxiv_2205_02574
