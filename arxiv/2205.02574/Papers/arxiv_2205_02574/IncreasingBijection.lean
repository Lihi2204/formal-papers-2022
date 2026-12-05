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

public import Papers.arxiv_2205_02574.ZeckendorfBijection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Increasing Bijection and Uniqueness Characterization for $\mathcal{F}c$

This module formalizes the value-interval characterizations, bijectivity, representation maps on
$\mathbb{Z}$ and $\mathbb{Z}^2$, signed-order isomorphism, and uniqueness characterization for the
Fibonacci complement numeration system $\mathcal{F}c$ from Labbé and Lepšová's paper
(`arXiv:2205.02574v5`), together with verification of all $30$ representations in Table 2
($-10 \le n \le 19$) and all $34$ representations in Figure 2 ($-13 \le n \le 20$).

## Main declarations

* `Papers.arxiv_2205_02574.lem_intervals_of_values_one`,
  `Papers.arxiv_2205_02574.lem_intervals_of_values_two`,
  `Papers.arxiv_2205_02574.lem_intervals_of_values`: sign and interval bounds for
  $\mathrm{val}_{\mathcal{F}c}$ on nonempty `11`-free binary words.
* `Papers.arxiv_2205_02574.lem_excercise_on_Fibo_one`,
  `Papers.arxiv_2205_02574.lem_excercise_on_Fibo_two`,
  `Papers.arxiv_2205_02574.cex_lem_excercise_on_Fibo_two_zero`,
  `Papers.arxiv_2205_02574.lem_excercise_on_Fibo_two_all`,
  `Papers.arxiv_2205_02574.lem_excercise_on_Fibo_three`: value intervals for odd-length words
  $w \in D$ in the Fibonacci complement language.
* `Papers.arxiv_2205_02574.valFc_injective_on_fibComplLang`,
  `Papers.arxiv_2205_02574.valFc_surjective_on_fibComplLang`,
  `Papers.arxiv_2205_02574.prop_Frep`, `Papers.arxiv_2205_02574.valFcEquiv`,
  `Papers.arxiv_2205_02574.repFc`, `Papers.arxiv_2205_02574.repFcZ2`,
  `Papers.arxiv_2205_02574.repFcZ2_injective`, `Papers.arxiv_2205_02574.valFc_sumF_repFcZ2`:
  bijectivity of $\mathrm{val}_{\mathcal{F}c} : D \to \mathbb{Z}$ and representations on
  $\mathbb{Z}$ and $\mathbb{Z}^2$.
* `Papers.arxiv_2205_02574.lem_valFc_is_increasing`,
  `Papers.arxiv_2205_02574.repFc_fibComplLt_iff`,
  `Papers.arxiv_2205_02574.instIsStrictTotalOrderFibComplLang`,
  `Papers.arxiv_2205_02574.valFcRelIso`, `Papers.arxiv_2205_02574.thm_repF_is_increasing`,
  `Papers.arxiv_2205_02574.thm_repF_is_increasing_word`,
  `Papers.arxiv_2205_02574.table_repFc_check`,
  `Papers.arxiv_2205_02574.fig_numeration_system_F_check`: relation isomorphism
  `(D, \prec) ≃r (\mathbb{Z}, <)`, uniqueness of $\mathrm{rep}_{\mathcal{F}c}$, Table 2 check
  ($-10 \le n \le 19$), and Figure 2 check ($-13 \le n \le 20$).

## Source correspondence

* `main.tex` (`arXiv:2205.02574v5`):
  * Section 1, Table 2 (`\label{table:repFc}`, `main.tex:363-417`) — `table_repFc_check`
  * Section 2, Figure 2 (`\label{fig:numeration-system-F}`, `main.tex:795-892`) —
    `fig_numeration_system_F_check`
  * Section 2, Proposition 2.3 (`\label{prop:Frep}`, `main.tex:910-920`) & Definition 2.4
    (`\label{def:num-sys-Z}`, `main.tex:924-929`) — `prop_Frep`, `valFcEquiv`,
    `valFc_injective_on_fibComplLang`, `valFc_surjective_on_fibComplLang`, `repFc`, `repFc_def`,
    `repFc_mem`, `odd_length_repFc`, `valFc_repFc`, `repFc_valFc`, `existsUnique_fibComplLang`,
    `repFc_zero`, `repFc_neg_one`
  * Section 2, Definition 2.6 (`\label{def:num-sys-Z2}`, `main.tex:966-977`) — `repFcZ2`,
    `repFcZ2_def`, `valFc_repFcZ2_fst`, `valFc_repFcZ2_snd`, `length_repFcZ2_fst_eq_snd`,
    `odd_length_repFcZ2_fst`, `odd_length_repFcZ2_snd`, `repFcZ2_injective`,
    `valFc_sumF_repFcZ2`
  * Section 5.2 (`\subsection{Proof of Proposition~\ref{prop:Frep}}`):
    * Lemma 5.4 (`\label{lem:intervals-of-values}`, `main.tex:1841-1850`) —
      `lem_intervals_of_values_one`, `lem_intervals_of_values_two`, `lem_intervals_of_values`
    * Lemma 5.5 (`\label{lem:excercise_on_Fibo}`, `main.tex:1897-1906`) —
      `lem_excercise_on_Fibo_one`, `lem_excercise_on_Fibo_two`,
      `cex_lem_excercise_on_Fibo_two_zero`, `lem_excercise_on_Fibo_two_all`,
      `lem_excercise_on_Fibo_three` (note: in `lem:excercise_on_Fibo` item 2 at
      `main.tex:1897-1906`, the equivalence
      $w \in 1\Sigma^{2k} \iff -F_{2k-1} \le \mathrm{val}_{\mathcal{F}c}(w) < -F_{2k-3}$ is
      stated for $k \in \mathbb{N}$ whereas the proof assumes $k \ge 1$; at $k = 0$,
      $w = 1 \in D \cap 1\Sigma^0$ has $\mathrm{val}_{\mathcal{F}c}(1) = -1$ while
      $[-F_{-1}, -F_{-3}) = [-1, -1)$ is empty as witnessed by
      `cex_lem_excercise_on_Fibo_two_zero`, so $k = 0$ is item 3 `lem_excercise_on_Fibo_three`,
      $k \ge 1$ is `lem_excercise_on_Fibo_two`, and the all-$k$ form is
      `lem_excercise_on_Fibo_two_all`)
  * Section 5.3 (`\subsection{Ordering in the Fibonacci complement numeration system}`):
    * Lemma 5.7 (`\label{lem:valFc_is_increasing}`, `main.tex:2112-2115`) —
      `lem_valFc_is_increasing`, `repFc_fibComplLt_iff`, `instIsStrictTotalOrderFibComplLang`,
      `valFcRelIso`, `valFcRelIso_toEquiv`, `valFcRelIso_apply`, `coe_valFcRelIso_symm_apply`
    * Theorem B (`\label{thm:repF_is_increasing}`, `main.tex:2150-2156`) —
      `thm_repF_is_increasing`, `thm_repF_is_increasing_word`
-/

public section

namespace Papers.arxiv_2205_02574

/-! ### 1. Value intervals for $\mathrm{val}_{\mathcal{F}c}$ and bijectivity onto $\mathbb{Z}$ -/

/-- Exhaustive case split on a binary digit `a : Fin 2`. -/
private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- A binary word of length `1` with prefix `[1]` equals `[1]`. -/
private theorem eq_singleton_one_of_one_prefix_length_one {w : List (Fin 2)}
    (h1 : [(1 : Fin 2)] <+: w) (hlen : w.length = 2 * 0 + 1) : w = [1] := by
  rcases w with _ | ⟨a, _ | _⟩
  · simp at hlen
  · rcases h1 with ⟨_, ht⟩; injection ht with ha; subst ha; rfl
  · simp at hlen

/-- For every nonempty binary word $w \in \Sigma^+ \setminus \Sigma^* 11 \Sigma^*$ of length
$k = |w|$, $w$ starts with $0$ if and only if $0 \le \mathrm{val}_{\mathcal{F}c}(w) < F_{k-1}$. -/
theorem lem_intervals_of_values_one {w : List (Fin 2)} (hw_ne : w ≠ [])
    (hw_no11 : ¬ [(1 : Fin 2), 1] <:+: w) :
    [(0 : Fin 2)] <+: w ↔ 0 ≤ valFc w ∧ valFc w < fibInt ((w.length : ℤ) - 1) := by
  cases w with
  | nil => contradiction
  | cons a v =>
    have hv_no11 : ¬ [(1 : Fin 2), 1] <:+: v := not_one_one_infix_of_cons hw_no11
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp only [List.cons_prefix_cons, true_and, List.nil_prefix, true_iff, valFc_zero_cons,
        List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, fibInt_natCast]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (valF_lt_fibSeq_of_not_one_one_infix hv_no11)⟩
    · refine ⟨fun ⟨_, ht⟩ ↦ by injection ht with h01; exact (Fin.zero_ne_one h01).elim, ?_⟩
      rintro ⟨hnonneg, _⟩; exfalso; rw [valFc_cons_simplified] at hnonneg
      cases v with
      | nil => simp at hnonneg
      | cons b u =>
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · have hlt : (valF u : ℤ) < (fibSeq u.length : ℤ) :=
            Int.ofNat_lt.mpr
              (valF_lt_fibSeq_of_not_one_one_infix (not_one_one_infix_of_cons hv_no11))
          simp only [valF_zero_cons, Fin.val_one, Nat.cast_one, one_mul, List.length_cons,
            Nat.cast_add, add_sub_cancel_right, fibInt_natCast] at hnonneg
          omega
        · exact hw_no11 ⟨[], u, rfl⟩

/-- For every nonempty binary word $w \in \Sigma^+ \setminus \Sigma^* 11 \Sigma^*$ of length
$k = |w|$, $w$ starts with $1$ if and only if $-F_{k-2} \le \mathrm{val}_{\mathcal{F}c}(w) < 0$. -/
theorem lem_intervals_of_values_two {w : List (Fin 2)} (hw_ne : w ≠ [])
    (hw_no11 : ¬ [(1 : Fin 2), 1] <:+: w) :
    [(1 : Fin 2)] <+: w ↔ -fibInt ((w.length : ℤ) - 2) ≤ valFc w ∧ valFc w < 0 := by
  cases w with
  | nil => contradiction
  | cons a v =>
    have hv_no11 : ¬ [(1 : Fin 2), 1] <:+: v := not_one_one_infix_of_cons hw_no11
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · refine ⟨fun ⟨_, ht⟩ ↦ by injection ht with h10; exact (Fin.zero_ne_one h10.symm).elim, ?_⟩
      rintro ⟨_, hneg⟩; rw [valFc_zero_cons] at hneg
      exact (not_lt_of_ge (Nat.cast_nonneg _) hneg).elim
    · simp only [List.cons_prefix_cons, true_and, List.nil_prefix, true_iff, List.length_cons,
        Nat.cast_add, Nat.cast_one, show (v.length : ℤ) + 1 - 2 = (v.length : ℤ) - 1 by ring,
        valFc_cons_simplified, Fin.val_one, one_mul]
      refine ⟨by linarith [Nat.cast_nonneg (α := ℤ) (valF v)], ?_⟩
      cases v with
      | nil => simp
      | cons b u =>
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · have hlt : (valF u : ℤ) < (fibSeq u.length : ℤ) :=
            Int.ofNat_lt.mpr
              (valF_lt_fibSeq_of_not_one_one_infix (not_one_one_infix_of_cons hv_no11))
          simp only [valF_zero_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_right, fibInt_natCast]
          omega
        · exact (hw_no11 ⟨[], u, rfl⟩).elim

/-- Combined sign-and-interval characterization for nonempty `11`-free binary words
$w \in \Sigma^+ \setminus \Sigma^* 11 \Sigma^*$. -/
theorem lem_intervals_of_values {w : List (Fin 2)} (hw_ne : w ≠ [])
    (hw_no11 : ¬ [(1 : Fin 2), 1] <:+: w) :
    ([(0 : Fin 2)] <+: w ↔ 0 ≤ valFc w ∧ valFc w < fibInt ((w.length : ℤ) - 1)) ∧
      ([(1 : Fin 2)] <+: w ↔ -fibInt ((w.length : ℤ) - 2) ≤ valFc w ∧ valFc w < 0) :=
  ⟨lem_intervals_of_values_one hw_ne hw_no11, lem_intervals_of_values_two hw_ne hw_no11⟩

/-- Forward interval bound for nonnegative words in $D$ of length $2k + 1$. -/
private theorem valFc_bounds_of_zero_prefix {w : List (Fin 2)} (hw : w ∈ fibComplLang) {k : ℕ}
    (h0 : [(0 : Fin 2)] <+: w) (hlen : w.length = 2 * k + 1) :
    fibInt (2 * (k : ℤ) - 2) ≤ valFc w ∧ valFc w < fibInt (2 * (k : ℤ)) := by
  rcases mem_fibComplLang_iff.mp hw with ⟨_, hw_no11, hw_no000, _⟩
  have h1 := (lem_intervals_of_values_one (ne_nil_of_mem_fibComplLang hw) hw_no11).mp h0
  rw [hlen, show ((2 * k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) by push_cast; ring] at h1
  refine ⟨?_, h1.2⟩
  rcases k with _ | k
  · simp [h1.1]
  · rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases h0 with ⟨_, ht⟩; injection ht with ha; subst ha
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · rcases fin2_eq_zero_or_one c with rfl | rfl
        · exact (hw_no000 ⟨u, rfl⟩).elim
        · have hlen_u : u.length = 2 * (k + 1) - 2 := by simp only [List.length_cons] at hlen; omega
          rw [valFc_zero_cons, valF_zero_cons, valF_cons]
          simp only [Fin.val_one, one_mul, hlen_u,
            show 2 * ((k + 1 : ℕ) : ℤ) - 2 = ((2 * (k + 1) - 2 : ℕ) : ℤ) by omega, fibInt_natCast]
          exact_mod_cast Nat.le_add_right _ _
      · have hlen_cu : (c :: u).length = 2 * (k + 1) - 1 := by
          simp only [List.length_cons] at hlen ⊢; omega
        rw [valFc_zero_cons, valF_cons]
        simp only [Fin.val_one, one_mul, hlen_cu,
          show 2 * ((k + 1 : ℕ) : ℤ) - 2 = ((2 * (k + 1) - 2 : ℕ) : ℤ) by omega, fibInt_natCast]
        exact_mod_cast le_trans (fibSeq_mono (by omega)) (Nat.le_add_right _ _)

/-- For every word $w \in D$ and $k \in \mathbb{N}$, $w \in 0\Sigma^{2k}$ iff
$F_{2k-2} \le \mathrm{val}_{\mathcal{F}c}(w) < F_{2k}$. -/
theorem lem_excercise_on_Fibo_one {w : List (Fin 2)} (hw : w ∈ fibComplLang) (k : ℕ) :
    ([(0 : Fin 2)] <+: w ∧ w.length = 2 * k + 1) ↔
      fibInt (2 * (k : ℤ) - 2) ≤ valFc w ∧ valFc w < fibInt (2 * (k : ℤ)) := by
  refine ⟨fun ⟨h0, hlen⟩ ↦ valFc_bounds_of_zero_prefix hw h0 hlen, fun ⟨hge, hlt⟩ ↦ ?_⟩
  have h0_le : 0 ≤ fibInt (2 * (k : ℤ) - 2) := by
    simpa using fibInt_mono (a := -2) (b := 2 * (k : ℤ) - 2) le_rfl (by omega)
  have hw_ne : w ≠ [] := ne_nil_of_mem_fibComplLang hw
  rcases mem_fibComplLang_iff.mp hw with ⟨⟨m, hm⟩, hw_no11, _, _⟩
  have h0 : [(0 : Fin 2)] <+: w := by
    rcases zero_prefix_or_one_prefix_of_ne_nil hw_ne with h0 | h1
    · exact h0
    · have := ((lem_intervals_of_values_two hw_ne hw_no11).mp h1).2; omega
  have hm_bounds := valFc_bounds_of_zero_prefix hw h0 hm
  have hmk : m = k := by
    rcases lt_trichotomy m k with hlt_mk | rfl | hgt_mk
    · have := fibInt_mono (a := 2 * (m : ℤ)) (b := 2 * (k : ℤ) - 2) (by omega) (by omega); omega
    · rfl
    · have := fibInt_mono (a := 2 * (k : ℤ)) (b := 2 * (m : ℤ) - 2) (by omega) (by omega); omega
  subst hmk; exact ⟨h0, hm⟩

/-- Forward interval bound for negative words in $D$ of length $2k + 1$ with $k \ge 1$. -/
private theorem valFc_bounds_of_one_prefix {w : List (Fin 2)} (hw : w ∈ fibComplLang) {k : ℕ}
    (hk : 1 ≤ k) (h1 : [(1 : Fin 2)] <+: w) (hlen : w.length = 2 * k + 1) :
    -fibInt (2 * (k : ℤ) - 1) ≤ valFc w ∧ valFc w < -fibInt (2 * (k : ℤ) - 3) := by
  rcases mem_fibComplLang_iff.mp hw with ⟨_, hw_no11, _, hw_no101⟩
  have hlow := ((lem_intervals_of_values_two (ne_nil_of_mem_fibComplLang hw) hw_no11).mp h1).1
  rw [hlen, show ((2 * k + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) - 1 by push_cast; ring] at hlow
  refine ⟨hlow, ?_⟩
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · simp at hlen
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · rcases h1 with ⟨_, ht⟩; injection ht with ha; subst ha
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · rcases fin2_eq_zero_or_one c with rfl | rfl
      · have hu_no11 : ¬ [(1 : Fin 2), 1] <:+: u :=
          not_one_one_infix_of_cons (not_one_one_infix_of_cons (not_one_one_infix_of_cons hw_no11))
        have hlen_u : u.length = 2 * k - 2 := by simp only [List.length_cons] at hlen; omega
        have hu_lt : (valF u : ℤ) < fibInt (2 * (k : ℤ) - 2) := by
          rw [show 2 * (k : ℤ) - 2 = ((2 * k - 2 : ℕ) : ℤ) by omega, fibInt_natCast, ← hlen_u]
          exact Int.ofNat_lt.mpr (valF_lt_fibSeq_of_not_one_one_infix hu_no11)
        have hrec := fibInt_add_two (2 * (k : ℤ) - 3)
        rw [show 2 * (k : ℤ) - 3 + 2 = 2 * (k : ℤ) - 1 by ring,
          show 2 * (k : ℤ) - 3 + 1 = 2 * (k : ℤ) - 2 by ring] at hrec
        rw [valFc_cons_simplified, valF_zero_cons, valF_zero_cons]
        simp only [Fin.val_one, Nat.cast_one, one_mul, List.length_cons, hlen_u,
          show ((2 * k - 2 + 1 + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - 1 by omega]
        linarith
      · exact (hw_no101 ⟨u, rfl⟩).elim
    · exact (hw_no11 ⟨[], c :: u, rfl⟩).elim

/-- For every word $w \in D$ in the Fibonacci's complement language, $w = 1$ if and only if
$\mathrm{val}_{\mathcal{F}c}(w) = -1$. -/
theorem lem_excercise_on_Fibo_three {w : List (Fin 2)} (hw : w ∈ fibComplLang) :
    w = [1] ↔ valFc w = -1 := by
  refine ⟨by rintro rfl; decide, fun hval ↦ ?_⟩
  have hw_ne : w ≠ [] := ne_nil_of_mem_fibComplLang hw
  rcases mem_fibComplLang_iff.mp hw with ⟨⟨k, hk⟩, hw_no11, _, _⟩
  have h1 : [(1 : Fin 2)] <+: w := by
    rcases zero_prefix_or_one_prefix_of_ne_nil hw_ne with h0 | h1
    · have := ((lem_intervals_of_values_one hw_ne hw_no11).mp h0).1; omega
    · exact h1
  rcases k with _ | k
  · exact eq_singleton_one_of_one_prefix_length_one h1 hk
  · exfalso
    have hbounds := valFc_bounds_of_one_prefix hw (by omega) h1 hk
    have hfib : 1 ≤ fibInt (2 * ((k + 1 : ℕ) : ℤ) - 3) := one_le_fibInt (by omega)
    omega

/-- For every word $w \in D$ in the Fibonacci's complement language and every $k \ge 1$,
$w \in 1\Sigma^{2k}$ if and only if
$-F_{2k-1} \le \mathrm{val}_{\mathcal{F}c}(w) < -F_{2k-3}$. -/
theorem lem_excercise_on_Fibo_two {w : List (Fin 2)} (hw : w ∈ fibComplLang) {k : ℕ}
    (hk : 1 ≤ k) :
    ([(1 : Fin 2)] <+: w ∧ w.length = 2 * k + 1) ↔
      -fibInt (2 * (k : ℤ) - 1) ≤ valFc w ∧ valFc w < -fibInt (2 * (k : ℤ) - 3) := by
  refine ⟨fun ⟨h1, hlen⟩ ↦ valFc_bounds_of_one_prefix hw hk h1 hlen, fun ⟨hge, hlt⟩ ↦ ?_⟩
  have hfib1 : 1 ≤ fibInt (2 * (k : ℤ) - 3) := one_le_fibInt (by omega)
  have hw_ne : w ≠ [] := ne_nil_of_mem_fibComplLang hw
  rcases mem_fibComplLang_iff.mp hw with ⟨⟨m, hm⟩, hw_no11, _, _⟩
  have h1 : [(1 : Fin 2)] <+: w := by
    rcases zero_prefix_or_one_prefix_of_ne_nil hw_ne with h0 | h1
    · have := ((lem_intervals_of_values_one hw_ne hw_no11).mp h0).1; omega
    · exact h1
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · have := (lem_excercise_on_Fibo_three hw).mp
        (eq_singleton_one_of_one_prefix_length_one h1 hm)
      omega
    · omega
  have hm_bounds := valFc_bounds_of_one_prefix hw hm1 h1 hm
  have hmk : m = k := by
    rcases lt_trichotomy m k with hlt_mk | rfl | hgt_mk
    · have := fibInt_mono (a := 2 * (m : ℤ) - 1) (b := 2 * (k : ℤ) - 3) (by omega) (by omega)
      omega
    · rfl
    · have := fibInt_mono (a := 2 * (k : ℤ) - 1) (b := 2 * (m : ℤ) - 3) (by omega) (by omega)
      omega
  subst hmk
  exact ⟨h1, hm⟩

/-- At $k = 0$, the word $w = [1] \in D$ satisfies $w \in 1\Sigma^0$ with
$\mathrm{val}_{\mathcal{F}c}(1) = -1$, whereas $-F_{-1} = -1$ and $-F_{-3} = -1$, so the interval
$[-F_{2k-1}, -F_{2k-3}) = [-1, -1)$ is empty. -/
theorem cex_lem_excercise_on_Fibo_two_zero :
    ([1] : List (Fin 2)) ∈ fibComplLang ∧
      ([1] <+: ([1] : List (Fin 2)) ∧ ([1] : List (Fin 2)).length = 2 * 0 + 1) ∧
      ¬ (-fibInt (2 * (0 : ℤ) - 1) ≤ valFc ([1] : List (Fin 2)) ∧
          valFc ([1] : List (Fin 2)) < -fibInt (2 * (0 : ℤ) - 3)) := by
  rw [mem_fibComplLang_iff]
  decide

/-- All-$k$ characterization of $w \in 1\Sigma^{2k}$ for $w \in D$ and $k \in \mathbb{N}$,
combining the singleton $k = 0$ case ($\mathrm{val}_{\mathcal{F}c}(w) = -1$) and the interval
$k \ge 1$ case ($-F_{2k-1} \le \mathrm{val}_{\mathcal{F}c}(w) < -F_{2k-3}$). -/
theorem lem_excercise_on_Fibo_two_all {w : List (Fin 2)} (hw : w ∈ fibComplLang) (k : ℕ) :
    ([(1 : Fin 2)] <+: w ∧ w.length = 2 * k + 1) ↔
      (k = 0 ∧ valFc w = -1) ∨
        (-fibInt (2 * (k : ℤ) - 1) ≤ valFc w ∧ valFc w < -fibInt (2 * (k : ℤ) - 3)) := by
  rcases k with _ | k
  · have hempty :
        ¬ (-fibInt (2 * (0 : ℤ) - 1) ≤ valFc w ∧ valFc w < -fibInt (2 * (0 : ℤ) - 3)) := by
      simp [fibInt_neg_one, fibInt_neg_three]
    refine ⟨fun ⟨h1, hlen⟩ ↦ Or.inl ⟨rfl, (lem_excercise_on_Fibo_three hw).mp
      (eq_singleton_one_of_one_prefix_length_one h1 hlen)⟩, ?_⟩
    rintro (⟨_, hval⟩ | h)
    · rw [← lem_excercise_on_Fibo_three hw] at hval; subst hval; exact ⟨⟨[], rfl⟩, rfl⟩
    · exact (hempty h).elim
  · simp only [Nat.succ_ne_zero k, false_and, false_or]
    exact lem_excercise_on_Fibo_two hw (Nat.succ_le_succ (Nat.zero_le k))

/-- The Fibonacci's complement valuation $\mathrm{val}_{\mathcal{F}c}$ is injective on the
Fibonacci's complement language $D$. -/
theorem valFc_injective_on_fibComplLang : Set.InjOn (valFc (n := 2)) fibComplLang := by
  intro u hu v hv hval
  have hu_ne : u ≠ [] := ne_nil_of_mem_fibComplLang hu
  rcases mem_fibComplLang_iff.mp hu with ⟨⟨k, hk⟩, hu_no11, _, _⟩
  have hv_no11 : ¬ [(1 : Fin 2), 1] <:+: v := (mem_fibComplLang_iff.mp hv).2.1
  by_cases hnonneg : 0 ≤ valFc u
  · have hu0 : [(0 : Fin 2)] <+: u := by
      rcases zero_prefix_or_one_prefix_of_ne_nil hu_ne with h0 | h1
      · exact h0
      · have := ((lem_intervals_of_values_two hu_ne hu_no11).mp h1).2; omega
    have hv0_len := (lem_excercise_on_Fibo_one hv k).mpr
      (hval ▸ (lem_excercise_on_Fibo_one hu k).mp ⟨hu0, hk⟩)
    have hlen : u.length = v.length := hk.trans hv0_len.2.symm
    rcases hu0 with ⟨u', rfl⟩
    rcases hv0_len.1 with ⟨v', rfl⟩
    refine eq_of_valF_eq_of_length_eq hlen hu_no11 hv_no11 ?_
    simp only [List.singleton_append, valFc_zero_cons] at hval ⊢
    rw [valF_zero_cons, valF_zero_cons]
    exact_mod_cast hval
  · by_cases hm1 : valFc u = -1
    · exact ((lem_excercise_on_Fibo_three hu).mpr hm1).trans
        ((lem_excercise_on_Fibo_three hv).mpr (hval.symm.trans hm1)).symm
    · have hu1 : [(1 : Fin 2)] <+: u := by
        rcases zero_prefix_or_one_prefix_of_ne_nil hu_ne with h0 | h1
        · exact (hnonneg ((lem_intervals_of_values_one hu_ne hu_no11).mp h0).1).elim
        · exact h1
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · exact (hm1 ((lem_excercise_on_Fibo_three hu).mp
            (eq_singleton_one_of_one_prefix_length_one hu1 hk))).elim
        · omega
      have hv1_len := (lem_excercise_on_Fibo_two hv hk1).mpr
        (hval ▸ (lem_excercise_on_Fibo_two hu hk1).mp ⟨hu1, hk⟩)
      have hlen : u.length = v.length := hk.trans hv1_len.2.symm
      rcases hu1 with ⟨u', rfl⟩
      rcases hv1_len.1 with ⟨v', rfl⟩
      refine eq_of_valF_eq_of_length_eq hlen hu_no11 hv_no11 ?_
      have hlen' : u'.length = v'.length := by simpa using hlen
      simp only [List.singleton_append, valFc_cons_simplified, hlen'] at hval
      simp only [List.singleton_append, valF_cons, hlen']
      omega

/-- Every integer of the form $-m - 2$ ($m \in \mathbb{N}$) lies in an interval
$[-F_{2k-1}, -F_{2k-3})$ for some $k \ge 1$. -/
private theorem exists_neg_fibInt_interval_aux (m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧
      -fibInt (2 * (k : ℤ) - 1) ≤ -(m : ℤ) - 2 ∧ -(m : ℤ) - 2 < -fibInt (2 * (k : ℤ) - 3) := by
  induction m with
  | zero => exact ⟨1, le_rfl, by decide, by decide⟩
  | succ m ih =>
    rcases ih with ⟨k, hk1, hle, hlt⟩
    by_cases hge : -fibInt (2 * (k : ℤ) - 1) ≤ -((m + 1 : ℕ) : ℤ) - 2
    · exact ⟨k, hk1, hge, by push_cast; omega⟩
    · have heq : -((m + 1 : ℕ) : ℤ) - 2 = -fibInt (2 * (k : ℤ) - 1) - 1 := by
        push_cast at hge ⊢; omega
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [heq]
        have hpos : 1 ≤ fibInt (2 * (k : ℤ)) := one_le_fibInt (by omega)
        have hrec := fibInt_add_two (2 * (k : ℤ) - 1)
        rw [show 2 * (k : ℤ) - 1 + 2 = 2 * ((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
          show 2 * (k : ℤ) - 1 + 1 = 2 * (k : ℤ) by ring] at hrec
        linarith
      · rw [heq, show 2 * ((k + 1 : ℕ) : ℤ) - 3 = 2 * (k : ℤ) - 1 by push_cast; ring]
        omega

/-- Every integer $n < -1$ lies in an interval $[-F_{2k-1}, -F_{2k-3})$ for some $k \ge 1$. -/
private theorem exists_neg_fibInt_interval {n : ℤ} (hn : n < -1) :
    ∃ k : ℕ, 1 ≤ k ∧ -fibInt (2 * (k : ℤ) - 1) ≤ n ∧ n < -fibInt (2 * (k : ℤ) - 3) := by
  rw [show n = -((-n - 2).toNat : ℤ) - 2 by omega]
  exact exists_neg_fibInt_interval_aux (-n - 2).toNat

/-- The Fibonacci's complement valuation $\mathrm{val}_{\mathcal{F}c}$ is surjective from $D$
onto $\mathbb{Z}$. -/
theorem valFc_surjective_on_fibComplLang (n : ℤ) :
    ∃ w ∈ fibComplLang, valFc w = n := by
  by_cases hn0 : 0 ≤ n
  · rcases valF_surjective_on_zeckendorfLang n.toNat with ⟨w, hw, hw_val⟩
    rcases mem_zeckendorfLang_iff.mp hw with ⟨hw_no11, hw_no0⟩
    rcases Nat.even_or_odd w.length with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨(0 : Fin 2) :: w, mem_fibComplLang_iff.mpr ⟨⟨k, by simp [hk]; ring⟩,
        not_one_one_infix_zero_cons hw_no11, ?_, ?_⟩, ?_⟩
      · rintro ⟨t, ht⟩; simp only [List.cons_append, List.cons.injEq, true_and] at ht
        exact hw_no0 ⟨0 :: t, ht⟩
      · rintro ⟨_, ht⟩; injection ht with h10; exact Fin.zero_ne_one h10.symm
      · rw [valFc_zero_cons, hw_val, Int.toNat_of_nonneg hn0]
    · refine ⟨(0 : Fin 2) :: 0 :: w, mem_fibComplLang_iff.mpr ⟨⟨k + 1, by simp [hk]; ring⟩,
        not_one_one_infix_zero_cons (not_one_one_infix_zero_cons hw_no11), ?_, ?_⟩, ?_⟩
      · rintro ⟨t, ht⟩; simp only [List.cons_append, List.cons.injEq, true_and] at ht
        exact hw_no0 ⟨t, ht⟩
      · rintro ⟨_, ht⟩; injection ht with h10; exact Fin.zero_ne_one h10.symm
      · rw [valFc_zero_cons, valF_zero_cons, hw_val, Int.toNat_of_nonneg hn0]
  · by_cases hnm1 : n = -1
    · subst hnm1; exact ⟨[1], by rw [mem_fibComplLang_iff]; decide, by decide⟩
    · rcases exists_neg_fibInt_interval (by omega : n < -1) with ⟨k, hk1, hge, hlt'⟩
      have hrec := fibInt_add_two (2 * (k : ℤ) - 3)
      rw [show 2 * (k : ℤ) - 3 + 2 = 2 * (k : ℤ) - 1 by ring,
        show 2 * (k : ℤ) - 3 + 1 = 2 * (k : ℤ) - 2 by ring] at hrec
      set m := (fibInt (2 * (k : ℤ) - 1) + n).toNat
      have hm_eq : (m : ℤ) = fibInt (2 * (k : ℤ) - 1) + n := by omega
      have hm_lt : m < fibSeq (2 * k - 2) := by
        have : fibInt (2 * (k : ℤ) - 2) = (fibSeq (2 * k - 2) : ℤ) := by
          rw [show 2 * (k : ℤ) - 2 = ((2 * k - 2 : ℕ) : ℤ) by omega, fibInt_natCast]
        omega
      rcases valF_surjective_on_zeckendorfLang m with ⟨w, hw, hw_val⟩
      have hw_len : w.length ≤ 2 * k - 2 := by
        by_cases hw_ne : w = []
        · simp [hw_ne]
        · have hlow := fibSeq_pred_le_valF_of_mem_zeckendorfLang hw hw_ne
          have := fibSeq_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hlow (hw_val.symm ▸ hm_lt))
          omega
      set l := 2 * k - w.length
      obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ l)
      refine ⟨(1 : Fin 2) :: List.replicate l (0 : Fin 2) ++ w, mem_fibComplLang_iff.mpr
        ⟨⟨k, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
      · simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate]
        omega
      · rw [hl', List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
        exact not_one_one_infix_one_zero_cons (not_one_one_infix_zero_cons
          (not_one_one_infix_replicate_zero_append l' (mem_zeckendorfLang_iff.mp hw).1))
      · rintro ⟨_, ht⟩; injection ht with h01; exact Fin.zero_ne_one h01
      · rw [hl', List.replicate_succ, List.replicate_succ]; rintro ⟨_, ht⟩
        simp only [List.cons_append, List.cons.injEq, true_and] at ht
        exact Fin.zero_ne_one ht.1.symm
      · simp only [List.cons_append, valFc_cons_simplified, Fin.val_one, Nat.cast_one, one_mul,
          List.length_append, List.length_replicate, valF_replicate_zero_append, hw_val, hm_eq]
        rw [show ((l + w.length : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - 1 by omega]; ring

/-! ### 2. Representation maps `repFc` on $\mathbb{Z}$ and `repFcZ2` on $\mathbb{Z}^2$ -/

/-- The map $\mathrm{val}_{\mathcal{F}c} : D \to \mathbb{Z}$ from $D$ to $\mathbb{Z}$ is a
bijection. -/
theorem prop_Frep : Function.Bijective (fun w : fibComplLang ↦ valFc w.1) := by
  refine ⟨fun u v huv ↦ Subtype.ext (valFc_injective_on_fibComplLang u.2 v.2 huv), fun n ↦ ?_⟩
  rcases valFc_surjective_on_fibComplLang n with ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩

/-- Equivalence between $D$ and $\mathbb{Z}$ induced by $\mathrm{val}_{\mathcal{F}c}$. -/
noncomputable def valFcEquiv : fibComplLang ≃ ℤ :=
  Equiv.ofBijective (fun w : fibComplLang ↦ valFc w.1) prop_Frep

/-- Evaluating `valFcEquiv` on `w : fibComplLang` agrees with `valFc w.1`. -/
@[simp, grind =]
theorem valFcEquiv_apply (w : fibComplLang) : valFcEquiv w = valFc w.1 := by rfl

/-- The Fibonacci's complement representation map $\mathrm{rep}_{\mathcal{F}c} : \mathbb{Z} \to D$.
-/
noncomputable def repFc (n : ℤ) : List (Fin 2) := (valFcEquiv.symm n).1

/-- Definitional unfolding of `repFc`. -/
theorem repFc_def (n : ℤ) : repFc n = (valFcEquiv.symm n).1 := by rfl

/-- Every Fibonacci's complement representation $\mathrm{rep}_{\mathcal{F}c}(n)$ belongs to $D$. -/
theorem repFc_mem (n : ℤ) : repFc n ∈ fibComplLang := by exact (valFcEquiv.symm n).2

/-- Every Fibonacci's complement representation $\mathrm{rep}_{\mathcal{F}c}(n)$ has odd length. -/
theorem odd_length_repFc (n : ℤ) : Odd (repFc n).length := (mem_fibComplLang_iff.mp (repFc_mem n)).1

/-- Left-right inverse identity $\mathrm{val}_{\mathcal{F}c}(\mathrm{rep}_{\mathcal{F}c}(n)) = n$.
-/
@[simp, grind =]
theorem valFc_repFc (n : ℤ) : valFc (repFc n) = n := by exact valFcEquiv.apply_symm_apply n

/-- Right-left inverse identity $\mathrm{rep}_{\mathcal{F}c}(\mathrm{val}_{\mathcal{F}c}(w)) = w$
for $w \in D$. -/
theorem repFc_valFc {w : List (Fin 2)} (hw : w ∈ fibComplLang) : repFc (valFc w) = w := by
  exact congrArg Subtype.val (valFcEquiv.symm_apply_apply ⟨w, hw⟩)

/-- Every integer $n \in \mathbb{Z}$ admits a unique word $w \in D$ with
$\mathrm{val}_{\mathcal{F}c}(w) = n$. -/
theorem existsUnique_fibComplLang (n : ℤ) : ∃! w : List (Fin 2), w ∈ fibComplLang ∧ valFc w = n :=
  ⟨repFc n, ⟨repFc_mem n, valFc_repFc n⟩, fun _ ⟨hw, h⟩ ↦ h ▸ (repFc_valFc hw).symm⟩

/-- The Fibonacci's complement representation of $0$ is $[0]$. -/
@[simp, grind =]
theorem repFc_zero : repFc 0 = [0] := by
  simpa using repFc_valFc (w := [0]) (by rw [mem_fibComplLang_iff]; decide)

/-- The Fibonacci's complement representation of $-1$ is $[1]$. -/
@[simp, grind =]
theorem repFc_neg_one : repFc (-1) = [1] := by
  simpa using repFc_valFc (w := [1]) (by rw [mem_fibComplLang_iff]; decide)

/-- Two-dimensional Fibonacci's complement numeration system for $\mathbb{Z}^2$. -/
noncomputable def repFcZ2 (n : ℤ × ℤ) : List (Fin 2) × List (Fin 2) := pad (repFc n.1) (repFc n.2)

/-- Definitional unfolding of `repFcZ2`. -/
theorem repFcZ2_def (n : ℤ × ℤ) : repFcZ2 n = pad (repFc n.1) (repFc n.2) := by rfl

/-- Evaluating `valFc` on the first coordinate of `repFcZ2 n` recovers `n.1`. -/
@[simp, grind =]
theorem valFc_repFcZ2_fst (n : ℤ × ℤ) : valFc (repFcZ2 n).1 = n.1 := by simp [repFcZ2_def]

/-- Evaluating `valFc` on the second coordinate of `repFcZ2 n` recovers `n.2`. -/
@[simp, grind =]
theorem valFc_repFcZ2_snd (n : ℤ × ℤ) : valFc (repFcZ2 n).2 = n.2 := by simp [repFcZ2_def]

/-- The two padded words in `repFcZ2 n` have equal length. -/
theorem length_repFcZ2_fst_eq_snd (n : ℤ × ℤ) :
    (repFcZ2 n).1.length = (repFcZ2 n).2.length := by
  rw [repFcZ2_def, length_pad_fst (odd_length_repFc n.1) (odd_length_repFc n.2),
    length_pad_snd (odd_length_repFc n.1) (odd_length_repFc n.2)]

/-- The first component of `repFcZ2 n` has odd length. -/
theorem odd_length_repFcZ2_fst (n : ℤ × ℤ) : Odd (repFcZ2 n).1.length := by
  rw [repFcZ2_def, length_pad_fst (odd_length_repFc n.1) (odd_length_repFc n.2)]
  rcases le_total (repFc n.1).length (repFc n.2).length with h | h
  · rw [max_eq_right h]; exact odd_length_repFc n.2
  · rw [max_eq_left h]; exact odd_length_repFc n.1

/-- The second component of `repFcZ2 n` has odd length. -/
theorem odd_length_repFcZ2_snd (n : ℤ × ℤ) : Odd (repFcZ2 n).2.length :=
  length_repFcZ2_fst_eq_snd n ▸ odd_length_repFcZ2_fst n

/-- The two-dimensional Fibonacci's complement representation map `repFcZ2` is injective. -/
theorem repFcZ2_injective : Function.Injective repFcZ2 := by
  intro m n hmn
  ext
  · rw [← valFc_repFcZ2_fst m, hmn, valFc_repFcZ2_fst n]
  · rw [← valFc_repFcZ2_snd m, hmn, valFc_repFcZ2_snd n]

/-- Digitwise addition `sumF` of the components of `repFcZ2 n` has Fibonacci's complement
valuation `n.1 + n.2`. -/
@[simp, grind =]
theorem valFc_sumF_repFcZ2 (n : ℤ × ℤ) :
    valFc (sumF (repFcZ2 n).1 (repFcZ2 n).2) = n.1 + n.2 := by
  rw [valFc_sumF (odd_length_repFcZ2_fst n) (odd_length_repFcZ2_snd n), valFc_repFcZ2_fst,
    valFc_repFcZ2_snd]

/-! ### 3. Signed order isomorphism on `fibComplLang`, uniqueness, and table check -/

/-- For words $u, v \in D$, $u \prec v$ implies
$\mathrm{val}_{\mathcal{F}c}(u) < \mathrm{val}_{\mathcal{F}c}(v)$. -/
private theorem valFc_lt_of_fibComplLt {u v : List (Fin 2)}
    (hu : u ∈ fibComplLang) (hv : v ∈ fibComplLang) (huv : fibComplLt u v) :
    valFc u < valFc v := by
  have hu_ne : u ≠ [] := ne_nil_of_mem_fibComplLang hu
  have hv_ne : v ≠ [] := ne_nil_of_mem_fibComplLang hv
  rcases mem_fibComplLang_iff.mp hu with ⟨⟨k, hk⟩, hu_no11, _, _⟩
  rcases mem_fibComplLang_iff.mp hv with ⟨⟨l, hl⟩, hv_no11, _, _⟩
  rcases (fibComplLt_iff u v).mp huv with ⟨hu1, hv0⟩ | ⟨hu0, hv0, hrad⟩ | ⟨hu1, hv1, hrev⟩
  · have hu_neg := ((lem_intervals_of_values_two hu_ne hu_no11).mp hu1).2
    have hv_nonneg := ((lem_intervals_of_values_one hv_ne hv_no11).mp hv0).1
    omega
  · rcases (radixLt_iff u v).mp hrad with hlen | ⟨hlen, hlex⟩
    · have hu_lt := ((lem_excercise_on_Fibo_one hu k).mp ⟨hu0, hk⟩).2
      have hv_ge := ((lem_excercise_on_Fibo_one hv l).mp ⟨hv0, hl⟩).1
      have hfib : fibInt (2 * (k : ℤ)) ≤ fibInt (2 * (l : ℤ) - 2) :=
        fibInt_mono (by omega) (by omega)
      omega
    · have hvalF : valF u < valF v :=
        (valF_lt_valF_iff_lt_of_length_eq hlen hu_no11 hv_no11).mp hlex
      rcases hu0 with ⟨u', rfl⟩
      rcases hv0 with ⟨v', rfl⟩
      simp only [List.singleton_append, valFc_zero_cons]
      simp only [List.singleton_append, valF_zero_cons] at hvalF
      exact_mod_cast hvalF
  · rcases (revRadixLt_iff u v).mp hrev with hlen | ⟨hlen, hlex⟩
    · have hk1 : 1 ≤ k := by omega
      have hu_lt := ((lem_excercise_on_Fibo_two hu hk1).mp ⟨hu1, hk⟩).2
      have hv_ge := ((lem_intervals_of_values_two hv_ne hv_no11).mp hv1).1
      rw [hl, show ((2 * l + 1 : ℕ) : ℤ) - 2 = 2 * (l : ℤ) - 1 by push_cast; ring] at hv_ge
      have hfib : fibInt (2 * (l : ℤ) - 1) ≤ fibInt (2 * (k : ℤ) - 3) :=
        fibInt_mono (by omega) (by omega)
      omega
    · have hvalF : valF u < valF v :=
        (valF_lt_valF_iff_lt_of_length_eq hlen hu_no11 hv_no11).mp hlex
      rcases hu1 with ⟨u', rfl⟩
      rcases hv1 with ⟨v', rfl⟩
      have hlen' : u'.length = v'.length := by simpa using hlen
      simp only [List.singleton_append, valFc_cons_simplified, hlen']
      simp only [List.singleton_append, valF_cons, hlen'] at hvalF
      omega

/-- The Fibonacci's complement valuation $\mathrm{val}_{\mathcal{F}c}$ is an increasing bijection
from $(D, \prec)$ to $(\mathbb{Z}, <)$. -/
theorem lem_valFc_is_increasing :
    Function.Bijective (fun w : fibComplLang ↦ valFc w.1) ∧
      ∀ ⦃u v : List (Fin 2)⦄, u ∈ fibComplLang → v ∈ fibComplLang →
        (fibComplLt u v ↔ valFc u < valFc v) := by
  refine ⟨prop_Frep, fun u v hu hv ↦ ⟨valFc_lt_of_fibComplLt hu hv, fun hlt ↦ ?_⟩⟩
  rcases fibComplLt_trichotomous_of_mem_fibComplLang hu hv with h | rfl | h
  · exact h
  · exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (valFc_lt_of_fibComplLt hv hu h)).elim

/-- The Fibonacci's complement representation map $\mathrm{rep}_{\mathcal{F}c}$ is strictly
increasing from $(\mathbb{Z}, <)$ to $(D, \prec)$. -/
theorem repFc_fibComplLt_iff {m n : ℤ} :
    fibComplLt (repFc m) (repFc n) ↔ m < n := by
  rw [lem_valFc_is_increasing.2 (repFc_mem m) (repFc_mem n), valFc_repFc, valFc_repFc]

/-- `fibComplLt` restricts to a strict total order on `fibComplLang` (parameterized explicitly by
`fibComplLt` so it never conflicts with `Subtype`'s lexicographic `LinearOrder`). -/
instance instIsStrictTotalOrderFibComplLang :
    IsStrictTotalOrder fibComplLang (fun u v ↦ fibComplLt u.1 v.1) where
  irrefl u := fibComplLt_irrefl u.1
  trans _ _ _ := fibComplLt_trans
  trichotomous u v h1 h2 :=
    Subtype.ext
      (((fibComplLt_trichotomous_of_mem_fibComplLang u.2 v.2).resolve_left h1).resolve_right h2)

/-- Bundled strict-order isomorphism `(D, \prec) ≃r (ℤ, <)` induced by
$\mathrm{val}_{\mathcal{F}c}$. -/
noncomputable def valFcRelIso :
    (fun u v : fibComplLang ↦ fibComplLt u.1 v.1) ≃r (· < · : ℤ → ℤ → Prop) where
  toEquiv := valFcEquiv
  map_rel_iff' := by
    intro u v
    exact (lem_valFc_is_increasing.2 u.2 v.2).symm

/-- Underlying equivalence of `valFcRelIso` is `valFcEquiv`. -/
@[simp]
theorem valFcRelIso_toEquiv : valFcRelIso.toEquiv = valFcEquiv := by rfl

/-- Applying `valFcRelIso` evaluates `valFc` on the underlying word. -/
@[simp, grind =]
theorem valFcRelIso_apply (w : fibComplLang) : valFcRelIso w = valFc w.1 := by rfl

/-- Underlying word of `valFcRelIso.symm n` is `repFc n`. -/
@[simp, grind =]
theorem coe_valFcRelIso_symm_apply (n : ℤ) :
    (valFcRelIso.symm n : List (Fin 2)) = repFc n := by rfl

/-- Any strictly increasing bijection $g : \mathbb{Z} \to \mathbb{Z}$ fixing $0$ is the identity
map. -/
private theorem strictMono_bijective_int_eq_id {g : ℤ → ℤ} (hbij : Function.Bijective g)
    (hmono : StrictMono g) (hg0 : g 0 = 0) (n : ℤ) : g n = n := by
  have hstep : ∀ x : ℤ, g (x + 1) = g x + 1 := fun x ↦ by
    have hlt : g x < g (x + 1) := hmono (lt_add_one x)
    by_contra hne
    rcases hbij.2 (g x + 1) with ⟨m, hm⟩
    have hxm : x < m := hmono.lt_iff_lt.mp (by omega)
    have hmx1 : m < x + 1 := hmono.lt_iff_lt.mp (by omega)
    omega
  have hnat : ∀ k : ℕ, g (k : ℤ) = (k : ℤ) := fun k ↦ by
    induction k with
    | zero => exact hg0
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]
  have hneg : ∀ k : ℕ, g (-(k : ℤ)) = -(k : ℤ) := fun k ↦ by
    induction k with
    | zero => simpa using hg0
    | succ k ih =>
      have h := hstep (-((k + 1 : ℕ) : ℤ))
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega, ih] at h
      omega
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hnat k
  · exact hneg k

/-- Subtype characterization of $\mathrm{rep}_{\mathcal{F}c}$: a map $f : \mathbb{Z} \to D$ is an
increasing bijection from $(\mathbb{Z}, <)$ to $(D, \prec)$ satisfying $f(0) = 0$ if and only if
$f = \mathrm{rep}_{\mathcal{F}c}$. -/
theorem thm_repF_is_increasing (f : ℤ → fibComplLang) :
    (Function.Bijective f ∧
      (∀ ⦃m n : ℤ⦄, m < n → fibComplLt (f m).1 (f n).1) ∧
      (f 0).1 = [0]) ↔
      f = valFcEquiv.symm := by
  constructor
  · rintro ⟨hbij, hmono, hf0⟩
    set g : ℤ → ℤ := valFcEquiv ∘ f
    have hg_bij : Function.Bijective g := valFcEquiv.bijective.comp hbij
    have hg_mono : StrictMono g := fun m n hmn ↦
      (lem_valFc_is_increasing.2 (f m).2 (f n).2).mp (hmono hmn)
    have hg0 : g 0 = 0 := by
      change valFcEquiv (f 0) = 0
      rw [valFcEquiv_apply, hf0]; decide
    ext n : 1
    apply valFcEquiv.injective
    rw [valFcEquiv.apply_symm_apply]
    exact strictMono_bijective_int_eq_id hg_bij hg_mono hg0 n
  · rintro rfl
    exact ⟨valFcEquiv.symm.bijective, fun _ _ hmn ↦ repFc_fibComplLt_iff.mpr hmn, repFc_zero⟩

/-- Word-valued characterization of $\mathrm{rep}_{\mathcal{F}c}$: for any map
$f : \mathbb{Z} \to \Sigma^*$ taking values in
$D = \Sigma(\Sigma\Sigma)^* \setminus (\Sigma^* 11 \Sigma^* \cup 000 \Sigma^* \cup 101 \Sigma^*)$,
$f$ is an increasing bijection from $(\mathbb{Z}, <)$ to $(D, \prec)$ with $f(0) = 0$ if and only if
$f = \mathrm{rep}_{\mathcal{F}c}$. -/
theorem thm_repF_is_increasing_word (f : ℤ → List (Fin 2))
    (hf_mem : ∀ n : ℤ, f n ∈ fibComplLang) :
    (Set.BijOn f Set.univ fibComplLang ∧
      (∀ ⦃m n : ℤ⦄, m < n → fibComplLt (f m) (f n)) ∧
      f 0 = [0]) ↔
      f = repFc := by
  let F : ℤ → fibComplLang := fun n ↦ ⟨f n, hf_mem n⟩
  have hbij_iff : Set.BijOn f Set.univ fibComplLang ↔ Function.Bijective F := by
    refine ⟨fun ⟨_, hinj, hsurj⟩ ↦ ⟨fun a b hab ↦ hinj trivial trivial (congrArg Subtype.val hab),
      fun ⟨w, hw⟩ ↦ ?_⟩, fun ⟨hinj, hsurj⟩ ↦ ⟨fun n _ ↦ hf_mem n,
      fun a _ b _ hab ↦ hinj (Subtype.ext hab), fun w hw ↦ ?_⟩⟩
    · rcases hsurj hw with ⟨n, _, rfl⟩; exact ⟨n, rfl⟩
    · rcases hsurj ⟨w, hw⟩ with ⟨n, hn⟩; exact ⟨n, trivial, congrArg Subtype.val hn⟩
  have hF_eq_iff : F = valFcEquiv.symm ↔ f = repFc :=
    ⟨fun h ↦ funext fun n ↦ congrArg (fun g : ℤ → fibComplLang ↦ (g n).1) h,
      fun h ↦ funext fun n ↦ Subtype.ext (congrFun h n)⟩
  rw [hbij_iff, ← hF_eq_iff, ← thm_repF_is_increasing F]

/-- Auxiliary deduction of `repFc p.1 = p.2` across a finite table of `(n, w)` pairs. -/
private theorem forall_repFc_eq_of_forall_mem {l : List (ℤ × List (Fin 2))}
    (hl : ∀ p ∈ l, p.2 ∈ fibComplLang ∧ valFc p.2 = p.1) :
    ∀ p ∈ l, repFc p.1 = p.2 := by
  intro p hp; rcases hl p hp with ⟨hw, hval⟩; rw [← hval]; exact repFc_valFc hw

/-- Verification of all $30$ Fibonacci's complement representations $\mathrm{rep}_{\mathcal{F}c}(n)$
for $-10 \le n \le 19$. -/
theorem table_repFc_check :
    ∀ p ∈ ([
      (-10, [1, 0, 0, 0, 1, 0, 0]), (-9, [1, 0, 0, 0, 1, 0, 1]), (-8, [1, 0, 0, 1, 0, 0, 0]),
      (-7, [1, 0, 0, 1, 0, 0, 1]), (-6, [1, 0, 0, 1, 0, 1, 0]), (-5, [1, 0, 0, 0, 0]),
      (-4, [1, 0, 0, 0, 1]), (-3, [1, 0, 0, 1, 0]), (-2, [1, 0, 0]), (-1, [1]),
      (0, [0]), (1, [0, 0, 1]), (2, [0, 1, 0]), (3, [0, 0, 1, 0, 0]), (4, [0, 0, 1, 0, 1]),
      (5, [0, 1, 0, 0, 0]), (6, [0, 1, 0, 0, 1]), (7, [0, 1, 0, 1, 0]),
      (8, [0, 0, 1, 0, 0, 0, 0]), (9, [0, 0, 1, 0, 0, 0, 1]), (10, [0, 0, 1, 0, 0, 1, 0]),
      (11, [0, 0, 1, 0, 1, 0, 0]), (12, [0, 0, 1, 0, 1, 0, 1]), (13, [0, 1, 0, 0, 0, 0, 0]),
      (14, [0, 1, 0, 0, 0, 0, 1]), (15, [0, 1, 0, 0, 0, 1, 0]), (16, [0, 1, 0, 0, 1, 0, 0]),
      (17, [0, 1, 0, 0, 1, 0, 1]), (18, [0, 1, 0, 1, 0, 0, 0]), (19, [0, 1, 0, 1, 0, 0, 1])] :
        List (ℤ × List (Fin 2))),
      repFc p.1 = p.2 :=
  forall_repFc_eq_of_forall_mem (by decide)

/-- Verification of all $34$ Fibonacci complement representations $\mathrm{rep}_{\mathcal{F}c}(n)$
for $-13 \le n \le 20$ in the integer representation tree. -/
theorem fig_numeration_system_F_check :
    ∀ p ∈ ([
      (-13, [1, 0, 0, 0, 0, 0, 0]), (-12, [1, 0, 0, 0, 0, 0, 1]), (-11, [1, 0, 0, 0, 0, 1, 0]),
      (-10, [1, 0, 0, 0, 1, 0, 0]), (-9, [1, 0, 0, 0, 1, 0, 1]), (-8, [1, 0, 0, 1, 0, 0, 0]),
      (-7, [1, 0, 0, 1, 0, 0, 1]), (-6, [1, 0, 0, 1, 0, 1, 0]), (-5, [1, 0, 0, 0, 0]),
      (-4, [1, 0, 0, 0, 1]), (-3, [1, 0, 0, 1, 0]), (-2, [1, 0, 0]), (-1, [1]),
      (0, [0]), (1, [0, 0, 1]), (2, [0, 1, 0]), (3, [0, 0, 1, 0, 0]), (4, [0, 0, 1, 0, 1]),
      (5, [0, 1, 0, 0, 0]), (6, [0, 1, 0, 0, 1]), (7, [0, 1, 0, 1, 0]),
      (8, [0, 0, 1, 0, 0, 0, 0]), (9, [0, 0, 1, 0, 0, 0, 1]), (10, [0, 0, 1, 0, 0, 1, 0]),
      (11, [0, 0, 1, 0, 1, 0, 0]), (12, [0, 0, 1, 0, 1, 0, 1]), (13, [0, 1, 0, 0, 0, 0, 0]),
      (14, [0, 1, 0, 0, 0, 0, 1]), (15, [0, 1, 0, 0, 0, 1, 0]), (16, [0, 1, 0, 0, 1, 0, 0]),
      (17, [0, 1, 0, 0, 1, 0, 1]), (18, [0, 1, 0, 1, 0, 0, 0]), (19, [0, 1, 0, 1, 0, 0, 1]),
      (20, [0, 1, 0, 1, 0, 1, 0])] :
        List (ℤ × List (Fin 2))),
      repFc p.1 = p.2 :=
  forall_repFc_eq_of_forall_mem (by decide)

end Papers.arxiv_2205_02574
