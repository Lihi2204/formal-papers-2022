module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, Serge Adonsou, "On
   Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci",
   arXiv:2207.11331, https://arxiv.org/abs/2207.11331v1, DOI:
   https://doi.org/10.26637/mjm1003/003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11331.AnalyticBound
public import Papers.arxiv_2207_11331.BakerDavenportReduction
public import Papers.arxiv_2207_11331.FiniteSearch

import Mathlib.Tactic

/-!
# Main Theorem: Pillai's Problem for Padovan and Fibonacci Numbers

This module assembles the final classification for Pagdame Tiebekabe and Serge Adonsou, *On
Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci*
(`arXiv:2207.11331v1`), combining:

1. the three-stage Matveev analytic bound `pillai_analytic_bound` ($n < 7 \cdot 10^{47}$, via
   `PaperLib.Real.matveev_linearForm_log`, derived from the registered `PaperLib` megatheorem
   `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`);
2. the four-stage Baker–Davenport continued-fraction reduction `pillai_bakerDavenport_reduction`
   ($n \le 317$, proved under standard Lean axioms); and
3. the certified exhaustive finite search `pillai_finite_search_le_317` ($n \le 317$, $m \le 550$,
   proved under standard Lean axioms).

Together these prove Theorem 1.1 and the exactness and completeness of
Table 1. The module also records compiling counterexamples (proved under
standard Lean axioms) to the intermediate source discrepancies in `arXiv:2207.11331v1`.

## Main declarations

* `Papers.arxiv_2207_11331.HasTwoPillaiReps`: predicate asserting that $c \in \mathbb{Z}$ admits
  at least two distinct representations $(\mathcal{P}_m : \mathbb{Z}) - F_n = c$ with $m > 3$ and
  $n > 1$.
* `Papers.arxiv_2207_11331.pillai_ordered_n_le_317`,
  `Papers.arxiv_2207_11331.pillai_max_n_le_317`: combined Matveev + Baker–Davenport reduction to
  $n \le 317$.
* `Papers.arxiv_2207_11331.pillai_table_complete`,
  `Papers.arxiv_2207_11331.pillai_all_representations_eq_table`: completeness and exact
  row-by-row characterization of Table 1 across all $(m, n)$ with $m > 3$ and $n > 1$.
* `Papers.arxiv_2207_11331.theorem_principal`,
  `Papers.arxiv_2207_11331.theorem_principal_set`: Theorem 1.1,
  classifying all 35 multi-representable integers $c \in \mathbb{Z}$.
* `Papers.arxiv_2207_11331.not_printed_min_n_eq_twentyFour_fifteen`,
  `Papers.arxiv_2207_11331.not_m_le_190_from_bound_n_at_299`,
  `Papers.arxiv_2207_11331.not_printed_step2_rounding`,
  `Papers.arxiv_2207_11331.not_printed_step3_bound_at_4e47`: compiling counterexamples to the
  intermediate errata in Section 3 and Section 3.1 (complementing
  `not_printed_bound_n_twentyFour_fifteen` in `AnalyticBound.lean`).

## Source correspondence

* `main.tex`, Section 1, Theorem 1.1 (`\label{ppth:principal}`,
  lines 122–127): `HasTwoPillaiReps`, `theorem_principal`, `theorem_principal_set`.
* `main.tex`, Section 3 (lines 224–597) and Table 1
  (`\label{pplist}`, lines 598–678): `pillai_ordered_n_le_317`, `pillai_max_n_le_317`,
  `pillai_table_complete`, `pillai_all_representations_eq_table`.

## Formalization Notes

* Section 3, Equation (10b) (`\eqref{ppeq:min_n}`, `main.tex` line 240, `arXiv:2207.11331v1`):
  printed `=` instead of `\ge` before `\mathcal{P}_{m-5}`; refuted by
  `not_printed_min_n_eq_twentyFour_fifteen` and repaired by `padovan_sub_ge_padovan_sub_five` /
  `pillai_padovanAlpha_lt_goldenRatio`.
* Section 3, Equation (11) (`\eqref{ppeq:bound_n}`, `main.tex` line 245, `arXiv:2207.11331v1`):
  `m - 1` and `m - 7` transposed; refuted by `not_printed_bound_n_twentyFour_fifteen` and repaired
  by `pillai_bound_n`.
* Section 3 (`main.tex` line 248, `arXiv:2207.11331v1`): deducing `m \le 190` from `n < 300`
  inverts `\log \alpha / \log \delta`; refuted by `not_m_le_190_from_bound_n_at_299` and repaired by
  `pillai_padovan_le_550_of_fib_le_317`.
* Section 3.1, Equation (15) and Equation (17b) (`\eqref{ppmaj_h(gamma_1)}`, `\eqref{max}`,
  `main.tex` lines 359, 362, 369, 373, 433, `arXiv:2207.11331v1`): Case 1 rounds down
  `\frac{1}{2} \cdot 8.45 \cdot 10^{13} = 4.225 \cdot 10^{13}` to `4.22 \cdot 10^{13}` and
  prints `2.96 \cdot 10^{27} (1 + \log 2n)^2`; refuted by `not_printed_step2_rounding` and repaired
  by `pillai_step2_max_lt` (`2.97 \cdot 10^{27} (1 + \log 2n)^2`).
* Section 3.1 (`main.tex` lines 468–470, `arXiv:2207.11331v1`): omits `\log \delta` when comparing
  Matveev's lower bound on `\log |\Lambda_3|` with Equation (18)
  (`|\Lambda_3| < 13.8 \delta^{4-n}`); refuted by `not_printed_step3_bound_at_4e47` and repaired by
  `pillai_step3_log_bound` and `pillai_analytic_bound` ($n < 7 \cdot 10^{47}$).
-/

public section

namespace Papers.arxiv_2207_11331

/-! ## 1. Multi-Representable Integers and Combined Reduction to $n \le 317$ -/

/-- Predicate asserting that an integer $c \in \mathbb{Z}$ admits at least two distinct
representations of the form $(\mathcal{P}_m : \mathbb{Z}) - F_n = c$ with $m > 3$ and $n > 1$. -/
def HasTwoPillaiReps (c : ℤ) : Prop :=
  ∃ m₁ n₁ m n : ℕ,
    3 < m₁ ∧ 1 < n₁ ∧ 3 < m ∧ 1 < n ∧ (m₁, n₁) ≠ (m, n) ∧
      (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ) = c ∧
      (padovan m : ℤ) - (Nat.fib n : ℤ) = c

/-- Characterization of `HasTwoPillaiReps c`. -/
@[simp]
theorem hasTwoPillaiReps_iff (c : ℤ) :
    HasTwoPillaiReps c ↔
      ∃ m₁ n₁ m n : ℕ,
        3 < m₁ ∧ 1 < n₁ ∧ 3 < m ∧ 1 < n ∧ (m₁, n₁) ≠ (m, n) ∧
          (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ) = c ∧
          (padovan m : ℤ) - (Nat.fib n : ℤ) = c :=
  Iff.rfl

/-- Equivalence between `HasTwoPillaiReps c` and `Set.Nontrivial` on the solution set. -/
theorem hasTwoPillaiReps_iff_nontrivial (c : ℤ) :
    HasTwoPillaiReps c ↔
      Set.Nontrivial
        {p : ℕ × ℕ | 3 < p.1 ∧ 1 < p.2 ∧ (padovan p.1 : ℤ) - (Nat.fib p.2 : ℤ) = c} := by
  constructor
  · rintro ⟨m₁, n₁, m, n, hm₁, hn₁, hm, hn, hne, hc₁, hc₂⟩
    exact ⟨(m₁, n₁), ⟨hm₁, hn₁, hc₁⟩, (m, n), ⟨hm, hn, hc₂⟩, hne⟩
  · rintro ⟨⟨m₁, n₁⟩, ⟨hm₁, hn₁, hc₁⟩, ⟨m, n⟩, ⟨hm, hn, hc₂⟩, hne⟩
    exact ⟨m₁, n₁, m, n, hm₁, hn₁, hm, hn, hne, hc₁, hc₂⟩

/-- Combined Matveev + Baker–Davenport reduction: every ordered solution $(m, m_1, n, n_1)$ of
$\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1}$ with $3 < m_1 < m$ and $1 < n_1 < n$
satisfies $n \le 317$. -/
theorem pillai_ordered_n_le_317 {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    n ≤ 317 :=
  pillai_bakerDavenport_reduction hm₁ hm hn₁ hn heq
    (pillai_analytic_bound hm₁ hm hn₁ hn heq).1

/-- Symmetric reduction: any two distinct representations $(m_1, n_1) \ne (m, n)$ with $m_1, m > 3$,
$n_1, n > 1$, and $\mathcal{P}_{m_1} - F_{n_1} = \mathcal{P}_m - F_n$ satisfy $n_1 \le 317$ and
$n \le 317$. -/
theorem pillai_max_n_le_317 {m₁ n₁ m n : ℕ}
    (hm₁ : 3 < m₁) (hn₁ : 1 < n₁) (hm : 3 < m) (hn : 1 < n)
    (hne : (m₁, n₁) ≠ (m, n))
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    n₁ ≤ 317 ∧ n ≤ 317 := by
  have hne' : (n, m) ≠ (n₁, m₁) := fun h ↦
    hne (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)
  have hm_ne : m ≠ m₁ := pillai_ne_m_of_ne_pair hn hn₁ hne' heq
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hnn : n < n₁ := (pillai_lt_n_of_lt_m hm hlt heq.symm).1
    have hn₁_le : n₁ ≤ 317 := pillai_ordered_n_le_317 hm hlt hn hnn heq.symm
    exact ⟨hn₁_le, by omega⟩
  · have hnn : n₁ < n := (pillai_lt_n_of_lt_m hm₁ hgt heq).1
    have hn_le : n ≤ 317 := pillai_ordered_n_le_317 hm₁ hgt hn₁ hnn heq
    exact ⟨by omega, hn_le⟩

/-! ## 2. Global Completeness of the Representation Table and Main Classification -/

/-- Global completeness of `pillaiTable`: for any two distinct representations $(m_1, n_1) \ne
(m, n)$ of $c \in \mathbb{Z}$ as $\mathcal{P}_m - F_n$ with $m_1, m > 3$ and $n_1, n > 1$, the
integer $c$ belongs to `pillaiValues` and both pairs appear in the row of $c$ in `pillaiTable`. -/
theorem pillai_table_complete {m₁ n₁ m n : ℕ} {c : ℤ}
    (hm₁ : 3 < m₁) (hn₁ : 1 < n₁) (hm : 3 < m) (hn : 1 < n)
    (hne : (m₁, n₁) ≠ (m, n))
    (hc₁ : (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ) = c)
    (hc₂ : (padovan m : ℤ) - (Nat.fib n : ℤ) = c) :
    c ∈ pillaiValues ∧ ∃ ps, (c, ps) ∈ pillaiTable ∧ (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  obtain ⟨hn₁_le, hn_le⟩ := pillai_max_n_le_317 hm₁ hn₁ hm hn hne (hc₂.trans hc₁.symm)
  exact pillai_finite_search_le_317 hm₁ hn₁ hm hn hne hn₁_le hn_le hc₁ hc₂

private lemma pillaiTable_keys_nodup : (pillaiTable.map Prod.fst).Nodup := by
  rw [pillaiTable_def.2, pillaiValues_def]
  decide

private lemma list_unique_row {α β : Type*} {L : List (α × β)} (hnd : (L.map Prod.fst).Nodup)
    {c : α} {ps₁ ps₂ : β} (h₁ : (c, ps₁) ∈ L) (h₂ : (c, ps₂) ∈ L) : ps₁ = ps₂ := by
  induction L with
  | nil => cases h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h1eq | h1tl <;> rcases List.mem_cons.mp h₂ with h2eq | h2tl
    · exact congrArg Prod.snd (h1eq.trans h2eq.symm)
    · exfalso
      have hfst : hd.1 = c := congrArg Prod.fst h1eq.symm
      exact hnd.1 (hfst ▸ List.mem_map.mpr ⟨(c, ps₂), h2tl, rfl⟩)
    · exfalso
      have hfst : hd.1 = c := congrArg Prod.fst h2eq.symm
      exact hnd.1 (hfst ▸ List.mem_map.mpr ⟨(c, ps₁), h1tl, rfl⟩)
    · exact ih hnd.2 h1tl h2tl

private lemma pillaiTable_unique_row {c : ℤ} {ps₁ ps₂ : List (ℕ × ℕ)}
    (h₁ : (c, ps₁) ∈ pillaiTable) (h₂ : (c, ps₂) ∈ pillaiTable) : ps₁ = ps₂ :=
  list_unique_row pillaiTable_keys_nodup h₁ h₂

/-- Exact row-by-row characterization of `pillaiTable`: for every entry `(c, ps) ∈ pillaiTable`,
the pairs `(m, n) ∈ ps` are precisely all representations of $c$ as $\mathcal{P}_m - F_n$ with
$m > 3$ and $n > 1$. -/
theorem pillai_all_representations_eq_table {c : ℤ} {ps : List (ℕ × ℕ)}
    (hrow : (c, ps) ∈ pillaiTable) (m n : ℕ) :
    (3 < m ∧ 1 < n ∧ (padovan m : ℤ) - (Nat.fib n : ℤ) = c) ↔ (m, n) ∈ ps := by
  obtain ⟨hlen, hnodup, hsound⟩ := pillaiTable_sound hrow
  constructor
  · rintro ⟨hm, hn, hc⟩
    rcases ps with _ | ⟨⟨m₁, n₁⟩, _ | ⟨⟨m₂, n₂⟩, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [List.nodup_cons] at hnodup
      have hne12 : (m₁, n₁) ≠ (m₂, n₂) := fun h ↦ hnodup.1 (h ▸ List.mem_cons_self)
      have hpick : ∃ p ∈ (m₁, n₁) :: (m₂, n₂) :: rest, p ≠ (m, n) := by
        by_cases h1 : (m₁, n₁) = (m, n)
        · exact ⟨(m₂, n₂), List.mem_cons_of_mem _ List.mem_cons_self,
            fun h2 ↦ hne12 (h1.trans h2.symm)⟩
        · exact ⟨(m₁, n₁), List.mem_cons_self, h1⟩
      obtain ⟨⟨m', n'⟩, hp_mem, hp_ne⟩ := hpick
      obtain ⟨hm', hn', hc'⟩ := hsound m' n' hp_mem
      obtain ⟨_, ps', hrow', _, hmn_mem⟩ := pillai_table_complete hm' hn' hm hn hp_ne hc' hc
      rwa [pillaiTable_unique_row hrow' hrow] at hmn_mem
  · exact hsound m n

/-- Main Pillai classification: the only integers $c$ having at least two distinct representations
of the form $\mathcal{P}_m - F_n$ with $m > 3$ and $n > 1$ are the 35 integers listed in
`pillaiValues`. -/
theorem theorem_principal (c : ℤ) : HasTwoPillaiReps c ↔ c ∈ pillaiValues := by
  constructor
  · rintro ⟨m₁, n₁, m, n, hm₁, hn₁, hm, hn, hne, hc₁, hc₂⟩
    exact (pillai_table_complete hm₁ hn₁ hm hn hne hc₁ hc₂).1
  · exact pillaiValues_has_two_reps

/-- Explicit set-theoretic formulation of the Padovan–Fibonacci Pillai classification: the solution
set $\{(m, n) \in \mathbb{N}^2 \mid m > 3,\ n > 1,\ (\mathcal{P}_m : \mathbb{Z}) - F_n = c\}$ is
nontrivial if and only if $c$ belongs to the explicit 35-element finite set of integers. -/
theorem theorem_principal_set (c : ℤ) :
    Set.Nontrivial
        {p : ℕ × ℕ | 3 < p.1 ∧ 1 < p.2 ∧ (padovan p.1 : ℤ) - (Nat.fib p.2 : ℤ) = c} ↔
      c ∈ ({-226, -82, -52, -30, -27, -18, -9, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 6,
            7, 8, 10, 11, 13, 15, 16, 20, 25, 31, 32, 36, 44, 52, 62, 111, 262} : Finset ℤ) := by
  rw [← hasTwoPillaiReps_iff_nontrivial, theorem_principal, pillaiValues_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]

/-- Concrete positive witness: $c = 6$ admits multiple representations (e.g. $(8, 2)$ and
$(9, 4)$), proved directly under standard Lean axioms. -/
theorem hasTwoPillaiReps_six : HasTwoPillaiReps 6 :=
  ⟨8, 2, 9, 4, by decide⟩

/-- Concrete negative witness: $c = 5$ does not admit two distinct representations with $m > 3$
and $n > 1$. -/
theorem not_hasTwoPillaiReps_five : ¬ HasTwoPillaiReps 5 := by
  rw [theorem_principal, pillaiValues_def]
  decide

/-! ## 3. Compiling Counterexamples to Intermediate Errata in `arXiv:2207.11331v1` -/

/-- Counterexample to the equality $\mathcal{P}_m - \mathcal{P}_{m_1} = \mathcal{P}_{m-5}$: the
genuine solution $(m, n) = (24, 15)$, $(m_1, n_1) = (9, 4)$ satisfies all standing hypotheses
while $\mathcal{P}_{24} - \mathcal{P}_9 = 607 \ne 151 = \mathcal{P}_{19}$. -/
theorem not_printed_min_n_eq_twentyFour_fifteen :
    (3 < 9 ∧ 9 < 24 ∧ 1 < 4 ∧ 4 < 15 ∧
      (padovan 24 : ℤ) - (Nat.fib 15 : ℤ) = (padovan 9 : ℤ) - (Nat.fib 4 : ℤ)) ∧
    padovan 24 - padovan 9 ≠ padovan (24 - 5) := by
  decide

/-- Counterexample to deducing $m \le 190$ from $n < 300$ and the repaired logarithmic sandwich:
the pair $(m, n) = (510, 299)$ satisfies $n < 300$ and both sides of `pillai_bound_n`, yet
$m = 510 > 190$. -/
theorem not_m_le_190_from_bound_n_at_299 :
    299 < 300 ∧
    1 + (Real.log padovanAlpha / Real.log Real.goldenRatio) * ((510 : ℝ) - 7) < (299 : ℝ) ∧
    (299 : ℝ) < (Real.log padovanAlpha / Real.log Real.goldenRatio) * ((510 : ℝ) - 1) + 4 ∧
    ¬ (510 ≤ 190) := by
  obtain ⟨_, hlo, hhi⟩ := log_padovanAlpha_div_log_goldenRatio_bounds
  exact ⟨by decide, by nlinarith, by nlinarith, by decide⟩

/-- Counterexample showing that the unrounded Matveev chain from Step 1 to Case 1 exceeds both the
downward-rounded Case 1 height coefficient $4.22 \cdot 10^{13}$ and the resulting Case 1 constant
$2.96 \cdot 10^{27}$: with $M_0 = C(3, 6) \cdot (3 \log \delta)(2 \log \alpha)$ and
$C_1 = M_0 \cdot 6 h(\sqrt{5} a)$, one has $\frac{1}{2} C_1 > 4.22 \cdot 10^{13}$,
$3 C_1 > 2.53 \cdot 10^{14}$, and $M_0 \cdot (3 C_1) > 2.96 \cdot 10^{27}$. -/
theorem not_printed_step2_rounding :
    let M₀ : ℝ := matveevConst 3 6 * (3 * Real.log Real.goldenRatio) * (2 * Real.log padovanAlpha)
    let C₁ : ℝ := M₀ * (6 * NumberField.absLogHeight₁ (Real.sqrt 5 * padovanCoeffA))
    ¬ (C₁ / 2 ≤ 4.22e13) ∧ ¬ (3 * C₁ ≤ 2.53e14) ∧ ¬ (M₀ * (3 * C₁) ≤ 2.96e27) := by
  intro M₀ C₁
  have hS : (0 : ℝ) < scale448 := Nat.cast_pos.mpr scale448_pos
  have hlog2_lo : 0.693147 < Real.log 2 := by
    have h := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 2) 7
    iterate 7 rw [atanhTaylor_succ] at h
    rw [atanhTaylor_zero_right] at h; norm_num at h; linarith [(abs_le.mp h).1]
  have hlog15_lo : 0.405465 < Real.log (3 / 2) := by
    have h := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 3 / 2) 5
    iterate 5 rw [atanhTaylor_succ] at h
    rw [atanhTaylor_zero_right] at h; norm_num at h; linarith [(abs_le.mp h).1]
  have hlog6_lo : 1.791759 < Real.log (6 : ℕ) := by
    have h6 : ((6 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (3 / 2) := by norm_num
    rw [h6, Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num; linarith
  have hs3_lo : 1.73205 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hlogd_lo : 0.481211 < Real.log Real.goldenRatio := by
    have h1 : (481211 : ℝ) * scale448 < 1000000 * (logDeltaLit.1 : ℝ) := by
      exact_mod_cast (by decide : 481211 * scale448 < 1000000 * logDeltaLit.1)
    nlinarith [logDelta_bounds_lit.1]
  have hloga_lo : 0.281199 < Real.log padovanAlpha := by
    have h1 : (281199 : ℝ) * scale448 < 1000000 * (logAlphaLit.1 : ℝ) := by
      exact_mod_cast (by decide : 281199 * scale448 < 1000000 * logAlphaLit.1)
    nlinarith [logAlpha_bounds_lit.1]
  have hM0_lo : 1.16837e13 < M₀ := by
    have hrpow : ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) = 81 * Real.sqrt 3 := by
      rw [Nat.cast_ofNat, show (4.5 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]; norm_num
    have hC_lo : 1.439068e13 < matveevConst 3 6 := by
      rw [matveevConst_def, hrpow]; norm_num; nlinarith
    have hda_lo : 0.811896 < (3 * Real.log Real.goldenRatio) * (2 * Real.log padovanAlpha) := by
      nlinarith
    have hprod : (1.439068e13 : ℝ) * 0.811896 <
        matveevConst 3 6 * ((3 * Real.log Real.goldenRatio) * (2 * Real.log padovanAlpha)) :=
      mul_lt_mul'' hC_lo hda_lo (by norm_num) (by norm_num)
    have hM0_eq : M₀ = matveevConst 3 6 *
        ((3 * Real.log Real.goldenRatio) * (2 * Real.log padovanAlpha)) := by dsimp [M₀]; ring
    rw [hM0_eq]; exact lt_trans (by norm_num) hprod
  have h6h_lo : 7.2292 < 6 * NumberField.absLogHeight₁ (Real.sqrt 5 * padovanCoeffA) := by
    rw [six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_eq]
    have hg_pos : 0 < Real.sqrt 5 * padovanCoeffA :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) padovanCoeffA_pos
    have hsplit : Real.log (529 * 5 * padovanCoeffA ^ 2) =
        2 * Real.log 23 + 2 * Real.log (Real.sqrt 5 * padovanCoeffA) := by
      rw [show (529 : ℝ) * 5 * padovanCoeffA ^ 2 = (23 : ℝ) ^ 2 * (Real.sqrt 5 * padovanCoeffA) ^ 2
        by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hlogg_lo : 0.479145 < Real.log (Real.sqrt 5 * padovanCoeffA) := by
      have h1 : (479145 : ℝ) * scale448 < 1000000 * (logGammaLit.1 : ℝ) := by
        exact_mod_cast (by decide : 479145 * scale448 < 1000000 * logGammaLit.1)
      nlinarith [logGamma_bounds_lit.1]
    have hlog23_lo : 3.13549 < Real.log 23 := by
      have hsplit23 : Real.log 23 = 4 * Real.log 2 + Real.log (23 / 16) := by
        rw [show (23 : ℝ) = (2 : ℝ) ^ 4 * (23 / 16) by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
      have hrem := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 23 / 16) 4
      iterate 4 rw [atanhTaylor_succ] at hrem
      rw [atanhTaylor_zero_right] at hrem; norm_num at hrem; linarith [(abs_le.mp hrem).1]
    rw [hsplit]; linarith
  have hC1_lo : 8.4463e13 < C₁ := by
    dsimp [C₁]
    exact lt_trans (by norm_num) (mul_lt_mul'' hM0_lo h6h_lo (by norm_num) (by norm_num))
  have h3C1_lo : 2.53389e14 < 3 * C₁ := by linarith
  have hM03C1_lo : 2.9605e27 < M₀ * (3 * C₁) :=
    lt_trans (by norm_num) (mul_lt_mul'' hM0_lo h3C1_lo (by norm_num) (by norm_num))
  refine ⟨by push Not; linarith, by push Not; linarith, by push Not; linarith⟩

/-- Counterexample to omitting $\log \delta$ in the final Matveev comparison: at
$n = 4 \cdot 10^{47} \ge 300$, the true comparison
$(n - 4) \log \delta - \log 13.8 < 2.081 \cdot 10^{41} (1 + \log(2n))^3$ holds, whereas both
$n - 4 < 2.08 \cdot 10^{41} (1 + \log(2n))^3$ and $n < 2.83 \cdot 10^{47}$ fail. -/
theorem not_printed_step3_bound_at_4e47 :
    let n : ℕ := 4 * 10 ^ 47
    300 ≤ n ∧
    ((n : ℝ) - 4) * Real.log Real.goldenRatio - Real.log 13.8 <
      2.081e41 * (1 + Real.log (2 * (n : ℝ))) ^ 3 ∧
    ¬ ((n : ℝ) - 4 < 2.08e41 * (1 + Real.log (2 * (n : ℝ))) ^ 3) ∧
    ¬ ((n : ℝ) < 2.83e47) := by
  intro n
  have hlog2_lo : 0.6931 < Real.log 2 := by
    have h := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 2) 4
    rw [atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_succ,
      atanhTaylor_zero_right] at h
    norm_num at h; linarith [(abs_le.mp h).1]
  have hlog2_hi : Real.log 2 < 0.6932 := by
    have h := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 2) 4
    rw [atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_succ,
      atanhTaylor_zero_right] at h
    norm_num at h; linarith [(abs_le.mp h).2]
  have hlogd_hi : Real.log Real.goldenRatio < 0.4813 := by
    have hs5 : Real.sqrt 5 < 2.2361 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have hd : Real.goldenRatio < 1.6181 := by rw [Real.goldenRatio]; linarith
    have h1 := Real.log_lt_log Real.goldenRatio_pos hd
    have h2 := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 1.6181) 3
    rw [atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_zero_right] at h2
    norm_num at h1 h2; linarith [(abs_le.mp h2).2]
  have hn_val : (n : ℝ) = 4e47 := by dsimp [n]; norm_num
  have h159 : (2 : ℝ) ^ 159 < 2 * (n : ℝ) := by rw [hn_val]; norm_num
  have h160 : 2 * (n : ℝ) < (2 : ℝ) ^ 160 := by rw [hn_val]; norm_num
  have hlog_lo : 111 < 1 + Real.log (2 * (n : ℝ)) := by
    have h := Real.log_lt_log (by positivity) h159
    rw [Real.log_pow, show ((159 : ℕ) : ℝ) = 159 by norm_num] at h; linarith
  have hlog_hi : 1 + Real.log (2 * (n : ℝ)) < 112 := by
    have h := Real.log_lt_log (by rw [hn_val]; positivity) h160
    rw [Real.log_pow, show ((160 : ℕ) : ℝ) = 160 by norm_num] at h; linarith
  have hcube_lo : (1367631 : ℝ) < (1 + Real.log (2 * (n : ℝ))) ^ 3 :=
    lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ hlog_lo (by norm_num) (by decide : 3 ≠ 0))
  have hcube_hi : (1 + Real.log (2 * (n : ℝ))) ^ 3 < (1404928 : ℝ) :=
    lt_of_lt_of_eq (pow_lt_pow_left₀ hlog_hi (by linarith) (by decide : 3 ≠ 0)) (by norm_num)
  have hlog138_pos : 0 < Real.log 13.8 := Real.log_pos (by norm_num)
  have hmul_lo : (2.8e47 : ℝ) < 2.081e41 * (1 + Real.log (2 * (n : ℝ))) ^ 3 :=
    lt_trans (by norm_num) (mul_lt_mul_of_pos_left hcube_lo (by norm_num))
  have hmul_hi : 2.08e41 * (1 + Real.log (2 * (n : ℝ))) ^ 3 < (3.0e47 : ℝ) :=
    lt_trans (mul_lt_mul_of_pos_left hcube_hi (by norm_num)) (by norm_num)
  have hlhs_lt : ((n : ℝ) - 4) * Real.log Real.goldenRatio < (2.0e47 : ℝ) := by
    rw [hn_val]
    exact (mul_lt_mul_of_pos_left hlogd_hi (by norm_num)).trans (by norm_num)
  refine ⟨by dsimp [n]; norm_num, by linarith, ?_, ?_⟩
  · push Not
    have h4 : (3.0e47 : ℝ) ≤ (n : ℝ) - 4 := by rw [hn_val]; norm_num
    linarith
  · rw [hn_val]; norm_num

end Papers.arxiv_2207_11331
