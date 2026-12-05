module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.Language
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2202_04938.BetaExpansion

/-!
# Positional Numeration Systems, Greedy Representations, and Bertrand Conditions

This module formalizes positional numeration systems over $\mathbb{N}$, their finite digit
alphabets $A_U$, greedy representations $\mathrm{rep}_U(n)$, numeration languages
$\mathcal{N}_U = 0^* \mathrm{rep}_U(\mathbb{N})$, Bertrand numeration systems, the two
non-Bertrand examples from Section 3, and the three technical lemmas on suffix bounds,
factoriality, and convergence of $\mathrm{rep}_U(U(i) - 1)$ for Bertrand systems.

## Main declarations

- `IsPositionalNumeration`, `alphabetBound`, `alphabetSet`:
  positional numeration systems with bounded step ratios and canonical finite alphabet $A_U$.
- `evalDigits`, `greedyRepAux`, `greedyRepLen`, `greedyRep`, `greedyRep_unique`,
  `greedyRep_lt_greedyRep_of_lt`, `greedyRep_U_sub_one_maximal`:
  positional evaluation, fixed-length and canonical greedy representations, uniqueness,
  monotonicity, and maximality of $\mathrm{rep}_U(U(i) - 1)$.
- `repLanguage`, `numerationLanguage`, `languageFactors`, `IsBertrandNumeration`:
  greedy representation set, numeration language $\mathcal{N}_U$, suffix closure, and the
  Bertrand condition.
- `exampleU1`, `exampleU2`, `not_isBertrandNumeration_exampleU1`,
  `not_isBertrandNumeration_exampleU2`: non-prolongable and non-prefix-closed examples.
- `lem_repU_equal_suff`, `lem_fac_bertrand`, `lem_convergence_bertrand`:
  suffix characterization of $\mathcal{N}_U$, factoriality of $\mathcal{N}_U$ for Bertrand systems,
  and infinite-word prefix characterization of Bertrand numeration systems.

## Source correspondence

- `paper.tex` (`arXiv:2202.04938`):
  - Section 1 (lines 94–104), `\label{Eq : BertrandCondition}` — `IsPositionalNumeration`,
    `alphabetBound`, `alphabetSet`, `evalDigits`, `greedyRep`, `greedyRep_unique`,
    `numerationLanguage`, `IsBertrandNumeration`.
  - Section 3, Example 1 (lines 139–143) — `exampleU1`, `exampleU2`,
    `not_isBertrandNumeration_exampleU1`, `not_isBertrandNumeration_exampleU2`.
  - Section 3, `\label{Lem : RepUEqualSuff}` (line 262) — `lem_repU_equal_suff`.
  - Section 3, `\label{Lem : FacBertrand}` (line 271) — `lem_fac_bertrand`.
  - Section 3, `\label{Lem : ConvergenceBertrand}` (line 283) — `lem_convergence_bertrand`.

-/

@[expose] public section

namespace Papers.arxiv_2202_04938

open SymbolicDynamics.FullShift
open scoped Computability

section PositionalNumeration

/-- A positional numeration system is a strictly increasing sequence `U : ℕ → ℕ` with `U 0 = 1`
and bounded step quotients `U (i + 1) / U i`. -/
def IsPositionalNumeration (U : ℕ → ℕ) : Prop :=
  StrictMono U ∧ U 0 = 1 ∧ ∃ C : ℝ, ∀ i : ℕ, (U (i + 1) : ℝ) / (U i : ℝ) ≤ C

/-- Definitional unfolding for `IsPositionalNumeration`. -/
lemma isPositionalNumeration_def (U : ℕ → ℕ) :
    IsPositionalNumeration U =
      (StrictMono U ∧ U 0 = 1 ∧ ∃ C : ℝ, ∀ i : ℕ, (U (i + 1) : ℝ) / (U i : ℝ) ≤ C) := rfl

/-- Characterization of `IsPositionalNumeration`. -/
lemma isPositionalNumeration_iff {U : ℕ → ℕ} :
    IsPositionalNumeration U ↔
      StrictMono U ∧ U 0 = 1 ∧ ∃ C : ℝ, ∀ i : ℕ, (U (i + 1) : ℝ) / (U i : ℝ) ≤ C := Iff.rfl

/-- Strict monotonicity extracted from `IsPositionalNumeration`. -/
lemma IsPositionalNumeration.strictMono {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    StrictMono U := hU.1

/-- Base value `U 0 = 1` extracted from `IsPositionalNumeration`. -/
lemma IsPositionalNumeration.apply_zero {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    U 0 = 1 := hU.2.1

/-- Every term `U i` of a positional numeration system is at least `1`. -/
lemma IsPositionalNumeration.one_le_apply {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (i : ℕ) :
    1 ≤ U i := hU.apply_zero ▸ hU.strictMono.monotone (Nat.zero_le i)

/-- Every term `U i` of a positional numeration system is strictly positive. -/
lemma IsPositionalNumeration.pos_apply {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (i : ℕ) :
    0 < U i := hU.one_le_apply i

/-- Every term `U i` of a positional numeration system satisfies `i + 1 ≤ U i`. -/
lemma IsPositionalNumeration.add_one_le_apply {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (i : ℕ) :
    i + 1 ≤ U i := by
  induction i with
  | zero => exact hU.apply_zero.ge
  | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hU.strictMono (Nat.lt_succ_self i)))

/-- A sequence `U : ℕ → ℕ` is a positional numeration system iff it is strictly increasing with
`U 0 = 1` and admits a uniform natural-number multiplier bound `U (i + 1) ≤ M * U i`. -/
theorem isPositionalNumeration_iff_exists_nat_bound {U : ℕ → ℕ} :
    IsPositionalNumeration U ↔
      StrictMono U ∧ U 0 = 1 ∧ ∃ M : ℕ, ∀ i : ℕ, U (i + 1) ≤ M * U i := by
  have hpos_of : ∀ (hmono : StrictMono U) (h0 : U 0 = 1) (i : ℕ), (0 : ℝ) < (U i : ℝ) :=
    fun hmono h0 i ↦ by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (h0 ▸ hmono.monotone (Nat.zero_le i))
  constructor
  · rintro ⟨hmono, h0, C, hC⟩
    refine ⟨hmono, h0, ⌈C⌉₊, fun i ↦ ?_⟩
    have hpos := hpos_of hmono h0 i
    exact_mod_cast ((div_le_iff₀ hpos).mp (hC i)).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil C) hpos.le)
  · rintro ⟨hmono, h0, M, hM⟩
    refine ⟨hmono, h0, (M : ℝ), fun i ↦ ?_⟩
    rw [div_le_iff₀ (hpos_of hmono h0 i)]
    exact_mod_cast hM i

/-- The strict upper bound $\sup_{i \ge 0} \lceil U(i + 1) / U(i) \rceil$ on the digits of $U$. -/
noncomputable def alphabetBound (U : ℕ → ℕ) : ℕ :=
  sSup (Set.range fun i : ℕ ↦ ⌈(U (i + 1) : ℝ) / (U i : ℝ)⌉₊)

/-- Definitional unfolding for `alphabetBound`. -/
lemma alphabetBound_def (U : ℕ → ℕ) :
    alphabetBound U = sSup (Set.range fun i : ℕ ↦ ⌈(U (i + 1) : ℝ) / (U i : ℝ)⌉₊) := rfl

/-- The finite digit alphabet $A_U = \{0, \ldots, \sup_{i \ge 0} \lceil U(i+1)/U(i)\rceil - 1\}$. -/
noncomputable def alphabetSet (U : ℕ → ℕ) : Set ℕ := Set.Iio (alphabetBound U)

/-- Definitional unfolding for `alphabetSet`. -/
lemma alphabetSet_def (U : ℕ → ℕ) : alphabetSet U = Set.Iio (alphabetBound U) := rfl

/-- Membership characterization for `alphabetSet U`. -/
@[simp] lemma mem_alphabetSet_iff {U : ℕ → ℕ} {a : ℕ} :
    a ∈ alphabetSet U ↔ a < alphabetBound U := Iff.rfl

/-- For a positional numeration system `U`, the range of ceiling quotients is bounded above. -/
lemma IsPositionalNumeration.bddAbove_alphabetRange {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    BddAbove (Set.range fun i : ℕ ↦ ⌈(U (i + 1) : ℝ) / (U i : ℝ)⌉₊) := by
  obtain ⟨C, hC⟩ := hU.2.2
  exact ⟨⌈C⌉₊, by rintro _ ⟨i, rfl⟩; exact Nat.ceil_mono (hC i)⟩

/-- Every positional numeration system has `alphabetBound U ≥ 2`. -/
lemma two_le_alphabetBound {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    2 ≤ alphabetBound U := by
  have h1 : 2 ≤ U 1 := by have hlt := hU.strictMono Nat.zero_lt_one; rwa [hU.apply_zero] at hlt
  exact h1.trans (le_csSup hU.bddAbove_alphabetRange ⟨0, by simp [hU.apply_zero]⟩)

/-- `0` always belongs to the digit alphabet `alphabetSet U`. -/
lemma zero_mem_alphabetSet {U : ℕ → ℕ} (hU : IsPositionalNumeration U) : 0 ∈ alphabetSet U :=
  Nat.lt_of_lt_of_le (by norm_num) (two_le_alphabetBound hU)

/-- Closed-interval characterization `A_U = Set.Iic (alphabetBound U - 1)`. -/
lemma alphabetSet_eq_Iic {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    alphabetSet U = Set.Iic (alphabetBound U - 1) := by
  ext a; have h2 := two_le_alphabetBound hU; simp only [mem_alphabetSet_iff, Set.mem_Iic]; omega

/-- Every quotient `m / U i` with `m < U (i + 1)` lies strictly below `alphabetBound U`. -/
lemma div_lt_alphabetBound {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {i m : ℕ}
    (hm : m < U (i + 1)) : m / U i < alphabetBound U := by
  have hposr : (0 : ℝ) < (U i : ℝ) := by exact_mod_cast hU.pos_apply i
  have hreal : ((m / U i : ℕ) : ℝ) < (U (i + 1) : ℝ) / (U i : ℝ) := by
    rw [lt_div_iff₀ hposr]
    exact_mod_cast lt_of_le_of_lt (Nat.div_mul_le_self m (U i)) hm
  have hlt_ceil : m / U i < ⌈(U (i + 1) : ℝ) / (U i : ℝ)⌉₊ := by
    exact_mod_cast lt_of_lt_of_le hreal (Nat.le_ceil _)
  exact lt_of_lt_of_le hlt_ceil (le_csSup hU.bddAbove_alphabetRange ⟨i, rfl⟩)

end PositionalNumeration

section GreedyRepresentation

/-- Positional evaluation of a big-endian digit list `a_1 ⋯ a_ℓ` with respect to `U`. -/
def evalDigits (U : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: w => a * U w.length + evalDigits U w

/-- Definitional unfolding for `evalDigits`. -/
lemma evalDigits_def (U : ℕ → ℕ) (w : List ℕ) :
    evalDigits U w = match w with | [] => 0 | a :: w => a * U w.length + evalDigits U w := by
  cases w <;> rfl

/-- Evaluation of the empty digit word is `0`. -/
@[simp] lemma evalDigits_nil (U : ℕ → ℕ) : evalDigits U [] = 0 := rfl

/-- Evaluation step on a cons cell `a :: w`. -/
@[simp] lemma evalDigits_cons (U : ℕ → ℕ) (a : ℕ) (w : List ℕ) :
    evalDigits U (a :: w) = a * U w.length + evalDigits U w := rfl

/-- Evaluation of a single-digit word `[a]`. -/
lemma evalDigits_singleton (U : ℕ → ℕ) (a : ℕ) : evalDigits U [a] = a * U 0 := by simp

/-- Evaluation of a concatenated digit word `u ++ v`. -/
lemma evalDigits_append (U : ℕ → ℕ) (u v : List ℕ) :
    evalDigits U (u ++ v) = evalDigits (fun j ↦ U (j + v.length)) u + evalDigits U v := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append, evalDigits_cons, List.length_append, ih]; omega

/-- Evaluating a word of all zeros yields `0`. -/
@[simp] lemma evalDigits_replicate_zero (U : ℕ → ℕ) (k : ℕ) :
    evalDigits U (List.replicate k 0) = 0 := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

/-- Leading zeros do not change positional evaluation. -/
@[simp] lemma evalDigits_replicate_zero_append (U : ℕ → ℕ) (k : ℕ) (v : List ℕ) :
    evalDigits U (List.replicate k 0 ++ v) = evalDigits U v := by
  rw [evalDigits_append, evalDigits_replicate_zero, Nat.zero_add]

private lemma evalDigits_append_zero_le (U : ℕ → ℕ) (u : List ℕ) (b : ℕ) :
    evalDigits U (u ++ [0]) ≤ evalDigits U (u ++ [b]) := by
  rw [evalDigits_append, evalDigits_append]; simp

/-- A word satisfying the greedy remainder inequalities evaluates strictly below `U w.length`. -/
lemma evalDigits_lt_of_greedy {U : ℕ → ℕ} (hU0 : U 0 = 1) {w : List ℕ}
    (hg : ∀ k, 1 ≤ k → k ≤ w.length → evalDigits U (w.drop (w.length - k)) < U k) :
    evalDigits U w < U w.length := by
  cases w with
  | nil => simp [hU0]
  | cons a v => simpa using hg (v.length + 1) (Nat.succ_pos _) le_rfl

/-- Fixed-length greedy decomposition of `m` using positions `k - 1, ..., 0`. -/
def greedyRepAux (U : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, m => (m / U k) :: greedyRepAux U k (m % U k)

/-- Definitional unfolding for `greedyRepAux`. -/
lemma greedyRepAux_def (U : ℕ → ℕ) (k m : ℕ) :
    greedyRepAux U k m = match k with
      | 0 => []
      | k + 1 => (m / U k) :: greedyRepAux U k (m % U k) := by cases k <;> rfl

/-- Base case of `greedyRepAux` at length `0`. -/
@[simp] lemma greedyRepAux_zero (U : ℕ → ℕ) (m : ℕ) : greedyRepAux U 0 m = [] := rfl

/-- Recursive step of `greedyRepAux` at length `k + 1`. -/
@[simp] lemma greedyRepAux_succ (U : ℕ → ℕ) (k m : ℕ) :
    greedyRepAux U (k + 1) m = (m / U k) :: greedyRepAux U k (m % U k) := rfl

/-- Length of `greedyRepAux U k m` is `k`. -/
@[simp] lemma length_greedyRepAux (U : ℕ → ℕ) (k m : ℕ) : (greedyRepAux U k m).length = k := by
  induction k generalizing m with | zero => rfl | succ k ih => simp [ih]

/-- For `m < U k`, the fixed-length greedy representation evaluates to `m`. -/
lemma evalDigits_greedyRepAux {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {k m : ℕ}
    (hm : m < U k) : evalDigits U (greedyRepAux U k m) = m := by
  induction k generalizing m with
  | zero => rw [hU.apply_zero] at hm; simp [Nat.lt_one_iff.mp hm]
  | succ k ih =>
    simp only [greedyRepAux_succ, evalDigits_cons, length_greedyRepAux,
      ih (Nat.mod_lt m (hU.pos_apply k))]
    exact Nat.div_add_mod' m (U k)

/-- Every suffix of `greedyRepAux U k m` (for `m < U k`) satisfies the greedy bound. -/
lemma evalDigits_drop_greedyRepAux_lt {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {k m : ℕ}
    (hm : m < U k) {j : ℕ} (hj : j ≤ k) :
    evalDigits U ((greedyRepAux U k m).drop (k - j)) < U j := by
  induction k generalizing m j with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hj; simp [hU.apply_zero]
  | succ k ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [Nat.sub_self, List.drop_zero, evalDigits_greedyRepAux hU hm]; exact hm
    · have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [greedyRepAux_succ, hsub, List.drop_succ_cons]
      exact ih (Nat.mod_lt m (hU.pos_apply k)) (Nat.lt_succ_iff.mp hlt)

/-- Every digit of `greedyRepAux U k m` (for `m < U k`) belongs to `alphabetSet U`. -/
lemma mem_alphabetSet_of_greedyRepAux {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {k m : ℕ}
    (hm : m < U k) {a : ℕ} (ha : a ∈ greedyRepAux U k m) : a ∈ alphabetSet U := by
  induction k generalizing m with
  | zero => simp at ha
  | succ k ih =>
    rw [greedyRepAux_succ, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact div_lt_alphabetBound hU hm
    · exact ih (Nat.mod_lt m (hU.pos_apply k)) ha'

/-- Padding `greedyRepAux U k m` to length `z + k` prepends `z` leading zeros when `m < U k`. -/
lemma greedyRepAux_add_eq_replicate_zero_append {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {k m : ℕ} (hm : m < U k) (z : ℕ) :
    greedyRepAux U (z + k) m = List.replicate z 0 ++ greedyRepAux U k m := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hm' : m < U (z + k) := lt_of_lt_of_le hm (hU.strictMono.monotone (Nat.le_add_left k z))
    rw [Nat.succ_add, greedyRepAux_succ, Nat.div_eq_of_lt hm', Nat.mod_eq_of_lt hm', ih,
      List.replicate_succ, List.cons_append]

/-- Any word satisfying the greedy suffix bounds equals `greedyRepAux` of its evaluation. -/
lemma greedyRepAux_unique {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {w : List ℕ}
    (hg : ∀ k, 1 ≤ k → k ≤ w.length → evalDigits U (w.drop (w.length - k)) < U k) :
    w = greedyRepAux U w.length (evalDigits U w) := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    have hvg : ∀ k, 1 ≤ k → k ≤ v.length → evalDigits U (v.drop (v.length - k)) < U k := by
      intro k hk1 hk2
      have hsub : (a :: v).length - k = (v.length - k) + 1 := by simp; omega
      have h := hg k hk1 (Nat.le_succ_of_le hk2)
      rwa [hsub, List.drop_succ_cons] at h
    have hvlt : evalDigits U v < U v.length := evalDigits_lt_of_greedy hU.apply_zero hvg
    have hdiv : (a * U v.length + evalDigits U v) / U v.length = a := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (hU.pos_apply v.length),
        Nat.div_eq_of_lt hvlt, Nat.zero_add]
    have hmod : (a * U v.length + evalDigits U v) % U v.length = evalDigits U v := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvlt]
    simp only [List.length_cons, greedyRepAux_succ, evalDigits_cons, hdiv, hmod]
    exact congrArg (a :: ·) (ih hvg)

/-- Strict monotonicity of `greedyRepAux U k` in `m < U k` with respect to `wordLexLt`. -/
lemma greedyRepAux_lt_of_lt {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {k m₁ m₂ : ℕ}
    (hm : m₁ < m₂) (hm₂ : m₂ < U k) :
    wordLexLt (greedyRepAux U k m₁) (greedyRepAux U k m₂) := by
  induction k generalizing m₁ m₂ with
  | zero => rw [hU.apply_zero] at hm₂; omega
  | succ k ih =>
    simp only [greedyRepAux_succ, wordLexLt_cons_cons_iff, length_greedyRepAux, true_and]
    rcases eq_or_lt_of_le (Nat.div_le_div_right (c := U k) hm.le) with hdeq | hdlt
    · have hmod : m₁ % U k < m₂ % U k := by
        have h1 := Nat.div_add_mod' m₁ (U k)
        have h2 := Nat.div_add_mod' m₂ (U k)
        rw [hdeq] at h1; omega
      exact Or.inr ⟨hdeq, ih hmod (Nat.mod_lt m₂ (hU.pos_apply k))⟩
    · exact Or.inl hdlt

/-- The canonical length of the greedy `U`-representation of `n`. -/
noncomputable def greedyRepLen (U : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical exact if h : ∃ k : ℕ, n < U k then Nat.find h else 0

/-- Definitional unfolding for `greedyRepLen`. -/
lemma greedyRepLen_def (U : ℕ → ℕ) (n : ℕ) :
    greedyRepLen U n = by
      classical exact if h : ∃ k : ℕ, n < U k then Nat.find h else 0 := rfl

private lemma greedyRepLen_eq_find {U : ℕ → ℕ} {n : ℕ} (h : ∃ k : ℕ, n < U k) :
    greedyRepLen U n = Nat.find h := by
  classical rw [greedyRepLen, dite_eq_left h]

/-- For `U 0 = 1`, `greedyRepLen U 0 = 0`. -/
@[simp] lemma greedyRepLen_zero {U : ℕ → ℕ} (hU0 : U 0 = 1) : greedyRepLen U 0 = 0 := by
  have hex : ∃ k : ℕ, 0 < U k := ⟨0, by simp [hU0]⟩
  rw [greedyRepLen_eq_find hex, Nat.find_eq_zero]; simp [hU0]

/-- Minimal property: if `n < U k`, then `greedyRepLen U n ≤ k`. -/
lemma greedyRepLen_le_of_lt {U : ℕ → ℕ} {n k : ℕ} (hk : n < U k) : greedyRepLen U n ≤ k := by
  have hex : ∃ m : ℕ, n < U m := ⟨k, hk⟩
  rw [greedyRepLen_eq_find hex]; exact Nat.find_min' hex hk

/-- Every `n` satisfies `n < U (greedyRepLen U n)`. -/
lemma lt_apply_greedyRepLen {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (n : ℕ) :
    n < U (greedyRepLen U n) := by
  have hex : ∃ k : ℕ, n < U k := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hU.add_one_le_apply n)⟩
  rw [greedyRepLen_eq_find hex]; exact Nat.find_spec hex

/-- If `0 < n`, then `U (greedyRepLen U n - 1) ≤ n`. -/
lemma apply_greedyRepLen_sub_one_le {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {n : ℕ}
    (hn : 0 < n) : U (greedyRepLen U n - 1) ≤ n := by
  have hex : ∃ k : ℕ, n < U k := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hU.add_one_le_apply n)⟩
  rw [greedyRepLen_eq_find hex]
  have hne : Nat.find hex ≠ 0 := by
    intro h0; have hs := Nat.find_spec hex; rw [h0, hU.apply_zero] at hs; omega
  exact Nat.not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hne) Nat.zero_lt_one))

/-- If `U k ≤ n < U (k + 1)` in a positional system, then `greedyRepLen U n = k + 1`. -/
lemma greedyRepLen_eq_succ {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {k n : ℕ}
    (h1 : U k ≤ n) (h2 : n < U (k + 1)) : greedyRepLen U n = k + 1 := by
  have hle : greedyRepLen U n ≤ k + 1 := greedyRepLen_le_of_lt h2
  have hgt : k < greedyRepLen U n := by
    by_contra hnot
    have hlt := lt_apply_greedyRepLen hU n
    have hmono := hU.strictMono.monotone (Nat.not_lt.mp hnot)
    omega
  omega

/-- The canonical greedy `U`-representation $\mathrm{rep}_U(n)$ of `n : ℕ`. -/
noncomputable def greedyRep (U : ℕ → ℕ) (n : ℕ) : List ℕ := greedyRepAux U (greedyRepLen U n) n

/-- Definitional unfolding for `greedyRep`. -/
lemma greedyRep_def (U : ℕ → ℕ) (n : ℕ) : greedyRep U n = greedyRepAux U (greedyRepLen U n) n := rfl

/-- The greedy representation of `0` is `[]` whenever `U 0 = 1`. -/
@[simp] lemma greedyRep_zero {U : ℕ → ℕ} (hU0 : U 0 = 1) : greedyRep U 0 = [] := by
  simp [greedyRep, greedyRepLen_zero hU0]

/-- The length of `greedyRep U n` is `greedyRepLen U n`. -/
@[simp] lemma length_greedyRep (U : ℕ → ℕ) (n : ℕ) :
    (greedyRep U n).length = greedyRepLen U n := by simp [greedyRep]

/-- `greedyRep U n` evaluates to `n`. -/
lemma evalDigits_greedyRep {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (n : ℕ) :
    evalDigits U (greedyRep U n) = n := evalDigits_greedyRepAux hU (lt_apply_greedyRepLen hU n)

/-- `greedyRep U n` has no leading zero. -/
lemma head?_greedyRep_ne_zero {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (n : ℕ) :
    ∀ a ∈ (greedyRep U n).head?, a ≠ 0 := by
  intro a ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hU.apply_zero] at ha
  · have hpos : 0 < greedyRepLen U n := by
      by_contra h0
      have hlt := lt_apply_greedyRepLen hU n
      rw [Nat.eq_zero_of_not_pos h0, hU.apply_zero] at hlt; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hge : U k ≤ n := by
      have h1 := apply_greedyRepLen_sub_one_le hU (Nat.pos_of_ne_zero hn)
      rwa [hk, Nat.succ_sub_one] at h1
    rw [greedyRep, hk, greedyRepAux_succ, List.head?_cons, Option.mem_some_iff] at ha
    subst ha; exact (Nat.div_pos hge (hU.pos_apply k)).ne'

/-- Every suffix of `greedyRep U n` satisfies the greedy upper bound. -/
lemma evalDigits_drop_greedyRep_lt {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (n : ℕ)
    {k : ℕ} (hk : k ≤ (greedyRep U n).length) :
    evalDigits U ((greedyRep U n).drop ((greedyRep U n).length - k)) < U k := by
  rw [length_greedyRep] at hk ⊢
  exact evalDigits_drop_greedyRepAux_lt hU (lt_apply_greedyRepLen hU n) hk

/-- Uniqueness of the greedy `U`-representation matching lines 94–97 of `paper.tex`. -/
theorem greedyRep_unique {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {n : ℕ} {w : List ℕ}
    (hval : evalDigits U w = n) (hhead : ∀ a ∈ w.head?, a ≠ 0)
    (hg : ∀ k, 1 ≤ k → k ≤ w.length → evalDigits U (w.drop (w.length - k)) < U k) :
    w = greedyRep U n := by
  have hlen : w.length = greedyRepLen U n := by
    cases w with
    | nil => simp only [evalDigits_nil] at hval; subst hval; simp [greedyRepLen_zero hU.apply_zero]
    | cons a v =>
      have ha : a ≠ 0 := hhead a (by simp)
      have hlt : n < U (v.length + 1) := by
        have h := hg (v.length + 1) (Nat.succ_pos _) le_rfl; simpa [hval] using h
      have hge : U v.length ≤ n := by
        rw [← hval, evalDigits_cons]
        exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)) (Nat.le_add_right _ _)
      exact (greedyRepLen_eq_succ hU hge hlt).symm
  rw [greedyRep, ← hlen, ← hval]; exact greedyRepAux_unique hU hg

/-- Complete iff-characterization of `w = greedyRep U n`. -/
theorem greedyRep_iff {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {n : ℕ} {w : List ℕ} :
    w = greedyRep U n ↔
      evalDigits U w = n ∧ (∀ a ∈ w.head?, a ≠ 0) ∧
        ∀ k, 1 ≤ k → k ≤ w.length → evalDigits U (w.drop (w.length - k)) < U k :=
  ⟨fun h ↦ h ▸ ⟨evalDigits_greedyRep hU n, head?_greedyRep_ne_zero hU n,
      fun _ _ hk ↦ evalDigits_drop_greedyRep_lt hU n hk⟩,
    fun ⟨h1, h2, h3⟩ ↦ greedyRep_unique hU h1 h2 h3⟩

/-- Every digit in `greedyRep U n` belongs to the alphabet `alphabetSet U`. -/
lemma mem_alphabetSet_of_greedyRep {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {n a : ℕ}
    (ha : a ∈ greedyRep U n) : a ∈ alphabetSet U :=
  mem_alphabetSet_of_greedyRepAux hU (lt_apply_greedyRepLen hU n) ha

/-- Explicit formula `greedyRep U (U i - 1) = greedyRepAux U i (U i - 1)`. -/
lemma greedyRep_apply_sub_one {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (i : ℕ) :
    greedyRep U (U i - 1) = greedyRepAux U i (U i - 1) := by
  cases i with
  | zero => simp [hU.apply_zero]
  | succ i =>
    have h1 : U i ≤ U (i + 1) - 1 := Nat.le_sub_one_of_lt (hU.strictMono (Nat.lt_succ_self i))
    have h2 : U (i + 1) - 1 < U (i + 1) := Nat.sub_lt (hU.pos_apply (i + 1)) Nat.zero_lt_one
    rw [greedyRep, greedyRepLen_eq_succ hU h1 h2]

/-- The greedy representation of `U i - 1` has length `i`. -/
lemma length_greedyRep_apply_sub_one {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (i : ℕ) :
    (greedyRep U (U i - 1)).length = i := by
  rw [greedyRep_apply_sub_one hU i, length_greedyRepAux]

/-- Strict monotonicity of `greedyRep U` on numbers having the same representation length. -/
lemma greedyRep_lt_greedyRep_of_lt {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {m₁ m₂ : ℕ}
    (hm : m₁ < m₂) (hlen : (greedyRep U m₁).length = (greedyRep U m₂).length) :
    wordLexLt (greedyRep U m₁) (greedyRep U m₂) := by
  simp only [length_greedyRep] at hlen
  rw [greedyRep, greedyRep, hlen]
  exact greedyRepAux_lt_of_lt hU hm (lt_apply_greedyRepLen hU m₂)

end GreedyRepresentation

section NumerationLanguage

/-- The language $\mathrm{rep}_U(\mathbb{N})$ of greedy `U`-representations. -/
noncomputable def repLanguage (U : ℕ → ℕ) : Language ℕ := Set.range (greedyRep U)

/-- Definitional unfolding for `repLanguage`. -/
lemma repLanguage_def (U : ℕ → ℕ) : repLanguage U = Set.range (greedyRep U) := rfl

/-- Membership characterization for `repLanguage U`. -/
@[simp] lemma mem_repLanguage_iff {U : ℕ → ℕ} {w : List ℕ} :
    w ∈ repLanguage U ↔ ∃ n : ℕ, greedyRep U n = w := Iff.rfl

/-- The numeration language $\mathcal{N}_U = 0^* \mathrm{rep}_U(\mathbb{N})$. -/
noncomputable def numerationLanguage (U : ℕ → ℕ) : Language ℕ :=
  ({[0]} : Language ℕ)∗ * repLanguage U

/-- Definitional unfolding for `numerationLanguage`. -/
lemma numerationLanguage_def (U : ℕ → ℕ) :
    numerationLanguage U = ({[0]} : Language ℕ)∗ * repLanguage U := rfl

/-- Membership in `numerationLanguage U` as `0^z ++ greedyRep U n`. -/
lemma mem_numerationLanguage_iff_exists_replicate {U : ℕ → ℕ} {w : List ℕ} :
    w ∈ numerationLanguage U ↔ ∃ z n : ℕ, List.replicate z 0 ++ greedyRep U n = w := by
  rw [numerationLanguage_def, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, ⟨n, rfl⟩, rfl⟩
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hu
    clear hu
    refine ⟨L.length, n, congrArg (· ++ greedyRep U n) ?_⟩
    induction L with
    | nil => rfl
    | cons x L ih =>
      have hx : x = [0] := hL x (by simp)
      rw [List.flatten_cons, hx, List.singleton_append, List.length_cons, List.replicate_succ]
      exact congrArg (0 :: ·) (ih fun y hy ↦ hL y (by simp [hy]))
  · rintro ⟨z, n, rfl⟩
    refine ⟨List.replicate z 0, Language.mem_kstar.mpr ⟨List.replicate z [0], ?_,
      fun y hy ↦ (List.mem_replicate.mp hy).2⟩, greedyRep U n, ⟨n, rfl⟩, rfl⟩
    induction z with
    | zero => rfl
    | succ z ih =>
      rw [List.replicate_succ (n := z) (a := [0]), List.flatten_cons, List.singleton_append,
        ← ih, List.replicate_succ]

/-- Exact greedy characterization of `numerationLanguage U`. -/
theorem numerationLanguage_eq {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    numerationLanguage U =
      ({w : List ℕ | evalDigits U w < U w.length ∧
        ∀ k ≤ w.length, evalDigits U (w.drop (w.length - k)) < U k} : Language ℕ) := by
  ext w
  constructor
  · intro hw
    obtain ⟨z, n, rfl⟩ := mem_numerationLanguage_iff_exists_replicate.mp hw
    have hw_eq : List.replicate z 0 ++ greedyRep U n =
        greedyRepAux U (z + greedyRepLen U n) n :=
      (greedyRepAux_add_eq_replicate_zero_append hU (lt_apply_greedyRepLen hU n) z).symm
    have hlt : n < U (z + greedyRepLen U n) :=
      lt_of_lt_of_le (lt_apply_greedyRepLen hU n) (hU.strictMono.monotone (Nat.le_add_left _ _))
    rw [hw_eq]
    refine ⟨by rw [evalDigits_greedyRepAux hU hlt, length_greedyRepAux]; exact hlt, fun k hk ↦ ?_⟩
    rw [length_greedyRepAux] at hk ⊢; exact evalDigits_drop_greedyRepAux_lt hU hlt hk
  · rintro ⟨hlt, hg⟩
    have hw_eq := greedyRepAux_unique hU (fun k _ hk ↦ hg k hk)
    have hsum := Nat.sub_add_cancel (greedyRepLen_le_of_lt hlt)
    rw [hw_eq, ← hsum, greedyRepAux_add_eq_replicate_zero_append hU (lt_apply_greedyRepLen hU _)]
    exact mem_numerationLanguage_iff_exists_replicate.mpr ⟨_, _, rfl⟩

/-- Every digit appearing in a word of `numerationLanguage U` belongs to `alphabetSet U`. -/
lemma mem_alphabetSet_of_mem_numerationLanguage {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {w : List ℕ} (hw : w ∈ numerationLanguage U) {a : ℕ} (ha : a ∈ w) :
    a ∈ alphabetSet U := by
  obtain ⟨z, n, rfl⟩ := mem_numerationLanguage_iff_exists_replicate.mp hw
  rw [List.mem_append, List.mem_replicate] at ha
  rcases ha with ⟨_, rfl⟩ | ha'
  · exact zero_mem_alphabetSet hU
  · exact mem_alphabetSet_of_greedyRep hU ha'

/-- The numeration language of any positional numeration system is suffix-closed. -/
lemma mem_numerationLanguage_of_suffix {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {v w : List ℕ} (hvw : v <:+ w) (hw : w ∈ numerationLanguage U) :
    v ∈ numerationLanguage U := by
  rw [numerationLanguage_eq hU] at hw ⊢
  obtain ⟨u, rfl⟩ := hvw
  have hsuff : ∀ k ≤ v.length, v.drop (v.length - k) = (u ++ v).drop ((u ++ v).length - k) := by
    intro k hk; have hlen : (u ++ v).length - k = u.length + (v.length - k) := by simp; omega
    rw [hlen, ← List.drop_drop, List.drop_left]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have h1 := hw.2 v.length (by simp)
    rwa [← hsuff v.length le_rfl, Nat.sub_self, List.drop_zero] at h1
  · rw [hsuff k hk]; exact hw.2 k (le_trans hk (by simp))

/-- `greedyRep U (U i - 1)` is lexicographically greatest among length-`i` words in `NU`. -/
theorem greedyRep_U_sub_one_maximal {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {w : List ℕ} (hw : w ∈ numerationLanguage U) {i : ℕ} (hlen : w.length = i) :
    wordLexLe w (greedyRep U (U i - 1)) := by
  rw [numerationLanguage_eq hU] at hw
  have hw_eq : w = greedyRepAux U i (evalDigits U w) := by
    rw [← hlen]; exact greedyRepAux_unique hU (fun k _ hk ↦ hw.2 k hk)
  have hle : evalDigits U w ≤ U i - 1 := Nat.le_sub_one_of_lt (hlen ▸ hw.1)
  rw [greedyRep_apply_sub_one hU i, hw_eq]
  rcases eq_or_lt_of_le hle with heq | hlt'
  · rw [heq]; exact wordLexLe_refl _
  · exact (greedyRepAux_lt_of_lt hU hlt' (Nat.sub_lt (hU.pos_apply i) Nat.zero_lt_one)).le

/-- The set of all contiguous factors of words in a language `L`. -/
def languageFactors (L : Language ℕ) : Language ℕ :=
  ({u : List ℕ | ∃ w ∈ L, u <:+: w} : Language ℕ)

/-- Definitional unfolding for `languageFactors`. -/
lemma languageFactors_def (L : Language ℕ) :
    languageFactors L = ({u : List ℕ | ∃ w ∈ L, u <:+: w} : Language ℕ) := rfl

/-- Membership characterization for `languageFactors L`. -/
@[simp] lemma mem_languageFactors_iff {L : Language ℕ} {u : List ℕ} :
    u ∈ languageFactors L ↔ ∃ w ∈ L, u <:+: w := Iff.rfl

/-- A positional numeration system `U` is Bertrand iff for every `w ∈ A_U^*`,
`w ∈ N_U ↔ w0 ∈ N_U` (`Eq : BertrandCondition`). -/
def IsBertrandNumeration (U : ℕ → ℕ) : Prop :=
  IsPositionalNumeration U ∧
    ∀ w : List ℕ, (∀ a ∈ w, a ∈ alphabetSet U) →
      (w ∈ numerationLanguage U ↔ w ++ [0] ∈ numerationLanguage U)

/-- Definitional unfolding for `IsBertrandNumeration`. -/
lemma isBertrandNumeration_def (U : ℕ → ℕ) :
    IsBertrandNumeration U =
      (IsPositionalNumeration U ∧
        ∀ w : List ℕ, (∀ a ∈ w, a ∈ alphabetSet U) →
          (w ∈ numerationLanguage U ↔ w ++ [0] ∈ numerationLanguage U)) := rfl

/-- Characterization of `IsBertrandNumeration`. -/
lemma isBertrandNumeration_iff {U : ℕ → ℕ} :
    IsBertrandNumeration U ↔
      IsPositionalNumeration U ∧
        ∀ w : List ℕ, (∀ a ∈ w, a ∈ alphabetSet U) →
          (w ∈ numerationLanguage U ↔ w ++ [0] ∈ numerationLanguage U) := Iff.rfl

/-- Unconstrained form of the Bertrand condition over all words `w : List ℕ`. -/
lemma isBertrandNumeration_iff_forall_iff_append_zero {U : ℕ → ℕ}
    (hU : IsPositionalNumeration U) :
    IsBertrandNumeration U ↔
      ∀ w : List ℕ, w ∈ numerationLanguage U ↔ w ++ [0] ∈ numerationLanguage U := by
  refine ⟨fun hB w ↦ ?_, fun h ↦ ⟨hU, fun w _ ↦ h w⟩⟩
  by_cases ha : ∀ a ∈ w, a ∈ alphabetSet U
  · exact hB.2 w ha
  · exact ⟨fun hw ↦ absurd (fun a hm ↦ mem_alphabetSet_of_mem_numerationLanguage hU hw hm) ha,
      fun hw0 ↦ absurd (fun a hm ↦
        mem_alphabetSet_of_mem_numerationLanguage hU hw0 (List.mem_append_left [0] hm)) ha⟩

/-- If `U` is Bertrand, then `numerationLanguage U` is prefix-closed. -/
lemma IsBertrandNumeration.mem_of_prefix {U : ℕ → ℕ} (hB : IsBertrandNumeration U)
    {u w : List ℕ} (huw : u <+: w) (hw : w ∈ numerationLanguage U) :
    u ∈ numerationLanguage U := by
  have hsnoc : ∀ (v : List ℕ) (b : ℕ),
      v ++ [b] ∈ numerationLanguage U → v ∈ numerationLanguage U := by
    intro v b hvb
    have hv0 : v ++ [0] ∈ numerationLanguage U := by
      rw [numerationLanguage_eq hB.1] at hvb ⊢
      refine ⟨lt_of_le_of_lt (evalDigits_append_zero_le U v b) (by simpa using hvb.1),
        fun k hk ↦ ?_⟩
      cases k with
      | zero => simp [hB.1.apply_zero]
      | succ k =>
        have hsub : (v ++ [0]).length - (k + 1) = v.length - k := by simp
        have hsub' : (v ++ [b]).length - (k + 1) = v.length - k := by simp
        have hle : v.length - k ≤ v.length := Nat.sub_le _ _
        rw [hsub, List.drop_append_of_le_length hle]
        have hvbk := hvb.2 (k + 1) (by simpa using hk)
        rw [hsub', List.drop_append_of_le_length hle] at hvbk
        exact lt_of_le_of_lt (evalDigits_append_zero_le U _ b) hvbk
    exact ((isBertrandNumeration_iff_forall_iff_append_zero hB.1).mp hB v).mpr hv0
  obtain ⟨t, rfl⟩ := huw
  induction t using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton t b ih => rw [← List.append_assoc] at hw; exact ih (hsnoc _ b hw)

end NumerationLanguage

section Example1

/-- First non-Bertrand sequence from Example 1: `U₁(0) = 1`, `U₁(1) = 3`,
`U₁(i) = U₁(i - 1) + U₁(i - 2)`. -/
def exampleU1 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => exampleU1 (n + 1) + exampleU1 n

/-- Base value `exampleU1 0 = 1`. -/
lemma exampleU1_zero : exampleU1 0 = 1 := rfl
/-- Initial value `exampleU1 1 = 3`. -/
lemma exampleU1_one : exampleU1 1 = 3 := rfl
/-- Recurrence step for `exampleU1`. -/
lemma exampleU1_succ_succ (n : ℕ) :
    exampleU1 (n + 2) = exampleU1 (n + 1) + exampleU1 n := rfl

private lemma exampleU1_pos (n : ℕ) : 0 < exampleU1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => exact Nat.zero_lt_one
    | 1 => decide
    | n + 2 => exact Nat.add_pos_left (ih (n + 1) (Nat.lt_succ_self _)) _

/-- `exampleU1` is a positional numeration system. -/
lemma isPositionalNumeration_exampleU1 : IsPositionalNumeration exampleU1 := by
  rw [isPositionalNumeration_iff_exists_nat_bound]
  have hlt : ∀ n : ℕ, exampleU1 n < exampleU1 (n + 1) := by
    intro n; cases n with
    | zero => decide
    | succ n => exact Nat.lt_add_of_pos_right (exampleU1_pos n)
  refine ⟨strictMono_nat_of_lt_succ hlt, rfl, 3, fun i ↦ ?_⟩
  cases i with
  | zero => decide
  | succ i => rw [exampleU1_succ_succ]; have hle := (hlt i).le; omega

/-- `[2] ∈ numerationLanguage exampleU1`. -/
lemma mem_numerationLanguage_exampleU1_two : [2] ∈ numerationLanguage exampleU1 := by
  rw [numerationLanguage_eq isPositionalNumeration_exampleU1]
  refine ⟨by decide, fun k hk ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> decide

/-- `[2, 0] ∉ numerationLanguage exampleU1`. -/
lemma not_mem_numerationLanguage_exampleU1_two_zero : [2, 0] ∉ numerationLanguage exampleU1 := by
  rw [numerationLanguage_eq isPositionalNumeration_exampleU1]
  intro h; have hlt : evalDigits exampleU1 [2, 0] < exampleU1 2 := h.1; revert hlt; decide

/-- `exampleU1` is not a Bertrand numeration system because `N_{U₁}` is not prolongable. -/
theorem not_isBertrandNumeration_exampleU1 : ¬ IsBertrandNumeration exampleU1 := fun hB ↦
  not_mem_numerationLanguage_exampleU1_two_zero (((isBertrandNumeration_iff_forall_iff_append_zero
    isPositionalNumeration_exampleU1).mp hB [2]).mp mem_numerationLanguage_exampleU1_two)

/-- Second non-Bertrand sequence from Example 1: `U₂(0) = 1`, `U₂(1) = 2`,
`U₂(i) = 5 U₂(i - 1) + U₂(i - 2)`. -/
def exampleU2 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 5 * exampleU2 (n + 1) + exampleU2 n

/-- Base value `exampleU2 0 = 1`. -/
lemma exampleU2_zero : exampleU2 0 = 1 := rfl
/-- Initial value `exampleU2 1 = 2`. -/
lemma exampleU2_one : exampleU2 1 = 2 := rfl
/-- Recurrence step for `exampleU2`. -/
lemma exampleU2_succ_succ (n : ℕ) :
    exampleU2 (n + 2) = 5 * exampleU2 (n + 1) + exampleU2 n := rfl

private lemma exampleU2_pos (n : ℕ) : 0 < exampleU2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => exact Nat.zero_lt_one
    | 1 => decide
    | n + 2 => exact Nat.add_pos_right _ (ih n (Nat.lt_succ_of_lt (Nat.lt_succ_self n)))

/-- `exampleU2` is a positional numeration system. -/
lemma isPositionalNumeration_exampleU2 : IsPositionalNumeration exampleU2 := by
  rw [isPositionalNumeration_iff_exists_nat_bound]
  have hlt : ∀ n : ℕ, exampleU2 n < exampleU2 (n + 1) := by
    intro n; cases n with
    | zero => decide
    | succ n =>
      rw [exampleU2_succ_succ]
      have h1 := exampleU2_pos (n + 1); have h2 := exampleU2_pos n; omega
  refine ⟨strictMono_nat_of_lt_succ hlt, rfl, 6, fun i ↦ ?_⟩
  cases i with
  | zero => decide
  | succ i => rw [exampleU2_succ_succ]; have hle := (hlt i).le; omega

/-- `[5, 0] ∈ Set.range (greedyRep exampleU2)` (and hence in `numerationLanguage exampleU2`). -/
lemma mem_greedyRep_range_exampleU2_five_zero : [5, 0] ∈ Set.range (greedyRep exampleU2) := by
  refine ⟨10, (greedyRep_unique isPositionalNumeration_exampleU2 (by decide) ?_ ?_).symm⟩
  · intro a ha; simp only [List.head?_cons, Option.mem_some_iff] at ha; omega
  · intro k _ hk2; rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;> decide

/-- `[5, 0] ∈ numerationLanguage exampleU2`. -/
lemma mem_numerationLanguage_exampleU2_five_zero : [5, 0] ∈ numerationLanguage exampleU2 := by
  obtain ⟨n, hn⟩ := mem_greedyRep_range_exampleU2_five_zero
  exact mem_numerationLanguage_iff_exists_replicate.mpr ⟨0, n, by simpa using hn⟩

/-- `[5] ∉ numerationLanguage exampleU2`. -/
lemma not_mem_numerationLanguage_exampleU2_five : [5] ∉ numerationLanguage exampleU2 := by
  rw [numerationLanguage_eq isPositionalNumeration_exampleU2]
  intro h; have hlt : evalDigits exampleU2 [5] < exampleU2 1 := h.1; revert hlt; decide

/-- `[5] ∉ Set.range (greedyRep exampleU2)`. -/
lemma not_mem_greedyRep_range_exampleU2_five : [5] ∉ Set.range (greedyRep exampleU2) := by
  rintro ⟨n, hn⟩
  exact not_mem_numerationLanguage_exampleU2_five
    (mem_numerationLanguage_iff_exists_replicate.mpr ⟨0, n, by simpa using hn⟩)

/-- `exampleU2` is not a Bertrand numeration system because `N_{U₂}` is not prefix-closed. -/
theorem not_isBertrandNumeration_exampleU2 : ¬ IsBertrandNumeration exampleU2 := fun hB ↦
  not_mem_numerationLanguage_exampleU2_five (((isBertrandNumeration_iff_forall_iff_append_zero
    isPositionalNumeration_exampleU2).mp hB [5]).mpr mem_numerationLanguage_exampleU2_five_zero)

end Example1

section BertrandLemmas

private lemma greedyRepAux_lt_of_wordLexLt {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {k m₁ m₂ : ℕ} (hm₁ : m₁ < U k) (hm₂ : m₂ < U k)
    (hlex : wordLexLt (greedyRepAux U k m₁) (greedyRepAux U k m₂)) : m₁ < m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact hlt
  · exact absurd hlex (wordLexLt_irrefl _)
  · exact absurd (wordLexLt_trans hlex (greedyRepAux_lt_of_lt hU hgt hm₁)) (wordLexLt_irrefl _)

/-- The numeration language $\mathcal{N}_U$ of a positional numeration system $U$ consists of all
words over $A_U$ whose length-$i$ suffixes are lexicographically at most
$\mathrm{rep}_U(U(i) - 1)$ for all $i \le |w|$ (`\label{Lem : RepUEqualSuff}`). -/
theorem lem_repU_equal_suff {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    numerationLanguage U =
      ({w : List ℕ | (∀ a ∈ w, a ∈ alphabetSet U) ∧
        ∀ i ≤ w.length, wordLexLe (w.drop (w.length - i)) (greedyRep U (U i - 1))} :
          Language ℕ) := by
  ext w
  constructor
  · intro hw
    refine ⟨fun a ha ↦ mem_alphabetSet_of_mem_numerationLanguage hU hw ha, fun i hi ↦ ?_⟩
    exact greedyRep_U_sub_one_maximal hU
      (mem_numerationLanguage_of_suffix hU (List.drop_suffix _ _) hw) (by simp; omega)
  · rintro ⟨_, hsuff⟩
    rw [numerationLanguage_eq hU]
    suffices hrec : ∀ u : List ℕ,
        (∀ i ≤ u.length, wordLexLe (u.drop (u.length - i)) (greedyRep U (U i - 1))) →
        evalDigits U u < U u.length ∧
          ∀ k ≤ u.length, evalDigits U (u.drop (u.length - k)) < U k from hrec w hsuff
    intro u
    induction u with
    | nil => intro _; simp [hU.apply_zero]
    | cons a v ih =>
      intro hu
      have hv : ∀ i ≤ v.length, wordLexLe (v.drop (v.length - i)) (greedyRep U (U i - 1)) := by
        intro i hi
        have hsub : (a :: v).length - i = (v.length - i) + 1 := by simp; omega
        have h1 := hu i (Nat.le_succ_of_le hi)
        rwa [hsub, List.drop_succ_cons] at h1
      obtain ⟨hvlt, hvg⟩ := ih hv
      have hva : evalDigits U (a :: v) < U (a :: v).length := by
        have htop := hu (v.length + 1) le_rfl
        rw [List.length_cons, Nat.sub_self, List.drop_zero,
          greedyRep_apply_sub_one hU (v.length + 1), greedyRepAux_succ] at htop
        have hv_eq : v = greedyRepAux U v.length (evalDigits U v) :=
          greedyRepAux_unique hU (fun k _ hk ↦ hvg k hk)
        have hrem : (U (v.length + 1) - 1) % U v.length < U v.length :=
          Nat.mod_lt _ (hU.pos_apply v.length)
        have hsum_top : (U (v.length + 1) - 1) / U v.length * U v.length +
            (U (v.length + 1) - 1) % U v.length = U (v.length + 1) - 1 := Nat.div_add_mod' _ _
        have htop_lt : U (v.length + 1) - 1 < U (v.length + 1) :=
          Nat.sub_lt (hU.pos_apply (v.length + 1)) Nat.zero_lt_one
        rw [wordLexLe_iff, wordLexLt_iff] at htop
        rcases htop with heq | ⟨_, hlt⟩
        · obtain ⟨ha_eq, hv_eq'⟩ := List.cons.inj heq
          have hv_eval : evalDigits U v = (U (v.length + 1) - 1) % U v.length := by
            conv_lhs => rw [hv_eq']
            exact evalDigits_greedyRepAux hU hrem
          rw [ha_eq, evalDigits_cons, List.length_cons, hv_eval, hsum_top]
          exact htop_lt
        · cases hlt with
          | rel halt =>
            calc evalDigits U (a :: v)
                  = a * U v.length + evalDigits U v := rfl
                _ < a * U v.length + U v.length := Nat.add_lt_add_left hvlt _
                _ = (a + 1) * U v.length := by rw [Nat.succ_mul]
                _ ≤ (U (v.length + 1) - 1) / U v.length * U v.length :=
                  Nat.mul_le_mul_right _ halt
                _ ≤ (U (v.length + 1) - 1) / U v.length * U v.length +
                    (U (v.length + 1) - 1) % U v.length := Nat.le_add_right _ _
                _ = U (v.length + 1) - 1 := hsum_top
                _ < U (v.length + 1) := htop_lt
          | cons htail =>
            have hlt_m : evalDigits U v < (U (v.length + 1) - 1) % U v.length := by
              refine greedyRepAux_lt_of_wordLexLt hU hvlt hrem ?_
              rw [← hv_eq]
              exact wordLexLt_iff.mpr ⟨by simp, htail⟩
            calc evalDigits U (((U (v.length + 1) - 1) / U v.length) :: v)
                  = (U (v.length + 1) - 1) / U v.length * U v.length + evalDigits U v := rfl
                _ < (U (v.length + 1) - 1) / U v.length * U v.length +
                    (U (v.length + 1) - 1) % U v.length := Nat.add_lt_add_left hlt_m _
                _ = U (v.length + 1) - 1 := hsum_top
                _ < U (v.length + 1) := htop_lt
      refine ⟨hva, fun k hk ↦ ?_⟩
      rcases eq_or_lt_of_le hk with rfl | hklt
      · simpa using hva
      · have hsub : (a :: v).length - k = (v.length - k) + 1 := by simp at hklt ⊢; omega
        rw [hsub, List.drop_succ_cons]; exact hvg k (Nat.lt_succ_iff.mp hklt)

/-- The numeration language $\mathcal{N}_U$ of a Bertrand numeration system $U$ is factorial,
i.e. $\mathrm{Fac}(\mathcal{N}_U) = \mathcal{N}_U$ (`\label{Lem : FacBertrand}`). -/
theorem lem_fac_bertrand {U : ℕ → ℕ} (hB : IsBertrandNumeration U) :
    languageFactors (numerationLanguage U) = numerationLanguage U := by
  ext u
  refine ⟨fun ⟨w, hw, s, t, hst⟩ ↦ ?_, fun hu ↦ ⟨u, hu, List.infix_refl u⟩⟩
  subst hst
  exact mem_numerationLanguage_of_suffix hB.1 (List.suffix_append _ _)
    (hB.mem_of_prefix (List.prefix_append _ _) hw)

/-- A positional numeration system `U` is Bertrand iff there exists an infinite word `a` over
`A_U` satisfying `greedyRep U (U i - 1) = List.infPrefix a i` for all `i`. -/
theorem isBertrandNumeration_iff_exists_infWord {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    IsBertrandNumeration U ↔
      ∃ a : ℕ → ℕ, (∀ n : ℕ, a n ∈ alphabetSet U) ∧
        ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix a i := by
  constructor
  · intro hB
    have hstep : ∀ i : ℕ, greedyRep U (U i - 1) <+: greedyRep U (U (i + 1) - 1) := by
      intro i
      set r₀ := greedyRep U (U i - 1)
      set r₁ := greedyRep U (U (i + 1) - 1)
      have hr₀_len : r₀.length = i := length_greedyRep_apply_sub_one hU i
      have hr₁_len : r₁.length = i + 1 := length_greedyRep_apply_sub_one hU (i + 1)
      set p := r₁.take i
      have hp_len : p.length = i := by simp [p, hr₁_len]
      have hp_mem : p ∈ numerationLanguage U := hB.mem_of_prefix (List.take_prefix i r₁)
        (mem_numerationLanguage_iff_exists_replicate.mpr ⟨0, U (i + 1) - 1, rfl⟩)
      have hle₁ : wordLexLe p r₀ := greedyRep_U_sub_one_maximal hU hp_mem hp_len
      have hr₀_zero : r₀ ++ [0] ∈ numerationLanguage U :=
        ((isBertrandNumeration_iff_forall_iff_append_zero hU).mp hB r₀).mp
          (mem_numerationLanguage_iff_exists_replicate.mpr ⟨0, U i - 1, rfl⟩)
      have hle₂ : wordLexLe (r₀ ++ [0]) r₁ :=
        greedyRep_U_sub_one_maximal hU hr₀_zero (by simp [hr₀_len])
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (show (r₁.drop i).length = 1 by simp [hr₁_len])
      rw [show r₁ = p ++ [c] by rw [← hc, List.take_append_drop]] at hle₂
      have heq : r₀ = p := wordLexLe_antisymm
        (wordLexLe_of_append_left (by rw [hr₀_len, hp_len]) hle₂) hle₁
      rw [heq]
      exact List.take_prefix i r₁
    have htake : ∀ i k : ℕ, greedyRep U (U i - 1) = (greedyRep U (U (i + k) - 1)).take i := by
      intro i k
      induction k with
      | zero => simp [length_greedyRep_apply_sub_one hU i]
      | succ k ih =>
        have htake_k := List.prefix_iff_eq_take.mp (hstep (i + k))
        rw [length_greedyRep_apply_sub_one hU (i + k)] at htake_k
        rw [ih, htake_k, List.take_take, min_eq_left (Nat.le_add_right i k), Nat.add_assoc]
    let a : ℕ → ℕ := fun n ↦ (greedyRep U (U (n + 1) - 1))[n]'(by
      rw [length_greedyRep_apply_sub_one hU]; exact Nat.lt_succ_self n)
    refine ⟨a, fun n ↦ mem_alphabetSet_of_greedyRep hU (List.getElem_mem _), fun i ↦ ?_⟩
    apply List.ext_getElem (by simp [length_greedyRep_apply_sub_one hU])
    intro j hj1 hj2
    rw [List.length_infPrefix] at hj2; rw [List.getElem_infPrefix]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj2
    have hget := congrArg (fun l ↦ l[j]?) (hk ▸ htake (j + 1) k)
    have hlen1 : j < (greedyRep U (U (j + 1) - 1)).length := by
      rw [length_greedyRep_apply_sub_one hU]; exact Nat.lt_succ_self j
    have hlen2 : j < ((greedyRep U (U i - 1)).take (j + 1)).length := by
      rw [length_greedyRep_apply_sub_one hU] at hj1
      simp [length_greedyRep_apply_sub_one hU, hj2]
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      List.getElem_take, Option.some.injEq] at hget
    exact hget.symm
  · rintro ⟨a, _, ha⟩
    refine ⟨hU, fun w hwa ↦ ?_⟩
    rw [lem_repU_equal_suff hU]
    change ((∀ d ∈ w, d ∈ alphabetSet U) ∧
        ∀ i ≤ w.length, wordLexLe (w.drop (w.length - i)) (greedyRep U (U i - 1))) ↔
      ((∀ d ∈ w ++ [0], d ∈ alphabetSet U) ∧
        ∀ i ≤ (w ++ [0]).length,
          wordLexLe ((w ++ [0]).drop ((w ++ [0]).length - i)) (greedyRep U (U i - 1)))
    have hstep : ∀ i ≤ w.length,
        wordLexLe ((w ++ [0]).drop ((w ++ [0]).length - (i + 1))) (greedyRep U (U (i + 1) - 1)) ↔
          wordLexLe (w.drop (w.length - i)) (greedyRep U (U i - 1)) := by
      intro i hi
      have hsub : (w ++ [0]).length - (i + 1) = w.length - i := by simp
      rw [hsub, List.drop_append_of_le_length (Nat.sub_le _ _), ha (i + 1), List.infPrefix_succ,
        ← ha i]
      exact wordLexLe_append_zero_iff
        (by rw [length_greedyRep_apply_sub_one hU, List.length_drop]; omega)
    constructor
    · rintro ⟨_, hsuff⟩
      refine ⟨fun d hd ↦ (List.mem_append.mp hd).elim (hwa d)
        (fun h0 ↦ (List.mem_singleton.mp h0) ▸ zero_mem_alphabetSet hU), fun i hi ↦ ?_⟩
      cases i with
      | zero => simp [hU.apply_zero]
      | succ i => exact (hstep i (by simp at hi; omega)).mpr (hsuff i (by simp at hi; omega))
    · rintro ⟨_, hsuff⟩
      exact ⟨hwa, fun i hi ↦ (hstep i hi).mp (hsuff (i + 1) (by simp [hi]))⟩

/-- Any infinite word `a` satisfying `greedyRep U (U i - 1) = List.infPrefix a i` for all `i`
satisfies `toLex (shift i a) ≤ toLex a` for all `i : ℕ`. -/
theorem toLex_shift_le_of_greedyRep_eq_infPrefix {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {a : ℕ → ℕ} (ha : ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix a i) (i : ℕ) :
    toLex (shift i a) ≤ toLex a := by
  have ha_alph : ∀ n : ℕ, a n ∈ alphabetSet U := fun n ↦ mem_alphabetSet_of_greedyRep hU <| by
    rw [ha (n + 1)]; exact List.mem_infPrefix.mpr ⟨n, Nat.lt_succ_self n, rfl⟩
  have hB : IsBertrandNumeration U :=
    (isBertrandNumeration_iff_exists_infWord hU).mpr ⟨a, ha_alph, ha⟩
  rw [toLex_le_iff_forall_prefix]
  intro l
  rw [infPrefix_shift]
  have hpref_mem : List.infPrefix a (i + l) ∈ numerationLanguage U := by
    rw [← ha (i + l)]
    exact mem_numerationLanguage_iff_exists_replicate.mpr ⟨0, U (i + l) - 1, rfl⟩
  have hfac : List.infSlice a i l ∈ numerationLanguage U := by
    rw [← lem_fac_bertrand hB]
    exact ⟨List.infPrefix a (i + l), hpref_mem, List.infSlice_infix_infPrefix a i l⟩
  rw [← ha l]
  exact greedyRep_U_sub_one_maximal hU hfac (List.length_infSlice a i l)

/-- A positional numeration system $U$ is Bertrand iff there exists an infinite word $a$ over $A_U$
such that $\mathrm{rep}_U(U(i) - 1) = \mathrm{Pref}_i(a)$ for all $i \ge 0$; in this case
$\sigma^i(a) \le_{\mathrm{lex}} a$ for all $i \ge 1$ (`\label{Lem : ConvergenceBertrand}`). -/
theorem lem_convergence_bertrand {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    (IsBertrandNumeration U ↔
      ∃ a : ℕ → ℕ, (∀ n : ℕ, a n ∈ alphabetSet U) ∧
        ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix a i) ∧
    (∀ a : ℕ → ℕ, (∀ n : ℕ, a n ∈ alphabetSet U) →
      (∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix a i) →
      ∀ i : ℕ, 1 ≤ i → toLex (shift i a) ≤ toLex a) :=
  ⟨isBertrandNumeration_iff_exists_infWord hU,
    fun _ _ ha i _ ↦ toLex_shift_le_of_greedyRep_eq_infPrefix hU ha i⟩

end BertrandLemmas

end Papers.arxiv_2202_04938
