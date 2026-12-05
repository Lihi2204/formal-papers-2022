module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Monochromatic products and
   sums in 2-colorings of N", arXiv:2205.12921, https://arxiv.org/abs/2205.12921, DOI:
   https://doi.org/10.1016/j.aim.2024.110095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12921.Defs
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
# Errata Witnesses and Literal-Statement Refutations for arXiv:2205.12921

Constructs explicit, standard-Lean-axioms counterexamples refuting the two literal misprints
documented in `Papers/arxiv_2205_12921/README.md` (`## Formalization Notes`) for Matt Bowen,
*"Monochromatic products and sums in $2$-colorings of $\mathbb{N}$"* (`arXiv:2205.12921`):

1. **Piecewise syndeticity definition misprint**: shows that the intersection of a thick set and
   a piecewise syndetic set can be empty (hence not piecewise syndetic) in both `(ℕ+, *)` and
   `(ℕ+, +)`, refuting the literal wording of `Definition 2.2(3)` (`main.tex:172`).
2. **Locally balanced Moreira-type statement misprint**: constructs an explicit locally balanced
   2-coloring `counterexampleColoring : ℕ+ → Fin 2` that admits neither the 0-indexed nor the
   1-indexed literal reading of the misprinted display in `Theorem 1.6` (`\label{thm:local}`,
   `main.tex:141-143`).

## Main declarations

- `def_2_2_3_mul_counterexample`, `def_2_2_3_mul_refutation`: disjoint thick sets `T₁, T₂` in
  `(ℕ+, *)` whose empty intersection refutes the literal multiplicative wording.
- `def_2_2_3_add_counterexample`, `def_2_2_3_add_refutation`: disjoint additively thick sets
  `A₁, A₂` in `(ℕ+, +)` whose empty intersection refutes the literal additive wording.
- `sqrtPowTwoDepth`, `sqrtPowTwoDepth_sq_mul`, `sqrtPowTwoDepth_eq_zero_of_not_isSquare`:
  iterated integer square-root depth on `ℕ` (number of consecutive squarings from a non-square).
- `counterexampleColoring`, `isLocallyBalancedColoring_counterexampleColoring`,
  `counterexampleColoring_surjective`, `counterexampleColoring_ne_sq`: locally balanced
  2-coloring avoiding every pair `{x, x^2}` with `x ≥ 2`.
- `not_both_one_add_and_one_add_four_mul_square`: elementary number-theoretic obstruction showing
  `1 + x` and `1 + 4 * x` cannot both be perfect squares for `x > 0`.
- `not_hasLiteralLocalConfigZero_counterexample`, `literal_thm_1_6_zero_refutation`,
  `not_hasLiteralLocalConfigOne_counterexample`, `literal_thm_1_6_one_refutation`: refutations of
  both literal indexings of the misprinted display.

## Source correspondence

- `Definition 2.2(3)` (`main.tex:172`, literal misprint "intersection of a thick set and a
  piecewise syndetic set"): `def_2_2_3_mul_counterexample`, `def_2_2_3_mul_refutation`,
  `def_2_2_3_add_counterexample`, `def_2_2_3_add_refutation`.
- `Theorem 1.6` (`\label{thm:local}`, `main.tex:141-143`, literal misprint
  `\prod_{j ≤ i} x_i + \sum_{j < i ≤ n} c_j x_j`): `counterexampleColoring`,
  `isLocallyBalancedColoring_counterexampleColoring`,
  `not_hasLiteralLocalConfigZero_counterexample`, `literal_thm_1_6_zero_refutation`,
  `not_hasLiteralLocalConfigOne_counterexample`, `literal_thm_1_6_one_refutation`.
-/

public section

namespace Papers.arxiv_2205_12921

open Function Set

/-! ### 1. Disproof of the Literal Piecewise Syndeticity Wording -/

private lemma nat_log_two_add_two_pow {v e : ℕ} (hv : v < 2 ^ e) :
    Nat.log 2 (v + 2 ^ e) = e := by
  have hpos : v + 2 ^ e ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right v (Nat.two_pow_pos e))
  refine (Nat.log_eq_iff (Or.inr ⟨by decide, hpos⟩)).2 ⟨Nat.le_add_left _ _, ?_⟩
  calc
    v + 2 ^ e < 2 ^ e + 2 ^ e := Nat.add_lt_add_right hv _
    _ = 2 ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_two]

private lemma factorization_two_mul_two_pow (t : ℕ+) (k : ℕ) :
    (((t * ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ+) : ℕ).factorization 2) =
      (t : ℕ).factorization 2 + k := by
  have hmul : ((t * ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ+) : ℕ) = (t : ℕ) * 2 ^ k := rfl
  rw [hmul, Nat.factorization_mul t.ne_zero (Nat.ne_of_gt (Nat.two_pow_pos k)), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]

/-- Disjoint multiplicatively thick subsets of `ℕ+` witness that the intersection of a thick set
and a piecewise syndetic set in `(ℕ+, *)` need not be piecewise syndetic. -/
theorem def_2_2_3_mul_counterexample :
    ∃ T₁ T₂ : Set ℕ+,
      Set.IsThickSet T₁ ∧ Set.IsThickSet T₂ ∧ Set.IsSemigroupPiecewiseSyndetic T₂ ∧
      Disjoint T₁ T₂ ∧ T₁ ∩ T₂ = ∅ ∧ ¬ Set.IsSemigroupPiecewiseSyndetic (T₁ ∩ T₂) := by
  let T₁ : Set ℕ+ := {m : ℕ+ | Even (Nat.log 2 ((m : ℕ).factorization 2))}
  let T₂ : Set ℕ+ := {m : ℕ+ | Odd (Nat.log 2 ((m : ℕ).factorization 2))}
  have hT₁ : Set.IsThickSet T₁ := by
    rw [Set.isThickSet_iff]
    intro F
    let M := F.sup (fun t : ℕ+ ↦ (t : ℕ).factorization 2)
    let e := 2 * (M + 1)
    refine ⟨⟨2 ^ (2 ^ e), Nat.two_pow_pos _⟩, fun t ht ↦ ?_⟩
    have hv_le : (t : ℕ).factorization 2 ≤ M :=
      Finset.le_sup (f := fun u : ℕ+ ↦ (u : ℕ).factorization 2) ht
    have hv_lt : (t : ℕ).factorization 2 < 2 ^ e :=
      lt_of_le_of_lt hv_le (lt_trans (by omega : M < e) Nat.lt_two_pow_self)
    change Even (Nat.log 2 (((t * ⟨2 ^ (2 ^ e), Nat.two_pow_pos _⟩ : ℕ+) : ℕ).factorization 2))
    rw [factorization_two_mul_two_pow, nat_log_two_add_two_pow hv_lt]
    exact ⟨M + 1, by omega⟩
  have hT₂ : Set.IsThickSet T₂ := by
    rw [Set.isThickSet_iff]
    intro F
    let M := F.sup (fun t : ℕ+ ↦ (t : ℕ).factorization 2)
    let e := 2 * (M + 1) + 1
    refine ⟨⟨2 ^ (2 ^ e), Nat.two_pow_pos _⟩, fun t ht ↦ ?_⟩
    have hv_le : (t : ℕ).factorization 2 ≤ M :=
      Finset.le_sup (f := fun u : ℕ+ ↦ (u : ℕ).factorization 2) ht
    have hv_lt : (t : ℕ).factorization 2 < 2 ^ e :=
      lt_of_le_of_lt hv_le (lt_trans (by omega : M < e) Nat.lt_two_pow_self)
    change Odd (Nat.log 2 (((t * ⟨2 ^ (2 ^ e), Nat.two_pow_pos _⟩ : ℕ+) : ℕ).factorization 2))
    rw [factorization_two_mul_two_pow, nat_log_two_add_two_pow hv_lt]
    exact ⟨M + 1, rfl⟩
  have hdisj : Disjoint T₁ T₂ := by
    rw [Set.disjoint_left]
    intro m hm₁ hm₂
    exact (Nat.not_odd_iff_even.mpr hm₁) hm₂
  have hinter : T₁ ∩ T₂ = ∅ := hdisj.inter_eq
  refine ⟨T₁, T₂, hT₁, hT₂, hT₂.isSemigroupPiecewiseSyndetic, hdisj, hinter, ?_⟩
  rw [hinter]
  exact Set.not_isSemigroupPiecewiseSyndetic_empty

/-- Refutation of the literal biconditional characterizing multiplicatively piecewise syndetic
subsets of `ℕ+` as intersections of thick sets and piecewise syndetic sets. -/
theorem def_2_2_3_mul_refutation :
    ¬ (∀ A : Set ℕ+, Set.IsSemigroupPiecewiseSyndetic A ↔
        ∃ T P : Set ℕ+, Set.IsThickSet T ∧ Set.IsSemigroupPiecewiseSyndetic P ∧ A = T ∩ P) := by
  intro h
  obtain ⟨T₁, T₂, hT₁, _, hP₂, _, _, hnot⟩ := def_2_2_3_mul_counterexample
  exact hnot ((h (T₁ ∩ T₂)).mpr ⟨T₁, T₂, hT₁, hP₂, rfl⟩)

/-- Disjoint additively thick subsets of `ℕ+` witness that the intersection of a thick set and a
piecewise syndetic set in `(ℕ+, +)` need not be piecewise syndetic. -/
theorem def_2_2_3_add_counterexample :
    ∃ A₁ A₂ : Set ℕ+,
      Set.IsAddThickSet A₁ ∧ Set.IsAddThickSet A₂ ∧ Set.IsAddSemigroupPiecewiseSyndetic A₂ ∧
      Disjoint A₁ A₂ ∧ A₁ ∩ A₂ = ∅ ∧ ¬ Set.IsAddSemigroupPiecewiseSyndetic (A₁ ∩ A₂) := by
  let A₁ : Set ℕ+ := {m : ℕ+ | Even (Nat.log 2 (m : ℕ))}
  let A₂ : Set ℕ+ := {m : ℕ+ | Odd (Nat.log 2 (m : ℕ))}
  have hA₁ : Set.IsAddThickSet A₁ := by
    rw [Set.isAddThickSet_iff]
    intro F
    let M := F.sup (fun t : ℕ+ ↦ (t : ℕ))
    let e := 2 * (M + 1)
    refine ⟨⟨2 ^ e, Nat.two_pow_pos _⟩, fun t ht ↦ ?_⟩
    have ht_le : (t : ℕ) ≤ M := Finset.le_sup (f := fun u : ℕ+ ↦ (u : ℕ)) ht
    have ht_lt : (t : ℕ) < 2 ^ e :=
      lt_of_le_of_lt ht_le (lt_trans (by omega : M < e) Nat.lt_two_pow_self)
    change Even (Nat.log 2 ((t : ℕ) + 2 ^ e))
    rw [nat_log_two_add_two_pow ht_lt]
    exact ⟨M + 1, by omega⟩
  have hA₂ : Set.IsAddThickSet A₂ := by
    rw [Set.isAddThickSet_iff]
    intro F
    let M := F.sup (fun t : ℕ+ ↦ (t : ℕ))
    let e := 2 * (M + 1) + 1
    refine ⟨⟨2 ^ e, Nat.two_pow_pos _⟩, fun t ht ↦ ?_⟩
    have ht_le : (t : ℕ) ≤ M := Finset.le_sup (f := fun u : ℕ+ ↦ (u : ℕ)) ht
    have ht_lt : (t : ℕ) < 2 ^ e :=
      lt_of_le_of_lt ht_le (lt_trans (by omega : M < e) Nat.lt_two_pow_self)
    change Odd (Nat.log 2 ((t : ℕ) + 2 ^ e))
    rw [nat_log_two_add_two_pow ht_lt]
    exact ⟨M + 1, rfl⟩
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro m hm₁ hm₂
    exact (Nat.not_odd_iff_even.mpr hm₁) hm₂
  have hinter : A₁ ∩ A₂ = ∅ := hdisj.inter_eq
  refine ⟨A₁, A₂, hA₁, hA₂, hA₂.isAddSemigroupPiecewiseSyndetic, hdisj, hinter, ?_⟩
  rw [hinter]
  exact Set.not_isAddSemigroupPiecewiseSyndetic_empty

/-- Refutation of the literal biconditional characterizing additively piecewise syndetic subsets
of `ℕ+` as intersections of thick sets and piecewise syndetic sets. -/
theorem def_2_2_3_add_refutation :
    ¬ (∀ A : Set ℕ+, Set.IsAddSemigroupPiecewiseSyndetic A ↔
        ∃ T P : Set ℕ+, Set.IsAddThickSet T ∧ Set.IsAddSemigroupPiecewiseSyndetic P ∧
          A = T ∩ P) := by
  intro h
  obtain ⟨A₁, A₂, hA₁, _, hP₂, _, _, hnot⟩ := def_2_2_3_add_counterexample
  exact hnot ((h (A₁ ∩ A₂)).mpr ⟨A₁, A₂, hA₁, hP₂, rfl⟩)

/-! ### 2. Iterated Square-Root Depth and Locally Balanced Counterexample Coloring -/

/-- Number of consecutive exact integer square roots that can be taken from `m` while staying at
least `2`; equals `0` whenever `m < 2` or `m` is not a perfect square. -/
def sqrtPowTwoDepth (m : ℕ) : ℕ :=
  if h : 2 ≤ m then
    if Nat.sqrt m * Nat.sqrt m = m then
      sqrtPowTwoDepth (Nat.sqrt m) + 1
    else 0
  else 0
termination_by m
decreasing_by
  exact Nat.sqrt_lt'.mpr (by rw [sq]; exact lt_mul_of_one_lt_left (by omega) (by omega))

/-- Stepping from `m ≥ 2` to `m * m` increases `sqrtPowTwoDepth` by `1`. -/
theorem sqrtPowTwoDepth_sq_mul {m : ℕ} (hm : 2 ≤ m) :
    sqrtPowTwoDepth (m * m) = sqrtPowTwoDepth m + 1 := by
  rw [sqrtPowTwoDepth]
  have hge : 2 ≤ m * m := le_trans hm (Nat.le_mul_of_pos_right m (by omega))
  have hsqrt : Nat.sqrt (m * m) = m := Nat.sqrt_eq m
  simp [hge, hsqrt]

/-- Any non-square natural number has `sqrtPowTwoDepth` equal to `0`. -/
theorem sqrtPowTwoDepth_eq_zero_of_not_isSquare {m : ℕ} (hnsq : ¬ IsSquare m) :
    sqrtPowTwoDepth m = 0 := by
  rw [sqrtPowTwoDepth]
  split_ifs with hge hsq
  · exfalso
    exact hnsq ⟨Nat.sqrt m, hsq.symm⟩
  · rfl
  · rfl

/-- Explicit locally balanced 2-coloring of `ℕ+` built from the 2-adic valuation modulo `3`
together with the parity of `sqrtPowTwoDepth + 1` on numbers with `v₂(m) ≡ 0 (mod 3)` and
`m > 1`. -/
def counterexampleColoring (m : ℕ+) : Fin 2 :=
  if m = 1 then 0
  else if (m : ℕ).factorization 2 % 3 = 1 then 0
  else if (m : ℕ).factorization 2 % 3 = 2 then 1
  else ⟨(sqrtPowTwoDepth (m : ℕ) + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

/-- Definitional unfolding of `counterexampleColoring`. -/
lemma counterexampleColoring_def (m : ℕ+) :
    counterexampleColoring m =
      (if m = 1 then 0
        else if (m : ℕ).factorization 2 % 3 = 1 then 0
        else if (m : ℕ).factorization 2 % 3 = 2 then 1
        else ⟨(sqrtPowTwoDepth (m : ℕ) + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) := by
  rfl

/-- Evaluation of `counterexampleColoring` at `1`. -/
@[simp]
lemma counterexampleColoring_one : counterexampleColoring 1 = 0 := by
  simp [counterexampleColoring_def]

/-- Evaluation of `counterexampleColoring` at `2`. -/
@[simp]
lemma counterexampleColoring_two : counterexampleColoring 2 = 0 := by
  rw [counterexampleColoring_def]
  have hne : (2 : ℕ+) ≠ 1 := by decide
  have hv : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  simp [hne, hv]

/-- Evaluation of `counterexampleColoring` at `4`. -/
@[simp]
lemma counterexampleColoring_four : counterexampleColoring 4 = 1 := by
  rw [counterexampleColoring_def]
  have hne : (4 : ℕ+) ≠ 1 := by decide
  have hv : (4 : ℕ).factorization 2 = 2 := by
    change (2 ^ 2 : ℕ).factorization 2 = 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  simp [hne, hv]

private lemma counterexampleColoring_eq_zero_of_mod_three_eq_one {m : ℕ+}
    (hv : (m : ℕ).factorization 2 % 3 = 1) : counterexampleColoring m = 0 := by
  rw [counterexampleColoring_def]
  split_ifs <;> rfl

private lemma counterexampleColoring_eq_one_of_mod_three_eq_two {m : ℕ+}
    (hv : (m : ℕ).factorization 2 % 3 = 2) : counterexampleColoring m = 1 := by
  have hm : m ≠ 1 := by
    intro h1
    subst h1
    simp at hv
  rw [counterexampleColoring_def]
  split_ifs <;> first | rfl | exact absurd ‹_› hm | omega

/-- `counterexampleColoring` is locally balanced: taking `T = Set.univ` and `F = {1, 2, 4}` shows
that both color classes are multiplicatively syndetic. -/
theorem isLocallyBalancedColoring_counterexampleColoring :
    IsLocallyBalancedColoring counterexampleColoring := by
  rw [isLocallyBalancedColoring_iff, isLocallyBalanced_iff]
  have hcov : {n : ℕ+ | counterexampleColoring n = 0} ∪
      {n : ℕ+ | counterexampleColoring n = 1} = Set.univ := by
    ext n
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.ext_iff]
    have hlt := (counterexampleColoring n).isLt
    change (counterexampleColoring n).1 = 0 ∨ (counterexampleColoring n).1 = 1
    omega
  have hv2 : ∀ s : ℕ+, (((2 : ℕ+) * s : ℕ+) : ℕ).factorization 2 =
      (s : ℕ).factorization 2 + 1 := by
    intro s
    have hmul : (((2 : ℕ+) * s : ℕ+) : ℕ) = 2 * (s : ℕ) := rfl
    rw [hmul, Nat.factorization_mul (by decide) s.ne_zero, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.add_comm]
  have hv4 : ∀ s : ℕ+, (((4 : ℕ+) * s : ℕ+) : ℕ).factorization 2 =
      (s : ℕ).factorization 2 + 2 := by
    intro s
    have hmul : (((4 : ℕ+) * s : ℕ+) : ℕ) = 2 ^ 2 * (s : ℕ) := rfl
    rw [hmul, Nat.factorization_mul (by decide) s.ne_zero, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, Nat.add_comm]
  let F : Finset ℕ+ := {1, 2, 4}
  have hs0 : Set.IsSyndeticSet {n : ℕ+ | counterexampleColoring n = 0} := by
    rw [Set.isSyndeticSet_iff]
    refine ⟨F, fun s ↦ ?_⟩
    have hmod : (s : ℕ).factorization 2 % 3 = 0 ∨ (s : ℕ).factorization 2 % 3 = 1 ∨
        (s : ℕ).factorization 2 % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨2, by simp [F], ?_⟩
      exact counterexampleColoring_eq_zero_of_mod_three_eq_one (by rw [hv2]; omega)
    · refine ⟨1, by simp [F], ?_⟩
      simpa using counterexampleColoring_eq_zero_of_mod_three_eq_one h1
    · refine ⟨4, by simp [F], ?_⟩
      exact counterexampleColoring_eq_zero_of_mod_three_eq_one (by rw [hv4]; omega)
  have hs1 : Set.IsSyndeticSet {n : ℕ+ | counterexampleColoring n = 1} := by
    rw [Set.isSyndeticSet_iff]
    refine ⟨F, fun s ↦ ?_⟩
    have hmod : (s : ℕ).factorization 2 % 3 = 0 ∨ (s : ℕ).factorization 2 % 3 = 1 ∨
        (s : ℕ).factorization 2 % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨4, by simp [F], ?_⟩
      exact counterexampleColoring_eq_one_of_mod_three_eq_two (by rw [hv4]; omega)
    · refine ⟨2, by simp [F], ?_⟩
      exact counterexampleColoring_eq_one_of_mod_three_eq_two (by rw [hv2]; omega)
    · refine ⟨1, by simp [F], ?_⟩
      simpa using counterexampleColoring_eq_one_of_mod_three_eq_two h2
  exact ⟨hcov, Set.univ, {n | counterexampleColoring n = 0}, {n | counterexampleColoring n = 1},
    Set.isThickSet_univ, hs0, hs1, Set.inter_subset_left, Set.inter_subset_left⟩

/-- `counterexampleColoring` attains both colors `0` and `1`. -/
theorem counterexampleColoring_surjective : Function.Surjective counterexampleColoring := by
  rintro ⟨col, hlt⟩
  have hcases : col = 0 ∨ col = 1 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨1, counterexampleColoring_one⟩
  · exact ⟨4, counterexampleColoring_four⟩

/-! ### 3. Refutations of the Literal Local Configuration Statements -/

/-- For every `x ≥ 2`, `x` and `x * x` receive opposite colors under `counterexampleColoring`. -/
theorem counterexampleColoring_ne_sq {x : ℕ+} (hx : 2 ≤ (x : ℕ)) :
    counterexampleColoring x ≠ counterexampleColoring (x * x) := by
  have hx1 : x ≠ 1 := by
    intro h
    subst h
    simp at hx
  have hsq1 : x * x ≠ 1 := by
    intro h
    have hval : (x : ℕ) * (x : ℕ) = 1 := congrArg PNat.val h
    have hge : 2 ≤ (x : ℕ) * (x : ℕ) := le_trans hx (Nat.le_mul_of_pos_right _ x.pos)
    omega
  have hv_sq : ((x * x : ℕ+) : ℕ).factorization 2 = 2 * (x : ℕ).factorization 2 := by
    have hmul : ((x * x : ℕ+) : ℕ) = (x : ℕ) * (x : ℕ) := rfl
    rw [hmul, Nat.factorization_mul x.ne_zero x.ne_zero, Finsupp.add_apply, Nat.two_mul]
  have hmod : (x : ℕ).factorization 2 % 3 = 0 ∨ (x : ℕ).factorization 2 % 3 = 1 ∨
      (x : ℕ).factorization 2 % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hmul : ((x * x : ℕ+) : ℕ) = (x : ℕ) * (x : ℕ) := rfl
    have hmod_sq : ((x : ℕ) * (x : ℕ)).factorization 2 % 3 = 0 := by rw [← hmul, hv_sq]; omega
    rw [counterexampleColoring_def, counterexampleColoring_def]
    simp only [hx1, hsq1, h0, hmul, hmod_sq, sqrtPowTwoDepth_sq_mul hx, ↓reduceIte,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide]
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · rw [counterexampleColoring_eq_zero_of_mod_three_eq_one h1,
      counterexampleColoring_eq_one_of_mod_three_eq_two (by rw [hv_sq]; omega)]
    decide
  · rw [counterexampleColoring_eq_one_of_mod_three_eq_two h2,
      counterexampleColoring_eq_zero_of_mod_three_eq_one (by rw [hv_sq]; omega)]
    decide

/-- For any positive natural number `x`, `1 + x` and `1 + 4 * x` cannot both be perfect
squares. -/
theorem not_both_one_add_and_one_add_four_mul_square {x : ℕ} (hx : 0 < x) :
    ¬ (IsSquare (1 + x) ∧ IsSquare (1 + 4 * x)) := by
  rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  have hs_odd : s % 2 = 1 := by
    by_contra h
    have hev : s % 2 = 0 := by omega
    have hmul : (s * s) % 2 = 0 := by
      rw [Nat.mul_mod, hev]
    omega
  obtain ⟨m, hm⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
  have hsq_exp : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    have h4 : 2 * m * (2 * m) = 4 * (m * m) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
    omega
  have hx_eq : x = m * m + m := by
    rw [hm, hsq_exp] at hs
    omega
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hx_eq
    omega
  have hr_eq : r * r = m * m + m + 1 := by omega
  by_cases hle : r ≤ m
  · have hmul : r * r ≤ m * m := Nat.mul_le_mul hle hle
    omega
  · have hge : m + 1 ≤ r := by omega
    have hmul : (m + 1) * (m + 1) ≤ r * r := Nat.mul_le_mul hge hge
    have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
      omega
    omega

private lemma isSquare_of_counterexampleColoring_eq_zero_of_odd {m : ℕ+}
    (hm : 2 ≤ (m : ℕ)) (hodd : (m : ℕ) % 2 = 1) (hcol : counterexampleColoring m = 0) :
    IsSquare (m : ℕ) := by
  have hne1 : m ≠ 1 := by
    intro h
    subst h
    simp at hm
  have hv0 : (m : ℕ).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  by_contra hnsq
  rw [counterexampleColoring_def] at hcol
  simp only [hne1, hv0, sqrtPowTwoDepth_eq_zero_of_not_isSquare hnsq, ↓reduceIte,
    show (0 : ℕ) % 3 ≠ 1 by decide, show (0 : ℕ) % 3 ≠ 2 by decide] at hcol
  have hval := congrArg Fin.val hcol
  dsimp only at hval
  omega

private lemma not_isSquare_of_mod_four_eq_three {n : ℕ} (h : n % 4 = 3) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [Nat.mul_mod, h0] at h; omega
  · rw [Nat.mul_mod, h1] at h; omega
  · rw [Nat.mul_mod, h2] at h; omega
  · rw [Nat.mul_mod, h3] at h; omega

private lemma filter_lt_one_fin2 :
    (Finset.univ.filter (· < (1 : Fin 2)) : Finset (Fin 2)) = {0} := by
  decide

/-- No 2-tuple in `ℕ+` satisfies the 0-indexed literal local configuration predicate for
`counterexampleColoring` at `n = 1, k = 4`. -/
theorem not_hasLiteralLocalConfigZero_counterexample (col : Fin 2) (x : Fin 2 → ℕ+) :
    ¬ HasLiteralLocalConfigZero counterexampleColoring col 1 4 x := by
  rw [hasLiteralLocalConfigZero_iff]
  rintro ⟨hx_col, hcfg⟩
  have heval : ∀ d ≤ 4,
      counterexampleColoring ⟨(x 1 : ℕ) ^ 2 + d * (x 0 : ℕ),
        Nat.add_pos_left (Nat.pow_pos (x 1).pos) _⟩ = col := by
    intro d hd
    have hinst := hcfg 1 (fun _ ↦ d) (fun _ ↦ hd)
    have hEq :
        (⟨((x 1 : ℕ) ^ ((1 : Fin 2).1 + 1)) +
            ∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)), d * (x j : ℕ),
          Nat.add_pos_left (Nat.pow_pos (x 1).pos) _⟩ : ℕ+) =
        ⟨(x 1 : ℕ) ^ 2 + d * (x 0 : ℕ),
          Nat.add_pos_left (Nat.pow_pos (x 1).pos) _⟩ := by
      apply PNat.eq
      simp only [PNat.mk_coe, filter_lt_one_fin2, Finset.sum_singleton]
      rfl
    rwa [hEq] at hinst
  have hx1_sq : counterexampleColoring (x 1 * x 1) = col := by
    have h0 := heval 0 (by decide)
    have hEq : (⟨(x 1 : ℕ) ^ 2 + 0 * (x 0 : ℕ),
        Nat.add_pos_left (Nat.pow_pos (x 1).pos) _⟩ : ℕ+) = x 1 * x 1 := by
      apply PNat.eq
      change (x 1 : ℕ) ^ 2 + 0 * (x 0 : ℕ) = (x 1 : ℕ) * (x 1 : ℕ)
      simp [sq]
    rwa [hEq] at h0
  have hx1_eq_one : x 1 = 1 := by
    by_contra hne
    have hge : 2 ≤ (x 1 : ℕ) := by
      have hpos := (x 1).pos
      have hval : (x 1 : ℕ) ≠ 1 := fun h ↦ hne (PNat.eq h)
      omega
    exact counterexampleColoring_ne_sq hge ((hx_col 1).trans hx1_sq.symm)
  have hcol0 : col = 0 := by
    have h1 := hx_col 1
    rw [hx1_eq_one, counterexampleColoring_one] at h1
    exact h1.symm
  subst hcol0
  have h1d : ∀ d ≤ 4,
      counterexampleColoring ⟨1 + d * (x 0 : ℕ), Nat.add_pos_left Nat.one_pos _⟩ = 0 := by
    intro d hd
    have hd' := heval d hd
    have hEq : (⟨(x 1 : ℕ) ^ 2 + d * (x 0 : ℕ),
        Nat.add_pos_left (Nat.pow_pos (x 1).pos) _⟩ : ℕ+) =
        ⟨1 + d * (x 0 : ℕ), Nat.add_pos_left Nat.one_pos _⟩ := by
      apply PNat.eq
      simp [hx1_eq_one]
    rwa [hEq] at hd'
  by_cases hodd : (x 0 : ℕ) % 2 = 1
  · have h2 := h1d 2 (by decide)
    have hsq : IsSquare (1 + 2 * (x 0 : ℕ)) :=
      isSquare_of_counterexampleColoring_eq_zero_of_odd
        (m := ⟨1 + 2 * (x 0 : ℕ), Nat.add_pos_left Nat.one_pos _⟩)
        (by have := (x 0).pos; change 2 ≤ 1 + 2 * (x 0 : ℕ); omega)
        (by change (1 + 2 * (x 0 : ℕ)) % 2 = 1; omega) h2
    exact not_isSquare_of_mod_four_eq_three (by omega) hsq
  · have heven : (x 0 : ℕ) % 2 = 0 := by omega
    have h1 := h1d 1 (by decide)
    have h4 := h1d 4 (by decide)
    have hsq1 : IsSquare (1 + (x 0 : ℕ)) := by
      have h1' : counterexampleColoring ⟨1 + (x 0 : ℕ), Nat.add_pos_left Nat.one_pos _⟩ = 0 := by
        simpa only [one_mul] using h1
      exact isSquare_of_counterexampleColoring_eq_zero_of_odd
        (m := ⟨1 + (x 0 : ℕ), Nat.add_pos_left Nat.one_pos _⟩)
        (by have := (x 0).pos; change 2 ≤ 1 + (x 0 : ℕ); omega)
        (by change (1 + (x 0 : ℕ)) % 2 = 1; omega) h1'
    have hsq4 : IsSquare (1 + 4 * (x 0 : ℕ)) :=
      isSquare_of_counterexampleColoring_eq_zero_of_odd
        (m := ⟨1 + 4 * (x 0 : ℕ), Nat.add_pos_left Nat.one_pos _⟩)
        (by have := (x 0).pos; change 2 ≤ 1 + 4 * (x 0 : ℕ); omega)
        (by change (1 + 4 * (x 0 : ℕ)) % 2 = 1; omega) h4
    exact not_both_one_add_and_one_add_four_mul_square (x 0).pos ⟨hsq1, hsq4⟩

/-- Refutation of the 0-indexed literal local configuration statement for locally balanced
2-colorings of `ℕ+`. -/
theorem literal_thm_1_6_zero_refutation :
    ¬ (∀ c : ℕ+ → Fin 2, IsLocallyBalancedColoring c →
        ∀ n k : ℕ, ∃ (col : Fin 2) (x : Fin (n + 1) → ℕ+),
          HasLiteralLocalConfigZero c col n k x) := by
  intro h
  obtain ⟨col, x, hcfg⟩ := h counterexampleColoring
    isLocallyBalancedColoring_counterexampleColoring 1 4
  exact not_hasLiteralLocalConfigZero_counterexample col x hcfg

/-- No 2-tuple in `ℕ+` satisfies the 1-indexed literal local configuration predicate for
`counterexampleColoring` at `n = 2, k = 4`. -/
theorem not_hasLiteralLocalConfigOne_counterexample (col : Fin 2) (x : Fin 2 → ℕ+) :
    ¬ HasLiteralLocalConfigOne counterexampleColoring col 4 x := by
  intro h
  exact not_hasLiteralLocalConfigZero_counterexample col x
    (hasLiteralLocalConfigZero_iff.mpr (hasLiteralLocalConfigOne_iff.mp h))

/-- Refutation of the 1-indexed literal local configuration statement for locally balanced
2-colorings of `ℕ+`. -/
theorem literal_thm_1_6_one_refutation :
    ¬ (∀ c : ℕ+ → Fin 2, IsLocallyBalancedColoring c →
        ∀ (n : ℕ) (_ : 1 ≤ n) (k : ℕ), ∃ (col : Fin 2) (x : Fin n → ℕ+),
          HasLiteralLocalConfigOne c col k x) := by
  intro h
  obtain ⟨col, x, hcfg⟩ := h counterexampleColoring
    isLocallyBalancedColoring_counterexampleColoring 2 (by decide) 4
  exact not_hasLiteralLocalConfigOne_counterexample col x hcfg

end Papers.arxiv_2205_12921
