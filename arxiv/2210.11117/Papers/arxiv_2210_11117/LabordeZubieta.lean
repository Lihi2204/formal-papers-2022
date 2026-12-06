module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.DGGBijection
public import Papers.arxiv_2210_11117.LeafPairBijection
public import Papers.arxiv_2210_11117.OccupiedCorners
public import Papers.arxiv_2210_11117.RecurrenceAlgebra

/-!
# Closed-Form Second-Diagonal Counts and Laborde-Zubieta Formula (OEIS A184185)

This module instantiates the recurrence algebra of `RecurrenceAlgebra` onto the concrete
second-diagonal leading-zero count `secondDiagLeadZeroCount` (`f(n, k)`) using the leaf-pair
bijection recurrence `secondDiagLeadZeroCount_rec_lt` from `LeafPairBijection`, the upper-diagonal
CNM enumeration `card_upperDiagonalCNM` from `DGGBijection`, and the corner-free tableau
bijection `tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag` from `OccupiedCorners`:

- the full cumulative sum `secondDiagLeadZeroSum_pred_eq_factorial` (`s(n, n - 1) = (n - 1)!`);
- Case 2 of the recurrence (`secondDiagLeadZeroCount_rec_pred`), the two-term difference recurrence
  (`secondDiagLeadZeroCount_step`), and the diagonal recurrence (`secondDiagLeadZeroCount_diag`);
- boundary evaluations `f(n, 0) = (n - 2)!` and `f(n, 1) = (n - 2)!`, the alternating
  binomial-factorial closed form `binomRepSum n k` (`secondDiagLeadZeroCount_eq_binomRepSum`), the
  diagonal formula `f(n, n - 1) = diagZeroSum n` (`secondDiagLeadZeroCount_pred_eq_diagZeroSum`),
  and the Laborde-Zubieta enumeration `labordeZubietaFormula n` for tree-like tableaux with no
  occupied corners (`card_tlt_noOccupiedCorners_eq_labordeZubietaFormula`);
- the consecutive-increasing-cycle-free permutation predicate `HasNoConsecCycle` (OEIS A184185,
  Laborde-Zubieta 2015) and its exact low-order counts for `n = 1, 2, 3`.

Throughout Section 4.1.3 (initiated by Definition 4.18 on `0 ≤ k < n - 1`), the
standing assumption `2 ≤ n` makes the second diagonal nonempty; in Case 2 of Theorem 4.21,
summing over `Finset.range (n - 3)` handles `n = 2, 3` uniformly via
the empty sum `0`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.sum_secondDiagLeadZeroCount_eq_factorial` and
  `secondDiagLeadZeroSum_pred_eq_factorial`: `s(n, n - 1) = (n - 1)!`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.secondDiagLeadZeroCount_rec_pred`,
  `secondDiagLeadZeroCount_zero`, `secondDiagLeadZeroCount_one`,
  `secondDiagLeadZeroCount_step`, and `secondDiagLeadZeroCount_diag`: Case 2, base cases, two-term
  difference recurrence, and diagonal recurrence for `f(n, k)`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.secondDiagLeadZeroCount_eq_binomRepSum`,
  `secondDiagLeadZeroCount_pred_eq_diagZeroSum`,
  `secondDiagLeadZeroCount_succ_self_eq_labordeZubietaFormula`, and
  `card_tlt_noOccupiedCorners_eq_labordeZubietaFormula`: closed-form formulas
  (Theorem 4.26, Theorem 4.27, and Remark 4.28), plus
  `secondDiagLeadZeroCount_five_four_ne_truncLowerSum` witnessing the `j`-index lower-limit slip in
  Remark 4.28.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.HasNoConsecCycle` and `hasNoConsecCycle_def`:
  permutations avoiding consecutive-increasing cycles `(i, i + 1, ..., i + j)` (OEIS A184185),
  verified for `n = 1, 2, 3`.

## Source correspondence

Corresponds to the synthesis of Section 4.1.3 (Remark 4.20, Theorem 4.21 Case 2, Lemma 4.22,
Lemma 4.23, Lemma 4.24, Theorem 4.26, Theorem 4.27, and Remark 4.28, lines 709–902) of
Chen and Ohlig, `arXiv:2210.11117v2`, under standard Lean axioms.

## Formalization Notes

- In Remark 4.28 (`main.tex`, line 894), after dropping zero terms with
  `j > n - j`, the lower limit of the `j`-sum is written as `\lfloor n / 2 \rfloor + 1` instead of
  summing over `0 ≤ j ≤ ⌊(n + 1) / 2⌋`. At `n = 4`, `(secondDiagLeadZeroCount 5 4 : ℤ) = 6`,
  whereas summing over `\lfloor 4 / 2 \rfloor + 1 ≤ j ≤ 4` gives `0`
  (`secondDiagLeadZeroCount_five_four_ne_truncLowerSum`). The target identity `f(n + 1, n) = a(n)`
  holds as proved in `diagZeroSum_succ_eq_labordeZubietaFormula`.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Row sums and recurrences for `secondDiagLeadZeroCount` -/

/-- For all `1 ≤ n`, summing `f(n, j)` over `j < n` yields `(n - 1)!`. -/
theorem sum_secondDiagLeadZeroCount_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, secondDiagLeadZeroCount n j = (n - 1).factorial :=
  (sum_secondDiagLeadZeroCount hn).trans (card_upperDiagonalCNM n hn)

/-- For all `1 ≤ n`, the full cumulative sum `s(n, n - 1)` equals `(n - 1)!`. -/
theorem secondDiagLeadZeroSum_pred_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    secondDiagLeadZeroSum n (n - 1) = (n - 1).factorial :=
  (secondDiagLeadZeroSum_pred_eq_card hn).trans (card_upperDiagonalCNM n hn)

/-- Two-term difference recurrence: for `2 ≤ n` and `2 ≤ k < n - 1`,
`f(n, k) = f(n, k - 1) - f(n - 1, k - 2)` in `ℤ`. -/
theorem secondDiagLeadZeroCount_step {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k < n - 1) :
    (secondDiagLeadZeroCount n k : ℤ) =
      (secondDiagLeadZeroCount n (k - 1) : ℤ) -
        (secondDiagLeadZeroCount (n - 1) (k - 2) : ℤ) :=
  rec_step_of_rec secondDiagLeadZeroCount (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm)
    n hn k hk2 hkn

/-- Two-term difference recurrence with `zeroExtend` for all `0 < k < n - 1`:
`f(n, k) = f(n, k - 1) - f(n - 1, k - 2)` where `f(n - 1, -1) = 0`. -/
theorem secondDiagLeadZeroCount_step_int {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 0 < k)
    (hkn : k < n - 1) :
    (secondDiagLeadZeroCount n k : ℤ) =
      (secondDiagLeadZeroCount n (k - 1) : ℤ) -
        zeroExtend secondDiagLeadZeroCount (n - 1) ((k : ℤ) - 2) := by
  have h := rec_step_int_of_rec secondDiagLeadZeroCount
    (fun _ hm ↦ sum_secondDiagLeadZeroCount_eq_factorial hm)
    (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm) n hn k hk hkn
  have hk1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rwa [zeroExtend_ofNat, hk1, zeroExtend_ofNat] at h

/-- Diagonal recurrence: for all `2 ≤ n`,
`f(n, n - 1) = f(n + 1, n - 1) - f(n, n - 2)` in `ℤ`. -/
theorem secondDiagLeadZeroCount_diag {n : ℕ} (hn : 2 ≤ n) :
    (secondDiagLeadZeroCount n (n - 1) : ℤ) =
      (secondDiagLeadZeroCount (n + 1) (n - 1) : ℤ) -
        (secondDiagLeadZeroCount n (n - 2) : ℤ) :=
  rec_diag_of_rec secondDiagLeadZeroCount (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm)
    n hn

/-! ### Closed-form evaluations for `secondDiagLeadZeroCount` and corner-free tableaux -/

/-- Weighted-sum recurrence for the all-zero second diagonal: for `2 ≤ n`,
`f(n, n - 1) = ∑ j ∈ Finset.range (n - 3), (n - 3 - j) * f(n - 1, j)`. -/
theorem secondDiagLeadZeroCount_rec_pred {n : ℕ} (hn : 2 ≤ n) :
    secondDiagLeadZeroCount n (n - 1) =
      ∑ j ∈ Finset.range (n - 3), (n - 3 - j) * secondDiagLeadZeroCount (n - 1) j :=
  rec_case2_of_rec secondDiagLeadZeroCount (fun _ hm ↦ sum_secondDiagLeadZeroCount_eq_factorial hm)
    (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm) n hn

/-- For `2 ≤ n`, `f(n, 0) = (n - 2)!`. -/
theorem secondDiagLeadZeroCount_zero {n : ℕ} (hn : 2 ≤ n) :
    secondDiagLeadZeroCount n 0 = (n - 2).factorial :=
  rec_zero_of_rec secondDiagLeadZeroCount (fun _ hm ↦ sum_secondDiagLeadZeroCount_eq_factorial hm)
    (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm) n hn

/-- For `3 ≤ n`, `f(n, 1) = (n - 2)!`. -/
theorem secondDiagLeadZeroCount_one {n : ℕ} (hn : 3 ≤ n) :
    secondDiagLeadZeroCount n 1 = (n - 2).factorial :=
  rec_one_of_rec secondDiagLeadZeroCount (fun _ hm ↦ sum_secondDiagLeadZeroCount_eq_factorial hm)
    (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm) n hn

/-- Alternating binomial-factorial closed form: for `2 ≤ n` and `k < n - 1`,
`(f(n, k) : ℤ) = ∑ j ∈ Finset.range (k + 1), C(k - j, j) * (-1)^j * (n - 2 - j)!`. -/
theorem secondDiagLeadZeroCount_eq_binomRepSum {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hkn : k < n - 1) :
    (secondDiagLeadZeroCount n k : ℤ) = binomRepSum n k :=
  binomRep_of_rec secondDiagLeadZeroCount (fun _ hm ↦ sum_secondDiagLeadZeroCount_eq_factorial hm)
    (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm) n hn k hkn

/-- Closed form on the diagonal `k = n - 1`: for `1 ≤ n`,
`(f(n, n - 1) : ℤ) = ∑ j ∈ Finset.range n, C(n - j, j) * (-1)^j * (n - 1 - j)!`. -/
theorem secondDiagLeadZeroCount_pred_eq_diagZeroSum {n : ℕ} (hn : 1 ≤ n) :
    (secondDiagLeadZeroCount n (n - 1) : ℤ) = diagZeroSum n :=
  diagZero_of_rec secondDiagLeadZeroCount (fun _ hm ↦ sum_secondDiagLeadZeroCount_eq_factorial hm)
    (fun _ hm _ hkm ↦ secondDiagLeadZeroCount_rec_lt hm hkm) n hn

/-- For every `n : ℕ`, `f(n + 1, n)` equals Laborde-Zubieta's alternating sum
`labordeZubietaFormula n`. -/
theorem secondDiagLeadZeroCount_succ_self_eq_labordeZubietaFormula (n : ℕ) :
    (secondDiagLeadZeroCount (n + 1) n : ℤ) = labordeZubietaFormula n := by
  have h1 := secondDiagLeadZeroCount_pred_eq_diagZeroSum (n := n + 1) (by omega)
  rw [Nat.add_sub_cancel] at h1
  exact h1.trans (diagZeroSum_succ_eq_labordeZubietaFormula n)

/-- **Laborde-Zubieta Enumeration**: for every `0 < n`, the number of tree-like tableaux of size
`n` having no occupied corners equals `labordeZubietaFormula n`. -/
theorem card_tlt_noOccupiedCorners_eq_labordeZubietaFormula {n : ℕ} (hn : 0 < n) :
    (Fintype.card {T : TreeLikeTableau n // T.HasNoOccupiedCorners} : ℤ) =
      labordeZubietaFormula n := by
  have hequiv :
      {T : TreeLikeTableau n // T.HasNoOccupiedCorners} ≃
        {M : CNM (n + 1) // M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = n} :=
    (tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag n hn).trans <|
      Equiv.subtypeEquivRight fun M ↦ and_congr_right fun _ ↦
        (M.secondDiagLeadZeros_eq_pred_iff).symm
  have hsub :
      Fintype.card {M : CNM (n + 1) // M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = n} =
        secondDiagLeadZeroCount (n + 1) n := by
    rw [Fintype.card_subtype, secondDiagLeadZeroCount_def]
  rw [Fintype.card_congr hequiv, hsub]
  exact secondDiagLeadZeroCount_succ_self_eq_labordeZubietaFormula n

/-- At `n = 4`, `(secondDiagLeadZeroCount 5 4 : ℤ) = 6`, whereas summing `C(5 - j, j) * (-1)^j *
(4 - j)!` only over `4 / 2 + 1 ≤ j ≤ 4` omits the `j = 2` term and evaluates to `0`. -/
theorem secondDiagLeadZeroCount_five_four_ne_truncLowerSum :
    (secondDiagLeadZeroCount 5 4 : ℤ) = 6 ∧
      (∑ j ∈ Finset.Icc (4 / 2 + 1) 4,
        (Nat.choose (5 - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (4 - j) : ℤ)) = 0 :=
  ⟨(secondDiagLeadZeroCount_succ_self_eq_labordeZubietaFormula 4).trans labordeZubietaFormula_four,
    by decide⟩

/-! ### Permutations avoiding consecutive-increasing cycles (OEIS A184185) -/

/-- A permutation `σ : Equiv.Perm (Fin n)` contains a consecutive-increasing cycle
`(i, i + 1, ..., i + j)` (`0 ≤ j`) if `σ (i + m) = i + m + 1` for all `m < j` and
`σ (i + j) = i`. -/
def HasConsecCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, ∃ hij : i.val + j.val < n,
    (∀ m : Fin j.val,
      σ ⟨i.val + m.val, by omega⟩ = ⟨i.val + m.val + 1, by omega⟩) ∧
    σ ⟨i.val + j.val, hij⟩ = i

/-- A permutation `σ : Equiv.Perm (Fin n)` has no consecutive-increasing cycle
(OEIS A184185; Laborde-Zubieta 2015). -/
def HasNoConsecCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ HasConsecCycle σ

/-- Definitional unfolding of `HasNoConsecCycle`. -/
theorem hasNoConsecCycle_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    HasNoConsecCycle σ ↔
      ¬ ∃ i j : Fin n, ∃ hij : i.val + j.val < n,
        (∀ m : Fin j.val,
          σ ⟨i.val + m.val, by omega⟩ = ⟨i.val + m.val + 1, by omega⟩) ∧
        σ ⟨i.val + j.val, hij⟩ = i := by
  rw [HasNoConsecCycle, HasConsecCycle]

/-- Decidability of `HasNoConsecCycle` on `Equiv.Perm (Fin n)`. -/
instance instDecidableHasNoConsecCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Decidable (HasNoConsecCycle σ) :=
  inferInstanceAs (Decidable (¬ ∃ i j : Fin n, ∃ hij : i.val + j.val < n,
    (∀ m : Fin j.val,
      σ ⟨i.val + m.val, by omega⟩ = ⟨i.val + m.val + 1, by omega⟩) ∧
    σ ⟨i.val + j.val, hij⟩ = i))

/-- For `n = 1`, the unique permutation on `Fin 1` has the `1`-cycle `(0)`, so `0` permutations
avoid consecutive-increasing cycles, matching `labordeZubietaFormula 1 = 0`. -/
theorem card_hasNoConsecCycle_one :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) ↦ HasNoConsecCycle σ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hno
  apply hno
  refine ⟨0, 0, by decide, fun m ↦ Fin.elim0 m, ?_⟩
  exact Subsingleton.elim _ _

/-- For `n = 2`, neither permutation on `Fin 2` avoids consecutive-increasing cycles (`id` has `(0)`
and `swap 0 1` has `(0 1)`), matching `labordeZubietaFormula 2 = 0`. -/
theorem card_hasNoConsecCycle_two :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 2) ↦ HasNoConsecCycle σ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hno
  apply hno
  by_cases h0 : σ 0 = 0
  · exact ⟨0, 0, by decide, fun m ↦ Fin.elim0 m, h0⟩
  · have h01 : σ 0 = 1 := by
      have hlt := (σ 0).isLt
      have hne : (σ 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      exact Fin.ext (by omega)
    have h10 : σ 1 = 0 := by
      have hlt := (σ 1).isLt
      have hne : (σ 1).val ≠ 1 := fun hv ↦ by
        have heq : σ 1 = σ 0 := (Fin.ext hv).trans h01.symm
        exact absurd (σ.injective heq) (by decide)
      exact Fin.ext (by omega)
    refine ⟨0, 1, by decide, fun m ↦ ?_, h10⟩
    fin_cases m
    exact h01

/-- For `n = 3`, the reverse `3`-cycle `0 ↦ 2 ↦ 1 ↦ 0` avoids consecutive-increasing cycles, so at
least `1` permutation on `Fin 3` satisfies `HasNoConsecCycle` (matching
`labordeZubietaFormula 3 = 1`). -/
theorem one_le_card_hasNoConsecCycle_three :
    1 ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ HasNoConsecCycle σ).card := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  refine Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [hasNoConsecCycle_def]
  rintro ⟨i, j, hij, hstep, hlast⟩
  dsimp only [σ] at hstep hlast
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals
    simp only [Equiv.coe_fn_mk] at hstep hlast
    simp at hlast
  all_goals
    have h0 := hstep ⟨0, by omega⟩
    simp at h0

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
