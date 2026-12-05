module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess

/-!
# Truncated Excess Decomposition and Difference Triangle Lower Bound

This module develops the truncated representation decomposition and difference-triangle cardinality
lower bound for Section 2 of Jin-Hui Fang and Csaba Sándor,
*"Additive completition of thin sets"* (`arXiv:2209.08509v1`), inside `Papers.arxiv_2209_08509`
under standard Lean axioms:

1. **Truncated representation decomposition and sum-difference excess bound**: exact decomposition
   of `A.natCount X * B.natCount X - X` into `Finset.sumExcess`, upper-tail sums in
   `[X + 1, 2 * X]`, and unrepresented elements in `[1, X]`; lower bound on the upper-tail count
   by `B(X) - B(X - a^*(X))`; and Ruzsa's sum-difference excess reduction to `Finset.diffExcess`.
2. **Difference triangle set `diffTriangleSet` and unified cardinality lower bound**: lower bound
   on `Finset.diffExcess` via `|D| - (X - a^*(X) + 1)` for
   `D = {(a, b) ∈ A × B | a ≤ b ≤ X - a^*(X)}`, together with a unified lower bound on `|D|`
   valid across all regimes of `X - a^*(X)` relative to `a^*(X)`.

Note on the intermediate decomposition: rewriting `∑_{n=1}^{2 X} σ(X, n) - X` into the sum over
`1 ≤ n ≤ X` with `σ(X, n) ≥ 1` of `σ(X, n) - 1` plus the upper-tail sum over `X + 1 ≤ n ≤ 2 X`
requires subtracting the unrepresented prefix count `#{1 ≤ n ≤ X | σ(X, n) = 0}`
(`natCount_mul_sub_eq_sumExcess_add_upper_sub_zero`). Because `σ(X, 1) = 0` for every pair
`A, B ⊆ Set.Ici 1` (`truncSumRep_one_eq_zero`), omitting this prefix term yields a strict
inequality `<` for all `X ≥ 1` (`strict_lt_displayed_excess_decomp`). When `A + B` contains all
integers `n ≥ N₀`, every `n ∈ [N₀, X]` satisfies `σ(X, n) ≥ 1`, so
`#{1 ≤ n ≤ X | σ(X, n) = 0} ≤ N₀ = O(1) = o(a^*(x) / A(x)^2)`
(`natCount_mul_sub_ge_div_diffExcess_add_tail`) and Theorem 1.1 holds as stated.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2209_08509

/-! ### 1. Truncated excess decomposition, upper-tail injection, and difference-excess bound -/

section ExcessDecomposition

/-- For subsets `A, B ⊆ Set.Ici 1` of positive integers and any threshold `x : ℝ`, the integer `1`
has zero truncated sum representations: `truncSumRep A B x 1 = 0`. -/
theorem truncSumRep_one_eq_zero {A B : Set ℕ} (hA : A ⊆ Set.Ici 1) (hB : B ⊆ Set.Ici 1)
    (x : ℝ) : truncSumRep A B x 1 = 0 := by
  by_contra hne
  obtain ⟨a, ha, b, hb, _, _, hab⟩ := truncSumRep_pos_iff.mp (Nat.pos_of_ne_zero hne)
  have ha1 : 1 ≤ a := hA ha
  have hb1 : 1 ≤ b := hB hb
  omega

private lemma Icc_one_two_mul_eq_union (X : ℕ) :
    Finset.Icc 1 (2 * X) = Finset.Icc 1 X ∪ Finset.Icc (X + 1) (2 * X) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

private lemma disjoint_Icc_one_Icc_succ (X : ℕ) :
    Disjoint (Finset.Icc 1 X) (Finset.Icc (X + 1) (2 * X)) :=
  Finset.disjoint_left.mpr fun _ hn1 hn2 ↦ by
    simp only [Finset.mem_Icc] at hn1 hn2
    omega

/-- Exact truncated sum-excess identity for positive-integer subsets `A, B ⊆ Set.Ici 1` and
`X : ℕ`, retaining both the upper-tail support count on `[X + 1, 2 * X]` and the unrepresented
count `#{1 ≤ n ≤ X | truncSumRep A B X n = 0}` on `[1, X]`. -/
theorem natCount_mul_sub_eq_sumExcess_add_upper_sub_zero {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) (X : ℕ) :
    (A.natCount X * B.natCount X : ℝ) - (X : ℝ) =
      (Finset.sumExcess (truncFinsetInt A X) (truncFinsetInt B X) : ℝ) +
        ((Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ truncSumRep A B X n)).card -
        ((Finset.Icc 1 X).filter (fun n ↦ truncSumRep A B X n = 0)).card := by
  let σ : ℕ → ℕ := truncSumRep A B X
  have htot : ∑ n ∈ Finset.Icc 1 (2 * X), σ n = A.natCount X * B.natCount X := by
    simpa only [Nat.floor_natCast, Set.realCount_natCast] using
      sum_Icc_truncSumRep hA hB (Nat.cast_nonneg X)
  have hexc : ∑ n ∈ Finset.Icc 1 (2 * X) with 1 ≤ σ n, (σ n - 1) =
      Finset.sumExcess (truncFinsetInt A X) (truncFinsetInt B X) := by
    have h := sum_Icc_filter_pos_truncSumRep_eq_sumExcess hA hB (Nat.cast_nonneg X)
    rw [Nat.floor_natCast] at h
    simpa only [Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero] using h
  have hsum_pos : ∑ n ∈ Finset.Icc 1 (2 * X), σ n =
      (∑ n ∈ Finset.Icc 1 (2 * X) with 1 ≤ σ n, (σ n - 1)) +
        ((Finset.Icc 1 (2 * X)).filter (fun n ↦ 1 ≤ σ n)).card := by
    have hfilt : ∑ n ∈ Finset.Icc 1 (2 * X), σ n =
        ∑ n ∈ Finset.Icc 1 (2 * X) with 1 ≤ σ n, σ n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
      have hle : ¬ 1 ≤ σ n := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      omega
    rw [hfilt, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h1 : 1 ≤ σ n := (Finset.mem_filter.mp hn).2
    omega
  have hcard_split : ((Finset.Icc 1 (2 * X)).filter (fun n ↦ 1 ≤ σ n)).card =
      ((Finset.Icc 1 X).filter (fun n ↦ 1 ≤ σ n)).card +
        ((Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ σ n)).card := by
    rw [Icc_one_two_mul_eq_union X, Finset.filter_union,
      Finset.card_union_of_disjoint ((disjoint_Icc_one_Icc_succ X).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hprefix : ((Finset.Icc 1 X).filter (fun n ↦ 1 ≤ σ n)).card +
      ((Finset.Icc 1 X).filter (fun n ↦ σ n = 0)).card = X := by
    have hnot : (Finset.Icc 1 X).filter (fun n ↦ ¬ 1 ≤ σ n) =
        (Finset.Icc 1 X).filter (fun n ↦ σ n = 0) := by
      ext n
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ by omega
    rw [← hnot, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have hnat : A.natCount X * B.natCount X +
      ((Finset.Icc 1 X).filter (fun n ↦ σ n = 0)).card =
      Finset.sumExcess (truncFinsetInt A X) (truncFinsetInt B X) + X +
        ((Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ σ n)).card := by
    omega
  have hreal : ((A.natCount X * B.natCount X +
      ((Finset.Icc 1 X).filter (fun n ↦ σ n = 0)).card : ℕ) : ℝ) =
      ((Finset.sumExcess (truncFinsetInt A X) (truncFinsetInt B X) + X +
        ((Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ σ n)).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- For any positive-integer subsets `A, B ⊆ Set.Ici 1` and any `X ≥ 1`, omitting the
unrepresented prefix count `#{1 ≤ n ≤ X | truncSumRep A B X n = 0}` yields a strict inequality,
since `1 ∈ Finset.Icc 1 X` satisfies `truncSumRep A B X 1 = 0`. -/
theorem strict_lt_displayed_excess_decomp {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) {X : ℕ} (hX : 1 ≤ X) :
    (A.natCount X * B.natCount X : ℝ) - (X : ℝ) <
      (∑ n ∈ Finset.Icc 1 X with 1 ≤ truncSumRep A B X n,
          ((truncSumRep A B X n : ℝ) - 1)) +
        ∑ n ∈ Finset.Icc (X + 1) (2 * X) with 1 ≤ truncSumRep A B X n,
          (truncSumRep A B X n : ℝ) := by
  let σ : ℕ → ℕ := truncSumRep A B X
  have hupper : (∑ n ∈ Finset.Icc (X + 1) (2 * X) with 1 ≤ σ n, (σ n : ℝ)) =
      (∑ n ∈ Finset.Icc (X + 1) (2 * X) with 1 ≤ σ n, ((σ n : ℝ) - 1)) +
        ((Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ σ n)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomb : (∑ n ∈ Finset.Icc 1 X with 1 ≤ σ n, ((σ n : ℝ) - 1)) +
      (∑ n ∈ Finset.Icc (X + 1) (2 * X) with 1 ≤ σ n, ((σ n : ℝ) - 1)) =
      (Finset.sumExcess (truncFinsetInt A X) (truncFinsetInt B X) : ℝ) := by
    have hunion : (Finset.Icc 1 (2 * X)).filter (fun n ↦ 1 ≤ σ n) =
        (Finset.Icc 1 X).filter (fun n ↦ 1 ≤ σ n) ∪
          (Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ σ n) := by
      rw [Icc_one_two_mul_eq_union X, Finset.filter_union]
    rw [← Finset.sum_union ((disjoint_Icc_one_Icc_succ X).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ← hunion]
    have hgt : (∑ n ∈ Finset.Icc 1 (2 * X) with 1 ≤ σ n, ((σ n : ℝ) - 1)) =
        ∑ n ∈ Finset.Icc 1 (2 * X) with 1 < σ n, ((σ n : ℝ) - 1) := by
      symm
      refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)
      · simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, by omega⟩
      · obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
        have hnotgt : ¬ 1 < σ n := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn1, h⟩)
        have h1 : σ n = 1 := by omega
        simp [h1]
    rw [hgt]
    simpa only [Nat.floor_natCast] using
      sum_Icc_filter_gt_one_truncSumRep_real_eq_sumExcess hA hB (Nat.cast_nonneg X)
  have h1_mem : 1 ∈ (Finset.Icc 1 X).filter (fun n ↦ σ n = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, truncSumRep_one_eq_zero hA hB X⟩
  have hcard_pos : (1 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n ↦ σ n = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
  linarith [natCount_mul_sub_eq_sumExcess_add_upper_sub_zero hA hB X]

/-- Upper-tail injection bound: if `1 ≤ A.natCount X`, translating `b ∈ B ∩ (X - A.natMaxLe X, X]`
by `A.natMaxLe X ∈ A` injects into `{n ∈ [X + 1, 2 * X] | 1 ≤ truncSumRep A B X n}`. -/
theorem natCount_sub_natCount_le_card_upper_truncSumRep {A B : Set ℕ} {X : ℕ}
    (hAX : 1 ≤ A.natCount X) :
    B.natCount X - B.natCount (X - A.natMaxLe X) ≤
      ((Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ truncSumRep A B X n)).card := by
  set a := A.natMaxLe X
  have ha_le : a ≤ X := A.natMaxLe_le X
  have ha_mem : a ∈ A := by
    rw [A.natCount_def] at hAX
    exact Set.natMaxLe_mem (Set.nonempty_of_ncard_ne_zero (by omega))
  rw [B.natCount_sub_natCount_eq_ncard_Ioc (Nat.sub_le X a)]
  let T : Finset ℕ := (Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ truncSumRep A B X n)
  rw [← Set.ncard_coe_finset T]
  refine Set.ncard_le_ncard_of_injOn (fun b ↦ a + b) (fun b hb ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h) T.finite_toSet
  obtain ⟨hbB, hb_gt, hb_le⟩ := hb
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  exact truncSumRep_pos_iff.mpr ⟨a, ha_mem, b, hbB, by exact_mod_cast ha_le,
    by exact_mod_cast hb_le, rfl⟩

/-- Truncated difference-excess lower bound for `A.natCount X * B.natCount X - X`: if
`A, B ⊆ Set.Ici 1`, every `n ≥ N₀` belongs to `A + B`, and `1 ≤ A.natCount X`, then
`diffExcess / A(X) + B(X) - B(X - a^*(X)) - N₀ ≤ A(X) * B(X) - X`. -/
theorem natCount_mul_sub_ge_div_diffExcess_add_tail {A B : Set ℕ} {N₀ X : ℕ}
    (hA : A ⊆ Set.Ici 1) (hB : B ⊆ Set.Ici 1) (hcov : ∀ n ≥ N₀, n ∈ A + B)
    (hAX : 1 ≤ A.natCount X) :
    (Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) : ℝ) / (A.natCount X : ℝ) +
        (B.natCount X : ℝ) - (B.natCount (X - A.natMaxLe X) : ℝ) - (N₀ : ℝ) ≤
      (A.natCount X * B.natCount X : ℝ) - (X : ℝ) := by
  have hzero_le : ((Finset.Icc 1 X).filter (fun n ↦ truncSumRep A B X n = 0)).card ≤ N₀ := by
    rw [← Finset.card_range N₀]
    refine Finset.card_le_card fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    by_contra hge
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hcov n (Nat.not_lt.mp hge))
    have hpos : 0 < truncSumRep A B X n := truncSumRep_pos_iff.mpr
      ⟨a, ha, b, hb, by exact_mod_cast (by omega : a ≤ X), by exact_mod_cast (by omega : b ≤ X),
        hab⟩
    omega
  have hzero_r : (((Finset.Icc 1 X).filter (fun n ↦ truncSumRep A B X n = 0)).card : ℝ) ≤
      (N₀ : ℝ) := by exact_mod_cast hzero_le
  have htail_nat := natCount_sub_natCount_le_card_upper_truncSumRep (B := B) hAX
  have hB_mono : B.natCount (X - A.natMaxLe X) ≤ B.natCount X :=
    B.natCount_mono (Nat.sub_le X _)
  have htail_r : (B.natCount X : ℝ) - (B.natCount (X - A.natMaxLe X) : ℝ) ≤
      (((Finset.Icc (X + 1) (2 * X)).filter (fun n ↦ 1 ≤ truncSumRep A B X n)).card : ℝ) := by
    rw [← Nat.cast_sub hB_mono]
    exact_mod_cast htail_nat
  have hruzsa : (Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) : ℝ) /
      (A.natCount X : ℝ) ≤
      (Finset.sumExcess (truncFinsetInt A X) (truncFinsetInt B X) : ℝ) := by
    simpa only [Set.realCount_natCast] using div_realCount_diffExcess_le_sumExcess A B X
  linarith [natCount_mul_sub_eq_sumExcess_add_upper_sub_zero hA hB X]

/-- Filtered-sum formulation of `natCount_mul_sub_ge_div_diffExcess_add_tail` over differences
`n ∈ [-X, X]` with `1 < truncDiffRep A B X n`. -/
theorem natCount_mul_sub_ge_div_sum_truncDiffRep_add_tail {A B : Set ℕ} {N₀ X : ℕ}
    (hA : A ⊆ Set.Ici 1) (hB : B ⊆ Set.Ici 1) (hcov : ∀ n ≥ N₀, n ∈ A + B)
    (hAX : 1 ≤ A.natCount X) :
    (∑ n ∈ Finset.Icc (-(X : ℤ)) X with 1 < truncDiffRep A B X n,
        ((truncDiffRep A B X n : ℝ) - 1)) / (A.natCount X : ℝ) +
        (B.natCount X : ℝ) - (B.natCount (X - A.natMaxLe X) : ℝ) - (N₀ : ℝ) ≤
      (A.natCount X * B.natCount X : ℝ) - (X : ℝ) := by
  have hdiff := sum_Icc_filter_gt_one_truncDiffRep_real_eq_diffExcess A B (Nat.cast_nonneg X)
  rw [Nat.floor_natCast] at hdiff
  rw [hdiff]
  exact natCount_mul_sub_ge_div_diffExcess_add_tail hA hB hcov hAX

end ExcessDecomposition

/-! ### 2. Difference triangle set `diffTriangleSet` and unified cardinality lower bound -/

section DiffTriangle

/-- Ordered pairs `(a, b) ∈ A × B` satisfying `a ≤ b ≤ X - A.natMaxLe X`. -/
@[expose] def diffTriangleSet (A B : Set ℕ) (X : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ p.2 ≤ X - A.natMaxLe X}

/-- Definitional unfolding of `diffTriangleSet`. -/
theorem diffTriangleSet_def (A B : Set ℕ) (X : ℕ) :
    diffTriangleSet A B X =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ p.2 ≤ X - A.natMaxLe X} := rfl

@[simp, grind =]
theorem mem_diffTriangleSet {A B : Set ℕ} {X : ℕ} {p : ℕ × ℕ} :
    p ∈ diffTriangleSet A B X ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ p.2 ≤ X - A.natMaxLe X := Iff.rfl

/-- `diffTriangleSet A B X` is finite for all `A, B : Set ℕ` and `X : ℕ`. -/
theorem finite_diffTriangleSet (A B : Set ℕ) (X : ℕ) : (diffTriangleSet A B X).Finite :=
  ((Set.finite_Iic (X - A.natMaxLe X)).prod (Set.finite_Iic (X - A.natMaxLe X))).subset
    fun ⟨_, _⟩ ⟨_, _, hab, hbw⟩ ↦ ⟨Set.mem_Iic.mpr (hab.trans hbw), Set.mem_Iic.mpr hbw⟩

/-- Lower bound on `Finset.diffExcess` via the triangle set `diffTriangleSet`:
`((diffTriangleSet A B X).ncard : ℝ) - ((X - A.natMaxLe X) + 1) ≤ diffExcess`. -/
theorem card_diffTriangleSet_sub_le_diffExcess (A B : Set ℕ) (X : ℕ) :
    ((diffTriangleSet A B X).ncard : ℝ) - (((X - A.natMaxLe X : ℕ) : ℝ) + 1) ≤
      (Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) : ℝ) := by
  classical
  set w := X - A.natMaxLe X
  have hwX : w ≤ X := Nat.sub_le X _
  let FD : Finset (ℕ × ℕ) :=
    (((Finset.Iic w).filter (· ∈ A)) ×ˢ ((Finset.Iic w).filter (· ∈ B))).filter
      (fun p ↦ p.1 ≤ p.2)
  have hncard : (diffTriangleSet A B X).ncard = #FD := by
    rw [← Set.ncard_coe_finset FD]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_diffTriangleSet, Finset.mem_coe, FD, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Iic]
    exact ⟨fun ⟨ha, hb, hab, hbw⟩ ↦ ⟨⟨⟨hab.trans hbw, ha⟩, ⟨hbw, hb⟩⟩, hab⟩,
      fun ⟨⟨⟨_, ha⟩, ⟨hbw, hb⟩⟩, hab⟩ ↦ ⟨ha, hb, hab, hbw⟩⟩
  let IW : Finset ℤ := (Finset.Iic w).image (Nat.cast : ℕ → ℤ)
  have hIW_card : #IW = w + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Iic]
  have hfib : #FD = ∑ d ∈ IW, #{p ∈ FD | (p.2 : ℤ) - (p.1 : ℤ) = d} := by
    refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
    simp only [Finset.mem_coe, FD, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨p.2 - p.1, Finset.mem_Iic.mpr (by omega), by omega⟩)
  have hle_rep : ∀ d ∈ IW, #{p ∈ FD | (p.2 : ℤ) - (p.1 : ℤ) = d} ≤ truncDiffRep A B X d := by
    intro d _
    rw [truncDiffRep_def, Finset.diffRepCard_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))) (fun p hp ↦ ?_)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦
        Prod.ext (Nat.cast_inj.mp (Prod.mk.inj h).1) (Nat.cast_inj.mp (Prod.mk.inj h).2))
    simp only [Finset.mem_coe, Finset.mem_filter, FD, Finset.mem_product,
      Finset.mem_Iic] at hp ⊢
    exact ⟨⟨natCast_mem_truncFinsetInt.mpr ⟨hp.1.1.1.2, by exact_mod_cast hp.1.1.1.1.trans hwX⟩,
      natCast_mem_truncFinsetInt.mpr ⟨hp.1.1.2.2, by exact_mod_cast hp.1.1.2.1.trans hwX⟩⟩, hp.2⟩
  have hsum_step : ∑ d ∈ IW, truncDiffRep A B X d ≤
      (∑ d ∈ IW, (truncDiffRep A B X d - 1)) + #IW := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ ↦ by omega
  have hsub_exc : ∑ d ∈ IW, (truncDiffRep A B X d - 1) ≤
      Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) := by
    have hfilt : ∑ d ∈ IW, (truncDiffRep A B X d - 1) =
        ∑ d ∈ IW with 0 < truncDiffRep A B X d, (truncDiffRep A B X d - 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
      have hnp : ¬ 0 < truncDiffRep A B X d := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
      omega
    have hexc := sum_Icc_filter_pos_truncDiffRep_eq_diffExcess A B (Nat.cast_nonneg X)
    rw [Nat.floor_natCast] at hexc
    rw [hfilt, ← hexc]
    refine Finset.sum_le_sum_of_subset fun d hd ↦ ?_
    obtain ⟨hdIW, hdpos⟩ := Finset.mem_filter.mp hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hdIW
    have hkw : k ≤ w := Finset.mem_Iic.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdpos⟩
  have hnat : (diffTriangleSet A B X).ncard ≤
      Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) + (w + 1) := by
    calc (diffTriangleSet A B X).ncard = #FD := hncard
      _ = ∑ d ∈ IW, #{p ∈ FD | (p.2 : ℤ) - (p.1 : ℤ) = d} := hfib
      _ ≤ ∑ d ∈ IW, truncDiffRep A B X d := Finset.sum_le_sum hle_rep
      _ ≤ (∑ d ∈ IW, (truncDiffRep A B X d - 1)) + #IW := hsum_step
      _ ≤ Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) + (w + 1) := by
          rw [hIW_card]; exact Nat.add_le_add_right hsub_exc (w + 1)
  have hreal : ((diffTriangleSet A B X).ncard : ℝ) ≤
      ((Finset.diffExcess (truncFinsetInt A X) (truncFinsetInt B X) + (w + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

private lemma ncard_diffTriangleSet_eq_sum (A B : Set ℕ) (X : ℕ) [DecidablePred (· ∈ B)] :
    (diffTriangleSet A B X).ncard =
      ∑ b ∈ (Finset.Iic (X - A.natMaxLe X)).filter (· ∈ B), A.natCount b := by
  classical
  set w := X - A.natMaxLe X
  let FB : Finset ℕ := (Finset.Iic w).filter (· ∈ B)
  let FA : ℕ → Finset ℕ := fun b ↦ (Finset.Iic b).filter (· ∈ A)
  have hbij : (diffTriangleSet A B X).ncard = #(FB.sigma FA) := by
    rw [← Set.ncard_coe_finset (FB.sigma FA)]
    refine Set.ncard_congr (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨a, b⟩ hp ↦ ?_)
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ h ↦
        Prod.ext (eq_of_heq (Sigma.mk.inj h).2) (Sigma.mk.inj h).1)
      (fun ⟨b, a⟩ hq ↦ ?_)
    · simp only [mem_diffTriangleSet] at hp
      simp only [Finset.mem_coe, Finset.mem_sigma, FB, FA, Finset.mem_filter, Finset.mem_Iic]
      exact ⟨⟨hp.2.2.2, hp.2.1⟩, ⟨hp.2.2.1, hp.1⟩⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, FB, FA, Finset.mem_filter,
        Finset.mem_Iic] at hq
      exact ⟨(a, b), ⟨hq.2.2, hq.1.2, hq.2.1, hq.1.1⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  exact Finset.sum_congr rfl fun b _ ↦ (A.natCount_eq_card_filter b).symm

private lemma card_filter_Ioc_eq_natCount_sub (B : Set ℕ) [DecidablePred (· ∈ B)] {m n : ℕ}
    (hmn : m ≤ n) :
    #((Finset.Ioc m n).filter (· ∈ B)) = B.natCount n - B.natCount m := by
  rw [B.natCount_sub_natCount_eq_ncard_Ioc hmn, ← Set.ncard_coe_finset]
  congr 1
  ext b
  simp [and_comm]

/-- Unified lower bound on `(diffTriangleSet A B X).ncard` across all regimes of
`X - A.natMaxLe X`: whenever `0 ≤ v < A.natMaxLe X` and `A.realCount v = A.natCount X - 1`,
`A(X) * B(X - a^*(X)) - B(a^*(X)) - A(v) * B(v) ≤ (diffTriangleSet A B X).ncard`. -/
theorem ncard_diffTriangleSet_ge {A B : Set ℕ} {X : ℕ} {v : ℝ} (hv0 : 0 ≤ v)
    (hv_lt : v < (A.natMaxLe X : ℝ)) (hAv : A.realCount v = A.natCount X - 1) :
    (A.natCount X : ℝ) * (B.natCount (X - A.natMaxLe X) : ℝ) -
        (B.natCount (A.natMaxLe X) : ℝ) - (A.realCount v * B.realCount v : ℝ) ≤
      ((diffTriangleSet A B X).ncard : ℝ) := by
  classical
  set a := A.natMaxLe X
  set w := X - a
  set k := A.natCount X
  set m := ⌊v⌋₊
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have haz : a = 0 := by omega
    rw [haz, Nat.cast_zero] at hv_lt
    linarith
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : A.natCount X = 0 := by omega
    rw [Set.natCount_def, Set.ncard_eq_zero ((Set.finite_Iic X).subset Set.inter_subset_right)]
      at hkz
    have haz : a = 0 := by simp [a, Set.natMaxLe_def, hkz]
    omega
  have hm_lt_a : m < a := by
    by_contra hge
    have hle : (a : ℝ) ≤ v := (Nat.cast_le.mpr (Nat.not_lt.mp hge)).trans (Nat.floor_le hv0)
    linarith
  have hAm : A.natCount m = k - 1 := by
    rwa [A.realCount_eq_natCount_floor hv0] at hAv
  have hBv : B.realCount v = B.natCount m := B.realCount_eq_natCount_floor hv0
  have hprod_v : (A.realCount v * B.realCount v : ℝ) = ((k : ℝ) - 1) * (B.natCount m : ℝ) := by
    rw [hAv, hBv, Nat.cast_sub hk_pos, Nat.cast_one]
  rw [hprod_v, ncard_diffTriangleSet_eq_sum A B X]
  by_cases hwm : w ≤ m
  · have hBwm : (B.natCount w : ℝ) ≤ (B.natCount m : ℝ) :=
      Nat.cast_le.mpr (B.natCount_mono hwm)
    have hBwa : (B.natCount w : ℝ) ≤ (B.natCount a : ℝ) :=
      Nat.cast_le.mpr (B.natCount_mono (hwm.trans hm_lt_a.le))
    have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      linarith
    have hnonneg : (0 : ℝ) ≤ ((∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith
  · push Not at hwm
    by_cases hwa : w ≤ a
    · have hsub : (Finset.Ioc m w).filter (· ∈ B) ⊆ (Finset.Iic w).filter (· ∈ B) :=
        Finset.filter_subset_filter _ (fun _ hb ↦ Finset.mem_Iic.mpr (Finset.mem_Ioc.mp hb).2)
      have hnat : (k - 1) * (B.natCount w - B.natCount m) ≤
          ∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b := by
        calc (k - 1) * (B.natCount w - B.natCount m)
            = ∑ _b ∈ (Finset.Ioc m w).filter (· ∈ B), (k - 1) := by
                rw [Finset.sum_const, card_filter_Ioc_eq_natCount_sub B hwm.le, smul_eq_mul,
                  mul_comm]
          _ ≤ ∑ b ∈ (Finset.Ioc m w).filter (· ∈ B), A.natCount b :=
                Finset.sum_le_sum fun b hb ↦ hAm ▸
                  A.natCount_mono (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1.le
          _ ≤ ∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b :=
                Finset.sum_le_sum_of_subset hsub
      have hBmw : B.natCount m ≤ B.natCount w := B.natCount_mono hwm.le
      have hBwa : (B.natCount w : ℝ) ≤ (B.natCount a : ℝ) :=
        Nat.cast_le.mpr (B.natCount_mono hwa)
      have hcast : (((k - 1) * (B.natCount w - B.natCount m) : ℕ) : ℝ) ≤
          ((∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub hk_pos, Nat.cast_sub hBmw, Nat.cast_one] at hcast
      linarith
    · push Not at hwa
      let S₁ : Finset ℕ := (Finset.Ioc m a).filter (· ∈ B)
      let S₂ : Finset ℕ := (Finset.Ioc a w).filter (· ∈ B)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb2).1).1
        omega
      have hsub : S₁ ∪ S₂ ⊆ (Finset.Iic w).filter (· ∈ B) := fun b hb ↦ by
        rcases Finset.mem_union.mp hb with hb1 | hb2
        · obtain ⟨hba, hbB⟩ := Finset.mem_filter.mp hb1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr
            ((Finset.mem_Ioc.mp hba).2.trans hwa.le), hbB⟩
        · obtain ⟨hbw, hbB⟩ := Finset.mem_filter.mp hb2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Finset.mem_Ioc.mp hbw).2, hbB⟩
      have hsum1 : (k - 1) * (B.natCount a - B.natCount m) ≤ ∑ b ∈ S₁, A.natCount b := by
        calc (k - 1) * (B.natCount a - B.natCount m)
            = ∑ _b ∈ S₁, (k - 1) := by
                rw [Finset.sum_const, card_filter_Ioc_eq_natCount_sub B hm_lt_a.le, smul_eq_mul,
                  mul_comm]
          _ ≤ ∑ b ∈ S₁, A.natCount b := Finset.sum_le_sum fun b hb ↦
                hAm ▸ A.natCount_mono (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1.le
      have hsum2 : k * (B.natCount w - B.natCount a) ≤ ∑ b ∈ S₂, A.natCount b := by
        calc k * (B.natCount w - B.natCount a)
            = ∑ _b ∈ S₂, k := by
                rw [Finset.sum_const, card_filter_Ioc_eq_natCount_sub B hwa.le, smul_eq_mul,
                  mul_comm]
          _ ≤ ∑ b ∈ S₂, A.natCount b := Finset.sum_le_sum fun b hb ↦ by
                obtain ⟨habw, _⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
                have hbX : b ≤ X :=
                  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).2.trans (Nat.sub_le X a)
                exact (Set.natCount_eq_of_natMaxLe_le habw.le hbX).symm.le
      have hnat : (k - 1) * (B.natCount a - B.natCount m) + k * (B.natCount w - B.natCount a) ≤
          ∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b :=
        (Nat.add_le_add hsum1 hsum2).trans
          ((Finset.sum_union hdisj).symm.le.trans (Finset.sum_le_sum_of_subset hsub))
      have hBma : B.natCount m ≤ B.natCount a := B.natCount_mono hm_lt_a.le
      have hBaw : B.natCount a ≤ B.natCount w := B.natCount_mono hwa.le
      have hcast :
          (((k - 1) * (B.natCount a - B.natCount m) +
            k * (B.natCount w - B.natCount a) : ℕ) : ℝ) ≤
          ((∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk_pos, Nat.cast_sub hBma,
        Nat.cast_sub hBaw, Nat.cast_one] at hcast
      linarith

end DiffTriangle

end Papers.arxiv_2209_08509
