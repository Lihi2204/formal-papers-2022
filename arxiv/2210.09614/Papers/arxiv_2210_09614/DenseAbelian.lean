module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Ilya D. Shkredov, "The
   popularity gap", arXiv:2210.09614, https://arxiv.org/abs/2210.09614. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2210_09614.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Popularity Gap for Dense Subsets of Finite Abelian Groups (`arXiv:2210.09614v1`, Section 5)

Formalization of Section 5 (`\label{s:arbG}`) and Theorem 5 (`\label{t:arbG}`) from Vsevolod F.
Lev and Ilya D. Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09614».restrictedTupleCount_large_subset_le`: upper bound on
  $T^{(k)}_D(D)$ for a symmetric dense subset $D \subseteq G$ (`\label{l:Sigma_large}`, Lemma 4).
* `Papers.«arxiv-2210.09614».exists_nonzero_repCount_ge_dense`: existence of a nonzero element
  $d \in G$ with large representation count $r_A(d)$ when $|A - A| = (1 - \varepsilon)|G|$
  (`\label{t:arbG}`, Theorem 5).

## Source correspondence

* Section 1 (`\label{s:intro}`), Theorem 5 (`\label{t:arbG}`):
  `exists_nonzero_repCount_ge_dense`.
* Section 5 (`\label{s:arbG}`), Lemma 4 (`\label{l:Sigma_large}`, `\label{e:Sigma_large}`):
  `restrictedTupleCount_large_subset_le`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09614

open scoped Pointwise

section IndicatorExpansion

/-- Helper identifying `{m : Fin (k + 1) | 0 < m}` with the image of `Fin.succ`. -/
private theorem filter_zero_lt_eq_image_succ (k : ℕ) :
    Finset.univ.filter (fun m : Fin (k + 1) ↦ (0 : Fin (k + 1)) < m) =
      Finset.univ.image Fin.succ := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine Fin.cases ?_ ?_ m
  · simp
  · intro j
    exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ Fin.succ_pos j⟩

/-- Helper identifying `{m : Fin (k + 1) | i.succ < m}` with the image of `{m | i < m}`. -/
private theorem filter_succ_lt_eq_image_succ {k : ℕ} (i : Fin k) :
    Finset.univ.filter (fun m : Fin (k + 1) ↦ i.succ < m) =
      (Finset.univ.filter (fun m : Fin k ↦ i < m)).image Fin.succ := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine Fin.cases ?_ ?_ m
  · simp
  · intro j
    exact ⟨fun h ↦ ⟨j, Fin.succ_lt_succ_iff.mp h, rfl⟩,
      fun ⟨j', hj', heq⟩ ↦ Fin.succ_lt_succ_iff.mpr (Fin.succ_injective _ heq ▸ hj')⟩

/-- First-order expansion of $\prod_{i=0}^{k-1} (1 - f(i))$ (`\label{e:Dy}`). -/
private theorem prod_one_sub_eq_one_sub_sum (k : ℕ) (f : Fin k → ℝ) :
    ∏ i : Fin k, (1 - f i) =
      1 - ∑ i : Fin k, f i * ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ i < m), (1 - f m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, ih (fun i : Fin k ↦ f i.succ), Fin.sum_univ_succ,
      filter_zero_lt_eq_image_succ, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h),
      ih (fun i : Fin k ↦ f i.succ)]
    have hsum_eq :
        ∑ i : Fin k, f i.succ *
            ∏ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ i.succ < m), (1 - f m) =
          ∑ i : Fin k, f i.succ *
            ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ i < m), (1 - f m.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [filter_succ_lt_eq_image_succ, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
    rw [hsum_eq]
    ring

/-- Second-order expansion of $\prod_{i=0}^{k-1} (1 - f(i))$. -/
private theorem prod_one_sub_eq_second_order (k : ℕ) (f : Fin k → ℝ) :
    ∏ i : Fin k, (1 - f i) =
      1 - ∑ i : Fin k, f i +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          f i * f j * ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ j < m), (1 - f m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_eq :
        ∏ i : Fin (k + 1), (1 - f i) =
          (∏ i : Fin k, (1 - f i.succ)) - f 0 * (∏ i : Fin k, (1 - f i.succ)) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [h_eq]
    conv_lhs => arg 1; rw [ih (fun i : Fin k ↦ f i.succ)]
    conv_lhs => arg 2; arg 2; rw [prod_one_sub_eq_one_sub_sum k (fun i : Fin k ↦ f i.succ)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, filter_zero_lt_eq_image_succ,
      Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
    have hterm0 :
        ∑ j : Fin k, f 0 * f j.succ *
            ∏ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ j.succ < m), (1 - f m) =
          f 0 * ∑ j : Fin k, f j.succ *
            ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ j < m), (1 - f m.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [filter_succ_lt_eq_image_succ, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
      ring
    have hterm_succ :
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.succ < j),
            f i.succ * f j *
              ∏ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ j < m), (1 - f m) =
          ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
            f i.succ * f j.succ *
              ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ j < m), (1 - f m.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [filter_succ_lt_eq_image_succ, Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [filter_succ_lt_eq_image_succ, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
    rw [hterm0, hterm_succ]
    ring

/-- Product of `1 - f i` over a finite set is at most `1` when `0 ≤ f i ≤ 1`. -/
private theorem prod_sub_le_one_of_unit {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 0 ≤ 1 - f a := by linarith [hf1 a]
    have h2 : 1 - f a ≤ 1 := by linarith [hf0 a]
    have h3 : 0 ≤ ∏ i ∈ s, (1 - f i) := Finset.prod_nonneg fun i _ ↦ by linarith [hf1 i]
    nlinarith

/-- Second-order upper bound for `0 ≤ f i ≤ 1`. -/
private theorem prod_one_sub_le_second_order {k : ℕ} {f : Fin k → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    ∏ i : Fin k, (1 - f i) ≤
      1 - ∑ i : Fin k, f i +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), f i * f j := by
  rw [prod_one_sub_eq_second_order]
  have hsum :
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          f i * f j * ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ j < m), (1 - f m) ≤
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), f i * f j := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hprod := prod_sub_le_one_of_unit
      (Finset.univ.filter (fun m : Fin k ↦ j < m)) hf0 hf1
    calc
      f i * f j * ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ j < m), (1 - f m)
          ≤ f i * f j * 1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg (hf0 i) (hf0 j))
      _ = f i * f j := mul_one _
  linarith

/-- Sum of `r - i` over `i : Fin (r + 1)` equals `(r + 1).choose 2`. -/
private theorem sum_fin_sub_eq_choose (r : ℕ) :
    ∑ i : Fin (r + 1), (r - i.val) = Nat.choose (r + 1) 2 := by
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ihr, Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right]

/-- Number of ordered pairs `(i, j)` in `Fin (r + 1)` with `i < j` equals `(r + 1).choose 2`. -/
private theorem sum_card_filter_lt_eq_choose (r : ℕ) :
    ∑ i : Fin (r + 1), (Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j)).card =
      Nat.choose (r + 1) 2 := by
  have h1 : ∀ i : Fin (r + 1),
      (Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j)).card = r - i.val := by
    intro i
    have hbij :
        (Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j)).card =
          (Finset.univ : Finset (Fin (r - i.val))).card := by
      refine Finset.card_bij
        (fun j hj ↦ ⟨j.val - (i.val + 1), by
          have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ h
        have hi1 : i.val < j₁.val := (Finset.mem_filter.mp hj₁).2
        have hi2 : i.val < j₂.val := (Finset.mem_filter.mp hj₂).2
        have hval := congr_arg Fin.val h
        dsimp at hval
        ext
        omega
      · intro s _
        refine ⟨⟨i.val + 1 + s.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.lt_def]; omega⟩, ?_⟩
        ext
        simp
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  simp_rw [h1]
  exact sum_fin_sub_eq_choose r

end IndicatorExpansion

section TupleDecomposition

/-- Valid `k`-tuples in `D` with all pairwise differences in `D`. -/
private def validTuples {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (D : Finset G) : Finset (Fin k → G) :=
  (Fintype.piFinset (fun _ : Fin k ↦ D)).filter fun x ↦ ∀ i j : Fin k, x i - x j ∈ D

private theorem card_validTuples {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (D : Finset G) :
    (validTuples k D).card = restrictedTupleCount k D D :=
  rfl

/-- Real-valued indicator of the complement `Finset.univ \ D`. -/
private def compInd {G : Type*} [Fintype G] [DecidableEq G] (D : Finset G) (x : G) : ℝ :=
  if x ∈ Finset.univ \ D then 1 else 0

private theorem compInd_nonneg {G : Type*} [Fintype G] [DecidableEq G]
    (D : Finset G) (x : G) : 0 ≤ compInd D x := by
  unfold compInd; split_ifs <;> norm_num

private theorem compInd_le_one {G : Type*} [Fintype G] [DecidableEq G]
    (D : Finset G) (x : G) : compInd D x ≤ 1 := by
  unfold compInd; split_ifs <;> norm_num

private theorem one_sub_compInd_eq {G : Type*} [Fintype G] [DecidableEq G]
    (D : Finset G) (x : G) :
    1 - compInd D x = if x ∈ D then 1 else 0 := by
  unfold compInd
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  split_ifs <;> norm_num

private theorem sum_univ_compInd {G : Type*} [Fintype G] [DecidableEq G] (D : Finset G) :
    ∑ x : G, compInd D x = ((Finset.univ \ D).card : ℝ) := by
  simp only [compInd, Finset.sum_boole, Nat.cast_inj]
  congr 1
  ext x
  simp

private theorem sum_univ_compInd_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (a : G) :
    ∑ x : G, compInd D (x - a) = ((Finset.univ \ D).card : ℝ) :=
  (Equiv.sum_comp (Equiv.subRight a) (compInd D)).trans (sum_univ_compInd D)

private theorem sum_univ_compInd_mul_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (z : G) :
    ∑ g : G, ∑ x : G, compInd D (x - g) * compInd D (x - z) =
      ((Finset.univ \ D).card : ℝ) ^ 2 := by
  rw [Finset.sum_comm]
  have hinner : ∀ x : G,
      ∑ g : G, compInd D (x - g) * compInd D (x - z) =
        ((Finset.univ \ D).card : ℝ) * compInd D (x - z) := by
    intro x
    have hshift : ∑ g : G, compInd D (x - g) = ((Finset.univ \ D).card : ℝ) :=
      (Equiv.sum_comp (Equiv.subLeft x) (compInd D)).trans (sum_univ_compInd D)
    rw [← Finset.sum_mul, hshift]
  simp_rw [hinner, ← Finset.mul_sum, sum_univ_compInd_shift, sq]

/-- Base case `k = 2` identity $T^{(2)}_D(D) = \sum_{x \in D} r_D(x)$. -/
private theorem restrictedTupleCount_two_eq_sum_repCount
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D) :
    restrictedTupleCount 2 D D = ∑ x ∈ D, repCount D x := by
  rw [← card_validTuples]
  have hsum :
      ∑ x ∈ D, repCount D x = (D.sigma fun x ↦ D.filter fun a0 ↦ a0 - x ∈ D).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun x _ ↦ repCount_eq_card_filter D x
  rw [hsum]
  refine Finset.card_bij (fun a _ ↦ ⟨a 0 - a 1, a 0⟩) ?_ ?_ ?_
  · intro a ha
    rw [validTuples, Finset.mem_filter, Fintype.mem_piFinset] at ha
    rw [Finset.mem_sigma, Finset.mem_filter]
    refine ⟨ha.2 0 1, ha.1 0, ?_⟩
    simpa [sub_sub_cancel] using ha.1 1
  · intro a₁ _ a₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨hdiff, h0eq⟩
    ext i
    fin_cases i
    · exact h0eq
    · calc
        a₁ 1 = a₁ 0 - (a₁ 0 - a₁ 1) := (sub_sub_cancel _ _).symm
        _ = a₂ 0 - (a₂ 0 - a₂ 1) := by rw [hdiff, h0eq]
        _ = a₂ 1 := sub_sub_cancel _ _
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_filter] at hp
    rcases hp with ⟨hx, ha0, ha0x⟩
    refine ⟨![p.2, p.2 - p.1], ?_, by simp⟩
    rw [validTuples, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i
      · exact ha0
      · exact ha0x
    · fin_cases i <;> fin_cases j <;> dsimp only
      · simpa using h0
      · simpa [sub_sub_cancel] using hx
      · let v : Fin 2 → G := ![p.2, p.2 - p.1]
        change v 1 - v 0 ∈ D
        have heq : v 1 - v 0 = -p.1 := by
          simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero]
          abel
        rw [heq, ← hneg, Finset.mem_neg]
        exact ⟨p.1, hx, rfl⟩
      · simpa using h0

/-- Base case `k = 2` bound for Lemma 4. -/
private theorem restrictedTupleCount_two_large_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D)
    {τ : ℝ} (hcard : ((Finset.univ \ D).card : ℝ) = τ * (D.card : ℝ))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) :
    (restrictedTupleCount 2 D D : ℝ) ≤
      (1 - (1 / 4 : ℝ) * 2 * (2 - 1) * τ) * (D.card : ℝ) ^ 2 := by
  let C := Finset.univ \ D
  have hpoint : ∀ x : G, repCount D x + C.card = D.card + repCount C x := by
    intro x
    rw [repCount_eq_card_inter_add D x, repCount_eq_card_inter_add C x]
    have hpartD : (D ∩ (x +ᵥ D)).card + (D ∩ (x +ᵥ C)).card = D.card := by
      have hdisj : Disjoint (D ∩ (x +ᵥ D)) (D ∩ (x +ᵥ C)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [Finset.mem_inter, Finset.mem_vadd_finset] at hy1 hy2
        rcases hy1.2 with ⟨d, hd, hde⟩
        rcases hy2.2 with ⟨c, hc, hce⟩
        have hdc : d = c := add_left_cancel (hde.trans hce.symm)
        subst hdc
        exact (Finset.mem_sdiff.mp hc).2 hd
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add,
        C, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      · intro hy
        by_cases hmem : -x + y ∈ D
        · exact Or.inl ⟨hy, ⟨-x + y, hmem, by abel⟩⟩
        · exact Or.inr ⟨hy, ⟨-x + y, hmem, by abel⟩⟩
    have hpartC : (D ∩ (x +ᵥ C)).card + (C ∩ (x +ᵥ C)).card = (x +ᵥ C).card := by
      have hdisj : Disjoint (D ∩ (x +ᵥ C)) (C ∩ (x +ᵥ C)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).1).2
          (Finset.mem_inter.mp hy1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, C, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    rw [Finset.card_vadd_finset] at hpartC
    omega
  have hsum_nat :
      restrictedTupleCount 2 D D + D.card * C.card ≤ D.card ^ 2 + C.card ^ 2 := by
    rw [restrictedTupleCount_two_eq_sum_repCount h0 hneg]
    have h1 :
        ∑ x ∈ D, (repCount D x + C.card) = ∑ x ∈ D, (D.card + repCount C x) :=
      Finset.sum_congr rfl fun x _ ↦ hpoint x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, ← sq] at h1
    have h2 : ∑ x ∈ D, repCount C x ≤ ∑ x : G, repCount C x :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    rw [sum_repCount_univ_eq_sq C] at h2
    omega
  have hsum_real :
      (restrictedTupleCount 2 D D : ℝ) + (D.card : ℝ) * (C.card : ℝ) ≤
        (D.card : ℝ) ^ 2 + (C.card : ℝ) ^ 2 := by
    exact_mod_cast hsum_nat
  have hC : (C.card : ℝ) = τ * (D.card : ℝ) := hcard
  rw [hC] at hsum_real
  have hD_nonneg : 0 ≤ (D.card : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Inductive step identity expressing $T^{(k+1)}_D(D)$ via indicator products. -/
private theorem restrictedTupleCount_succ_eq_sum
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D) (k : ℕ) :
    (restrictedTupleCount (k + 1) D D : ℝ) =
      ∑ x' ∈ validTuples k D, ∑ x ∈ D, ∏ i : Fin k, (1 - compInd D (x - x' i)) := by
  rw [← card_validTuples]
  have hcard_eq :
      (validTuples (k + 1) D).card =
        ((validTuples k D).sigma fun x' ↦ D.filter fun x ↦ ∀ i : Fin k, x - x' i ∈ D).card := by
    refine Finset.card_bij (fun y _ ↦ ⟨Fin.init y, y (Fin.last k)⟩) ?_ ?_ ?_
    · intro y hy
      rw [validTuples, Finset.mem_filter, Fintype.mem_piFinset] at hy
      rw [Finset.mem_sigma, validTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_filter]
      refine ⟨⟨fun i ↦ hy.1 i.castSucc, fun i j ↦ hy.2 i.castSucc j.castSucc⟩,
        hy.1 (Fin.last k), fun i ↦ hy.2 (Fin.last k) i.castSucc⟩
    · intro y₁ _ y₂ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rw [← Fin.snoc_init_self y₁, ← Fin.snoc_init_self y₂, h.1, h.2]
    · intro p hp
      rw [Finset.mem_sigma, validTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_filter] at hp
      rcases hp with ⟨⟨hpD, hpdiff⟩, hlastD, hlastdiff⟩
      refine ⟨Fin.snoc p.1 p.2, ?_, by simp⟩
      rw [validTuples, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Fin.lastCases (by simpa using hlastD) (fun r ↦ by simpa using hpD r) i,
        fun i j ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · exact Fin.lastCases (by simpa using h0) (fun s ↦ by simpa using hlastdiff s) j
      · intro r
        refine Fin.lastCases ?_ (fun s ↦ by simpa using hpdiff r s) j
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have heq : p.1 r - p.2 = -(p.2 - p.1 r) := by abel
        rw [heq, ← hneg, Finset.mem_neg]
        exact ⟨p.2 - p.1 r, hlastdiff r, rfl⟩
  rw [hcard_eq, Finset.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [one_sub_compInd_eq]
  by_cases hcond : ∀ i : Fin k, x - x' i ∈ D
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Nat.cast_one, Finset.prod_eq_one]
    exact fun i _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (hcond i) h)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), Nat.cast_zero]
    push Not at hcond
    obtain ⟨i, hi⟩ := hcond
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hi)

/-- Projecting a valid `(m + 1)`-tuple to its `i`-th coordinate and remaining `m`-tuple. -/
private theorem sum_validTuples_succ_le_prod
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (D : Finset G) (i : Fin (m + 1)) {g : (Fin m → G) → G → ℝ}
    (hg : ∀ y' a, 0 ≤ g y' a) :
    ∑ x' ∈ validTuples (m + 1) D, g (i.removeNth x') (x' i) ≤
      ∑ y' ∈ validTuples m D, ∑ a : G, g y' a := by
  rw [← Finset.sum_product']
  let emb : (Fin (m + 1) → G) ↪ (Fin m → G) × G :=
    ⟨fun x' ↦ (i.removeNth x', x' i), fun x₁ x₂ h ↦ by
      rw [Prod.mk.injEq] at h
      ext q
      rcases lt_trichotomy q i with hlt | rfl | hgt
      · let s : Fin m := ⟨q.val, by omega⟩
        have hs : i.succAbove s = q := by
          rw [Fin.succAbove_of_castSucc_lt]
          · ext; rfl
          · simp [s, hlt]
        simpa [Fin.removeNth, hs] using congr_fun h.1 s
      · exact h.2
      · let s : Fin m := ⟨q.val - 1, by omega⟩
        have hs : i.succAbove s = q := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; dsimp [s]; omega
          · simp [Fin.le_def, s]; omega
        simpa [Fin.removeNth, hs] using congr_fun h.1 s⟩
  have hsub : (validTuples (m + 1) D).map emb ⊆ (validTuples m D) ×ˢ Finset.univ := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨x', hx', rfl⟩
    rw [validTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx'
    rw [Finset.mem_product, validTuples, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨fun r ↦ hx'.1 (i.succAbove r), fun r s ↦ hx'.2 (i.succAbove r) (i.succAbove s)⟩,
      Finset.mem_univ _⟩
  calc
    ∑ x' ∈ validTuples (m + 1) D, g (i.removeNth x') (x' i)
        = ∑ p ∈ (validTuples (m + 1) D).map emb, g p.1 p.2 := by
          rw [Finset.sum_map]; rfl
    _ ≤ ∑ p ∈ (validTuples m D) ×ˢ Finset.univ, g p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg p.1 p.2

/-- Inductive step bound from `m` and `m - 1` to `m + 1` (`2 ≤ m`). -/
private theorem restrictedTupleCount_step_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D)
    {τ : ℝ} (hcard : ((Finset.univ \ D).card : ℝ) = τ * (D.card : ℝ))
    {m : ℕ} (hm : 2 ≤ m) :
    (restrictedTupleCount (m + 1) D D : ℝ) ≤
      (1 - τ * (m : ℝ)) * (restrictedTupleCount m D D : ℝ) * (D.card : ℝ) +
        (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
          (restrictedTupleCount (m - 1) D D : ℝ) * (D.card : ℝ) ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hm_sub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
  rw [hm_sub, restrictedTupleCount_succ_eq_sum h0 hneg (r + 1)]
  have hsum_le :
      ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
          ∏ i : Fin (r + 1), (1 - compInd D (x - x' i)) ≤
        (∑ x' ∈ validTuples (r + 1) D, ∑ _x ∈ D, (1 : ℝ)) -
          (∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, ∑ i : Fin (r + 1), compInd D (x - x' i)) +
            (∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
              ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
                compInd D (x - x' i) * compInd D (x - x' j)) := by
    have h1 :
        ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
            ∏ i : Fin (r + 1), (1 - compInd D (x - x' i)) ≤
          ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
            (1 - ∑ i : Fin (r + 1), compInd D (x - x' i) +
              ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
                compInd D (x - x' i) * compInd D (x - x' j)) :=
      Finset.sum_le_sum fun x' _ ↦ Finset.sum_le_sum fun x _ ↦ prod_one_sub_le_second_order
        (fun i ↦ compInd_nonneg D (x - x' i)) (fun i ↦ compInd_le_one D (x - x' i))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    exact h1
  have hsigma1 :
      (∑ x' ∈ validTuples (r + 1) D, ∑ _x ∈ D, (1 : ℝ)) =
        (restrictedTupleCount (r + 1) D D : ℝ) * (D.card : ℝ) := by
    simp [card_validTuples]
  have hsigma2 :
      ((r + 1 : ℕ) : ℝ) * τ * (D.card : ℝ) * (restrictedTupleCount (r + 1) D D : ℝ) -
          ((r + 1 : ℕ) : ℝ) * τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) ≤
        ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, ∑ i : Fin (r + 1), compInd D (x - x' i) := by
    have hswap :
        ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, ∑ i : Fin (r + 1), compInd D (x - x' i) =
          ∑ i : Fin (r + 1), ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, compInd D (x - x' i) := by
      calc
        ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, ∑ i : Fin (r + 1), compInd D (x - x' i)
            = ∑ x' ∈ validTuples (r + 1) D, ∑ i : Fin (r + 1), ∑ x ∈ D, compInd D (x - x' i) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin (r + 1), ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, compInd D (x - x' i) :=
              Finset.sum_comm
    rw [hswap]
    have hi_bound : ∀ i : Fin (r + 1),
        τ * (D.card : ℝ) * (restrictedTupleCount (r + 1) D D : ℝ) -
            τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) ≤
          ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, compInd D (x - x' i) := by
      intro i
      have hD_eq : ∀ x' : Fin (r + 1) → G,
          ∑ x ∈ D, compInd D (x - x' i) =
            ∑ x : G, (1 - compInd D x) * compInd D (x - x' i) := by
        intro x'
        rw [← Finset.sum_subset (Finset.subset_univ D)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [one_sub_compInd_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul]
        · intro x _ hx
          rw [one_sub_compInd_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul]
      have hsplit : ∀ x' : Fin (r + 1) → G,
          ∑ x ∈ D, compInd D (x - x' i) =
            ((Finset.univ \ D).card : ℝ) - ∑ x : G, compInd D x * compInd D (x - x' i) := by
        intro x'
        rw [hD_eq]
        have hexp : ∀ x : G,
            (1 - compInd D x) * compInd D (x - x' i) =
              compInd D (x - x' i) - compInd D x * compInd D (x - x' i) := fun x ↦ by ring
        have hsum_exp :
            ∑ x : G, (1 - compInd D x) * compInd D (x - x' i) =
              ∑ x : G, (compInd D (x - x' i) - compInd D x * compInd D (x - x' i)) :=
          Finset.sum_congr rfl fun x _ ↦ hexp x
        rw [hsum_exp, Finset.sum_sub_distrib, sum_univ_compInd_shift]
      have hsum_split :
          ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, compInd D (x - x' i) =
            ∑ x' ∈ validTuples (r + 1) D,
              (((Finset.univ \ D).card : ℝ) - ∑ x : G, compInd D x * compInd D (x - x' i)) :=
        Finset.sum_congr rfl fun x' _ ↦ hsplit x'
      rw [hsum_split, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_validTuples,
        hcard]
      have hproj := sum_validTuples_succ_le_prod r D i
        (g := fun _ a ↦ ∑ x : G, compInd D x * compInd D (x - a))
        (fun _ a ↦ Finset.sum_nonneg fun x _ ↦
          mul_nonneg (compInd_nonneg D x) (compInd_nonneg D (x - a)))
      have heval :
          ∑ y' ∈ validTuples r D, ∑ a : G, ∑ x : G, compInd D x * compInd D (x - a) =
            τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) := by
        have hinner :
            ∑ a : G, ∑ x : G, compInd D x * compInd D (x - a) =
              ((Finset.univ \ D).card : ℝ) ^ 2 := by
          rw [Finset.sum_comm]
          have hsum_x :
              ∑ x : G, ∑ a : G, compInd D x * compInd D (x - a) =
                ∑ x : G, compInd D x * ((Finset.univ \ D).card : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hshift : ∑ a : G, compInd D (x - a) = ((Finset.univ \ D).card : ℝ) :=
              (Equiv.sum_comp (Equiv.subLeft x) (compInd D)).trans (sum_univ_compInd D)
            rw [← Finset.mul_sum, hshift]
          rw [hsum_x, ← Finset.sum_mul, sum_univ_compInd, sq]
        have hsum_y :
            ∑ y' ∈ validTuples r D, ∑ a : G, ∑ x : G, compInd D x * compInd D (x - a) =
              ∑ _y' ∈ validTuples r D, ((Finset.univ \ D).card : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ hinner
        rw [hsum_y, Finset.sum_const, nsmul_eq_mul, card_validTuples, hcard]
        ring
      rw [heval] at hproj
      linarith
    calc
      ((r + 1 : ℕ) : ℝ) * τ * (D.card : ℝ) * (restrictedTupleCount (r + 1) D D : ℝ) -
          ((r + 1 : ℕ) : ℝ) * τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ)
          = ∑ _i : Fin (r + 1),
              (τ * (D.card : ℝ) * (restrictedTupleCount (r + 1) D D : ℝ) -
                τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin (r + 1),
            ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, compInd D (x - x' i) :=
          Finset.sum_le_sum fun i _ ↦ hi_bound i
  have hsigma3 :
      ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
          ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
            compInd D (x - x' i) * compInd D (x - x' j) ≤
        (1 / 2 : ℝ) * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) * τ ^ 2 *
          (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) := by
    have hswap :
        ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
            ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
              compInd D (x - x' i) * compInd D (x - x' j) =
          ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
            ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
              compInd D (x - x' i) * compInd D (x - x' j) := by
      have h1 :
          ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
              ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
                compInd D (x - x' i) * compInd D (x - x' j) =
            ∑ x' ∈ validTuples (r + 1) D,
              ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
                ∑ x ∈ D, compInd D (x - x' i) * compInd D (x - x' j) := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hij_bound : ∀ (i : Fin (r + 1)) (j : Fin (r + 1)), i < j →
        ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, compInd D (x - x' i) * compInd D (x - x' j) ≤
          τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) := by
      intro i j hij
      let s : Fin r := ⟨j.val - 1, by have := hij; omega⟩
      have hs : i.succAbove s = j := by
        rw [Fin.succAbove_of_le_castSucc]
        · ext; dsimp [s]; have := hij; omega
        · simp only [Fin.le_def, Fin.val_castSucc, s]; have := hij; omega
      have hproj := sum_validTuples_succ_le_prod r D i
        (g := fun y' a ↦ ∑ x : G, compInd D (x - a) * compInd D (x - y' s))
        (fun y' a ↦ Finset.sum_nonneg fun x _ ↦
          mul_nonneg (compInd_nonneg D (x - a)) (compInd_nonneg D (x - y' s)))
      have heval :
          ∑ y' ∈ validTuples r D, ∑ a : G, ∑ x : G,
              compInd D (x - a) * compInd D (x - y' s) =
            τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) := by
        have hsum_y :
            ∑ y' ∈ validTuples r D, ∑ a : G, ∑ x : G,
                compInd D (x - a) * compInd D (x - y' s) =
              ∑ _y' ∈ validTuples r D, ((Finset.univ \ D).card : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun y' _ ↦ sum_univ_compInd_mul_shift D (y' s)
        rw [hsum_y, Finset.sum_const, nsmul_eq_mul, card_validTuples, hcard]
        ring
      rw [heval] at hproj
      calc
        ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D, compInd D (x - x' i) * compInd D (x - x' j)
            ≤ ∑ x' ∈ validTuples (r + 1) D,
                ∑ x : G, compInd D (x - x' i) * compInd D (x - x' j) :=
              Finset.sum_le_sum fun x' _ ↦
                Finset.sum_le_univ_sum_of_nonneg fun x ↦
                  mul_nonneg (compInd_nonneg D (x - x' i)) (compInd_nonneg D (x - x' j))
        _ = ∑ x' ∈ validTuples (r + 1) D,
              ∑ x : G, compInd D (x - x' i) * compInd D (x - (i.removeNth x') s) := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              simp [Fin.removeNth, hs]
        _ ≤ τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) := hproj
    have hpairs :
        ((∑ i : Fin (r + 1), (Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j)).card : ℕ) : ℝ) =
          (1 / 2 : ℝ) * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) := by
      rw [sum_card_filter_lt_eq_choose, Nat.choose_two_right, Nat.add_sub_cancel]
      have hmul : 2 ∣ (r + 1) * r := (Nat.even_mul_pred_self (r + 1)).two_dvd
      rw [Nat.cast_div hmul (by norm_num)]
      push_cast
      ring
    calc
      ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
          ∑ x' ∈ validTuples (r + 1) D, ∑ x ∈ D,
            compInd D (x - x' i) * compInd D (x - x' j)
          ≤ ∑ i : Fin (r + 1), ∑ _j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j),
              (τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
              hij_bound i j (Finset.mem_filter.mp hj).2
      _ = ((∑ i : Fin (r + 1), (Finset.univ.filter (fun j : Fin (r + 1) ↦ i < j)).card : ℕ) : ℝ) *
            (τ ^ 2 * (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Nat.cast_sum, Finset.sum_mul]
      _ = (1 / 2 : ℝ) * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) * τ ^ 2 *
            (D.card : ℝ) ^ 2 * (restrictedTupleCount r D D : ℝ) := by
            rw [hpairs]
            ring
  linarith

end TupleDecomposition

section MainTheorems

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Lemma 4 (`\label{l:Sigma_large}`, `\label{e:Sigma_large}`): upper bound on
`restrictedTupleCount k D D` when `D` is a symmetric dense subset of a finite abelian group. -/
theorem restrictedTupleCount_large_subset_le
    {k : ℕ} (hk : 1 ≤ k) {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D)
    {τ : ℝ} (hcard : ((Finset.univ \ D).card : ℝ) = τ * (D.card : ℝ))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ min (1 / 2) (2 / ((k : ℝ) ^ 2 - k + 2))) :
    (restrictedTupleCount k D D : ℝ) ≤ (1 - (1 / 4 : ℝ) * k * (k - 1) * τ) * (D.card : ℝ) ^ k := by
  induction k using Nat.strong_induction_on generalizing τ with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [restrictedTupleCount_one h0 D]
      push_cast
      ring_nf
      exact le_rfl
    · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
      · exact restrictedTupleCount_two_large_le h0 hneg hcard hτ_pos
          (le_trans hτ_le (min_le_left _ _))
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm : 2 ≤ m := by omega
        have hm1_le : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hτ_half : τ ≤ 1 / 2 := le_trans hτ_le (min_le_left _ _)
        have hτ_denom : τ ≤ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) + 2) :=
          le_trans hτ_le (min_le_right _ _)
        have hdenom_eq :
            (((m + 1 : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) ^ 2 + (m : ℝ) + 2 := by
          push_cast; ring
        rw [hdenom_eq] at hτ_denom
        have hdenom_pos : 0 < (m : ℝ) ^ 2 + (m : ℝ) + 2 := by nlinarith
        have hτ_quad : τ * ((m : ℝ) ^ 2 + (m : ℝ) + 2) ≤ 2 :=
          (le_div_iff₀ hdenom_pos).mp hτ_denom
        have hτ_m : τ ≤ min (1 / 2) (2 / ((m : ℝ) ^ 2 - (m : ℝ) + 2)) := by
          refine le_min hτ_half ?_
          have hd : 0 < (m : ℝ) ^ 2 - (m : ℝ) + 2 := by nlinarith
          rw [le_div_iff₀ hd]
          nlinarith
        have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - ((1 : ℕ) : ℝ) := Nat.cast_sub hm1_le
          simpa using hsub
        have hτ_m1 : τ ≤ min (1 / 2) (2 / (((m - 1 : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) + 2)) := by
          refine le_min hτ_half ?_
          rw [hm1_cast]
          have hd : 0 < ((m : ℝ) - 1) ^ 2 - ((m : ℝ) - 1) + 2 := by nlinarith
          rw [le_div_iff₀ hd]
          nlinarith
        have hih_m := ih m (by omega) hm1_le hcard hτ_pos hτ_m
        have hih_m1 := ih (m - 1) (by omega) (by omega) hcard hτ_pos hτ_m1
        have hstep := restrictedTupleCount_step_bound h0 hneg hcard hm
        have h1mτ : 0 ≤ 1 - τ * (m : ℝ) := by nlinarith
        have hD_nonneg : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
        have hterm1 :
            (1 - τ * (m : ℝ)) * (restrictedTupleCount m D D : ℝ) * (D.card : ℝ) ≤
              (1 - τ * (m : ℝ)) * ((1 - (1 / 4 : ℝ) * m * (m - 1) * τ) * (D.card : ℝ) ^ m) *
                (D.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih_m h1mτ) hD_nonneg
        have hterm2 :
            (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                (restrictedTupleCount (m - 1) D D : ℝ) * (D.card : ℝ) ^ 2 ≤
              (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                ((1 - (1 / 4 : ℝ) * ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * τ) *
                  (D.card : ℝ) ^ (m - 1)) * (D.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hih_m1 (by positivity)) (sq_nonneg _)
        have hpow1 : (D.card : ℝ) ^ m * (D.card : ℝ) = (D.card : ℝ) ^ (m + 1) := by rw [pow_succ]
        have hpow2 : (D.card : ℝ) ^ (m - 1) * (D.card : ℝ) ^ 2 = (D.card : ℝ) ^ (m + 1) := by
          rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
        have hpoly :
            0 ≤ ((m : ℝ) ^ 2 - 1) * ((m : ℝ) - 2) * τ ^ 2 -
              2 * ((m : ℝ) ^ 2 + (m : ℝ) + 2) * τ + 4 := by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hsq_nonneg : 0 ≤ ((m : ℝ) ^ 2 - 1) * ((m : ℝ) - 2) * τ ^ 2 :=
            mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (sq_nonneg τ)
          linarith
        have hdiff :
            (1 - (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * τ) -
              ((1 - τ * (m : ℝ)) * (1 - (1 / 4 : ℝ) * m * (m - 1) * τ) +
                (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                  (1 - (1 / 4 : ℝ) * ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * τ)) =
              (1 / 8 : ℝ) * (m : ℝ) * τ *
                (((m : ℝ) ^ 2 - 1) * ((m : ℝ) - 2) * τ ^ 2 -
                  2 * ((m : ℝ) ^ 2 + (m : ℝ) + 2) * τ + 4) := by
          rw [hm1_cast]; push_cast; ring
        have hcoeff_le :
            (1 - τ * (m : ℝ)) * (1 - (1 / 4 : ℝ) * m * (m - 1) * τ) +
              (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                (1 - (1 / 4 : ℝ) * ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * τ) ≤
              1 - (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * τ := by
          have hpos : 0 ≤ (1 / 8 : ℝ) * (m : ℝ) * τ *
              (((m : ℝ) ^ 2 - 1) * ((m : ℝ) - 2) * τ ^ 2 -
                2 * ((m : ℝ) ^ 2 + (m : ℝ) + 2) * τ + 4) := by positivity
          linarith
        have hrw1 :
            (1 - τ * (m : ℝ)) * ((1 - (1 / 4 : ℝ) * m * (m - 1) * τ) * (D.card : ℝ) ^ m) *
                (D.card : ℝ) =
              (1 - τ * (m : ℝ)) * (1 - (1 / 4 : ℝ) * m * (m - 1) * τ) *
                (D.card : ℝ) ^ (m + 1) := by
          rw [← hpow1]; ring
        have hrw2 :
            (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                ((1 - (1 / 4 : ℝ) * ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * τ) *
                  (D.card : ℝ) ^ (m - 1)) * (D.card : ℝ) ^ 2 =
              (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                (1 - (1 / 4 : ℝ) * ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * τ) *
                (D.card : ℝ) ^ (m + 1) := by
          rw [← hpow2]; ring
        calc
          (restrictedTupleCount (m + 1) D D : ℝ)
              ≤ (1 - τ * (m : ℝ)) * (restrictedTupleCount m D D : ℝ) * (D.card : ℝ) +
                  (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                    (restrictedTupleCount (m - 1) D D : ℝ) * (D.card : ℝ) ^ 2 := hstep
          _ ≤ ((1 - τ * (m : ℝ)) * (1 - (1 / 4 : ℝ) * m * (m - 1) * τ) +
                (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * τ ^ 2 *
                  (1 - (1 / 4 : ℝ) * ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * τ)) *
                (D.card : ℝ) ^ (m + 1) := by
                linarith [hterm1, hterm2, hrw1, hrw2]
          _ ≤ (1 - (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * τ) *
                (D.card : ℝ) ^ (m + 1) :=
                mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hD_nonneg _)

/-- Parameter bounds for `k = ⌈1 / √τ⌉₊ + 1` in Theorem 5 (`\label{e:074}`). -/
private theorem step_074_bounds {ε τ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 2 ^ (-5 : ℤ))
    (hτ : τ = ε / (1 - ε)) :
    let k := ⌈1 / Real.sqrt τ⌉₊ + 1
    2 ≤ k ∧
    (k : ℝ) < 1 / Real.sqrt τ + 2 ∧
    τ ≤ min (1 / 2) (2 / ((k : ℝ) ^ 2 - k + 2)) ∧
    1 - (1 / 4 : ℝ) * k * (k - 1) * τ < 3 / 4 ∧
    (0.747 : ℝ) * Real.sqrt ε < 1 / (k : ℝ) := by
  intro k
  have h25 : ((2 : ℝ) ^ (-5 : ℤ)) = 1 / 32 := by norm_num
  have hε_num : ε ≤ 1 / 32 := h25 ▸ hε_le
  have hτ_pos : 0 < τ := by rw [hτ]; exact div_pos hε_pos (by linarith)
  have hτ_le_31 : τ ≤ 1 / 31 := by
    rw [hτ, div_le_iff₀ (by linarith)]
    linarith
  have hsqrtτ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
  have hinv_pos : 0 < 1 / Real.sqrt τ := one_div_pos.mpr hsqrtτ_pos
  have hceil_ge : 1 ≤ ⌈1 / Real.sqrt τ⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hinv_pos).ne'
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hk_ge : 1 / Real.sqrt τ + 1 ≤ (k : ℝ) := by
    dsimp [k]; push_cast; linarith [Nat.le_ceil (1 / Real.sqrt τ)]
  have hk_lt : (k : ℝ) < 1 / Real.sqrt τ + 2 := by
    dsimp [k]; push_cast; linarith [Nat.ceil_lt_add_one hinv_pos.le]
  have hsqrtτ_lt : Real.sqrt τ < 1 / 5 := by
    have h1 : Real.sqrt τ < Real.sqrt (1 / 25) := Real.sqrt_lt_sqrt hτ_pos.le (by linarith)
    have h2 : Real.sqrt (1 / 25 : ℝ) = 1 / 5 := by
      rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hτ_min : τ ≤ min (1 / 2) (2 / ((k : ℝ) ^ 2 - k + 2)) := by
    refine le_min (by linarith) ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hquad_pos : 0 < (k : ℝ) ^ 2 - k + 2 := by nlinarith
    rw [le_div_iff₀ hquad_pos]
    have hk_sq : (k : ℝ) ^ 2 < (1 / Real.sqrt τ + 2) ^ 2 := by nlinarith
    have hquad_lt :
        (k : ℝ) ^ 2 - k + 2 < (1 / Real.sqrt τ + 2) ^ 2 - (1 / Real.sqrt τ + 1) + 2 := by
      linarith
    have hmul_lt : τ * ((k : ℝ) ^ 2 - k + 2) <
        τ * ((1 / Real.sqrt τ + 2) ^ 2 - (1 / Real.sqrt τ + 1) + 2) :=
      mul_lt_mul_of_pos_left hquad_lt hτ_pos
    have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ_pos.le
    have h2 :
        τ * ((1 / Real.sqrt τ + 2) ^ 2 - (1 / Real.sqrt τ + 1) + 2) =
          1 + 3 * Real.sqrt τ + 5 * Real.sqrt τ ^ 2 := by
      calc
        τ * ((1 / Real.sqrt τ + 2) ^ 2 - (1 / Real.sqrt τ + 1) + 2)
            = (Real.sqrt τ ^ 2) * ((1 / Real.sqrt τ + 2) ^ 2 - (1 / Real.sqrt τ + 1) + 2) := by
              rw [hsqτ]
        _ = 1 + 3 * Real.sqrt τ + 5 * Real.sqrt τ ^ 2 := by
              field_simp [hsqrtτ_pos.ne']
              ring
    nlinarith
  have h34 : 1 - (1 / 4 : ℝ) * k * (k - 1) * τ < 3 / 4 := by
    have h1 : 1 / Real.sqrt τ < (k : ℝ) := by linarith
    have h2 : 1 / Real.sqrt τ ≤ (k : ℝ) - 1 := by linarith
    have hprod : (1 / Real.sqrt τ) * (1 / Real.sqrt τ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hsq : (1 / Real.sqrt τ) * (1 / Real.sqrt τ) * τ = 1 := by
      calc
        (1 / Real.sqrt τ) * (1 / Real.sqrt τ) * τ
            = (1 / Real.sqrt τ) * (1 / Real.sqrt τ) * (Real.sqrt τ ^ 2) := by
              rw [Real.sq_sqrt hτ_pos.le]
        _ = 1 := by field_simp [hsqrtτ_pos.ne']
    nlinarith
  have h074 : (0.747 : ℝ) * Real.sqrt ε < 1 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hsqrt1mε_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
    have hsqrtτ_eq : Real.sqrt τ = Real.sqrt ε / Real.sqrt (1 - ε) := by
      rw [hτ, Real.sqrt_div hε_pos.le]
    have h1 : (2 * Real.sqrt τ + 1) / Real.sqrt τ =
        (2 * Real.sqrt ε + Real.sqrt (1 - ε)) / Real.sqrt ε := by
      rw [hsqrtτ_eq]; field_simp [hsqrtε_pos.ne', hsqrt1mε_pos.ne']
    have hk_bound : (k : ℝ) < (2 * Real.sqrt ε + Real.sqrt (1 - ε)) / Real.sqrt ε := by
      have h2 : 1 / Real.sqrt τ + 2 = (2 * Real.sqrt τ + 1) / Real.sqrt τ := by
        field_simp [hsqrtτ_pos.ne']; ring
      linarith
    have hsqrt1mε_le : Real.sqrt (1 - ε) ≤ 1 - ε / 2 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg ε]
    have hsqrtε_le : Real.sqrt ε ≤ 0.1768 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
    have hnum : (0.747 : ℝ) * (2 * Real.sqrt ε + Real.sqrt (1 - ε)) < 1 := by nlinarith
    rw [lt_div_iff₀ hk_pos]
    have hmul : (0.747 : ℝ) * Real.sqrt ε * (k : ℝ) <
        (0.747 : ℝ) * Real.sqrt ε * ((2 * Real.sqrt ε + Real.sqrt (1 - ε)) / Real.sqrt ε) :=
      mul_lt_mul_of_pos_left hk_bound (by positivity)
    have hsimp :
        (0.747 : ℝ) * Real.sqrt ε * ((2 * Real.sqrt ε + Real.sqrt (1 - ε)) / Real.sqrt ε) =
          (0.747 : ℝ) * (2 * Real.sqrt ε + Real.sqrt (1 - ε)) := by
      field_simp [hsqrtε_pos.ne']
    linarith
  exact ⟨hk2, hk_lt, hτ_min, h34, h074⟩

/-- Numerical bound `|A|^(k√ε/2 - 1) < 0.101` in Theorem 5. -/
private theorem rpow_exponent_lt_0101 {A_card : ℕ} {ε τ : ℝ} {k : ℕ}
    (hA : 2 ^ 10 ≤ A_card) (hε_pos : 0 < ε) (hε_le : ε ≤ 2 ^ (-5 : ℤ))
    (hτ : τ = ε / (1 - ε)) (hk_lt : (k : ℝ) < 1 / Real.sqrt τ + 2) :
    (A_card : ℝ) ^ ((k : ℝ) * Real.sqrt ε / 2 - 1) < 0.101 := by
  have h25 : ((2 : ℝ) ^ (-5 : ℤ)) = 1 / 32 := by norm_num
  have hε_num : ε ≤ 1 / 32 := h25 ▸ hε_le
  have hτ_pos : 0 < τ := by rw [hτ]; exact div_pos hε_pos (by linarith)
  have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsqrt1mε_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hdiv : Real.sqrt ε / Real.sqrt τ = Real.sqrt (1 - ε) := by
    rw [hτ, Real.sqrt_div hε_pos.le]; field_simp [hsqrtε_pos.ne', hsqrt1mε_pos.ne']
  have hexp1 :
      (k : ℝ) * Real.sqrt ε / 2 - 1 < Real.sqrt (1 - ε) / 2 + Real.sqrt ε - 1 := by
    have hmul : (k : ℝ) * Real.sqrt ε < (1 / Real.sqrt τ + 2) * Real.sqrt ε :=
      mul_lt_mul_of_pos_right hk_lt hsqrtε_pos
    have hrw : (1 / Real.sqrt τ + 2) * Real.sqrt ε / 2 - 1 =
        (Real.sqrt ε / Real.sqrt τ) / 2 + Real.sqrt ε - 1 := by ring
    rw [← hdiv]; linarith
  have hsqrt1mε_le : Real.sqrt (1 - ε) ≤ 1 - ε / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg ε]
  have hsqrtε_le : Real.sqrt ε ≤ 0.1768 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hexp_lt : (k : ℝ) * Real.sqrt ε / 2 - 1 < -0.331 := by nlinarith
  have hA_ge : (1024 : ℝ) ≤ (A_card : ℝ) := by exact_mod_cast (by omega : 1024 ≤ A_card)
  have h1 : (A_card : ℝ) ^ ((k : ℝ) * Real.sqrt ε / 2 - 1) < (A_card : ℝ) ^ (-0.331 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) hexp_lt
  have h2 : (A_card : ℝ) ^ (-0.331 : ℝ) ≤ (1024 : ℝ) ^ (-0.331 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hA_ge (by norm_num)
  have h3 : (1024 : ℝ) ^ (-0.331 : ℝ) < 0.101 := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 100 ≠ 0)]
    rw [← Real.rpow_natCast ((1024 : ℝ) ^ (-0.331 : ℝ)) 100, ← Real.rpow_mul (by norm_num)]
    have hpow2 : (1024 : ℝ) ^ ((-0.331 : ℝ) * (100 : ℕ)) = (2 : ℝ) ^ (-331 : ℤ) := by
      have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
      rw [h1024, ← Real.rpow_mul (by norm_num)]
      have h331 : (10 : ℝ) * (-0.331 * (100 : ℕ)) = ((-331 : ℤ) : ℝ) := by norm_num
      rw [h331, Real.rpow_intCast]
    have hnat : (1000 : ℝ) ^ 100 < (2 : ℝ) ^ 331 * (101 : ℝ) ^ 100 := by
      have hsplit2 : (2 : ℕ) ^ 331 = 2 ^ 200 * 2 ^ 131 := by rw [← pow_add]
      have hnat' : (1000 : ℕ) ^ 100 < 2 ^ 331 * 101 ^ 100 := by
        rw [hsplit2]
        norm_num
      exact_mod_cast hnat'
    rw [hpow2, zpow_neg, show (0.101 : ℝ) = 101 / 1000 by norm_num, div_pow,
      inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity),
      mul_comm ((101 : ℝ) ^ 100), one_mul]
    exact hnat
  linarith

/-- Exponential comparison `(1 + √ε / 8)^k ≤ 1.232` in Theorem 5. -/
private theorem one_add_sqrt_pow_le {ε : ℝ} {k : ℕ}
    (hε_pos : 0 < ε) (hk : (0.747 : ℝ) * Real.sqrt ε < 1 / (k : ℝ)) :
    (1 + (1 / 8 : ℝ) * Real.sqrt ε) ^ k ≤ 1.232 := by
  have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    by_contra hle
    push Not at hle
    have hk0 : (k : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg k)
    rw [hk0, div_zero] at hk
    linarith [mul_pos (by norm_num : (0 : ℝ) < 0.747) hsqrtε_pos]
  have hk_mul : (k : ℝ) * Real.sqrt ε < 1 / 0.747 := by
    have h1 := (lt_div_iff₀ hk_pos).mp hk
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hstep1 : (1 + (1 / 8 : ℝ) * Real.sqrt ε) ^ k ≤
      (Real.exp ((1 / 8 : ℝ) * Real.sqrt ε)) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Real.sqrt ε)]
  rw [← Real.exp_nat_mul] at hstep1
  have hexp_le : Real.exp ((k : ℝ) * ((1 / 8 : ℝ) * Real.sqrt ε)) < Real.exp (1 / 5) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp_fifth : Real.exp (1 / 5) < 1.232 := by
    rw [← pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 5 ≠ 0)]
    rw [← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, mul_one_div_cancel (by norm_num : (5 : ℝ) ≠ 0)]
    linarith [Real.exp_one_lt_d9]
  linarith

/-- Theorem 5 (`\label{t:arbG}`): if $A \subseteq G$ has $|A| \ge 2^{10}$,
$|A - A| = (1 - \varepsilon)|G|$ with $0 < \varepsilon \le 2^{-5}$, and
$|A - A| \le |A|^{1 + \sqrt{\varepsilon}/2}$, then there exists $d \ne 0$ in $G$ with
$r_A(d) \ge \frac{|A|^2}{|A - A|}(1 + \frac{1}{8}\sqrt{\varepsilon})$. -/
theorem exists_nonzero_repCount_ge_dense
    {A : Finset G} {ε : ℝ}
    (hA : 2 ^ 10 ≤ A.card)
    (hD : ((A - A).card : ℝ) = (1 - ε) * (Fintype.card G : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 2 ^ (-5 : ℤ))
    (hsmall : ((A - A).card : ℝ) ≤ (A.card : ℝ) ^ (1 + Real.sqrt ε / 2)) :
    ∃ d : G, d ≠ 0 ∧
      ((A.card : ℝ) ^ 2 / ((A - A).card : ℝ)) * (1 + (1 / 8 : ℝ) * Real.sqrt ε) ≤
        (repCount A d : ℝ) := by
  have hA_pos_nat : 0 < A.card := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos_nat
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos_nat
  have h0 : (0 : G) ∈ A - A := by
    obtain ⟨a, ha⟩ := hA_ne
    simpa using Finset.sub_mem_sub ha ha
  have hneg : -(A - A) = A - A := by simp [neg_sub]
  have hD_pos : (0 : ℝ) < ((A - A).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have h25 : ((2 : ℝ) ^ (-5 : ℤ)) = 1 / 32 := by norm_num
  have hε_num : ε ≤ 1 / 32 := h25 ▸ hε_le
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    by_contra hle
    push Not at hle
    have : ((A - A).card : ℝ) ≤ 0 := by
      rw [hD]; exact mul_nonpos_of_nonneg_of_nonpos h1mε_pos.le hle
    linarith
  let τ : ℝ := ((Finset.univ \ (A - A)).card : ℝ) / ((A - A).card : ℝ)
  have hcard_τ : ((Finset.univ \ (A - A)).card : ℝ) = τ * ((A - A).card : ℝ) :=
    (div_mul_cancel₀ _ hD_pos.ne').symm
  have hcomp_card :
      ((Finset.univ \ (A - A)).card : ℝ) + ((A - A).card : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A - A))
  have hτ_eq : τ = ε / (1 - ε) := by
    have h1 : ((Finset.univ \ (A - A)).card : ℝ) = ε * (Fintype.card G : ℝ) := by linarith [hD]
    dsimp [τ]
    rw [h1, hD]
    field_simp [h1mε_pos.ne', hG_pos.ne']
  have hτ_pos : 0 < τ := by rw [hτ_eq]; exact div_pos hε_pos h1mε_pos
  obtain ⟨hk2, hk_lt, hτ_min, h34, h074⟩ := step_074_bounds hε_pos hε_le hτ_eq
  set k := ⌈1 / Real.sqrt τ⌉₊ + 1
  have hk1 : 1 ≤ k := by omega
  have hSigma := restrictedTupleCount_large_subset_le hk1 h0 hneg hcard_τ hτ_pos hτ_min
  have hbasic :
      (A.card : ℝ) ^ (2 * k + 2) ≤
        (restrictedTupleCount k (A - A) (A - A) : ℝ) *
          ((A.card : ℝ) ^ (k + 1) + (secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2) := by
    exact_mod_cast card_pow_le_restrictedTupleCount_mul_energyK hk1 A
  have hbasic_div :
      (A.card : ℝ) ^ (2 * k) ≤
        (restrictedTupleCount k (A - A) (A - A) : ℝ) *
          ((A.card : ℝ) ^ (k - 1) + (secondMaxRep A : ℝ) ^ k) := by
    have hfactor1 : (A.card : ℝ) ^ (2 * k + 2) = (A.card : ℝ) ^ (2 * k) * (A.card : ℝ) ^ 2 := by
      rw [← pow_add]
    have hfactor2 :
        (A.card : ℝ) ^ (k + 1) + (secondMaxRep A : ℝ) ^ k * (A.card : ℝ) ^ 2 =
          ((A.card : ℝ) ^ (k - 1) + (secondMaxRep A : ℝ) ^ k) * (A.card : ℝ) ^ 2 := by
      rw [add_mul, ← pow_add, show k - 1 + 2 = k + 1 by omega]
    rw [hfactor1, hfactor2, ← mul_assoc] at hbasic
    exact le_of_mul_le_mul_right hbasic (sq_pos_of_pos hA_pos)
  have hSigma_lt :
      (restrictedTupleCount k (A - A) (A - A) : ℝ) < (3 / 4 : ℝ) * ((A - A).card : ℝ) ^ k :=
    lt_of_le_of_lt hSigma (mul_lt_mul_of_pos_right h34 (pow_pos hD_pos k))
  have hrhs_pos : 0 < (A.card : ℝ) ^ (k - 1) + (secondMaxRep A : ℝ) ^ k := by
    have h1 : 0 < (A.card : ℝ) ^ (k - 1) := pow_pos hA_pos (k - 1)
    have h2 : 0 ≤ (secondMaxRep A : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) k
    linarith
  have hcomb :
      (A.card : ℝ) ^ (2 * k) <
        (3 / 4 : ℝ) * ((A.card : ℝ) ^ (k - 1) * ((A - A).card : ℝ) ^ k +
          (secondMaxRep A : ℝ) ^ k * ((A - A).card : ℝ) ^ k) := by
    have h1 := mul_lt_mul_of_pos_right hSigma_lt hrhs_pos
    linarith
  have hDk_le :
      ((A - A).card : ℝ) ^ k ≤ (A.card : ℝ) ^ ((k : ℝ) * (1 + Real.sqrt ε / 2)) := by
    calc
      ((A - A).card : ℝ) ^ k
          ≤ ((A.card : ℝ) ^ (1 + Real.sqrt ε / 2)) ^ k :=
            pow_le_pow_left₀ hD_pos.le hsmall k
      _ = (A.card : ℝ) ^ ((1 + Real.sqrt ε / 2) * (k : ℝ)) := by
            rw [← Real.rpow_natCast ((A.card : ℝ) ^ (1 + Real.sqrt ε / 2)) k,
              ← Real.rpow_mul hA_pos.le]
      _ = (A.card : ℝ) ^ ((k : ℝ) * (1 + Real.sqrt ε / 2)) := by ring_nf
  have hratio_lt :
      (A.card : ℝ) ^ (k - 1) * ((A - A).card : ℝ) ^ k < (0.101 : ℝ) * (A.card : ℝ) ^ (2 * k) := by
    have hkm1_nat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - ((1 : ℕ) : ℝ) := Nat.cast_sub hk1
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using hkm1_nat
    have h1 :
        (A.card : ℝ) ^ (k - 1) * ((A - A).card : ℝ) ^ k ≤
          (A.card : ℝ) ^ ((k : ℝ) - 1 + (k : ℝ) * (1 + Real.sqrt ε / 2)) := by
      calc
        (A.card : ℝ) ^ (k - 1) * ((A - A).card : ℝ) ^ k
            ≤ (A.card : ℝ) ^ (k - 1) * (A.card : ℝ) ^ ((k : ℝ) * (1 + Real.sqrt ε / 2)) :=
              mul_le_mul_of_nonneg_left hDk_le (pow_nonneg hA_pos.le _)
        _ = (A.card : ℝ) ^ (((k - 1 : ℕ) : ℝ)) *
              (A.card : ℝ) ^ ((k : ℝ) * (1 + Real.sqrt ε / 2)) := by rw [Real.rpow_natCast]
        _ = (A.card : ℝ) ^ (((k - 1 : ℕ) : ℝ) + (k : ℝ) * (1 + Real.sqrt ε / 2)) := by
              rw [← Real.rpow_add hA_pos]
        _ = (A.card : ℝ) ^ ((k : ℝ) - 1 + (k : ℝ) * (1 + Real.sqrt ε / 2)) := by rw [hkm1]
    have h2 :
        (A.card : ℝ) ^ ((k : ℝ) - 1 + (k : ℝ) * (1 + Real.sqrt ε / 2)) =
          (A.card : ℝ) ^ ((k : ℝ) * Real.sqrt ε / 2 - 1) * (A.card : ℝ) ^ (2 * k) := by
      have hexp :
          (k : ℝ) - 1 + (k : ℝ) * (1 + Real.sqrt ε / 2) =
            ((k : ℝ) * Real.sqrt ε / 2 - 1) + ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add hA_pos, Real.rpow_natCast]
    have h3 := rpow_exponent_lt_0101 hA hε_pos hε_le hτ_eq hk_lt
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos hA_pos (2 * k))
    linarith
  have hmu_pow :
      (1.232 : ℝ) * (A.card : ℝ) ^ (2 * k) <
        (secondMaxRep A : ℝ) ^ k * ((A - A).card : ℝ) ^ k := by
    have hA2k_pos : 0 < (A.card : ℝ) ^ (2 * k) := pow_pos hA_pos (2 * k)
    nlinarith
  have htarget_pow :
      (((A.card : ℝ) ^ 2 / ((A - A).card : ℝ)) * (1 + (1 / 8 : ℝ) * Real.sqrt ε)) ^ k ≤
        (secondMaxRep A : ℝ) ^ k := by
    have h1 := one_add_sqrt_pow_le hε_pos h074
    have hA2k_pos : 0 < (A.card : ℝ) ^ (2 * k) := pow_pos hA_pos (2 * k)
    have hDk_pos : 0 < ((A - A).card : ℝ) ^ k := pow_pos hD_pos k
    have h2 :
        (((A.card : ℝ) ^ 2 / ((A - A).card : ℝ)) * (1 + (1 / 8 : ℝ) * Real.sqrt ε)) ^ k =
          ((A.card : ℝ) ^ (2 * k) / ((A - A).card : ℝ) ^ k) *
            (1 + (1 / 8 : ℝ) * Real.sqrt ε) ^ k := by
      rw [mul_pow, div_pow, ← pow_mul]
    rw [h2, div_mul_eq_mul_div, div_le_iff₀ hDk_pos]
    have h3 :
        (A.card : ℝ) ^ (2 * k) * (1 + (1 / 8 : ℝ) * Real.sqrt ε) ^ k ≤
          (A.card : ℝ) ^ (2 * k) * 1.232 :=
      mul_le_mul_of_nonneg_left h1 hA2k_pos.le
    linarith
  have hlhs_pos :
      0 < ((A.card : ℝ) ^ 2 / ((A - A).card : ℝ)) * (1 + (1 / 8 : ℝ) * Real.sqrt ε) := by
    refine mul_pos (div_pos (sq_pos_of_pos hA_pos) hD_pos) ?_
    linarith [Real.sqrt_pos.mpr hε_pos]
  have hmu_ge :
      ((A.card : ℝ) ^ 2 / ((A - A).card : ℝ)) * (1 + (1 / 8 : ℝ) * Real.sqrt ε) ≤
        (secondMaxRep A : ℝ) := by
    rw [← pow_le_pow_iff_left₀ hlhs_pos.le (Nat.cast_nonneg _) (by omega : k ≠ 0)]
    exact htarget_pow
  have hmu_pos : 0 < secondMaxRep A :=
    Nat.cast_pos.mp (lt_of_lt_of_le hlhs_pos hmu_ge)
  have herase_ne : ((A - A).erase 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [secondMaxRep_def, hempty] at hmu_pos
  obtain ⟨d, hd_mem, hd_eq⟩ := Finset.exists_mem_eq_sup ((A - A).erase 0) herase_ne (repCount A)
  refine ⟨d, (Finset.mem_erase.mp hd_mem).1, ?_⟩
  have hrep : (repCount A d : ℝ) = (secondMaxRep A : ℝ) := by
    rw [secondMaxRep_def]
    exact_mod_cast hd_eq.symm
  rw [hrep]
  exact hmu_ge

end MainTheorems

end Papers.arxiv_2210_09614
