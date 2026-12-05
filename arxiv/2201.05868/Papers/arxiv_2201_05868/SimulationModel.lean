module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05868.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-!
# BOM Network Properties, Inner-Loop Fixed Point, and Simulation Invariants

Structural Bill-of-Materials (BOM) network theorems, existence and uniqueness of the Step 1
base-stock replenishment order fixed point in Algorithm 1 (`alg:simulation`), multi-period
non-negativity and conservation invariants, and the Appendix inventory-position equivalence from
Tan Wang and L. Jeff Hong, *Large-Scale Inventory Optimization: A Recurrent-Neural-Networks-
Inspired Simulation Approach* (`arXiv:2201.05868v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_05868.bomAvgInDegree_eq_mul_bomDensity`,
  `pow_apply_pos_iff_nonempty_bomWalk`, `IsAcyclicBom`, `pow_card_eq_zero_of_isAcyclicBom`,
  `pow_bomLayerCount_eq_zero`: BOM sparsity, walk characterization, and acyclic nilpotency.
* `Papers.arxiv_2201_05868.IsStep1OrderSolution`, `iterOrderVec_isStep1OrderSolution`,
  `eq_iterOrderVec_of_isStep1OrderSolution`: existence and uniqueness of the Step 1 order fixed
  point after `bomLayerCount A - 1` inner-loop updates.
* `Papers.arxiv_2201_05868.simRun_i0_mul_bOut_eq_zero`, `simRun_inv_nonneg_of_pos`,
  `simRun_arrivals_eq_sum`, `simRun_ip_eq_inventoryPositionAccounting`,
  `exists_pos_inv_and_pos_internalBacklog`: simulation invariants, pipeline arrivals, Appendix
  inventory-position identity, and 3-item assembly co-positivity witness.

## Source correspondence

* Section 4.1–4.2 (`subsec:bom-net`, `eqn:sparsity`, `subsec:model-imple`): `main.tex:352-422`.
* Section 2.1 (`eq.IPti-recursive` to `eq.Iti-end`): `main.tex:189-250`.
* Appendix (`eq.IPti-def`, `eq.OO`, `eq.Btiin`): `main.tex:1013-1046`.

## Formalization Notes

* Equation (`eq.Mti`, `main.tex:230`) writes $a_{i,j} \ne 0$ whereas Algorithm 1 (`main.tex:413`)
  uses $a_{j,i} \ne 0$; all invariants here use `prodQtyVec` from Algorithm 1.
-/

public section

namespace Papers.arxiv_2201_05868

open Matrix BigOperators

/-! ### Section 4.1: BOM Sparsity, Walk Characterization, and Layer Count -/

/-- For $n \ge 2$ items, the average BOM in-degree equals $(n - 1)$ times the network density. -/
theorem bomAvgInDegree_eq_mul_bomDensity {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    bomAvgInDegree A = ((n : ℝ) - 1) * bomDensity A := by
  rw [bomAvgInDegree_of_pos (by omega), bomDensity_of_two_le hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  field_simp

/-- A BOM matrix $A$ is acyclic if no item admits a nonempty directed walk back to itself. -/
def IsAcyclicBom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (r : ℕ) (i : Fin n), IsEmpty (BomWalk A (r + 1) i i)

@[simp]
theorem isAcyclicBom_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAcyclicBom A ↔ ∀ (r : ℕ) (i : Fin n), IsEmpty (BomWalk A (r + 1) i i) := Iff.rfl

/-- The BOM layer count `bomLayerCount A` is always at least $1$. -/
theorem one_le_bomLayerCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 1 ≤ bomLayerCount A := by
  rw [bomLayerCount_def]; omega

section BomWalks

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

private lemma pow_apply_nonneg (hA : ∀ i j, 0 ≤ A i j) (r : ℕ) (i j : Fin n) :
    0 ≤ (A ^ r) i j := by
  induction r generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (ih k)

/-- For non-negative $A$, $(A^r)_{i,j} > 0$ holds iff `BomWalk A r i j` is nonempty. -/
theorem pow_apply_pos_iff_nonempty_bomWalk (hA : ∀ i j, 0 ≤ A i j) (r : ℕ) (i j : Fin n) :
    0 < (A ^ r) i j ↔ Nonempty (BomWalk A r i j) := by
  induction r generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; refine ⟨fun h ↦ ?_, fun ⟨w⟩ ↦ by cases w; simp⟩
    by_cases hij : i = j; · exact hij ▸ ⟨BomWalk.nil i⟩
    simp [hij] at h
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]; refine ⟨fun hsum ↦ ?_, ?_⟩
    · have hex : ∃ k ∈ Finset.univ, 0 < A i k * (A ^ r) k j := by
        by_contra! hall; linarith [Finset.sum_nonpos hall]
      rcases hex with ⟨k, _, hmul⟩
      have hik : 0 < A i k := (hA i k).lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hmul; linarith
      have hrkj : 0 < (A ^ r) k j :=
        (pow_apply_nonneg hA r k j).lt_of_ne' fun h0 ↦ by rw [h0, mul_zero] at hmul; linarith
      exact ⟨BomWalk.cons hik ((ih k).mp hrkj).some⟩
    · rintro ⟨_ | ⟨hik, w'⟩⟩; rename_i k
      have hterm : 0 < A i k * (A ^ r) k j := mul_pos hik ((ih k).mpr ⟨w'⟩)
      linarith [Finset.single_le_sum
        (fun m _ ↦ mul_nonneg (hA i m) (pow_apply_nonneg hA r m j)) (Finset.mem_univ k)]

private def bomWalkVertex : ∀ {r : ℕ} {i j : Fin n}, BomWalk A r i j → Fin (r + 1) → Fin n
  | 0, i, _, .nil _, _ => i
  | _ + 1, i, _, .cons _ w, p => Fin.cases i (fun q ↦ bomWalkVertex w q) p

private lemma exists_bomWalk_from_start :
    ∀ {r : ℕ} {i j : Fin n} (w : BomWalk A r i j) (q : Fin (r + 1)),
      ∃ d : ℕ, Nonempty (BomWalk A d i (bomWalkVertex w q))
  | 0, i, _, .nil _, _ => ⟨0, ⟨BomWalk.nil i⟩⟩
  | _ + 1, i, _, .cons hik w, q =>
    Fin.cases ⟨0, ⟨BomWalk.nil i⟩⟩ (fun q' ↦
      let ⟨d, ⟨wd⟩⟩ := exists_bomWalk_from_start w q'; ⟨d + 1, ⟨BomWalk.cons hik wd⟩⟩) q

private lemma exists_pos_bomWalk_of_lt :
    ∀ {r : ℕ} {i j : Fin n} (w : BomWalk A r i j) {p q : Fin (r + 1)},
      p < q → ∃ d : ℕ, Nonempty (BomWalk A (d + 1) (bomWalkVertex w p) (bomWalkVertex w q))
  | 0, _, _, .nil _, _, _ => fun hpq ↦ by omega
  | _ + 1, _, _, .cons hik w, p, q => by
    refine Fin.cases ?_ (fun p' ↦ ?_) p
    · refine Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun q' _ ↦ ?_) q
      obtain ⟨d, ⟨wd⟩⟩ := exists_bomWalk_from_start w q'; exact ⟨d, ⟨BomWalk.cons hik wd⟩⟩
    · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero p'.succ)) (fun q' hpq' ↦ ?_) q
      exact exists_pos_bomWalk_of_lt w (Fin.succ_lt_succ_iff.mp hpq')

/-- Any directed BOM walk of length $r \ge n$ on $n$ items contradicts `IsAcyclicBom`. -/
theorem bomWalk_not_acyclic_of_ge_card {r : ℕ} {i j : Fin n} (w : BomWalk A r i j) (hr : n ≤ r) :
    ¬ IsAcyclicBom A := by
  intro hAcyc
  obtain ⟨p, q, hpq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (bomWalkVertex w)
    (by simp only [Fintype.card_fin]; omega)
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · obtain ⟨d, ⟨wc⟩⟩ := exists_pos_bomWalk_of_lt w hlt
    exact (hAcyc d (bomWalkVertex w p)).false (heq ▸ wc)
  · obtain ⟨d, ⟨wc⟩⟩ := exists_pos_bomWalk_of_lt w hgt
    exact (hAcyc d (bomWalkVertex w q)).false (heq.symm ▸ wc)

/-- Every diagonal entry of a non-negative acyclic BOM matrix vanishes. -/
theorem diag_eq_zero_of_isAcyclicBom (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A)
    (i : Fin n) : A i i = 0 :=
  (hA i i).eq_or_lt.elim Eq.symm fun hpos ↦
    False.elim ((hAcyc 0 i).false (BomWalk.cons hpos (BomWalk.nil i)))

/-- On a non-negative acyclic BOM, `e ∈ bomEdgeSet A` holds iff `A e.1 e.2 ≠ 0`. -/
theorem mem_bomEdgeSet_iff_ne_zero_of_isAcyclicBom (hA : ∀ i j, 0 ≤ A i j)
    (hAcyc : IsAcyclicBom A) (e : Fin n × Fin n) : e ∈ bomEdgeSet A ↔ A e.1 e.2 ≠ 0 := by
  rw [mem_bomEdgeSet_iff]
  refine ⟨fun h ↦ h.2.ne', fun hne ↦ ⟨fun heq ↦ hne ?_, lt_of_le_of_ne (hA e.1 e.2) hne.symm⟩⟩
  rw [heq, diag_eq_zero_of_isAcyclicBom hA hAcyc e.2]

/-- Any power $A^r$ with $r \ge n$ of a non-negative acyclic $n \times n$ BOM matrix is zero. -/
theorem pow_eq_zero_of_ge_card_of_isAcyclicBom (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A)
    {r : ℕ} (hr : n ≤ r) : A ^ r = 0 := by
  ext i j; simp only [Matrix.zero_apply]
  refine (pow_apply_nonneg hA r i j).eq_or_lt.elim Eq.symm fun hpos ↦ ?_
  obtain ⟨w⟩ := (pow_apply_pos_iff_nonempty_bomWalk hA r i j).mp hpos
  exact absurd hAcyc (bomWalk_not_acyclic_of_ge_card w hr)

/-- A non-negative acyclic $n \times n$ BOM matrix satisfies $A^n = 0$. -/
theorem pow_card_eq_zero_of_isAcyclicBom (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A) :
    A ^ n = 0 :=
  pow_eq_zero_of_ge_card_of_isAcyclicBom hA hAcyc le_rfl

/-- On a non-negative acyclic BOM, $\{r \mid \exists i, j,\, (A^r)_{i,j} > 0\}$ is bounded. -/
theorem bddAbove_posPowSet_of_isAcyclicBom (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A) :
    BddAbove {r : ℕ | ∃ i j : Fin n, 0 < (A ^ r) i j} := by
  refine ⟨n, fun r ⟨i, j, hpos⟩ ↦ ?_⟩
  by_contra! hgt
  rw [pow_eq_zero_of_ge_card_of_isAcyclicBom hA hAcyc (by omega), Matrix.zero_apply] at hpos
  linarith

/-- For a nonempty non-negative acyclic BOM network ($n \ge 1$), `bomLayerCount A ≤ n`. -/
theorem bomLayerCount_le_card (hn : 1 ≤ n) (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A) :
    bomLayerCount A ≤ n := by
  rw [bomLayerCount_def]
  have h0 : 0 ∈ {r : ℕ | ∃ i j : Fin n, 0 < (A ^ r) i j} := ⟨⟨0, hn⟩, ⟨0, hn⟩, by simp⟩
  have hsup : sSup {r : ℕ | ∃ i j : Fin n, 0 < (A ^ r) i j} ≤ n - 1 := by
    refine csSup_le ⟨0, h0⟩ fun r ⟨i, j, hpos⟩ ↦ ?_
    by_contra! hgt
    rw [pow_eq_zero_of_ge_card_of_isAcyclicBom hA hAcyc (by omega), Matrix.zero_apply] at hpos
    linarith
  omega

/-- For a non-negative acyclic BOM matrix $A$, `A ^ bomLayerCount A = 0`. -/
theorem pow_bomLayerCount_eq_zero (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A) :
    A ^ bomLayerCount A = 0 := by
  ext i j; simp only [Matrix.zero_apply]
  refine (pow_apply_nonneg hA (bomLayerCount A) i j).eq_or_lt.elim Eq.symm fun hpos ↦ ?_
  have hle := le_csSup (bddAbove_posPowSet_of_isAcyclicBom hA hAcyc) ⟨i, j, hpos⟩
  rw [bomLayerCount_def] at hle; omega

end BomWalks

/-! ### Section 2.1 Step 1 & Section 4.2: Inner-Loop Fixed-Point Convergence -/

private lemma vecMul_transpose_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (i : Fin n) : (v ᵥ* Aᵀ) i = ∑ j : Fin n, A i j * v j := by
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) (A i j)

/-- Coupled replenishment order equations $O_i = -\min(0, IP_i - D_i^{\mathrm{out}} -
\sum_j A_{i,j} O_j - S_i)$. -/
def IsStep1OrderSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s ord : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ord i = -min 0 (ip i - dOut i - ∑ j : Fin n, A i j * ord j - s i)

@[simp]
theorem isStep1OrderSolution_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s ord : Fin n → ℝ) :
    IsStep1OrderSolution A ip dOut s ord ↔
      ∀ i : Fin n, ord i = -min 0 (ip i - dOut i - ∑ j : Fin n, A i j * ord j - s i) := Iff.rfl

/-- `IsStep1OrderSolution` holds iff `ord` is a fixed point of `baseStockOrderMap`. -/
theorem isStep1OrderSolution_iff_baseStockOrderMap_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s ord : Fin n → ℝ) :
    IsStep1OrderSolution A ip dOut s ord ↔ baseStockOrderMap A ip dOut s ord = ord := by
  rw [isStep1OrderSolution_iff, funext_iff]
  exact forall_congr' fun i ↦ by rw [baseStockOrderMap_apply, vecMul_transpose_apply, eq_comm]

private lemma abs_neg_min_zero_sub_le (x y : ℝ) : |(-min 0 x) - (-min 0 y)| ≤ |x - y| := by
  rw [abs_le]; have h1 := neg_abs_le (x - y); have h2 := le_abs_self (x - y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · simp only [min_eq_left hx, min_eq_right hy]; constructor <;> linarith
  · simp only [min_eq_right hx, min_eq_left hy]; constructor <;> linarith
  · simp only [min_eq_right hx, min_eq_right hy]; constructor <;> linarith

/-- Componentwise matrix dominance of `baseStockOrderMap` for non-negative $A$. -/
theorem abs_baseStockOrderMap_sub_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (ip dOut s u v : Fin n → ℝ) (i : Fin n) :
    |baseStockOrderMap A ip dOut s u i - baseStockOrderMap A ip dOut s v i| ≤
      ∑ j : Fin n, A i j * |u j - v j| := by
  rw [baseStockOrderMap_apply, baseStockOrderMap_apply, vecMul_transpose_apply,
    vecMul_transpose_apply]
  refine (abs_neg_min_zero_sub_le _ _).trans ?_
  rw [show (ip i - dOut i - ∑ j, A i j * u j - s i) - (ip i - dOut i - ∑ j, A i j * v j - s i) =
      -(∑ j, A i j * u j - ∑ j, A i j * v j) by ring, abs_neg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun j _ ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg (hA i j)]

/-- `initialOrderVec` equals `baseStockOrderMap` evaluated at the zero order vector. -/
theorem initialOrderVec_eq_baseStockOrderMap_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) : initialOrderVec ip dOut s = baseStockOrderMap A ip dOut s 0 := by
  ext i; simp [Matrix.zero_vecMul]

/-- `iterOrderVec` after $k$ steps equals `(baseStockOrderMap A ip dOut s)^[k + 1] 0`. -/
theorem iterOrderVec_eq_iterate_succ_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) (k : ℕ) :
    iterOrderVec A ip dOut s k = (baseStockOrderMap A ip dOut s)^[k + 1] 0 := by
  induction k with
  | zero => simp [initialOrderVec_eq_baseStockOrderMap_zero A]
  | succ k ih =>
    rw [iterOrderVec_succ, ih,
      ← Function.iterate_succ_apply' (baseStockOrderMap A ip dOut s) (k + 1) 0]

/-- $k$-step matrix-power contraction bound for iterates of `baseStockOrderMap`. -/
theorem abs_iterate_baseStockOrderMap_sub_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (ip dOut s : Fin n → ℝ) (k : ℕ) (u v : Fin n → ℝ) (i : Fin n) :
    |((baseStockOrderMap A ip dOut s)^[k] u) i - ((baseStockOrderMap A ip dOut s)^[k] v) i| ≤
      ∑ j : Fin n, (A ^ k) i j * |u j - v j| := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (abs_baseStockOrderMap_sub_le hA ip dOut s _ _ i).trans ?_
    refine (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (ih m) (hA i m)).trans_eq ?_
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, pow_succ', Matrix.mul_apply]

/-- On a non-negative acyclic BOM, `bomLayerCount A - 1` inner updates solve Step 1. -/
theorem iterOrderVec_isStep1OrderSolution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A) (ip dOut s : Fin n → ℝ) :
    IsStep1OrderSolution A ip dOut s (iterOrderVec A ip dOut s (bomLayerCount A - 1)) := by
  rw [isStep1OrderSolution_iff_baseStockOrderMap_eq, iterOrderVec_eq_iterate_succ_zero,
    Nat.sub_add_cancel (one_le_bomLayerCount A)]
  ext i; let F := baseStockOrderMap A ip dOut s
  have hshift : F (F^[bomLayerCount A] 0) = F^[bomLayerCount A] (F 0) := by
    rw [← Function.iterate_succ_apply' F (bomLayerCount A) 0,
      Function.iterate_succ_apply F (bomLayerCount A) 0]
  change (F (F^[bomLayerCount A] 0)) i = (F^[bomLayerCount A] 0) i; rw [hshift]
  have hle := abs_iterate_baseStockOrderMap_sub_le hA ip dOut s (bomLayerCount A) (F 0) 0 i
  rw [pow_bomLayerCount_eq_zero hA hAcyc] at hle; simpa [F, sub_eq_zero] using hle

/-- Uniqueness of the Step 1 order vector on a non-negative acyclic BOM network. -/
theorem eq_iterOrderVec_of_isStep1OrderSolution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A) {ip dOut s ord : Fin n → ℝ}
    (hSol : IsStep1OrderSolution A ip dOut s ord) :
    ord = iterOrderVec A ip dOut s (bomLayerCount A - 1) := by
  rw [iterOrderVec_eq_iterate_succ_zero, Nat.sub_add_cancel (one_le_bomLayerCount A)]
  have hfp : Function.IsFixedPt (baseStockOrderMap A ip dOut s) ord :=
    (isStep1OrderSolution_iff_baseStockOrderMap_eq A ip dOut s ord).mp hSol
  ext i
  have hle := abs_iterate_baseStockOrderMap_sub_le hA ip dOut s (bomLayerCount A) ord 0 i
  rw [hfp.iterate (bomLayerCount A), pow_bomLayerCount_eq_zero hA hAcyc] at hle
  simpa [sub_eq_zero] using hle

/-! ### Section 2.1 Steps 2–4 & Appendix: Simulation Invariants and Accounting Equivalence -/

private lemma iterOrderVec_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) (k : ℕ) (i : Fin n) : 0 ≤ iterOrderVec A ip dOut s k i := by
  cases k <;> simp

private lemma fillRateScalar_bounds_of_nonneg {avail : ℝ} (ha : 0 ≤ avail) (need : ℝ) :
    0 ≤ fillRateScalar avail need ∧ fillRateScalar avail need ≤ 1 := by
  rcases le_or_gt need 0 with hle | hgt
  · rw [fillRateScalar_of_nonpos avail hle]; exact ⟨by norm_num, le_rfl⟩
  · rw [fillRateScalar_of_pos avail hgt]
    exact ⟨le_min (div_nonneg ha hgt.le) (by norm_num), min_le_right _ _⟩

private lemma fillRateScalar_mul_le_of_nonneg {avail : ℝ} (ha : 0 ≤ avail) (need : ℝ) :
    fillRateScalar avail need * need ≤ avail := by
  rcases le_or_gt need 0 with hle | hgt
  · rw [fillRateScalar_of_nonpos avail hle, one_mul]; exact hle.trans ha
  · rw [fillRateScalar_of_pos avail hgt]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hgt.le).trans_eq
      (div_mul_cancel₀ avail hgt.ne')

private lemma isRawMaterial_of_not_isProductionItem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {j : Fin n} (h : ¬ IsProductionItem A j) : IsRawMaterial A j := by
  rw [isProductionItem_iff] at h; push Not at h; exact (isRawMaterial_iff A j).mpr h

private lemma minUpstreamFillRate_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {r : Fin n → ℝ} (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k ≤ 1) (j : Fin n) :
    0 ≤ minUpstreamFillRate A r j ∧ minUpstreamFillRate A r j ≤ 1 := by
  classical
  by_cases hne : (upstreamItems A j).Nonempty
  · rw [minUpstreamFillRate_of_nonempty A r hne]; obtain ⟨k₀, hk₀⟩ := hne
    exact ⟨Finset.le_inf' ⟨k₀, hk₀⟩ _ fun k _ ↦ hr0 k, (Finset.inf'_le r hk₀).trans (hr1 k₀)⟩
  · rw [minUpstreamFillRate_of_isRawMaterial A r
      (isRawMaterial_of_not_isProductionItem ((upstreamItems_nonempty_iff A j).not.mp hne))]
    exact ⟨le_rfl, by norm_num⟩

private lemma prodQtyVec_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {r ord obPrev : Fin n → ℝ} (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k ≤ 1)
    {j : Fin n} (ho : 0 ≤ ord j) (hob : 0 ≤ obPrev j) :
    0 ≤ prodQtyVec A r ord obPrev j ∧ prodQtyVec A r ord obPrev j ≤ ord j + obPrev j := by
  by_cases hprod : IsProductionItem A j
  · rw [prodQtyVec_of_isProductionItem A r ord obPrev hprod]
    obtain ⟨hm0, hm1⟩ := minUpstreamFillRate_bounds A hr0 hr1 j
    exact ⟨mul_nonneg hm0 (add_nonneg ho hob), mul_le_of_le_one_left (add_nonneg ho hob) hm1⟩
  · rw [prodQtyVec_of_isRawMaterial A r ord obPrev (isRawMaterial_of_not_isProductionItem hprod)]
    exact ⟨le_rfl, add_nonneg ho hob⟩

section SimRun

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (iInit : Fin n → ℝ)
  (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
  (s : EuclideanSpace ℝ (Fin n))

local notation "run" => tensorizedSimRun A iInit dOut leadTime h p s

private lemma simRun_succ_iNeed (m : ℕ) :
    (run (m + 1)).iNeed = ((run (m + 1)).ord + (run m).ordBacklog) ᵥ* Aᵀ := by
  simp only [tensorizedSimRun_succ, tensorizedSimStep_def]
private lemma simRun_succ_fill (m : ℕ) :
    (run (m + 1)).fill = fillRateVec (run (m + 1)).i0 (run (m + 1)).iNeed := by
  simp only [tensorizedSimRun_succ, tensorizedSimStep_def]
private lemma simRun_succ_prod (m : ℕ) :
    (run (m + 1)).prod =
      prodQtyVec A (run (m + 1)).fill (run (m + 1)).ord (run m).ordBacklog := by
  simp only [tensorizedSimRun_succ, tensorizedSimStep_def]
private lemma simRun_succ_ordBacklog (m : ℕ) :
    (run (m + 1)).ordBacklog = (run (m + 1)).ord + (run m).ordBacklog - (run (m + 1)).prod := by
  simp only [tensorizedSimRun_succ, tensorizedSimStep_def]
private lemma simRun_succ_inv (m : ℕ) :
    (run (m + 1)).inv = (run (m + 1)).i0 - ((run (m + 1)).prod ᵥ* Aᵀ) := by
  simp only [tensorizedSimRun_succ, tensorizedSimStep_def]
private lemma simRun_succ_arrivals (m τ : ℕ) (i : Fin n) :
    (run (m + 1)).arrivals τ i = (run m).arrivals τ i +
      if τ = m + 1 + leadTime (m + 1) i then
        shippedQtyVec A (run (m + 1)).ord (run (m + 1)).prod i
      else 0 := by
  simp only [tensorizedSimRun_succ, tensorizedSimStep_def]

/-- Beginning-of-period post-outside-demand on-hand inventory $I_{m+1,i}^0$ is non-negative. -/
theorem simRun_i0_nonneg (m : ℕ) (i : Fin n) :
    0 ≤ (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).i0 i := by
  rw [tensorizedSimRun_succ, tensorizedSimStep_def]; exact le_max_left 0 _

/-- Backlogged outside demand $B_{m+1,i}^{\mathrm{out}}$ is non-negative. -/
theorem simRun_bOut_nonneg (m : ℕ) (i : Fin n) :
    0 ≤ (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).bOut i := by
  rw [tensorizedSimRun_succ, tensorizedSimStep_def]
  simp only [Left.nonneg_neg_iff, min_le_iff, le_refl, true_or]

/-- Outside-demand complementarity: $I_{m+1,i}^0 \cdot B_{m+1,i}^{\mathrm{out}} = 0$. -/
theorem simRun_i0_mul_bOut_eq_zero (m : ℕ) (i : Fin n) :
    (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).i0 i *
      (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).bOut i = 0 := by
  rw [tensorizedSimRun_succ, tensorizedSimStep_def]; dsimp only [Pi.add_apply, Pi.sub_apply]
  rcases le_total 0 ((run m).inv i + (run m).arrivals (m + 1) i - (run m).bOut i -
    dOut (m + 1) i) with hx | hx
  · simp [min_eq_left hx]
  · simp [max_eq_left hx]

/-- Net inventory identity $I_{m+1,i}^0 - B_{m+1,i}^{\mathrm{out}} = I_{m,i} + P_{m+1,i}
- B_{m,i}^{\mathrm{out}} - D_{m+1,i}^{\mathrm{out}}$. -/
theorem simRun_i0_sub_bOut_eq (m : ℕ) (i : Fin n) :
    (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).i0 i -
      (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).bOut i =
      (tensorizedSimRun A iInit dOut leadTime h p s m).inv i +
        (tensorizedSimRun A iInit dOut leadTime h p s m).arrivals (m + 1) i -
        (tensorizedSimRun A iInit dOut leadTime h p s m).bOut i - dOut (m + 1) i := by
  rw [tensorizedSimRun_succ, tensorizedSimStep_def]; dsimp only [Pi.add_apply, Pi.sub_apply]
  rcases le_total 0 ((run m).inv i + (run m).arrivals (m + 1) i - (run m).bOut i -
    dOut (m + 1) i) with hx | hx
  · simp [max_eq_right hx, min_eq_left hx]
  · simp [max_eq_left hx, min_eq_right hx]

/-- Replenishment orders $O_{t,i}$ are non-negative at every period $t \ge 0$. -/
theorem simRun_ord_nonneg (t : ℕ) (i : Fin n) :
    0 ≤ (tensorizedSimRun A iInit dOut leadTime h p s t).ord i := by
  cases t with
  | zero => simp
  | succ m =>
    rw [tensorizedSimRun_succ, tensorizedSimStep_def]; exact iterOrderVec_nonneg _ _ _ _ _ i

/-- At every period $t \ge 1$, component fill rates satisfy $0 \le r_{t,i} \le 1$. -/
theorem simRun_fill_mem_unit_interval {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    0 ≤ (tensorizedSimRun A iInit dOut leadTime h p s t).fill i ∧
      (tensorizedSimRun A iInit dOut leadTime h p s t).fill i ≤ 1 := by
  cases t with
  | zero => omega
  | succ m =>
    rw [simRun_succ_fill, fillRateVec_apply]
    exact fillRateScalar_bounds_of_nonneg (simRun_i0_nonneg A iInit dOut leadTime h p s m i) _

/-- Backlogged production orders $O_{t,i}^b$ are non-negative at every period $t \ge 0$. -/
theorem simRun_ordBacklog_nonneg (t : ℕ) (i : Fin n) :
    0 ≤ (tensorizedSimRun A iInit dOut leadTime h p s t).ordBacklog i := by
  induction t generalizing i with
  | zero => simp
  | succ m ih =>
    have hf := simRun_fill_mem_unit_interval A iInit dOut leadTime h p s (Nat.succ_pos m)
    rw [simRun_succ_ordBacklog, Pi.sub_apply, Pi.add_apply, simRun_succ_prod]
    linarith [(prodQtyVec_bounds A (fun k ↦ (hf k).1) (fun k ↦ (hf k).2)
      (simRun_ord_nonneg A iInit dOut leadTime h p s (m + 1) i) (ih i)).2]

/-- At every period $t \ge 1$, started production satisfies
$0 \le M_{t,i} \le O_{t,i} + O_{t-1,i}^b$. -/
theorem simRun_prod_bounds_of_pos {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    0 ≤ (tensorizedSimRun A iInit dOut leadTime h p s t).prod i ∧
      (tensorizedSimRun A iInit dOut leadTime h p s t).prod i ≤
        (tensorizedSimRun A iInit dOut leadTime h p s t).ord i +
          (tensorizedSimRun A iInit dOut leadTime h p s (t - 1)).ordBacklog i := by
  cases t with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]; rw [simRun_succ_prod]
    have hf := simRun_fill_mem_unit_interval A iInit dOut leadTime h p s (Nat.succ_pos m)
    exact prodQtyVec_bounds A (fun k ↦ (hf k).1) (fun k ↦ (hf k).2)
      (simRun_ord_nonneg A iInit dOut leadTime h p s (m + 1) i)
      (simRun_ordBacklog_nonneg A iInit dOut leadTime h p s m i)

/-- Closed-form pipeline arrivals after period $k$ over shipping periods $1 \le u \le k$. -/
theorem simRun_arrivals_eq_sum (k τ : ℕ) (i : Fin n) :
    (tensorizedSimRun A iInit dOut leadTime h p s k).arrivals τ i =
      ∑ u ∈ (Finset.Icc 1 k).filter (fun u ↦ u + leadTime u i = τ),
        shippedQtyVec A (tensorizedSimRun A iInit dOut leadTime h p s u).ord
          (tensorizedSimRun A iInit dOut leadTime h p s u).prod i := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [simRun_succ_arrivals, ih, hIcc, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rw [Finset.sum_insert (by simp)]; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact add_zero _

/-- Under positive lead times $l_{u,i} \ge 1$, period-$t$ arrivals sum prior shipments due at
$t$. -/
theorem simRun_arrivals_eq_sum_Ico_of_pos_leadTime (hLead : ∀ u i, 1 ≤ leadTime u i)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    (tensorizedSimRun A iInit dOut leadTime h p s (t - 1)).arrivals t i =
        (tensorizedSimRun A iInit dOut leadTime h p s t).arrivals t i ∧
      (tensorizedSimRun A iInit dOut leadTime h p s t).arrivals t i =
        ∑ u ∈ (Finset.Ico 1 t).filter (fun u ↦ u + leadTime u i = t),
          shippedQtyVec A (tensorizedSimRun A iInit dOut leadTime h p s u).ord
            (tensorizedSimRun A iInit dOut leadTime h p s u).prod i := by
  have hIcc_prev : Finset.Icc 1 (t - 1) = Finset.Ico 1 t := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hfilt : (Finset.Icc 1 t).filter (fun u ↦ u + leadTime u i = t) =
      (Finset.Ico 1 t).filter (fun u ↦ u + leadTime u i = t) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; have := hLead u i
    constructor <;> (rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩)
  rw [simRun_arrivals_eq_sum, simRun_arrivals_eq_sum, hIcc_prev, hfilt]; exact ⟨rfl, rfl⟩

/-- Recursive inventory position equals `inventoryPositionAccounting` for every $t \ge 1$. -/
theorem simRun_ip_eq_inventoryPositionAccounting {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    (tensorizedSimRun A iInit dOut leadTime h p s t).ip i =
      inventoryPositionAccounting A
        (fun u ↦ (tensorizedSimRun A iInit dOut leadTime h p s u).inv)
        (fun u ↦ (tensorizedSimRun A iInit dOut leadTime h p s u).bOut)
        (fun u ↦ (tensorizedSimRun A iInit dOut leadTime h p s u).ordBacklog)
        (fun u ↦ (tensorizedSimRun A iInit dOut leadTime h p s u).ord)
        (fun u ↦ (tensorizedSimRun A iInit dOut leadTime h p s (u - 1)).arrivals u) t i := by
  cases t with
  | zero => omega
  | succ k =>
    clear ht; induction k with
    | zero =>
      rw [tensorizedSimRun_succ, tensorizedSimStep_def, inventoryPositionAccounting_apply]
      simp [Matrix.zero_vecMul]
    | succ m ih =>
      have hip_succ : (run (m + 2)).ip i = (run (m + 1)).ip i + (run (m + 1)).ord i -
          (∑ j : Fin n, A i j * (run (m + 1)).ord j) - dOut (m + 1) i := by
        rw [tensorizedSimRun_succ, tensorizedSimStep_def]
        simp only [Pi.add_apply, Pi.sub_apply, Nat.add_sub_cancel]
        rw [vecMul_transpose_apply, effDemand_of_pos dOut (Nat.succ_pos m)]
      have hinv_m1 : (run (m + 1)).inv i =
          (run (m + 1)).i0 i - ∑ j : Fin n, A i j * (run (m + 1)).prod j := by
        rw [simRun_succ_inv, Pi.sub_apply, vecMul_transpose_apply]
      have hsplit := simRun_i0_sub_bOut_eq A iInit dOut leadTime h p s m i
      have hoo_succ :
          onOrderQty (fun u ↦ (run u).ord) (fun u ↦ (run (u - 1)).arrivals u) (m + 2) i =
            onOrderQty (fun u ↦ (run u).ord) (fun u ↦ (run (u - 1)).arrivals u) (m + 1) i +
              ((run (m + 1)).ord i - (run m).arrivals (m + 1) i) := by
        rw [onOrderQty_apply, onOrderQty_apply, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
        rfl
      have hob_m1 : ∀ j : Fin n, (run (m + 1)).prod j + (run (m + 1)).ordBacklog j =
          (run (m + 1)).ord j + (run m).ordBacklog j := fun j ↦ by
        have hob_def := congr_fun (simRun_succ_ordBacklog A iInit dOut leadTime h p s m) j
        dsimp only [Pi.sub_apply, Pi.add_apply] at hob_def; linarith
      have hbin_rel :
          (∑ j : Fin n, A i j * (run (m + 1)).prod j) +
              internalBacklog A (run (m + 1)).ordBacklog i =
            (∑ j : Fin n, A i j * (run (m + 1)).ord j) +
              internalBacklog A (run m).ordBacklog i := by
        rw [internalBacklog_apply, internalBacklog_apply, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, hob_m1 j, mul_add]
      rw [inventoryPositionAccounting_apply] at ih ⊢
      simp only [Nat.add_sub_cancel] at ih ⊢; linarith

end SimRun

/-- On a non-negative acyclic BOM, `(run (m + 1)).ord` solves `IsStep1OrderSolution`. -/
theorem simRun_ord_isStep1OrderSolution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAcyc : IsAcyclicBom A) (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    IsStep1OrderSolution A (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).ip
      (dOut (m + 1)) s.ofLp (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).ord := by
  rw [tensorizedSimRun_succ, tensorizedSimStep_def]
  exact iterOrderVec_isStep1OrderSolution hA hAcyc _ _ _

section NonnegInv

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- Ending on-hand inventory $I_{t,i}$ is non-negative at every $t \ge 1$ for non-negative $A$. -/
theorem simRun_inv_nonneg_of_pos (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    0 ≤ (tensorizedSimRun A iInit dOut leadTime h p s t).inv i := by
  cases t with
  | zero => omega
  | succ m =>
    have hi0 := simRun_i0_nonneg A iInit dOut leadTime h p s m i
    have hord := simRun_ord_nonneg A iInit dOut leadTime h p s (m + 1)
    have hob := simRun_ordBacklog_nonneg A iInit dOut leadTime h p s m
    rw [simRun_succ_inv, Pi.sub_apply, vecMul_transpose_apply]
    have hterm : ∀ j : Fin n,
        A i j * (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).prod j ≤
          A i j * ((tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).fill i *
            ((tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).ord j +
              (tensorizedSimRun A iInit dOut leadTime h p s m).ordBacklog j)) := fun j ↦ by
      by_cases haij : A i j = 0; · simp [haij]
      have hmem : i ∈ upstreamItems A j := (mem_upstreamItems_iff A j i).mpr haij
      have hne : (upstreamItems A j).Nonempty := ⟨i, hmem⟩
      rw [simRun_succ_prod, prodQtyVec_of_isProductionItem A _ _ _
        ((upstreamItems_nonempty_iff A j).mp hne), minUpstreamFillRate_of_nonempty A _ hne]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Finset.inf'_le _ hmem) (add_nonneg (hord j) (hob j))) (hA i j)
    have hsum :
        ∑ j : Fin n, A i j * (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).prod j ≤
          (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).fill i *
            (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).iNeed i := by
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
      rw [simRun_succ_iNeed, vecMul_transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [Pi.add_apply]; ring
    have hcap :
        (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).fill i *
            (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).iNeed i ≤
          (tensorizedSimRun A iInit dOut leadTime h p s (m + 1)).i0 i := by
      rw [simRun_succ_fill, fillRateVec_apply]; exact fillRateScalar_mul_le_of_nonneg hi0 _
    linarith

end NonnegInv

/-- Deterministic time-invariant lead times automatically satisfy `NonCrossingLeadTimes`. -/
theorem nonCrossingLeadTimes_of_const {n : ℕ} (T : ℕ) (l : Fin n → ℕ) :
    NonCrossingLeadTimes T (fun _ i ↦ l i) := by
  rw [nonCrossingLeadTimes_iff]; intro i u₁ u₂ _ _ _ _ hEq; omega

/-- A component in a 3-item assembly BOM can simultaneously hold positive ending inventory
$I_{1,0} > 0$ and positive internal backlog $B_{1,0}^{\mathrm{in}} > 0$. -/
theorem exists_pos_inv_and_pos_internalBacklog :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (iInit : Fin 3 → ℝ) (dOut : ℕ → Fin 3 → ℝ)
      (leadTime : ℕ → Fin 3 → ℕ) (h p : Fin 3 → ℝ) (s : EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 ≤ A i j) ∧ IsAcyclicBom A ∧
        0 < (tensorizedSimRun A iInit dOut leadTime h p s 1).inv 0 ∧
        0 < internalBacklog A
          (tensorizedSimRun A iInit dOut leadTime h p s 1).ordBacklog 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0
  let iInit : Fin 3 → ℝ := ![10, 0, 0]
  let dOut : ℕ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 5]
  let leadTime : ℕ → Fin 3 → ℕ := fun _ _ ↦ 1
  let cost : Fin 3 → ℝ := ![1, 1, 1]
  let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 10, 5]
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    simp only [A, Matrix.of_apply]; split_ifs <;> norm_num
  have hAcyc : IsAcyclicBom A := by
    have hA2 : A ^ 2 = 0 := by
      ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [isAcyclicBom_iff]; intro r i; refine ⟨fun w ↦ ?_⟩
    have hpos := (pow_apply_pos_iff_nonempty_bomWalk hA (r + 1) i i).mpr ⟨w⟩
    cases r with
    | zero => rw [pow_one] at hpos; fin_cases i <;> simp [A] at hpos
    | succ r' =>
      rw [show r' + 1 + 1 = 2 + r' by omega, pow_add, hA2, Matrix.zero_mul, Matrix.zero_apply]
        at hpos; linarith
  have hip1 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).ip = iInit := by
    rw [tensorizedSimRun_succ, tensorizedSimStep_def]; ext i; simp [Matrix.zero_vecMul]
  have hsol : IsStep1OrderSolution A iInit (dOut 1) s.ofLp ![10, 20, 10] := by
    rw [isStep1OrderSolution_iff]; intro i; rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [A, iInit, dOut, s]
  have hord1 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).ord = ![10, 20, 10] := by
    have hrun_sol := simRun_ord_isStep1OrderSolution hA hAcyc iInit dOut leadTime cost cost s 0
    rw [hip1] at hrun_sol
    exact (eq_iterOrderVec_of_isStep1OrderSolution hA hAcyc hrun_sol).trans
      (eq_iterOrderVec_of_isStep1OrderSolution hA hAcyc hsol).symm
  have hi0_0 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).i0 0 = 10 := by
    rw [tensorizedSimRun_succ, tensorizedSimStep_def]; norm_num [iInit, dOut]
  have hi0_1 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).i0 1 = 0 := by
    rw [tensorizedSimRun_succ, tensorizedSimStep_def]; norm_num [iInit, dOut]
  have hiNeed_1 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).iNeed 1 = 10 := by
    rw [simRun_succ_iNeed, vecMul_transpose_apply, Fin.sum_univ_three, hord1]; norm_num [A]
  have hfill_1 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).fill 1 = 0 := by
    rw [simRun_succ_fill, fillRateVec_apply, hi0_1, hiNeed_1,
      fillRateScalar_of_pos 0 (by norm_num)]; norm_num
  have hraw : ∀ j : Fin 3, j ≠ 2 →
      (tensorizedSimRun A iInit dOut leadTime cost cost s 1).prod j = 0 := fun j hj ↦ by
    rw [simRun_succ_prod, prodQtyVec_of_isRawMaterial]
    rw [isRawMaterial_iff]; intro k; fin_cases j <;> simp_all [A]
  have hprod2 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).prod 2 = 0 := by
    have hmem1 : (1 : Fin 3) ∈ upstreamItems A 2 := by rw [mem_upstreamItems_iff]; simp [A]
    have hne2 : (upstreamItems A 2).Nonempty := ⟨1, hmem1⟩
    have hb := minUpstreamFillRate_bounds A
      (fun k ↦ (simRun_fill_mem_unit_interval A iInit dOut leadTime cost cost s le_rfl k).1)
      (fun k ↦ (simRun_fill_mem_unit_interval A iInit dOut leadTime cost cost s le_rfl k).2) 2
    have hle : minUpstreamFillRate A
        (tensorizedSimRun A iInit dOut leadTime cost cost s 1).fill 2 ≤ 0 := by
      rw [← hfill_1, minUpstreamFillRate_of_nonempty A _ hne2]; exact Finset.inf'_le _ hmem1
    rw [simRun_succ_prod, prodQtyVec_of_isProductionItem A _ _ _
      ((upstreamItems_nonempty_iff A 2).mp hne2), le_antisymm hle hb.1, zero_mul]
  have hinv0 : 0 < (tensorizedSimRun A iInit dOut leadTime cost cost s 1).inv 0 := by
    rw [simRun_succ_inv, Pi.sub_apply, vecMul_transpose_apply, hi0_0, Fin.sum_univ_three,
      hraw 0 (by decide), hraw 1 (by decide), hprod2]; norm_num
  have hbin0 : 0 < internalBacklog A
      (tensorizedSimRun A iInit dOut leadTime cost cost s 1).ordBacklog 0 := by
    have hob2 : (tensorizedSimRun A iInit dOut leadTime cost cost s 1).ordBacklog 2 = 10 := by
      rw [simRun_succ_ordBacklog, Pi.sub_apply, Pi.add_apply, hord1, hprod2]; norm_num
    rw [internalBacklog_apply, Fin.sum_univ_three, hob2]; norm_num [A]
  exact ⟨A, iInit, dOut, leadTime, cost, cost, s, hA, hAcyc, hinv0, hbin0⟩

end Papers.arxiv_2201_05868
