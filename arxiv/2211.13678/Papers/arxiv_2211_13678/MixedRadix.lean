module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2211_13678.Preliminaries
import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed-Radix Place Values and Lexicographic Initial Segments

This module develops mixed-radix place values and digit expansions on finite product groups
$\prod_{k=0}^{r-1} \mathbb{Z}_{n_k}$ and defines the lexicographic initial segments
$\mathcal{I}(G, m)$ and $\mathcal{I}^*(G, m)$ from Section 2 of Béla Bajnok and Péter Pál Pach,
*On sumsets of nonbases of maximum size* (`arXiv:2211.13678`).

## Main declarations

- `Papers.arxiv_2211_13678.radixWeight`, `Papers.arxiv_2211_13678.mixedRadixValue`,
  `Papers.arxiv_2211_13678.mixedRadixDigits`: mixed-radix place weights, integer decoding, and
  digit extraction.
- `Papers.arxiv_2211_13678.piInitialSegment`,
  `Papers.arxiv_2211_13678.piModifiedInitialSegment`: lexicographic initial segments
  $\mathcal{I}(P, m)$ and $\mathcal{I}^*(P, m)$ on products of cyclic groups.
- `Papers.arxiv_2211_13678.initialSegment`,
  `Papers.arxiv_2211_13678.modifiedInitialSegment`: initial segments $\mathcal{I}(G, m)$ and
  $\mathcal{I}^*(G, m)$ transferred along an additive equivalence `G ≃+ ∀ k, ZMod (n k)`.
- `Papers.arxiv_2211_13678.card_piInitialSegment`,
  `Papers.arxiv_2211_13678.mem_piInitialSegment_succ_iff`,
  `Papers.arxiv_2211_13678.mixedRadixDigits_pred_div`: cardinality, head-tail decomposition, and
  uniform `(n_k - 1) / d` digit formula.

## Source correspondence

- Section 2 (`arXiv:2211.13678`, lines 231–246): mixed-radix place weights, digits `q_1, ..., q_r`,
  $\mathcal{I}(G, m)$, and $\mathcal{I}^*(G, m)$.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

section MixedRadix

/-- Mixed-radix place weight `∏_{j > k} n_j` for `k : Fin r`. -/
def radixWeight {r : ℕ} (n : Fin r → ℕ) (k : Fin r) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), n j

/-- Definitional unfolding of `radixWeight`. -/
theorem radixWeight_def {r : ℕ} (n : Fin r → ℕ) (k : Fin r) :
    radixWeight n k = ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), n j := by
  rw [radixWeight]

/-- Mixed-radix integer value `∑_k (x k).val * radixWeight n k` of a tuple
`x : ∀ k : Fin r, ZMod (n k)`. -/
def mixedRadixValue {r : ℕ} (n : Fin r → ℕ) (x : ∀ k : Fin r, ZMod (n k)) : ℕ :=
  ∑ k : Fin r, (x k).val * radixWeight n k

/-- Definitional unfolding of `mixedRadixValue`. -/
theorem mixedRadixValue_def {r : ℕ} (n : Fin r → ℕ) (x : ∀ k : Fin r, ZMod (n k)) :
    mixedRadixValue n x = ∑ k : Fin r, (x k).val * radixWeight n k := by
  rw [mixedRadixValue]

@[simp]
theorem mixedRadixValue_zero {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) :
    mixedRadixValue n 0 = 0 := by
  have : ∀ k, NeZero (n k) := fun k ↦ ⟨(hn k).ne'⟩
  simp [mixedRadixValue]

/-- Mixed-radix digits `(m / radixWeight n k) % n k` of a natural number `m`. -/
def mixedRadixDigits {r : ℕ} (n : Fin r → ℕ) (m : ℕ) (k : Fin r) : ℕ :=
  (m / radixWeight n k) % n k

/-- Definitional unfolding of `mixedRadixDigits`. -/
theorem mixedRadixDigits_def {r : ℕ} (n : Fin r → ℕ) (m : ℕ) (k : Fin r) :
    mixedRadixDigits n m k = (m / radixWeight n k) % n k := by
  rw [mixedRadixDigits]

@[simp]
theorem mixedRadixDigits_zero_left {r : ℕ} (n : Fin r → ℕ) (k : Fin r) :
    mixedRadixDigits n 0 k = 0 := by
  simp [mixedRadixDigits]

/-- The initial segment of the first `m` elements of `∀ k : Fin r, ZMod (n k)` in
lexicographic order. -/
noncomputable def piInitialSegment {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) (m : ℕ) :
    Finset (∀ k : Fin r, ZMod (n k)) :=
  have : ∀ k, NeZero (n k) := fun k ↦ ⟨(hn k).ne'⟩
  have : DecidableEq (∀ k : Fin r, ZMod (n k)) := Classical.decEq _
  Finset.univ.filter (fun x ↦ mixedRadixValue n x < m)

@[simp]
theorem mem_piInitialSegment_iff {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) {m : ℕ}
    {x : ∀ k : Fin r, ZMod (n k)} :
    x ∈ piInitialSegment hn m ↔ mixedRadixValue n x < m := by
  have : ∀ k, NeZero (n k) := fun k ↦ ⟨(hn k).ne'⟩
  simp [piInitialSegment]

/-- The modified initial segment `ℐ*(P, m)` obtained from `ℐ(P, m - 1)` by inserting the
`m`-th element (with mixed-radix digits of `m`). -/
noncomputable def piModifiedInitialSegment {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) (m : ℕ) :
    Finset (∀ k : Fin r, ZMod (n k)) := by
  classical
  exact piInitialSegment hn (m - 1) ∪ {fun k ↦ (mixedRadixDigits n m k : ZMod (n k))}

/-- Explicit union characterization of `piModifiedInitialSegment` under `[DecidableEq ...]`. -/
theorem piModifiedInitialSegment_eq_union {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) (m : ℕ)
    [DecidableEq (∀ k : Fin r, ZMod (n k))] :
    piModifiedInitialSegment hn m =
      piInitialSegment hn (m - 1) ∪ {fun k ↦ (mixedRadixDigits n m k : ZMod (n k))} := by
  ext x
  simp [piModifiedInitialSegment]

@[simp]
theorem mem_piModifiedInitialSegment_iff {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) {m : ℕ}
    {x : ∀ k : Fin r, ZMod (n k)} :
    x ∈ piModifiedInitialSegment hn m ↔
      mixedRadixValue n x < m - 1 ∨ x = fun k ↦ (mixedRadixDigits n m k : ZMod (n k)) := by
  simp [piModifiedInitialSegment, or_comm]

/-- The initial segment `ℐ(G, m)` transferred along an isomorphism `e : G ≃+ ∀ k, ZMod (n k)`. -/
noncomputable def initialSegment {G : Type*} [AddCommGroup G] {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ k, 0 < n k) (e : G ≃+ ∀ k : Fin r, ZMod (n k)) (m : ℕ) : Finset G :=
  (piInitialSegment hn m).map e.symm.toEmbedding

/-- Definitional unfolding of `initialSegment`. -/
theorem initialSegment_def {G : Type*} [AddCommGroup G] {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ k, 0 < n k) (e : G ≃+ ∀ k : Fin r, ZMod (n k)) (m : ℕ) :
    initialSegment hn e m = (piInitialSegment hn m).map e.symm.toEmbedding := by
  rw [initialSegment]

/-- The modified initial segment `ℐ*(G, m)` transferred along `e : G ≃+ ∀ k, ZMod (n k)`. -/
noncomputable def modifiedInitialSegment {G : Type*} [AddCommGroup G] {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ k, 0 < n k) (e : G ≃+ ∀ k : Fin r, ZMod (n k)) (m : ℕ) : Finset G :=
  (piModifiedInitialSegment hn m).map e.symm.toEmbedding

/-- Definitional unfolding of `modifiedInitialSegment`. -/
theorem modifiedInitialSegment_def {G : Type*} [AddCommGroup G] {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ k, 0 < n k) (e : G ≃+ ∀ k : Fin r, ZMod (n k)) (m : ℕ) :
    modifiedInitialSegment hn e m = (piModifiedInitialSegment hn m).map e.symm.toEmbedding := by
  rw [modifiedInitialSegment]

/-- Mixed-radix weights are strictly positive when all moduli `n k` are positive. -/
theorem radixWeight_pos {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) (k : Fin r) :
    0 < radixWeight n k :=
  Finset.prod_pos fun j _ ↦ hn j

@[simp]
theorem radixWeight_last {r : ℕ} (n : Fin (r + 1) → ℕ) :
    radixWeight n (Fin.last r) = 1 := by
  unfold radixWeight
  have hemp : Finset.univ.filter (fun j : Fin (r + 1) ↦ Fin.last r < j) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    exact Fin.le_last j
  rw [hemp, Finset.prod_empty]

/-- On a 1-factor product `Fin 1 → ZMod (n 0)`, `mixedRadixValue` is `(z 0).val`. -/
@[simp]
theorem mixedRadixValue_fin_one {n : Fin 1 → ℕ} (z : ∀ j : Fin 1, ZMod (n j)) :
    mixedRadixValue n z = (z 0).val := by
  have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
  have hw : radixWeight n 0 = 1 := by rw [← hlast]; exact radixWeight_last n
  simp [mixedRadixValue, hw]

/-- On a 1-factor product `Fin 1 → ZMod (n 0)`, `piInitialSegment hn k` filters `(z 0).val < k`. -/
theorem piInitialSegment_fin_one_eq {n : Fin 1 → ℕ} (hn : ∀ k, 0 < n k) (k : ℕ)
    [∀ j, NeZero (n j)] :
    piInitialSegment hn k =
      Finset.univ.filter (fun z : ∀ j : Fin 1, ZMod (n j) ↦ (z 0).val < k) := by
  ext z
  simp

/-- On a 1-factor product, `mixedRadixDigits n m 0 = m` when `m < n 0`. -/
theorem mixedRadixDigits_fin_one_of_lt {n : Fin 1 → ℕ} {m : ℕ} (hm : m < n 0) :
    mixedRadixDigits n m 0 = m := by
  have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
  have hw : radixWeight n 0 = 1 := by rw [← hlast]; exact radixWeight_last n
  rw [mixedRadixDigits_def, hw, Nat.div_one, Nat.mod_eq_of_lt hm]

/-- The least-significant mixed-radix digit of `m` is at most `m`. -/
theorem mixedRadixDigits_last_le {r : ℕ} (n : Fin (r + 1) → ℕ) (m : ℕ) :
    mixedRadixDigits n m (Fin.last r) ≤ m := by
  rw [mixedRadixDigits_def, radixWeight_last, Nat.div_one]
  exact Nat.mod_le m _

/-- The weight of the most-significant coordinate `0` is `∏ i : Fin r, n i.succ`. -/
theorem radixWeight_zero {r : ℕ} (n : Fin (r + 1) → ℕ) :
    radixWeight n 0 = ∏ i : Fin r, n i.succ := by
  unfold radixWeight
  refine Finset.prod_bij (fun j hj ↦ j.pred (Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp hj).2))
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h
    exact Fin.pred_inj.mp h
  · intro i _
    exact ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos i⟩, Fin.pred_succ i⟩
  · intro j _
    simp

/-- Most-significant digit of `m < n 0 * ∏ i, n i.succ` equals `m / ∏ i, n i.succ`. -/
theorem mixedRadixDigits_zero_of_lt {r : ℕ} {n : Fin (r + 1) → ℕ} {m : ℕ}
    (hm : m < n 0 * ∏ i : Fin r, n i.succ) :
    mixedRadixDigits n m 0 = m / ∏ i : Fin r, n i.succ := by
  rw [mixedRadixDigits_def, radixWeight_zero]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm))

/-- Shifting a coordinate `i : Fin r` to `i.succ` preserves its mixed-radix weight. -/
theorem radixWeight_succ {r : ℕ} (n : Fin (r + 1) → ℕ) (i : Fin r) :
    radixWeight n i.succ = radixWeight (fun j : Fin r ↦ n j.succ) i := by
  unfold radixWeight
  refine Finset.prod_bij (fun j hj ↦ j.pred (by
      have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
      exact Fin.pos_iff_ne_zero.mp ((Fin.succ_pos i).trans hlt))) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Fin.succ_lt_succ_iff.mp (by simpa using hj)
  · intro j₁ _ j₂ _ h
    exact Fin.pred_inj.mp h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr hj⟩,
      Fin.pred_succ j⟩
  · intro j _
    simp

/-- Head-tail decomposition of `mixedRadixValue` on `Fin (r + 1)`. -/
theorem mixedRadixValue_succ {r : ℕ} (n : Fin (r + 1) → ℕ)
    (x : ∀ k : Fin (r + 1), ZMod (n k)) :
    mixedRadixValue n x =
      (x 0).val * (∏ i : Fin r, n i.succ) +
        mixedRadixValue (fun i : Fin r ↦ n i.succ) (fun i ↦ x i.succ) := by
  unfold mixedRadixValue
  rw [Fin.sum_univ_succ, radixWeight_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [radixWeight_succ]

/-- Evaluating `mixedRadixValue` on bounded natural-number casts. -/
theorem mixedRadixValue_natCast_eq_sum {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k)
    {f : Fin r → ℕ} (hf : ∀ k, f k < n k) :
    mixedRadixValue n (fun k ↦ (f k : ZMod (n k))) = ∑ k : Fin r, f k * radixWeight n k := by
  unfold mixedRadixValue
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have : NeZero (n k) := ⟨(hn k).ne'⟩
  rw [ZMod.val_cast_of_lt (hf k)]

/-- Every tuple in `∀ k, ZMod (n k)` has `mixedRadixValue n x < ∏ k, n k`. -/
theorem mixedRadixValue_lt {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k)
    (x : ∀ k : Fin r, ZMod (n k)) :
    mixedRadixValue n x < ∏ k : Fin r, n k := by
  induction r with
  | zero =>
    simp [mixedRadixValue]
  | succ r ih =>
    rw [mixedRadixValue_succ, Fin.prod_univ_succ]
    have : NeZero (n 0) := ⟨(hn 0).ne'⟩
    have hx0 : (x 0).val < n 0 := ZMod.val_lt (x 0)
    have hrest := ih (fun i ↦ hn i.succ) (fun i ↦ x i.succ)
    set N' := ∏ i : Fin r, n i.succ
    have h1 : (x 0).val * N' + mixedRadixValue (fun i ↦ n i.succ) (fun i ↦ x i.succ) <
        ((x 0).val + 1) * N' := by
      rw [add_mul, one_mul]
      exact Nat.add_lt_add_left hrest _
    exact h1.trans_le (Nat.mul_le_mul_right N' hx0)

/-- `mixedRadixValue n` is injective on `∀ k, ZMod (n k)`. -/
theorem mixedRadixValue_injective {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) :
    Function.Injective (mixedRadixValue n) := by
  induction r with
  | zero =>
    intro x y _
    ext k
    exact Fin.elim0 k
  | succ r ih =>
    intro x y hxy
    rw [mixedRadixValue_succ, mixedRadixValue_succ] at hxy
    set N' := ∏ i : Fin r, n i.succ
    have hx' : mixedRadixValue (fun i ↦ n i.succ) (fun i ↦ x i.succ) < N' :=
      mixedRadixValue_lt (fun i ↦ hn i.succ) (fun i ↦ x i.succ)
    have hy' : mixedRadixValue (fun i ↦ n i.succ) (fun i ↦ y i.succ) < N' :=
      mixedRadixValue_lt (fun i ↦ hn i.succ) (fun i ↦ y i.succ)
    have h0_val : (x 0).val = (y 0).val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (x 0).val * N' + mixedRadixValue (fun i ↦ n i.succ) (fun i ↦ x i.succ) <
            ((x 0).val + 1) * N' := by rw [add_mul, one_mul]; omega
        have h2 : ((x 0).val + 1) * N' ≤ (y 0).val * N' := Nat.mul_le_mul_right N' hlt
        omega
      · have h1 : (y 0).val * N' + mixedRadixValue (fun i ↦ n i.succ) (fun i ↦ y i.succ) <
            ((y 0).val + 1) * N' := by rw [add_mul, one_mul]; omega
        have h2 : ((y 0).val + 1) * N' ≤ (x 0).val * N' := Nat.mul_le_mul_right N' hgt
        omega
    have hrest_eq : mixedRadixValue (fun i ↦ n i.succ) (fun i ↦ x i.succ) =
        mixedRadixValue (fun i ↦ n i.succ) (fun i ↦ y i.succ) := by
      rw [h0_val] at hxy
      omega
    have hrest := ih (fun i ↦ hn i.succ) hrest_eq
    have : NeZero (n 0) := ⟨(hn 0).ne'⟩
    have hx0 : x 0 = y 0 := ZMod.val_injective (n 0) h0_val
    ext k
    refine Fin.cases hx0 (fun i ↦ ?_) k
    exact congrFun hrest i

/-- Each mixed-radix digit `mixedRadixDigits n m k` is strictly less than `n k`. -/
theorem mixedRadixDigits_lt {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) (m : ℕ) (k : Fin r) :
    mixedRadixDigits n m k < n k :=
  Nat.mod_lt _ (hn k)

/-- Tail digits of `m` equal the digits of `m % ∏ i, n i.succ` in the shifted radix system. -/
theorem mixedRadixDigits_succ {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k) (m : ℕ)
    (i : Fin r) :
    mixedRadixDigits n m i.succ =
      mixedRadixDigits (fun j : Fin r ↦ n j.succ) (m % ∏ j : Fin r, n j.succ) i := by
  set N' := ∏ j : Fin r, n j.succ
  unfold mixedRadixDigits
  rw [radixWeight_succ]
  set W := radixWeight (fun j : Fin r ↦ n j.succ) i
  have hW_dvd : W ∣ N' := by
    unfold W radixWeight N'
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  obtain ⟨c, hc⟩ := hW_dvd
  have hdiv : m / W = (m % N') / W + c * (m / N') := by
    have hW_pos : 0 < W := radixWeight_pos (fun j ↦ hn j.succ) i
    have hmod := Nat.div_add_mod m N'
    conv_lhs =>
      rw [← hmod, hc, mul_assoc W c _, add_comm]
    rw [Nat.add_mul_div_left _ _ hW_pos, ← hc, mul_comm c (m / N')]
  have hni_dvd_c : n i.succ ∣ c := by
    have h1 : W * n i.succ ∣ N' := by
      unfold W radixWeight N'
      have hsub : insert i (Finset.univ.filter (fun j : Fin r ↦ i < j)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun j ↦ n j.succ) hsub
      rwa [Finset.prod_insert (by simp), mul_comm] at hprod
    rw [hc] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (radixWeight_pos (fun j ↦ hn j.succ) i)
      (by simpa [mul_comm] using h1)
  rw [hdiv]
  obtain ⟨q, rfl⟩ := hni_dvd_c
  rw [mul_assoc, Nat.add_mul_mod_self_left]

/-- Decoding the mixed-radix digits of `m < ∏ k, n k` recovers `m`. -/
theorem mixedRadixValue_digits {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) {m : ℕ}
    (hm : m < ∏ k : Fin r, n k) :
    mixedRadixValue n (fun k ↦ (mixedRadixDigits n m k : ZMod (n k))) = m := by
  induction r generalizing m with
  | zero =>
    simp only [Fin.prod_univ_zero] at hm
    simp [mixedRadixValue, Nat.lt_one_iff.mp hm]
  | succ r ih =>
    rw [mixedRadixValue_succ]
    set N' := ∏ i : Fin r, n i.succ
    have hN'_pos : 0 < N' := Finset.prod_pos fun i _ ↦ hn i.succ
    rw [Fin.prod_univ_succ] at hm
    have : NeZero (n 0) := ⟨(hn 0).ne'⟩
    have h0_lt : m / N' < n 0 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)
    have h0_digit : mixedRadixDigits n m 0 = m / N' := mixedRadixDigits_zero_of_lt hm
    have h0_val : ((mixedRadixDigits n m 0 : ZMod (n 0))).val = m / N' := by
      rw [h0_digit, ZMod.val_cast_of_lt h0_lt]
    have hrest := ih (fun i ↦ hn i.succ) (Nat.mod_lt m hN'_pos)
    have hfun_eq : (fun i : Fin r ↦ (mixedRadixDigits n m i.succ : ZMod (n i.succ))) =
        (fun i : Fin r ↦ (mixedRadixDigits (fun j ↦ n j.succ) (m % N') i : ZMod (n i.succ))) := by
      ext i
      rw [mixedRadixDigits_succ hn m i]
    rw [h0_val, hfun_eq, hrest, Nat.div_add_mod']

/-- Weighted sum of mixed-radix digits of `m < ∏ k, n k` equals `m`. -/
theorem sum_mixedRadixDigits_mul_radixWeight {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k)
    {m : ℕ} (hm : m < ∏ k : Fin r, n k) :
    ∑ i : Fin r, mixedRadixDigits n m i * radixWeight n i = m := by
  rw [← mixedRadixValue_natCast_eq_sum hn (mixedRadixDigits_lt hn m)]
  exact mixedRadixValue_digits hn hm

/-- Uniqueness of mixed-radix digits for any `m : ℕ`. -/
theorem mixedRadixDigits_unique {r : ℕ} {n : Fin r → ℕ} {q : Fin r → ℕ}
    (hq : ∀ k, q k < n k) {m : ℕ} (hm : ∑ k : Fin r, q k * radixWeight n k = m) :
    q = mixedRadixDigits n m := by
  have hn : ∀ k, 0 < n k := fun k ↦ Nat.zero_lt_of_lt (hq k)
  let x : ∀ k : Fin r, ZMod (n k) := fun k ↦ (q k : ZMod (n k))
  have hx_val : mixedRadixValue n x = m :=
    (mixedRadixValue_natCast_eq_sum hn hq).trans hm
  have hm_lt : m < ∏ k : Fin r, n k := by
    rw [← hx_val]
    exact mixedRadixValue_lt hn x
  let y : ∀ k : Fin r, ZMod (n k) := fun k ↦ (mixedRadixDigits n m k : ZMod (n k))
  have hxy : x = y :=
    mixedRadixValue_injective hn (hx_val.trans (mixedRadixValue_digits hn hm_lt).symm)
  ext k
  have : NeZero (n k) := ⟨(hn k).ne'⟩
  have hk := congrFun hxy k
  have h1 : (x k).val = q k := ZMod.val_cast_of_lt (hq k)
  have h2 : (y k).val = mixedRadixDigits n m k :=
    ZMod.val_cast_of_lt (mixedRadixDigits_lt hn m k)
  rw [← h1, ← h2, hk]

/-- Sum of upper bounds `(n k - 1) * radixWeight n k` equals `(∏ k, n k) - 1`. -/
theorem sum_pred_mul_radixWeight {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) :
    (∑ k : Fin r, (n k - 1) * radixWeight n k) + 1 = ∏ k : Fin r, n k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, radixWeight_zero]
    set N' := ∏ i : Fin r, n i.succ
    have hrest : (∑ i : Fin r, (n i.succ - 1) * radixWeight n i.succ) + 1 = N' := by
      have h1 := ih (fun i ↦ hn i.succ)
      convert h1 using 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [radixWeight_succ]
    have hn0 : 1 ≤ n 0 := hn 0
    calc (n 0 - 1) * N' + (∑ i : Fin r, (n i.succ - 1) * radixWeight n i.succ) + 1
        = (n 0 - 1) * N' + ((∑ i : Fin r, (n i.succ - 1) * radixWeight n i.succ) + 1) := by ring
      _ = (n 0 - 1) * N' + N' := by rw [hrest]
      _ = (n 0 - 1 + 1) * N' := by ring
      _ = n 0 * N' := by rw [Nat.sub_add_cancel hn0]

/-- When `d ≥ 1` divides `n k - 1` for every `k`, `d` divides `(∏ k, n k) - 1` and the mixed-radix
digits of `((∏ k, n k) - 1) / d` equal `(n k - 1) / d`. -/
theorem mixedRadixDigits_pred_div {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k)
    {d : ℕ} (hd : 1 ≤ d) (hdvd : ∀ k, d ∣ n k - 1) :
    d ∣ (∏ k : Fin r, n k) - 1 ∧
      ∀ k, mixedRadixDigits n (((∏ j : Fin r, n j) - 1) / d) k = (n k - 1) / d := by
  have hprod_pos : 1 ≤ ∏ k : Fin r, n k := Finset.prod_pos fun k _ ↦ hn k
  have hsum_eq : ∑ k : Fin r, (n k - 1) * radixWeight n k = (∏ k : Fin r, n k) - 1 := by
    have := sum_pred_mul_radixWeight hn
    omega
  have hmul_sum : d * ∑ k : Fin r, ((n k - 1) / d) * radixWeight n k =
      (∏ k : Fin r, n k) - 1 := by
    rw [Finset.mul_sum, ← hsum_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, Nat.mul_div_cancel' (hdvd k)]
  refine ⟨⟨∑ k : Fin r, ((n k - 1) / d) * radixWeight n k, hmul_sum.symm⟩, fun k ↦ ?_⟩
  have hdiv_eq : ∑ j : Fin r, ((n j - 1) / d) * radixWeight n j =
      ((∏ j : Fin r, n j) - 1) / d := by
    rw [← hmul_sum, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  have hq_lt : ∀ j : Fin r, (n j - 1) / d < n j := fun j ↦
    lt_of_le_of_lt (Nat.div_le_self _ _) (by have := hn j; omega)
  exact (congrFun (mixedRadixDigits_unique hq_lt hdiv_eq) k).symm

/-- The initial segment `piInitialSegment hn m` has cardinality `m` whenever `m ≤ ∏ k, n k`. -/
theorem card_piInitialSegment {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k) {m : ℕ}
    (hm : m ≤ ∏ k : Fin r, n k) :
    #(piInitialSegment hn m) = m := by
  have : ∀ k, NeZero (n k) := fun k ↦ ⟨(hn k).ne'⟩
  have hbij := Finset.card_bij
    (s := piInitialSegment hn m)
    (t := Finset.range m)
    (fun x _ ↦ mixedRadixValue n x)
    (fun x hx ↦ Finset.mem_range.mpr ((mem_piInitialSegment_iff hn).mp hx))
    (fun _ _ _ _ h ↦ mixedRadixValue_injective hn h)
    (fun v hv ↦ by
      have hv_lt : v < m := Finset.mem_range.mp hv
      refine ⟨fun k ↦ (mixedRadixDigits n v k : ZMod (n k)), ?_,
        mixedRadixValue_digits hn (hv_lt.trans_le hm)⟩
      rw [mem_piInitialSegment_iff hn, mixedRadixValue_digits hn (hv_lt.trans_le hm)]
      exact hv_lt)
  simpa using hbij

/-- Cardinality of `initialSegment hn e m` when `m ≤ ∏ k, n k`. -/
theorem card_initialSegment {G : Type*} [AddCommGroup G] {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ k, 0 < n k) (e : G ≃+ ∀ k : Fin r, ZMod (n k)) {m : ℕ}
    (hm : m ≤ ∏ k : Fin r, n k) :
    #(initialSegment hn e m) = m := by
  rw [initialSegment_def, Finset.card_map, card_piInitialSegment hn hm]

/-- Cardinality of `piModifiedInitialSegment hn m` when `1 ≤ m` and `m < ∏ k, n k`. -/
theorem card_piModifiedInitialSegment {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 0 < n k)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < ∏ k : Fin r, n k) :
    #(piModifiedInitialSegment hn m) = m := by
  classical
  let u_m : ∀ k : Fin r, ZMod (n k) := fun k ↦ (mixedRadixDigits n m k : ZMod (n k))
  have hu_not_mem : u_m ∉ piInitialSegment hn (m - 1) := by
    rw [mem_piInitialSegment_iff hn, not_lt, mixedRadixValue_digits hn hm]
    omega
  rw [piModifiedInitialSegment_eq_union hn m,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hu_not_mem),
    Finset.card_singleton, card_piInitialSegment hn (by omega : m - 1 ≤ ∏ k, n k)]
  omega

/-- Cardinality of `modifiedInitialSegment hn e m` when `1 ≤ m` and `m < ∏ k, n k`. -/
theorem card_modifiedInitialSegment {G : Type*} [AddCommGroup G] {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ k, 0 < n k) (e : G ≃+ ∀ k : Fin r, ZMod (n k)) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m < ∏ k : Fin r, n k) :
    #(modifiedInitialSegment hn e m) = m := by
  rw [modifiedInitialSegment_def, Finset.card_map, card_piModifiedInitialSegment hn hm1 hm]

/-- Membership characterization for `piInitialSegment` in `ZMod (n 0) × (∀ i, ZMod (n i.succ))`. -/
theorem mem_piInitialSegment_succ_iff {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    (m : ℕ) (x : ∀ k : Fin (r + 1), ZMod (n k)) :
    x ∈ piInitialSegment hn m ↔
      (x 0).val < m / (∏ i : Fin r, n i.succ) ∨
        ((x 0).val = m / (∏ i : Fin r, n i.succ) ∧
          (fun i : Fin r ↦ x i.succ) ∈ piInitialSegment (fun i : Fin r ↦ hn i.succ)
            (m % (∏ i : Fin r, n i.succ))) := by
  set N' := ∏ i : Fin r, n i.succ
  let n' : Fin r → ℕ := fun i ↦ n i.succ
  rw [mem_piInitialSegment_iff hn, mem_piInitialSegment_iff (fun i : Fin r ↦ hn i.succ),
    mixedRadixValue_succ]
  change (x 0).val * N' + mixedRadixValue n' (fun i ↦ x i.succ) < m ↔ _
  have hN'_pos : 0 < N' := Finset.prod_pos fun i _ ↦ hn i.succ
  have hx' : mixedRadixValue n' (fun i ↦ x i.succ) < N' :=
    mixedRadixValue_lt (fun i ↦ hn i.succ) (fun i ↦ x i.succ)
  have hm_mod : m % N' < N' := Nat.mod_lt m hN'_pos
  have hm_eq : m = (m / N') * N' + m % N' := (Nat.div_add_mod' m N').symm
  constructor
  · intro hlt
    rw [hm_eq] at hlt
    rcases lt_trichotomy (x 0).val (m / N') with h1 | h2 | h3
    · exact Or.inl h1
    · refine Or.inr ⟨h2, ?_⟩
      rw [h2] at hlt
      exact Nat.lt_of_add_lt_add_left hlt
    · exfalso
      have hge : (m / N' + 1) * N' ≤ (x 0).val * N' := Nat.mul_le_mul_right N' h3
      rw [add_mul, one_mul] at hge
      omega
  · rintro (hlt | ⟨heq, hrem⟩)
    · rw [hm_eq]
      have hle : ((x 0).val + 1) * N' ≤ (m / N') * N' := Nat.mul_le_mul_right N' hlt
      rw [add_mul, one_mul] at hle
      omega
    · rw [hm_eq, heq]
      exact Nat.add_lt_add_left hrem _

end MixedRadix

end Papers.arxiv_2211_13678
