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

public import Papers.arxiv_2211_13678.MixedRadix
import Mathlib.Algebra.BigOperators.Fin

/-!
# $h$-Fold Sumsets of Lexicographic Initial Segments $\mathcal{I}(G, m)$

This module establishes the $h$-fold sumset identity
$$h \mathcal{I}(G, m) = \mathcal{I}(G, h m - h + 1)$$
and its cardinality $|h \mathcal{I}(G, m)| = h m - h + 1$ from Section 2 of Béla Bajnok and
Péter Pál Pach, *On sumsets of nonbases of maximum size* (`arXiv:2211.13678`), under a relaxed
last-coordinate digit bound $h q_{r-1} \le n_{r-1} + h - 2$ that covers both Proposition 2.3(1)
and Claim 5 of Theorem 4.3.

## Main declarations

- `Papers.arxiv_2211_13678.nsmul_piInitialSegment_relaxed`: $h$-fold sumset identity for
  $\mathcal{I}(P, m)$ under $h q_{r-1} \le n_{r-1} + h - 2$.
- `Papers.arxiv_2211_13678.card_nsmul_piInitialSegment_relaxed`,
  `Papers.arxiv_2211_13678.card_nsmul_initialSegment_relaxed`: cardinality formula
  `#(h • ℐ(G, m)) = h * m - h + 1`.

## Source correspondence

- Section 2 (`arXiv:2211.13678`, lines 239–241, 249–254): sumset formula and Proposition 2.3(1).

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

section InitialSegmentSumsets

private lemma exists_nat_sum_bounded {h q : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) {a : ℕ}
    (ha : a ≤ h * q - 1) :
    ∃ (a₁ : ℕ) (rest : Fin (h - 1) → ℕ),
      a₁ ≤ q - 1 ∧ (∀ i, rest i ≤ q) ∧ a₁ + ∑ i, rest i = a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  clear hh
  induction k generalizing a with
  | zero =>
    have ha' : a ≤ q - 1 := by omega
    exact ⟨a, fun i ↦ Fin.elim0 i, ha', fun i ↦ Fin.elim0 i, by simp⟩
  | succ m ih =>
    have hsm1 : m.succ - 1 = m := rfl
    have hsm2 : (m + 1).succ - 1 = m + 1 := rfl
    have hmul1 : m.succ * q = (m + 1) * q := rfl
    have hmul2 : (m + 1).succ * q = (m + 1) * q + q := Nat.succ_mul (m + 1) q
    by_cases hle : a ≤ (m + 1) * q - 1
    · obtain ⟨a₁, rest, ha₁, hrest, hsum⟩ := ih (by omega)
      have hrest' : ∀ i : Fin (m + 1),
          (Fin.cons 0 (fun j : Fin m ↦ rest (j.cast hsm1.symm)) : Fin (m + 1) → ℕ) i ≤ q :=
        Fin.cases (Nat.zero_le q) (fun j ↦ hrest _)
      refine ⟨a₁, (Fin.cons 0 (fun j : Fin m ↦ rest (j.cast hsm1.symm)) : Fin (m + 1) → ℕ),
        ha₁, hrest', ?_⟩
      change a₁ + ∑ i : Fin (m + 1),
        (Fin.cons 0 (fun j : Fin m ↦ rest (j.cast hsm1.symm)) : Fin (m + 1) → ℕ) i = a
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
      convert hsum using 2
      exact Equiv.sum_comp (finCongr hsm1.symm) rest
    · have hdiff_le : a - (m + 1) * q ≤ q - 1 := by omega
      refine ⟨a - (m + 1) * q, fun _ ↦ q, hdiff_le, fun _ ↦ le_rfl, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsm2]
      omega

/-- Upper bound on `(y 0).val` for elements `y ∈ k • S`. -/
theorem head_val_le_of_mem_nsmul {r : ℕ} {n : Fin (r + 2) → ℕ}
    [DecidableEq (∀ j : Fin (r + 2), ZMod (n j))] (q₀ : ℕ)
    {S : Finset (∀ j : Fin (r + 2), ZMod (n j))} (hS0 : ∀ v ∈ S, (v 0).val ≤ q₀)
    {k : ℕ} {y : ∀ j : Fin (r + 2), ZMod (n j)} (hy : y ∈ k • S) :
    (y 0).val ≤ k * q₀ := by
  induction k generalizing y with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero] at hy
    subst hy
    simp
  | succ k ih =>
    rw [succ_nsmul] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
    have hu' := ih hu
    have hv' := hS0 v hv
    simp only [Pi.add_apply]
    have hval := ZMod.val_add_le (u 0) (v 0)
    have : (k + 1) * q₀ = k * q₀ + q₀ := by ring
    omega

/-- Extraction of the tail in `k • S'` when `(y 0).val = k * q₀`. -/
theorem tail_mem_nsmul_of_head_eq {r : ℕ} {n : Fin (r + 2) → ℕ}
    [DecidableEq (∀ j : Fin (r + 2), ZMod (n j))]
    [DecidableEq (∀ i : Fin (r + 1), ZMod (n i.succ))] (q₀ : ℕ)
    {S : Finset (∀ j : Fin (r + 2), ZMod (n j))}
    {S' : Finset (∀ i : Fin (r + 1), ZMod (n i.succ))}
    (hS_decomp : ∀ v ∈ S,
      (v 0).val < q₀ ∨ ((v 0).val = q₀ ∧ (fun i : Fin (r + 1) ↦ v i.succ) ∈ S'))
    {k : ℕ} (hk : 1 ≤ k) {y : ∀ j : Fin (r + 2), ZMod (n j)}
    (hy : y ∈ k • S) (hy0 : (y 0).val = k * q₀) :
    (fun i : Fin (r + 1) ↦ y i.succ) ∈ k • S' := by
  have hS0 : ∀ v ∈ S, (v 0).val ≤ q₀ := fun v hv ↦ by
    rcases hS_decomp v hv with h1 | ⟨h2, _⟩ <;> omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m generalizing y with
  | zero =>
    simp only [one_nsmul] at hy hy0 ⊢
    rcases hS_decomp y hy with hlt | ⟨_, hrem⟩
    · exfalso
      have h1 : (1 : ℕ) * q₀ = q₀ := one_mul q₀
      omega
    · exact hrem
  | succ m ih =>
    rw [succ_nsmul] at hy ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
    have hu_le : (u 0).val ≤ (m + 1) * q₀ := head_val_le_of_mem_nsmul q₀ hS0 hu
    have hv_le : (v 0).val ≤ q₀ := hS0 v hv
    simp only [Pi.add_apply] at hy0
    have hval_le := ZMod.val_add_le (u 0) (v 0)
    have hmul1 : (m + 1).succ * q₀ = (m + 1) * q₀ + q₀ := Nat.succ_mul (m + 1) q₀
    have hu0_eq : (u 0).val = (m + 1) * q₀ := by omega
    have hv0_eq : (v 0).val = q₀ := by omega
    have hu_succ := ih hu hu0_eq
    have hv_succ : (fun i : Fin (r + 1) ↦ v i.succ) ∈ S' := by
      rcases hS_decomp v hv with hlt | ⟨_, hrem⟩
      · omega
      · exact hrem
    exact Finset.add_mem_add hu_succ hv_succ

/-- Lifting a tail sumset element `y' ∈ k • S'` to `Fin.cons (k * q₀) y' ∈ k • S`. -/
theorem lift_tail_mem_nsmul {r : ℕ} {n : Fin (r + 2) → ℕ}
    [DecidableEq (∀ j : Fin (r + 2), ZMod (n j))]
    [DecidableEq (∀ i : Fin (r + 1), ZMod (n i.succ))] (q₀ : ℕ)
    {S : Finset (∀ j : Fin (r + 2), ZMod (n j))}
    {S' : Finset (∀ i : Fin (r + 1), ZMod (n i.succ))}
    (hlift1 : ∀ v' ∈ S', (Fin.cons (q₀ : ZMod (n 0)) v' : ∀ j, ZMod (n j)) ∈ S)
    {k : ℕ} {y' : ∀ i : Fin (r + 1), ZMod (n i.succ)} (hy' : y' ∈ k • S') :
    (Fin.cons ((k * q₀ : ℕ) : ZMod (n 0)) y' : ∀ j, ZMod (n j)) ∈ k • S := by
  induction k generalizing y' with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero] at hy' ⊢
    subst hy'
    ext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    simp
  | succ k ih =>
    rw [succ_nsmul] at hy' ⊢
    obtain ⟨u', hu', v', hv', rfl⟩ := Finset.mem_add.mp hy'
    have hcons_add :
        (Fin.cons (((k + 1) * q₀ : ℕ) : ZMod (n 0)) (u' + v') : ∀ j, ZMod (n j)) =
          (Fin.cons ((k * q₀ : ℕ) : ZMod (n 0)) u' : ∀ j, ZMod (n j)) +
            (Fin.cons (q₀ : ZMod (n 0)) v' : ∀ j, ZMod (n j)) := by
      ext j
      refine Fin.cases ?_ (fun _ ↦ rfl) j
      simp only [Pi.add_apply, Fin.cons_zero, add_mul, one_mul, Nat.cast_add]
    rw [hcons_add]
    exact Finset.add_mem_add (ih hu') (hlift1 v' hv')

/-- Realizing any tuple `x` with `(x 0).val < h * q₀` inside `h • S`. -/
theorem exists_lt_head_sum_mem_nsmul {r : ℕ} {n : Fin (r + 2) → ℕ} (hn : ∀ k, 0 < n k)
    [DecidableEq (∀ j : Fin (r + 2), ZMod (n j))]
    (q₀ : ℕ) (hq₀_pos : 1 ≤ q₀)
    {S : Finset (∀ j : Fin (r + 2), ZMod (n j))}
    (h_lt : ∀ (a : ℕ) (f : ∀ i : Fin (r + 1), ZMod (n i.succ)),
      a < q₀ → (Fin.cons (a : ZMod (n 0)) f : ∀ j, ZMod (n j)) ∈ S)
    (h_eq0 : (Fin.cons (q₀ : ZMod (n 0)) 0 : ∀ j, ZMod (n j)) ∈ S)
    {h : ℕ} (hh : 1 ≤ h) {x : ∀ j : Fin (r + 2), ZMod (n j)} (hx : (x 0).val < h * q₀) :
    x ∈ h • S := by
  obtain ⟨a₁, rest, ha₁_le, hrest_le, hsum_a⟩ :=
    exists_nat_sum_bounded hh hq₀_pos (by omega : (x 0).val ≤ h * q₀ - 1)
  let f₀ : ∀ i : Fin (r + 1), ZMod (n i.succ) := fun i ↦ x i.succ
  let z₀ : ∀ j : Fin (r + 2), ZMod (n j) := Fin.cons (a₁ : ZMod (n 0)) f₀
  have hz₀_mem : z₀ ∈ S := h_lt a₁ f₀ (by omega)
  let g : Fin (h - 1) → (∀ j : Fin (r + 2), ZMod (n j)) :=
    fun idx ↦ Fin.cons (rest idx : ZMod (n 0)) 0
  have hg_mem : ∀ idx : Fin (h - 1), g idx ∈ S := by
    intro idx
    rcases lt_or_eq_of_le (hrest_le idx) with hlt' | heq'
    · exact h_lt (rest idx) 0 hlt'
    · simpa [g, heq'] using h_eq0
  have hsum_mem : ∀ (k : ℕ) (Sidx : Finset (Fin (h - 1))), #Sidx = k →
      z₀ + ∑ idx ∈ Sidx, g idx ∈ (k + 1) • S := by
    intro k
    induction k with
    | zero =>
      intro Sidx hS
      rw [Finset.card_eq_zero.mp hS]
      simpa using hz₀_mem
    | succ k ihk =>
      intro Sidx hS
      obtain ⟨idx, S', hidx_not, rfl, hS'⟩ := Finset.card_eq_succ.mp hS
      rw [Finset.sum_insert hidx_not, ← add_assoc, add_right_comm z₀ (g idx), succ_nsmul]
      exact Finset.add_mem_add (ihk S' hS') (hg_mem idx)
  have htot := hsum_mem (h - 1) Finset.univ (by simp)
  rw [Nat.sub_add_cancel hh] at htot
  have heq_x : z₀ + ∑ idx : Fin (h - 1), g idx = x := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have : NeZero (n 0) := ⟨(hn 0).ne'⟩
      simp only [Pi.add_apply, z₀, g, Finset.sum_apply, Fin.cons_zero, ← Nat.cast_sum,
        ← Nat.cast_add, hsum_a, ZMod.natCast_zmod_val]
    · simp only [Pi.add_apply, z₀, g, Finset.sum_apply, Fin.cons_succ, f₀, Pi.zero_apply,
        Finset.sum_const_zero, add_zero]
  rwa [← heq_x]

/-- Upper bound `h * m ≤ (∏ k, n k) + h - 2` under the relaxed last-digit hypothesis. -/
theorem mul_le_prod_of_digits_bound {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    {m : ℕ} (hm : m < ∏ k : Fin (r + 1), n k) {h : ℕ} (_hh : 1 ≤ h)
    (hqinit : ∀ k : Fin (r + 1), k.1 < r → h * mixedRadixDigits n m k < n k)
    (hqlast_bound : h * mixedRadixDigits n m (Fin.last r) ≤ n (Fin.last r) + h - 2) :
    h * m ≤ (∏ k : Fin (r + 1), n k) + h - 2 := by
  have hdigits_sum := sum_mixedRadixDigits_mul_radixWeight hn hm
  have h1 : h * m = ∑ i : Fin (r + 1), (h * mixedRadixDigits n m i) * radixWeight n i := by
    calc h * m = h * ∑ i : Fin (r + 1), mixedRadixDigits n m i * radixWeight n i := by
          rw [hdigits_sum]
      _ = ∑ i : Fin (r + 1), (h * mixedRadixDigits n m i) * radixWeight n i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : Fin (r + 1), (h * mixedRadixDigits n m i) * radixWeight n i ≤
      (∑ i : Fin (r + 1), (n i - 1) * radixWeight n i) + (h - 1) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hinit_le :
        ∑ i : Fin r, (h * mixedRadixDigits n m i.castSucc) * radixWeight n i.castSucc ≤
          ∑ i : Fin r, (n i.castSucc - 1) * radixWeight n i.castSucc := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlt := hqinit i.castSucc i.2
      exact Nat.mul_le_mul_right _ (by omega)
    have hlast_le :
        (h * mixedRadixDigits n m (Fin.last r)) * radixWeight n (Fin.last r) ≤
          (n (Fin.last r) - 1) * radixWeight n (Fin.last r) + (h - 1) := by
      rw [radixWeight_last, mul_one, mul_one]
      have hpos := hn (Fin.last r)
      omega
    omega
  rw [← h1] at h2
  have h3 := sum_pred_mul_radixWeight hn
  have h4 : h * m + 1 ≤ (∏ k : Fin (r + 1), n k) + (h - 1) := by
    calc h * m + 1 ≤ (∑ i : Fin (r + 1), (n i - 1) * radixWeight n i) + (h - 1) + 1 :=
          Nat.add_le_add_right h2 1
      _ = (∑ k, (n k - 1) * radixWeight n k + 1) + (h - 1) := by ring
      _ = (∏ k : Fin (r + 1), n k) + (h - 1) := by rw [h3]
  omega

/-- Strict upper bound `h * m < ∏ k, n k` when `h * mixedRadixDigits n m k < n k` for all `k`. -/
theorem mul_lt_prod_of_digits_lt {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    {m : ℕ} (hm : m < ∏ k : Fin (r + 1), n k) {h : ℕ}
    (hq : ∀ k : Fin (r + 1), h * mixedRadixDigits n m k < n k) :
    h * m < ∏ k : Fin (r + 1), n k := by
  have hdigits_sum := sum_mixedRadixDigits_mul_radixWeight hn hm
  have h1 : h * m = ∑ i : Fin (r + 1), (h * mixedRadixDigits n m i) * radixWeight n i := by
    calc h * m = h * ∑ i : Fin (r + 1), mixedRadixDigits n m i * radixWeight n i := by
          rw [hdigits_sum]
      _ = ∑ i : Fin (r + 1), (h * mixedRadixDigits n m i) * radixWeight n i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : Fin (r + 1), (h * mixedRadixDigits n m i) * radixWeight n i ≤
      ∑ i : Fin (r + 1), (n i - 1) * radixWeight n i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlt := hq i
    exact Nat.mul_le_mul_right _ (by omega)
  rw [← h1] at h2
  have h3 := sum_pred_mul_radixWeight hn
  omega

/-- Unified `h`-fold sumset formula for `piInitialSegment hn m`, allowing
`h * q_{r-1} ≤ n_{r-1} + h - 2` in the last coordinate (covering both Proposition 2.3(1) and
`3 * (d_r / 3) = d_r` in Theorem 4.3 Claim 5). -/
theorem nsmul_piInitialSegment_relaxed {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    [DecidableEq (∀ k : Fin (r + 1), ZMod (n k))]
    {m : ℕ} (hm : m < ∏ k : Fin (r + 1), n k) {h : ℕ} (hh : 1 ≤ h)
    (hqlast : 1 ≤ mixedRadixDigits n m (Fin.last r))
    (hqinit : ∀ k : Fin (r + 1), k.1 < r → h * mixedRadixDigits n m k < n k)
    (hqlast_bound : h * mixedRadixDigits n m (Fin.last r) ≤ n (Fin.last r) + h - 2) :
    h • piInitialSegment hn m = piInitialSegment hn (h * m - h + 1) := by
  classical
  induction r generalizing m with
  | zero =>
    have hm_lt : m < n 0 := by simpa using hm
    have hne0 : ∀ j : Fin 1, NeZero (n j) := fun j ↦ by fin_cases j; exact ⟨(hn 0).ne'⟩
    have hlast_eq : (Fin.last 0 : Fin 1) = 0 := rfl
    have hq0 : mixedRadixDigits n m 0 = m := mixedRadixDigits_fin_one_of_lt hm_lt
    rw [hlast_eq, hq0] at hqlast hqlast_bound
    have hm_pos : 1 ≤ m := hqlast
    have hpi_eq := piInitialSegment_fin_one_eq hn
    have hseg_m : piInitialSegment hn m =
        Finset.univ.filter (fun z : ∀ j : Fin 1, ZMod (n j) ↦ (z 0).val < m) := by
      ext z; simp
    have hseg_t : piInitialSegment hn (h * m - h + 1) =
        Finset.univ.filter (fun z : ∀ j : Fin 1, ZMod (n j) ↦ (z 0).val < h * m - h + 1) := by
      ext z; simp
    rw [hseg_m, hseg_t]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have h_le : ∀ k : ℕ,
          ∀ y ∈ k • (Finset.univ.filter fun z : ∀ j : Fin 1, ZMod (n j) ↦ (z 0).val < m),
          (y 0).val ≤ k * (m - 1) := by
        intro k
        induction k with
        | zero =>
          intro y hy
          simp only [zero_nsmul, Finset.mem_zero] at hy
          subst hy; simp
        | succ k ihk =>
          intro y hy
          rw [succ_nsmul] at hy
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
          have hu' := ihk u hu
          have hv' : (v 0).val < m := (Finset.mem_filter.mp hv).2
          simp only [Pi.add_apply]
          have hval_le : (u 0 + v 0).val ≤ (u 0).val + (v 0).val := ZMod.val_add_le _ _
          have : (k + 1) * (m - 1) = k * (m - 1) + (m - 1) := by ring
          omega
      have hx' := h_le h x hx
      have : h * (m - 1) = h * m - h := Nat.mul_sub_one h m
      omega
    · intro hx
      have hx_le : (x 0).val ≤ h * (m - 1) := by
        have : h * (m - 1) = h * m - h := Nat.mul_sub_one h m
        omega
      have hex : ∀ (k v : ℕ), 1 ≤ k → v ≤ k * (m - 1) →
          ∃ y ∈ k • (Finset.univ.filter fun z : ∀ j : Fin 1, ZMod (n j) ↦ (z 0).val < m),
            y 0 = (v : ZMod (n 0)) := by
        intro k
        induction k with
        | zero => intro _ hk0; omega
        | succ k ihk =>
          intro v _ hv
          rcases k with _ | k
          · refine ⟨fun j ↦ Fin.cases (v : ZMod (n 0)) (fun i ↦ Fin.elim0 i) j, ?_, rfl⟩
            rw [one_nsmul, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            rw [Fin.cases_zero, ZMod.val_cast_of_lt (by omega : v < n 0)]
            omega
          · set step := min v (m - 1)
            have hstep_le : step ≤ m - 1 := Nat.min_le_right v (m - 1)
            have hrem_le : v - step ≤ (k + 1) * (m - 1) := by
              have : (k + 1 + 1) * (m - 1) = (k + 1) * (m - 1) + (m - 1) := by ring
              omega
            obtain ⟨y, hy, hy0⟩ := ihk (v - step) (by omega) hrem_le
            refine ⟨y + (fun j ↦ Fin.cases (step : ZMod (n 0)) (fun i ↦ Fin.elim0 i) j), ?_, ?_⟩
            · rw [succ_nsmul]
              refine Finset.add_mem_add hy ?_
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp only
              rw [Fin.cases_zero, ZMod.val_cast_of_lt (by omega : step < n 0)]
              omega
            · simp only [Pi.add_apply, hy0, Fin.cases_zero, ← Nat.cast_add]
              congr 1; omega
      obtain ⟨y, hy, hy0⟩ := hex h (x 0).val hh hx_le
      have hy_eq : y = x := by
        ext i; fin_cases i
        change y 0 = x 0
        rw [hy0, ZMod.natCast_zmod_val]
      rwa [← hy_eq]
  | succ r ih =>
    let n' : Fin (r + 1) → ℕ := fun i ↦ n i.succ
    have hn' : ∀ i, 0 < n' i := fun i ↦ hn i.succ
    set N' := ∏ i : Fin (r + 1), n' i
    have hN'_pos : 0 < N' := Finset.prod_pos fun i _ ↦ hn' i
    have : NeZero (n 0) := ⟨(hn 0).ne'⟩
    have hm_prod : m < n 0 * N' := by simpa [N', n', Fin.prod_univ_succ] using hm
    let q₀ := m / N'
    let m' := m % N'
    have hm_decomp : m = q₀ * N' + m' := (Nat.div_add_mod' m N').symm
    have hm'_lt : m' < N' := Nat.mod_lt m hN'_pos
    have hq₀_lt : q₀ < n 0 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm_prod)
    have hdigit0 : mixedRadixDigits n m 0 = q₀ := mixedRadixDigits_zero_of_lt hm_prod
    have hq₀_bound : h * q₀ < n 0 := by rw [← hdigit0]; exact hqinit 0 (Nat.zero_lt_succ r)
    have hlast_eq : (Fin.last (r + 1) : Fin (r + 2)) = (Fin.last r).succ := rfl
    have hqlast' : 1 ≤ mixedRadixDigits n' m' (Fin.last r) := by
      rw [← mixedRadixDigits_succ hn m (Fin.last r), ← hlast_eq]; exact hqlast
    have hqinit' : ∀ i : Fin (r + 1), i.1 < r → h * mixedRadixDigits n' m' i < n' i := by
      intro i hi; rw [← mixedRadixDigits_succ hn m i]; exact hqinit i.succ (Nat.succ_lt_succ hi)
    have hqlast_bound' : h * mixedRadixDigits n' m' (Fin.last r) ≤ n' (Fin.last r) + h - 2 := by
      rw [← mixedRadixDigits_succ hn m (Fin.last r)]; exact hqlast_bound
    have hm'_pos : 1 ≤ m' := by
      by_contra h0
      have hm'0 : m' = 0 := by omega
      rw [hm'0, mixedRadixDigits_zero_left] at hqlast'
      omega
    have hm'_upper : h * m' - h + 1 < N' := by
      have := mul_le_prod_of_digits_bound hn' hm'_lt hh hqinit' hqlast_bound'
      omega
    have htarget_eq : h * m - h + 1 = (h * q₀) * N' + (h * m' - h + 1) := by
      have hmul_eq : h * m = (h * q₀) * N' + h * m' := by rw [hm_decomp]; ring
      have hle_hm' : h ≤ h * m' := Nat.le_mul_of_pos_right h hm'_pos
      have hm_pos : 0 < m := by omega
      have hle_hm : h ≤ h * m := Nat.le_mul_of_pos_right h hm_pos
      omega
    have hdiv_target : (h * m - h + 1) / N' = h * q₀ := by
      rw [htarget_eq, add_comm, Nat.add_mul_div_right _ _ hN'_pos, Nat.div_eq_of_lt hm'_upper,
        zero_add]
    have hmod_target : (h * m - h + 1) % N' = h * m' - h + 1 := by
      rw [htarget_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm'_upper]
    have ih_eq := ih hn' hm'_lt hqlast' hqinit' hqlast_bound'
    have hS0 : ∀ v ∈ piInitialSegment hn m, (v 0).val ≤ q₀ := fun v hv ↦ by
      rcases (mem_piInitialSegment_succ_iff hn m v).mp hv with h1 | ⟨h2, _⟩
      · change (v 0).val < q₀ at h1; omega
      · change (v 0).val = q₀ at h2; omega
    ext x
    rw [mem_piInitialSegment_succ_iff hn (h * m - h + 1) x]
    change x ∈ h • piInitialSegment hn m ↔ (x 0).val < (h * m - h + 1) / N' ∨
      ((x 0).val = (h * m - h + 1) / N' ∧
        (fun i : Fin (r + 1) ↦ x i.succ) ∈ piInitialSegment hn' ((h * m - h + 1) % N'))
    rw [hdiv_target, hmod_target]
    constructor
    · intro hx
      rcases lt_or_eq_of_le (head_val_le_of_mem_nsmul q₀ hS0 hx) with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        have hx' := tail_mem_nsmul_of_head_eq q₀
          (fun v hv ↦ (mem_piInitialSegment_succ_iff hn m v).mp hv) hh hx heq
        convert hx' using 1
        exact ih_eq.symm
    · rintro (hlt | ⟨heq, hrem⟩)
      · have hq₀_pos : 1 ≤ q₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
        have hzero_mem : (0 : ∀ i : Fin (r + 1), ZMod (n' i)) ∈ piInitialSegment hn' m' := by
          rw [mem_piInitialSegment_iff hn', mixedRadixValue_zero hn']
          exact hm'_pos
        refine exists_lt_head_sum_mem_nsmul hn q₀ hq₀_pos (fun a f ha ↦ ?_) ?_ hh hlt
        · rw [mem_piInitialSegment_succ_iff hn m _]
          refine Or.inl ?_
          simp only [Fin.cons_zero]
          rw [ZMod.val_cast_of_lt (by omega : a < n 0)]
          exact ha
        · rw [mem_piInitialSegment_succ_iff hn m _]
          refine Or.inr ⟨?_, hzero_mem⟩
          simp only [Fin.cons_zero]
          exact ZMod.val_cast_of_lt hq₀_lt
      · have hrem' : (fun i : Fin (r + 1) ↦ x i.succ) ∈ h • piInitialSegment hn' m' := by
          rwa [ih_eq]
        have hx_cons : x = Fin.cons ((h * q₀ : ℕ) : ZMod (n 0)) (fun i ↦ x i.succ) := by
          ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
          simp only [Fin.cons_zero, ← heq, ZMod.natCast_zmod_val]
        rw [hx_cons]
        refine lift_tail_mem_nsmul q₀ (fun v' hv' ↦ ?_) hrem'
        rw [mem_piInitialSegment_succ_iff hn m _]
        refine Or.inr ⟨?_, hv'⟩
        simp only [Fin.cons_zero]
        exact ZMod.val_cast_of_lt hq₀_lt

/-- Cardinality of `h • piInitialSegment hn m` under the relaxed last-digit bound. -/
theorem card_nsmul_piInitialSegment_relaxed {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    [DecidableEq (∀ k : Fin (r + 1), ZMod (n k))]
    {m : ℕ} (hm : m < ∏ k : Fin (r + 1), n k) {h : ℕ} (hh : 1 ≤ h)
    (hqlast : 1 ≤ mixedRadixDigits n m (Fin.last r))
    (hqinit : ∀ k : Fin (r + 1), k.1 < r → h * mixedRadixDigits n m k < n k)
    (hqlast_bound : h * mixedRadixDigits n m (Fin.last r) ≤ n (Fin.last r) + h - 2) :
    #(h • piInitialSegment hn m) = h * m - h + 1 := by
  rw [nsmul_piInitialSegment_relaxed hn hm hh hqlast hqinit hqlast_bound]
  apply card_piInitialSegment hn
  have := mul_le_prod_of_digits_bound hn hm hh hqinit hqlast_bound
  omega

/-- Cardinality of `h • initialSegment hn e m` under the relaxed last-digit bound. -/
theorem card_nsmul_initialSegment_relaxed {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    (e : G ≃+ ∀ k : Fin (r + 1), ZMod (n k))
    {m : ℕ} (hm : m < ∏ k : Fin (r + 1), n k) {h : ℕ} (hh : 1 ≤ h)
    (hqlast : 1 ≤ mixedRadixDigits n m (Fin.last r))
    (hqinit : ∀ k : Fin (r + 1), k.1 < r → h * mixedRadixDigits n m k < n k)
    (hqlast_bound : h * mixedRadixDigits n m (Fin.last r) ≤ n (Fin.last r) + h - 2) :
    #(h • initialSegment hn e m) = h * m - h + 1 := by
  classical
  rw [initialSegment_def, map_nsmul_addEquiv e.symm h (piInitialSegment hn m), Finset.card_map]
  exact card_nsmul_piInitialSegment_relaxed hn hm hh hqlast hqinit hqlast_bound

end InitialSegmentSumsets

end Papers.arxiv_2211_13678
