module

/- Source paper attribution (adapted work):
   Title: A Geometric(1/2) Distribution Associated with Record Breaking
   Authors: Daniel Q. Naiman, Fred Torcaso
   Source: https://arxiv.org/abs/2210.08426 (arXiv:2210.08426, 2022-10-15)
   Copyright: Copyright (c) 2022 Daniel Q. Naiman and Fred Torcaso
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied. -/

public import Papers.arxiv_2210_08426.CellIntegrals

/-!
# Nested Chain Sums and Asymptotics for Uniform Pareto Record Breaking

Formalization of the decreasing index chain finsets `chainFinset`, nested chain sums
`nestedChainSum`, iterative algebraic reduction `nestedChainSum_reduction`, harmonic-logarithmic
upper bounds, and asymptotic limit `1 / 2 ^ (k + 1)` from Daniel Q. Naiman and Fred Torcaso,
*A Geometric(1/2) Distribution Associated with Record Breaking* (`arXiv:2210.08426`,
`Manuscript.tex`, lines 185 and 247–340).

## Main declarations

- **Chain index sets and nested sums**:
  `Papers.«arxiv-2210.08426».chainFinset`,
  `Papers.«arxiv-2210.08426».chainFinset_def`,
  `Papers.«arxiv-2210.08426».mem_chainFinset`,
  `Papers.«arxiv-2210.08426».nestedChainSum`,
  `Papers.«arxiv-2210.08426».nestedChainSum_def`,
  `Papers.«arxiv-2210.08426».nestedChainSum_zero`,
  `Papers.«arxiv-2210.08426».nestedChainSum_succ`.
- **Iterative reduction, harmonic bounds, and asymptotic limit**:
  `Papers.«arxiv-2210.08426».nestedChainSum_reduction`,
  `Papers.«arxiv-2210.08426».sum_chainFinset_inv_prod_nonneg`,
  `Papers.«arxiv-2210.08426».sum_chainFinset_inv_prod_le`,
  `Papers.«arxiv-2210.08426».tendsto_nestedChainSum`.

## Source correspondence

Anchored to `Manuscript.tex` (lines 185 and 247–340):
- Lines 185 and 247–266 (`\label{probability0}`, `\label{prob}`, `\label{probabilityexpression}`;
  index sets `\mathcal{I}_j` and nested chain sums):
  `Papers.«arxiv-2210.08426».chainFinset`, `Papers.«arxiv-2210.08426».nestedChainSum`.
- Lines 269–326 (`\label{probability1}`, `\label{sumexpression1}`, `\label{sumexpression2}`,
  `\label{secondterm}`; iterative reduction and harmonic-logarithmic error bound):
  `Papers.«arxiv-2210.08426».nestedChainSum_reduction`,
  `Papers.«arxiv-2210.08426».sum_chainFinset_inv_prod_nonneg`,
  `Papers.«arxiv-2210.08426».sum_chainFinset_inv_prod_le`.
- Lines 328–340 (limiting value `1 / 2 ^ (k + 1)` as `n → ∞` for all `k ≥ 1`):
  `Papers.«arxiv-2210.08426».tendsto_nestedChainSum`.

## Formalization notes

See `README.md#formalization-notes` for full disproofs of the discrepancies in
`Manuscript.tex` repaired here: line 326 vs. lines 260/291
(intermediate lower limit `k - j - 1`, `nestedChainSum_reduction`) and line 336 (`+` vs. `-`
telescoping sign, `tendsto_nestedChainSum`).
-/

namespace Papers.arxiv_2210_08426

open Filter
open scoped Topology

public section

/-! ### Nested chain index sets, sums, reduction, and limit -/

/-- The finite set of decreasing index chains `(i₁, ..., i_j)` matching `\mathcal{I}_j` with
`i₀` as ambient top bound and `k - p ≤ i_p < i_{p-1}`. -/
@[expose]
def chainFinset (i₀ k j : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j ↦ Finset.range (i₀ + 1)).filter fun t ↦
    ∀ p : Fin j, k - (p.1 + 1) ≤ t p ∧ t p < Fin.cases i₀ t p.castSucc

/-- Definitional characterization of `chainFinset`. -/
theorem chainFinset_def (i₀ k j : ℕ) :
    chainFinset i₀ k j =
      (Fintype.piFinset fun _ : Fin j ↦ Finset.range (i₀ + 1)).filter fun t ↦
        ∀ p : Fin j, k - (p.1 + 1) ≤ t p ∧ t p < Fin.cases i₀ t p.castSucc := rfl

private lemma lt_of_forall_lt_cases {i₀ j : ℕ} {t : Fin j → ℕ}
    (h : ∀ p : Fin j, t p < Fin.cases i₀ t p.castSucc) (p : Fin j) : t p < i₀ := by
  suffices hlt : ∀ m (hm : m < j), t ⟨m, hm⟩ < i₀ from hlt p.1 p.2
  intro m; induction m with
  | zero => intro hm; simpa using h ⟨0, hm⟩
  | succ m ihm =>
    intro hm; have hm' : m < j := Nat.lt_of_succ_lt hm
    have hstep := h ⟨m + 1, hm⟩
    rw [show (⟨m + 1, hm⟩ : Fin j).castSucc = (⟨m, hm'⟩ : Fin j).succ from rfl,
      Fin.cases_succ] at hstep
    exact hstep.trans (ihm hm')

/-- Membership characterization for `chainFinset`. -/
@[simp, grind =]
theorem mem_chainFinset {i₀ k j : ℕ} {t : Fin j → ℕ} :
    t ∈ chainFinset i₀ k j ↔
      ∀ p : Fin j, k - (p.1 + 1) ≤ t p ∧ t p < Fin.cases i₀ t p.castSucc := by
  rw [chainFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨fun p ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt (lt_of_forall_lt_cases (fun q ↦ (h q).2) p)),
      h⟩⟩

private lemma lt_of_mem_chainFinset {i₀ k j : ℕ} {t : Fin j → ℕ}
    (ht : t ∈ chainFinset i₀ k j) (p : Fin j) : t p < i₀ :=
  lt_of_forall_lt_cases (fun q ↦ ((mem_chainFinset.mp ht) q).2) p

private lemma mem_chainFinset_snoc {i₀ k j : ℕ} {t : Fin j → ℕ} {x : ℕ} :
    Fin.snoc (α := fun _ ↦ ℕ) t x ∈ chainFinset i₀ k (j + 1) ↔
      t ∈ chainFinset i₀ k j ∧ x ∈ Finset.Ico (k - (j + 1)) (Fin.cases i₀ t (Fin.last j)) := by
  have hcast_q : ∀ q : Fin j,
      Fin.cases (motive := fun _ ↦ ℕ) i₀ (Fin.snoc (α := fun _ ↦ ℕ) t x) q.castSucc.castSucc =
        Fin.cases (motive := fun _ ↦ ℕ) i₀ t q.castSucc := fun q ↦ by
    rcases q with ⟨qv, hq⟩; cases qv with
    | zero => rfl
    | succ qv =>
      rw [show (⟨qv + 1, hq⟩ : Fin j).castSucc.castSucc = (⟨qv, by omega⟩ : Fin (j + 1)).succ
            from rfl, Fin.cases_succ,
        show (⟨qv, by omega⟩ : Fin (j + 1)) = (⟨qv, by omega⟩ : Fin j).castSucc from rfl,
        Fin.snoc_castSucc,
        show (⟨qv + 1, hq⟩ : Fin j).castSucc = (⟨qv, by omega⟩ : Fin j).succ from rfl,
        Fin.cases_succ]
  have hcast_last :
      Fin.cases (motive := fun _ ↦ ℕ) i₀ (Fin.snoc (α := fun _ ↦ ℕ) t x) (Fin.last j).castSucc =
        Fin.cases (motive := fun _ ↦ ℕ) i₀ t (Fin.last j) := by
    cases j with
    | zero => rfl
    | succ m =>
      rw [show (Fin.last (m + 1)).castSucc = ((Fin.last m).castSucc).succ from rfl,
        Fin.cases_succ, Fin.snoc_castSucc,
        show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.cases_succ]
  simp only [mem_chainFinset, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last, Finset.mem_Ico, hcast_q, hcast_last]

private lemma sum_chainFinset_succ {α : Type*} [AddCommMonoid α] (i₀ k j : ℕ)
    (f : (Fin (j + 1) → ℕ) → α) :
    ∑ t' ∈ chainFinset i₀ k (j + 1), f t' =
      ∑ t ∈ chainFinset i₀ k j,
        ∑ x ∈ Finset.Ico (k - (j + 1)) (Fin.cases i₀ t (Fin.last j)), f (Fin.snoc t x) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun t' ↦ ⟨Fin.init t', t' (Fin.last j)⟩)
    (fun p ↦ Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2)
    (fun t' ht' ↦ Finset.mem_sigma.mpr (mem_chainFinset_snoc.mp
      (by simpa only [Fin.snoc_init_self] using ht')))
    (fun p hp ↦ mem_chainFinset_snoc.mpr (Finset.mem_sigma.mp hp))
    (fun t' _ ↦ Fin.snoc_init_self t') (fun p _ ↦ Sigma.ext (by simp) (heq_of_eq (by simp)))
    fun t' _ ↦ congrArg f (Fin.snoc_init_self t').symm

/-- The nested chain sum of length `j` appearing in the iterative reduction of `P[B_n = k]`,
returning `0` when `j = 0`. -/
@[expose]
noncomputable def nestedChainSum (i₀ k j : ℕ) : ℝ :=
  if hj : 1 ≤ j then
    ∑ t ∈ chainFinset i₀ k j,
      (∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) *
        (((i₀ : ℝ) - t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ + 1) *
          ((i₀ : ℝ) - t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ + 2))⁻¹
  else 0

/-- Definitional characterization of `nestedChainSum`. -/
theorem nestedChainSum_def (i₀ k j : ℕ) :
    nestedChainSum i₀ k j =
      if hj : 1 ≤ j then
        ∑ t ∈ chainFinset i₀ k j,
          (∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) *
            (((i₀ : ℝ) - t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ + 1) *
              ((i₀ : ℝ) - t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ + 2))⁻¹
      else 0 := rfl

/-- Evaluation of `nestedChainSum` at `j = 0`. -/
@[simp, grind =]
theorem nestedChainSum_zero (i₀ k : ℕ) : nestedChainSum i₀ k 0 = 0 := by
  rw [nestedChainSum_def]; simp

/-- Evaluation of `nestedChainSum` at `j + 1`. -/
@[simp, grind =]
theorem nestedChainSum_succ (i₀ k j : ℕ) :
    nestedChainSum i₀ k (j + 1) =
      ∑ t ∈ chainFinset i₀ k (j + 1), (∏ p : Fin (j + 1), ((i₀ : ℝ) - t p)⁻¹) *
        (((i₀ : ℝ) - t (Fin.last j) + 1) * ((i₀ : ℝ) - t (Fin.last j) + 2))⁻¹ := by
  rw [nestedChainSum_def]; split_ifs with h
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (⟨j + 1 - 1, Nat.sub_lt (Nat.succ_pos j) Nat.zero_lt_one⟩ : Fin (j + 1)) =
      Fin.last j by ext; simp]
  · exact absurd (Nat.succ_pos j) h

/-- One-step nested chain sum reduction for `1 ≤ j < k ≤ i₀`. -/
theorem nestedChainSum_reduction {i₀ k j : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hki : k ≤ i₀) :
    nestedChainSum i₀ k (j + 1) =
      (1 / 2) * nestedChainSum i₀ k j -
        (2 * ((i₀ - (k - j - 1) + 1 : ℕ) : ℝ) * (i₀ - (k - j - 1) + 2))⁻¹ *
          ∑ t ∈ chainFinset i₀ k j, ∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹ := by
  rw [nestedChainSum_succ, sum_chainFinset_succ]
  have hinner : ∀ t ∈ chainFinset i₀ k j,
      ∑ x ∈ Finset.Ico (k - (j + 1)) (Fin.cases i₀ t (Fin.last j)),
          (∏ p : Fin (j + 1), ((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x p)⁻¹) *
            (((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x (Fin.last j) + 1) *
              ((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x (Fin.last j) + 2))⁻¹ =
        (∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) *
          ((2 * ((i₀ : ℝ) - t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ + 1) *
              ((i₀ : ℝ) - t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ + 2))⁻¹ -
            (2 * ((i₀ - (k - j - 1) + 1 : ℕ) : ℝ) * (i₀ - (k - j - 1) + 2))⁻¹) := fun t ht ↦ by
    have hlast_cases : Fin.cases i₀ t (Fin.last j) =
        t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj) with ⟨m, rfl⟩
      rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.cases_succ]; congr 1
    have ht_lt := lt_of_mem_chainFinset ht ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩
    have ht_lb : k - j ≤ t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ := by
      simpa only [Nat.sub_add_cancel hj] using
        (mem_chainFinset.mp ht ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩).1
    have hterm_eq : ∀ x : ℕ, (∏ p : Fin (j + 1), ((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x p)⁻¹) *
          (((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x (Fin.last j) + 1) *
            ((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x (Fin.last j) + 2))⁻¹ =
        (∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) *
          (((i₀ : ℝ) - x) * ((i₀ : ℝ) - x + 1) * ((i₀ : ℝ) - x + 2))⁻¹ := fun x ↦ by
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [mul_inv, mul_inv, mul_inv]; ring
    simp_rw [hterm_eq, ← Finset.mul_sum]; congr 1; rw [hlast_cases]
    set U := t ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩
    have hIcc : ∑ x ∈ Finset.Ico (k - (j + 1)) U,
          (((i₀ : ℝ) - x) * ((i₀ : ℝ) - x + 1) * ((i₀ : ℝ) - x + 2))⁻¹ =
        ∑ m ∈ Finset.Icc (i₀ - U + 1) (i₀ - (k - j - 1)), ((m : ℝ) * (m + 1) * (m + 2))⁻¹ :=
      Finset.sum_nbij' (fun x ↦ i₀ - x) (fun m ↦ i₀ - m)
        (fun x hx ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega)
        (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢; omega)
        (fun x hx ↦ by simp only [Finset.mem_Ico] at hx; omega)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega)
        fun x hx ↦ by simp only [Finset.mem_Ico] at hx; rw [Nat.cast_sub (by omega : x ≤ i₀)]
    rw [hIcc, sum_Icc_cubicRecip (by omega) (by omega),
      show ((i₀ - U + 1 : ℕ) : ℝ) = (i₀ : ℝ) - U + 1 by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub ht_lt.le],
      show ((i₀ : ℝ) - U + 1 + 1) = (i₀ : ℝ) - U + 2 by ring,
      show ((i₀ - (k - j - 1) : ℕ) : ℝ) + 1 = ((i₀ - (k - j - 1) + 1 : ℕ) : ℝ) by push_cast; rfl,
      show ((i₀ - (k - j - 1) : ℕ) : ℝ) + 2 = (i₀ : ℝ) - (k - j - 1 : ℝ) + 2 by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hjk.le, Nat.cast_one]]
  rw [Finset.sum_congr rfl hinner]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hhalf : ∀ a : ℝ, (2 * (a + 1) * (a + 2))⁻¹ = (1 / 2 : ℝ) * ((a + 1) * (a + 2))⁻¹ :=
    fun a ↦ by rw [mul_assoc, mul_inv]; norm_num
  rw [nestedChainSum_def]; split_ifs
  rw [Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [hhalf]; ring
  · rw [mul_comm]

/-- Nonnegativity of the chain product sum over `chainFinset i₀ k j`. -/
theorem sum_chainFinset_inv_prod_nonneg (i₀ k j : ℕ) :
    0 ≤ ∑ t ∈ chainFinset i₀ k j, ∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹ :=
  Finset.sum_nonneg fun _ ht ↦ Finset.prod_nonneg fun p _ ↦
    inv_nonneg.mpr (sub_pos.mpr (Nat.cast_lt.mpr (lt_of_mem_chainFinset ht p))).le

/-- Harmonic-logarithmic upper bound on the chain product sum over `chainFinset i₀ k j` for
`1 ≤ i₀`. -/
theorem sum_chainFinset_inv_prod_le {i₀ k j : ℕ} (hi₀ : 1 ≤ i₀) :
    ∑ t ∈ chainFinset i₀ k j, ∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹ ≤ (1 + Real.log i₀) ^ j := by
  induction j with
  | zero => simp [Finset.eq_univ_iff_forall.mpr fun t ↦ mem_chainFinset.mpr fun p ↦ p.elim0]
  | succ j ih =>
    rw [sum_chainFinset_succ]
    have hterm : ∀ t ∈ chainFinset i₀ k j,
        ∑ x ∈ Finset.Ico (k - (j + 1)) (Fin.cases i₀ t (Fin.last j)),
            ∏ p : Fin (j + 1), ((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x p)⁻¹ ≤
          (∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) * (1 + Real.log i₀) := fun t ht ↦ by
      have hprod_eq : ∀ x : ℕ, ∏ p : Fin (j + 1), ((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x p)⁻¹ =
          (∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) * ((i₀ : ℝ) - x)⁻¹ := fun x ↦ by
        rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [hprod_eq, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p _ ↦
        inv_nonneg.mpr (sub_nonneg.mpr (Nat.cast_le.mpr (lt_of_mem_chainFinset ht p).le)))
      have hupper : Fin.cases i₀ t (Fin.last j) ≤ i₀ := by
        cases j with
        | zero => simp [Fin.last_zero]
        | succ m =>
          rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.cases_succ]
          exact (lt_of_mem_chainFinset ht (Fin.last m)).le
      have hIcc : ∑ x ∈ Finset.Ico (k - (j + 1)) (Fin.cases i₀ t (Fin.last j)), ((i₀ : ℝ) - x)⁻¹ =
          ∑ m ∈ Finset.Icc (i₀ - Fin.cases i₀ t (Fin.last j) + 1) (i₀ - (k - (j + 1))), (m : ℝ)⁻¹ :=
        Finset.sum_nbij' (fun x ↦ i₀ - x) (fun m ↦ i₀ - m)
          (fun x hx ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega)
          (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢; omega)
          (fun x hx ↦ by simp only [Finset.mem_Ico] at hx; omega)
          (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega)
          fun x hx ↦ by simp only [Finset.mem_Ico] at hx; rw [Nat.cast_sub (by omega : x ≤ i₀)]
      rw [hIcc]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc (by omega) (Nat.sub_le i₀ _)) fun _ _ _ ↦ by positivity).trans
        (sum_Icc_inv_le_one_add_log le_rfl)
    calc
      ∑ t ∈ chainFinset i₀ k j, ∑ x ∈ Finset.Ico (k - (j + 1)) (Fin.cases i₀ t (Fin.last j)),
            ∏ p : Fin (j + 1), ((i₀ : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) t x p)⁻¹
        ≤ ∑ t ∈ chainFinset i₀ k j, (∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) * (1 + Real.log i₀) :=
          Finset.sum_le_sum hterm
      _ = (∑ t ∈ chainFinset i₀ k j, ∏ p : Fin j, ((i₀ : ℝ) - t p)⁻¹) * (1 + Real.log i₀) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log i₀) ^ j * (1 + Real.log i₀) := mul_le_mul_of_nonneg_right ih
          (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hi₀)])
      _ = (1 + Real.log i₀) ^ (j + 1) := (pow_succ (1 + Real.log i₀) j).symm

private lemma nestedChainSum_one (i₀ k : ℕ) :
    nestedChainSum i₀ k 1 =
      1 / 4 - (2 * (((i₀ - (k - 1) : ℕ) : ℝ) + 1) * (((i₀ - (k - 1) : ℕ) : ℝ) + 2))⁻¹ := by
  rw [nestedChainSum_succ]
  have hbij : ∑ t ∈ chainFinset i₀ k 1, (∏ p : Fin 1, ((i₀ : ℝ) - t p)⁻¹) *
        (((i₀ : ℝ) - t (Fin.last 0) + 1) * ((i₀ : ℝ) - t (Fin.last 0) + 2))⁻¹ =
      ∑ m ∈ Finset.Icc 1 (i₀ - (k - 1)), ((m : ℝ) * (m + 1) * (m + 2))⁻¹ := by
    refine Finset.sum_nbij' (fun t ↦ i₀ - t 0) (fun m _ ↦ i₀ - m)
      (fun t ht ↦ by
        have ht0 := lt_of_mem_chainFinset ht 0; rw [mem_chainFinset] at ht
        have hlb := (ht 0).1; simp only [Fin.val_zero, zero_add] at hlb
        simp only [Finset.mem_Icc]; omega)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; rw [mem_chainFinset]; intro p; rw [Fin.eq_zero p]
        simp only [Fin.val_zero, zero_add, Fin.castSucc_zero, Fin.cases_zero]; omega)
      (fun t ht ↦ by
        have ht0 := lt_of_mem_chainFinset ht 0
        ext p; rw [Fin.eq_zero p]; exact Nat.sub_sub_self ht0.le)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; exact Nat.sub_sub_self (by omega : m ≤ i₀))
      fun t ht ↦ by
        have ht0 := lt_of_mem_chainFinset ht 0
        simp only [Fin.prod_univ_one, Fin.last_zero, Nat.cast_sub ht0.le]
        rw [mul_inv, mul_inv, mul_inv]; ring
  rw [hbij, sum_Icc_one_cubicRecip]

/-- Convergence of the nested chain sum `nestedChainSum (n - 1) k k` to `1 / 2 ^ (k + 1)` for
every `k ≥ 1` (covering `k = 1`, `k = 2`, and `k > 2`). -/
theorem tendsto_nestedChainSum {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ nestedChainSum (n - 1) k k) atTop (𝓝 (1 / 2 ^ (k + 1))) := by
  suffices hgen : ∀ j, 1 ≤ j → j ≤ k →
      Tendsto (fun n ↦ nestedChainSum (n - 1) k j) atTop (𝓝 (1 / 2 ^ (j + 1))) from
    hgen k hk le_rfl
  intro j hj hjk
  induction j, hj using Nat.le_induction with
  | base =>
    simp_rw [nestedChainSum_one]
    have hidx : Tendsto (fun n : ℕ ↦ (((n - 1) - (k - 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun m ↦ ⟨m + k, fun n hn ↦ by omega⟩)
    have hdenom : Tendsto (fun n : ℕ ↦ 2 * ((((n - 1) - (k - 1) : ℕ) : ℝ) + 1) *
        ((((n - 1) - (k - 1) : ℕ) : ℝ) + 2)) atTop atTop :=
      ((hidx.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀ (hidx.atTop_add tendsto_const_nhds)
    have hinv := tendsto_inv_atTop_zero.comp hdenom
    have hsub := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hinv
    rwa [show (1 / 4 : ℝ) - 0 = 1 / 2 ^ (1 + 1) by norm_num] at hsub
  | succ j hj ih =>
    have hjk' : j < k := Nat.lt_of_succ_le hjk
    let err : ℕ → ℝ := fun n ↦
      (2 * (((n - 1) - (k - j - 1) + 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - (k - j - 1) + 2))⁻¹ *
        ∑ t ∈ chainFinset (n - 1) k j, ∏ p : Fin j, (((n - 1 : ℕ) : ℝ) - t p)⁻¹
    have herr_tendsto : Tendsto err atTop (𝓝 0) := by
      have hlog_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
      have hbase_tendsto :
          Tendsto (fun n : ℕ ↦ 2 ^ j * (Real.log (n : ℝ) ^ j / (2 * (n : ℝ) + (-2 * k))))
            atTop (𝓝 0) := by
        simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 2 (-2 * k) j (by norm_num)).comp
          tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ j)
      have hcast_k : ((k - j - 1 : ℕ) : ℝ) = (k : ℝ) - j - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k - j), Nat.cast_sub hjk'.le, Nat.cast_one]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase_tendsto ?_ ?_
      · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have h2_eq : ((n - 1 : ℕ) : ℝ) - (k - j - 1) + 2 =
            ((n - 1 - (k - j - 1) : ℕ) : ℝ) + 2 := by rw [← hcast_k, ← Nat.cast_sub (by omega)]
        exact mul_nonneg (inv_nonneg.mpr (by rw [h2_eq]; positivity))
          (sum_chainFinset_inv_prod_nonneg (n - 1) k j)
      · filter_upwards [eventually_ge_atTop (k + 2), hlog_ge] with n hn hlog
        have hn1 : 1 ≤ n - 1 := by omega
        have hlog_mono : 1 + Real.log ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
          linarith [Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega : n - 1 ≤ n))]
        have hpow_le : (1 + Real.log ((n - 1 : ℕ) : ℝ)) ^ j ≤ 2 ^ j * Real.log (n : ℝ) ^ j := by
          rw [← mul_pow]; exact pow_le_pow_left₀
            (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hn1))) hlog_mono j
        have h2_eq : ((n - 1 : ℕ) : ℝ) - (k - j - 1) + 2 = ((n - 1 - (k - j - 1) : ℕ) : ℝ) + 2 :=
          by rw [← hcast_k, ← Nat.cast_sub (by omega)]
        have hden_ge : 2 * (n : ℝ) + (-2 * k) ≤ 2 * (((n - 1) - (k - j - 1) + 1 : ℕ) : ℝ) *
            (((n - 1 : ℕ) : ℝ) - (k - j - 1) + 2) := by
          have h1 : (n : ℝ) - k ≤ (((n - 1) - (k - j - 1) + 1 : ℕ) : ℝ) := by
            rw [← Nat.cast_sub (by omega : k ≤ n)]; exact Nat.cast_le.mpr (by omega)
          have h2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - (k - j - 1) + 2 := by
            rw [h2_eq]; linarith [show (0 : ℝ) ≤ ((n - 1 - (k - j - 1) : ℕ) : ℝ) by positivity]
          have hnk : (k : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
          nlinarith
        have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + (-2 * k) := by
          have hk_lt : (k : ℝ) < n := Nat.cast_lt.mpr (by omega); linarith
        calc
          err n ≤ (2 * (((n - 1) - (k - j - 1) + 1 : ℕ) : ℝ) *
                (((n - 1 : ℕ) : ℝ) - (k - j - 1) + 2))⁻¹ * (1 + Real.log ((n - 1 : ℕ) : ℝ)) ^ j :=
              mul_le_mul_of_nonneg_left (sum_chainFinset_inv_prod_le hn1)
                (inv_nonneg.mpr (by rw [h2_eq]; positivity))
          _ ≤ (2 * (n : ℝ) + (-2 * k))⁻¹ * (2 ^ j * Real.log (n : ℝ) ^ j) :=
              mul_le_mul ((inv_le_inv₀ (hden_pos.trans_le hden_ge) hden_pos).mpr hden_ge)
                hpow_le (pow_nonneg (add_nonneg zero_le_one
                  (Real.log_nonneg (Nat.one_le_cast.mpr hn1))) j) (inv_nonneg.mpr hden_pos.le)
          _ = 2 ^ j * (Real.log (n : ℝ) ^ j / (2 * (n : ℝ) + (-2 * k))) := by ring
    have hevent : (fun n ↦ nestedChainSum (n - 1) k (j + 1)) =ᶠ[atTop]
        fun n ↦ (1 / 2 : ℝ) * nestedChainSum (n - 1) k j - err n := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      exact nestedChainSum_reduction hj hjk' (by omega)
    convert (((ih hjk'.le).const_mul (1 / 2 : ℝ)).sub herr_tendsto).congr' hevent.symm using 2
    rw [pow_succ']; ring

end

end Papers.arxiv_2210_08426
