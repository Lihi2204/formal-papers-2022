module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.RealSpectralSeparation

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Controller Reduction via Balanced Truncation (`arxiv.tex` Section 4)

This module formalizes Section 4.1–4.2 of `arxiv.tex`:

1. **`algorithm_balanced_truncation`** (`arxiv.tex` Section 4.1, Algorithm 1): constructive
   balanced realization sorted in non-increasing Hankel singular value order, with Enns–Glover
   `H_∞` error bound and Hurwitz stability of both sub-blocks under disjoint singular values.
2. **`algorithm_balanced_truncation_stable_unstable`** (`arxiv.tex` Algorithm 2):
   separation `K = K_< + K_≥` via invertible coordinate change `Q_K` into Hurwitz-stable `K_<`
   and closed-RHP `K_≥`, followed by balanced truncation of `K_<`.
3. **`corollary_balanced_truncation_LQG_bound_of_mul_lt_one`** and
   **`corollary_balanced_truncation_LQG_bound`** (`arxiv.tex` Corollary 1): closed-loop internal
   stability and quadratic LQG performance bound for `K_r := K_{<,r} + K_≥`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### Balanced Truncation Algorithms 1–2 and Corollary 1 -/

section BalancedAlgorithmsAndCorollary

private lemma reindex_mul_eq {α β γ α' β' γ' R : Type*} [Fintype β] [Fintype β']
    [NonUnitalNonAssocSemiring R]
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (e₃ : γ' ≃ γ) (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).reindex e₁.symm e₃.symm =
      M.reindex e₁.symm e₂.symm * N.reindex e₂.symm e₃.symm := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.mul_apply, Equiv.symm_symm]
  exact (Equiv.sum_comp e₂ (fun k ↦ M (e₁ i) k * N k (e₃ j))).symm

/-- **`arxiv.tex` Algorithm 1** (`algorithm:balanced_truncation`):
any Hurwitz-stable, controllable, observable system `(A, B, C, D)` admits a balanced minimal
realization sorted in non-increasing order of Hankel singular values `σ_ord`, partitioned at any
truncation order `r ≤ Fintype.card n` into `(A₁₁, A₁₂, A₂₁, A₂₂, B₁, B₂, C₁, C₂)` with
`σ₁`, `σ₂` matching the leading `r` and trailing `Fintype.card n - r` entries of `σ_ord`. Whenever
the retained and truncated singular values share no eigenvalues, both blocks `A₁₁` and `A₂₂` are
Hurwitz stable and `‖P - P_r‖_{H_∞} ≤ 2 * trace(Σ₂)`. -/
theorem algorithm_balanced_truncation {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} (D : Matrix p m ℝ)
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) (hobs : A.IsObservable C)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    ∃ (e : Fin r ⊕ Fin (Fintype.card n - r) ≃ n)
      (T : Matrix n n ℝ) (σ_ord : Fin (Fintype.card n) → ℝ)
      (σ₁ : Fin r → ℝ) (σ₂ : Fin (Fintype.card n - r) → ℝ)
      (A₁₁ : Matrix (Fin r) (Fin r) ℝ) (A₁₂ : Matrix (Fin r) (Fin (Fintype.card n - r)) ℝ)
      (A₂₁ : Matrix (Fin (Fintype.card n - r)) (Fin r) ℝ)
      (A₂₂ : Matrix (Fin (Fintype.card n - r)) (Fin (Fintype.card n - r)) ℝ)
      (B₁ : Matrix (Fin r) m ℝ) (B₂ : Matrix (Fin (Fintype.card n - r)) m ℝ)
      (C₁ : Matrix p (Fin r) ℝ) (C₂ : Matrix p (Fin (Fintype.card n - r)) ℝ),
      IsUnit T ∧ Antitone σ_ord ∧ (∀ i, 0 < σ_ord i) ∧
      (Matrix.diagonal σ_ord * Matrix.diagonal σ_ord).charpoly =
        (Matrix.infiniteControllabilityGramian A B *
          Matrix.infiniteControllabilityGramian Aᵀ Cᵀ).charpoly ∧
      (T * A * T⁻¹).reindex e.symm e.symm = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ∧
      (T * B).reindex e.symm (Equiv.refl m) = Matrix.fromRows B₁ B₂ ∧
      (C * T⁻¹).reindex (Equiv.refl p) e.symm = Matrix.fromCols C₁ C₂ ∧
      transferMatrixWithFeedthrough (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
          (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) D =
        transferMatrixWithFeedthrough A B C D ∧
      (∀ i : Fin r, σ₁ i = σ_ord ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) ∧
      (∀ j : Fin (Fintype.card n - r), σ₂ j = σ_ord ⟨r + j.1, by omega⟩) ∧
      (∀ i, 0 < σ₁ i) ∧ (∀ j, 0 < σ₂ j) ∧
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
            (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
        -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ) ∧
      Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
            Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
        -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂) ∧
      ((∀ i j, σ₁ i ≠ σ₂ j) →
        A₁₁.IsHurwitzStable ∧ A₂₂.IsHurwitzStable ∧
          hInfNorm (transferMatrixWithFeedthrough A B C D -
            transferMatrixWithFeedthrough A₁₁ B₁ C₁ D) ≤
            2 * (Matrix.diagonal σ₂).trace) := by
  classical
  obtain ⟨_, _, _, _, T, σ, hT_u, hσ_pos, htr_b, hAb_hurw, _, _, _, _, _, _, hLyapC, hLyapO,
    hchar⟩ := prop_balanced_realization D hA hctrl hobs
  set A_b := T * A * T⁻¹
  set B_b := T * B
  set C_b := C * T⁻¹
  let e_fin : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let τ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sortDesc (σ ∘ e_fin.symm)
  let σ_ord : Fin (Fintype.card n) → ℝ := (σ ∘ e_fin.symm) ∘ τ
  have hσ_anti : Antitone σ_ord := Tuple.antitone_sortDesc (σ ∘ e_fin.symm)
  have hσ_ord_pos : ∀ i, 0 < σ_ord i := fun i ↦ hσ_pos _
  let e_ord : Fin (Fintype.card n) ≃ n := τ.trans e_fin.symm
  have hsum_card : r + (Fintype.card n - r) = Fintype.card n := Nat.add_sub_of_le hr
  let e_blk : Fin r ⊕ Fin (Fintype.card n - r) ≃ Fin (Fintype.card n) :=
    finSumFinEquiv.trans (finCongr hsum_card)
  let e : Fin r ⊕ Fin (Fintype.card n - r) ≃ n := e_blk.trans e_ord
  let σ₁ : Fin r → ℝ := fun i ↦ σ (e (Sum.inl i))
  let σ₂ : Fin (Fintype.card n - r) → ℝ := fun j ↦ σ (e (Sum.inr j))
  have hσ₁_eq : ∀ i : Fin r, σ₁ i = σ_ord ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ := fun _ ↦ rfl
  have hσ₂_eq : ∀ j : Fin (Fintype.card n - r), σ₂ j = σ_ord ⟨r + j.1, by omega⟩ := fun _ ↦ rfl
  have hσ₁_pos : ∀ i, 0 < σ₁ i := fun i ↦ hσ_pos _
  have hσ₂_pos : ∀ j, 0 < σ₂ j := fun j ↦ hσ_pos _
  let A_blk : Matrix (Fin r ⊕ Fin (Fintype.card n - r)) (Fin r ⊕ Fin (Fintype.card n - r)) ℝ :=
    A_b.reindex e.symm e.symm
  let B_blk : Matrix (Fin r ⊕ Fin (Fintype.card n - r)) m ℝ := B_b.reindex e.symm (Equiv.refl m)
  let C_blk : Matrix p (Fin r ⊕ Fin (Fintype.card n - r)) ℝ := C_b.reindex (Equiv.refl p) e.symm
  let A₁₁ := A_blk.toBlocks₁₁
  let A₁₂ := A_blk.toBlocks₁₂
  let A₂₁ := A_blk.toBlocks₂₁
  let A₂₂ := A_blk.toBlocks₂₂
  let B₁ : Matrix (Fin r) m ℝ := Matrix.of fun i j ↦ B_blk (Sum.inl i) j
  let B₂ : Matrix (Fin (Fintype.card n - r)) m ℝ := Matrix.of fun i j ↦ B_blk (Sum.inr i) j
  let C₁ : Matrix p (Fin r) ℝ := Matrix.of fun i j ↦ C_blk i (Sum.inl j)
  let C₂ : Matrix p (Fin (Fintype.card n - r)) ℝ := Matrix.of fun i j ↦ C_blk i (Sum.inr j)
  have hA_blk_eq : A_blk = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ :=
    (Matrix.fromBlocks_toBlocks A_blk).symm
  have hB_blk_eq : B_blk = Matrix.fromRows B₁ B₂ := by ext (i | i) j <;> rfl
  have hC_blk_eq : C_blk = Matrix.fromCols C₁ C₂ := by ext i (j | j) <;> rfl
  have hchar_ord : (Matrix.diagonal σ_ord * Matrix.diagonal σ_ord).charpoly =
      (Matrix.infiniteControllabilityGramian A B *
        Matrix.infiniteControllabilityGramian Aᵀ Cᵀ).charpoly := by
    have hdiag : Matrix.diagonal σ_ord * Matrix.diagonal σ_ord =
        (Matrix.diagonal σ * Matrix.diagonal σ).reindex e_ord.symm e_ord.symm := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [σ_ord, e_ord]
      · have hne : e_ord i ≠ e_ord j := fun h ↦ hij (e_ord.injective h)
        simp [hij, hne]
    rw [hdiag, Matrix.charpoly_reindex, hchar]
  have hdiag_reindex : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      (Matrix.diagonal σ).reindex e.symm e.symm := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [σ₁]
      · have hne : e (Sum.inl i) ≠ e (Sum.inl j) := fun h ↦ hij (Sum.inl.inj (e.injective h))
        simp [hij, hne]
    · simp [show e (Sum.inl i) ≠ e (Sum.inr j) from fun h ↦ by cases e.injective h]
    · simp [show e (Sum.inr i) ≠ e (Sum.inl j) from fun h ↦ by cases e.injective h]
    · by_cases hij : i = j
      · subst hij; simp [σ₂]
      · have hne : e (Sum.inr i) ≠ e (Sum.inr j) := fun h ↦ hij (Sum.inr.inj (e.injective h))
        simp [hij, hne]
  have hLyapC_blk : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ) := by
    rw [← hA_blk_eq, ← hB_blk_eq, hdiag_reindex]
    have hl := congrArg (fun M : Matrix n n ℝ ↦ M.reindex e.symm e.symm) hLyapC
    have hadd : (A_b * Matrix.diagonal σ + Matrix.diagonal σ * A_bᵀ).reindex e.symm e.symm =
        A_blk * (Matrix.diagonal σ).reindex e.symm e.symm +
          (Matrix.diagonal σ).reindex e.symm e.symm * A_blkᵀ := by
      have h1 := reindex_mul_eq e e e A_b (Matrix.diagonal σ)
      have h2 := reindex_mul_eq e e e (Matrix.diagonal σ) A_bᵀ
      change (A_b * Matrix.diagonal σ).reindex e.symm e.symm +
          (Matrix.diagonal σ * A_bᵀ).reindex e.symm e.symm = _
      rw [h1, h2]
      rfl
    have hneg : (-(B_b * B_bᵀ)).reindex e.symm e.symm = -(B_blk * B_blkᵀ) := by
      change -((B_b * B_bᵀ).reindex e.symm e.symm) = -(B_blk * B_blkᵀ)
      rw [reindex_mul_eq e (Equiv.refl m) e B_b B_bᵀ]
      rfl
    rw [hadd, hneg] at hl
    exact hl
  have hLyapO_blk : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂) := by
    rw [← hA_blk_eq, ← hC_blk_eq, hdiag_reindex]
    have ho := congrArg (fun M : Matrix n n ℝ ↦ M.reindex e.symm e.symm) hLyapO
    have hadd : (Matrix.diagonal σ * A_b + A_bᵀ * Matrix.diagonal σ).reindex e.symm e.symm =
        (Matrix.diagonal σ).reindex e.symm e.symm * A_blk +
          A_blkᵀ * (Matrix.diagonal σ).reindex e.symm e.symm := by
      have h1 := reindex_mul_eq e e e (Matrix.diagonal σ) A_b
      have h2 := reindex_mul_eq e e e A_bᵀ (Matrix.diagonal σ)
      change (Matrix.diagonal σ * A_b).reindex e.symm e.symm +
          (A_bᵀ * Matrix.diagonal σ).reindex e.symm e.symm = _
      rw [h1, h2]
      rfl
    have hneg : (-(C_bᵀ * C_b)).reindex e.symm e.symm = -(C_blkᵀ * C_blk) := by
      change -((C_bᵀ * C_b).reindex e.symm e.symm) = -(C_blkᵀ * C_blk)
      rw [reindex_mul_eq e (Equiv.refl p) e C_bᵀ C_b]
      rfl
    rw [hadd, hneg] at ho
    exact ho
  have htr_blk : transferMatrixWithFeedthrough (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
      (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) D =
      transferMatrixWithFeedthrough A B C D := by
    rw [← hA_blk_eq, ← hB_blk_eq, ← hC_blk_eq]
    change transferMatrix A_blk B_blk C_blk + D.map (algebraMap ℝ (RatFunc ℝ)) =
      transferMatrix A B C + D.map (algebraMap ℝ (RatFunc ℝ))
    rw [transferMatrix_reindex_eq e A_b B_b C_b]
    exact htr_b
  have hA_blk_hurw : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable := by
    rw [← hA_blk_eq, Matrix.isHurwitzStable_iff, Matrix.charpoly_reindex]
    exact Matrix.isHurwitzStable_iff.mp hAb_hurw
  refine ⟨e, T, σ_ord, σ₁, σ₂, A₁₁, A₁₂, A₂₁, A₂₂, B₁, B₂, C₁, C₂, hT_u, hσ_anti, hσ_ord_pos,
    hchar_ord, hA_blk_eq, hB_blk_eq, hC_blk_eq, htr_blk, hσ₁_eq, hσ₂_eq, hσ₁_pos, hσ₂_pos,
    hLyapC_blk, hLyapO_blk, fun hdisj ↦ ?_⟩
  have hlem := lemma_truncated_distinct_evals_assumption D hA_blk_hurw hσ₁_pos hσ₂_pos hdisj
    hLyapC_blk hLyapO_blk
  refine ⟨hlem.1, hlem.2.1, ?_⟩
  rw [← htr_blk]
  exact hlem.2.2

/-- **`arxiv.tex` Algorithm 2** (`algorithm:balanced_truncation_stable_unstable`):
given a minimal controller `(A_K, B_K, C_K)`, separates `K = K_< + K_≥` via an invertible real
coordinate transformation `Q_K` into Hurwitz-stable `K_<` (order `n₁`) and closed-RHP `K_≥`
(order `n₂`); for any `n_r ≤ n₁`, performs sorted balanced truncation
(`algorithm_balanced_truncation`) on `(A_lt, B_lt, C_lt)` to obtain the balanced realization,
Hankel singular values `(σ_ord, σ₁, σ₂)`, Lyapunov equations, and reduced controller
`(A_Kr, B_Kr, C_Kr)` of order `n_r + n₂`. When `Σ₁` and `Σ₂` share no eigenvalues, both `A_{<,r}`
and the truncated block `A_{<,22}` are Hurwitz stable, `(A_Kr, B_Kr, C_Kr)` is continuously
stabilizable and detectable, `K_r - K ∈ RH_∞`, and `‖K_r - K‖_{H_∞} ≤ 2 * trace(Σ₂)`. -/
theorem algorithm_balanced_truncation_stable_unstable {q m p : Type*}
    [Fintype q] [DecidableEq q] [Fintype m] [Fintype p] [DecidableEq p]
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hctrl : A_K.IsControllable B_K) (hobs : A_K.IsObservable C_K)
    (n_r : ℕ) :
    ∃ (n₁ n₂ : ℕ) (_hn : n₁ + n₂ = Fintype.card q) (e_sep : Fin n₁ ⊕ Fin n₂ ≃ q)
      (Q_K : Matrix q q ℝ)
      (A_lt : Matrix (Fin n₁) (Fin n₁) ℝ) (A_ge : Matrix (Fin n₂) (Fin n₂) ℝ)
      (B_lt : Matrix (Fin n₁) p ℝ) (B_ge : Matrix (Fin n₂) p ℝ)
      (C_lt : Matrix m (Fin n₁) ℝ) (C_ge : Matrix m (Fin n₂) ℝ),
      IsUnit Q_K ∧
      (Q_K⁻¹ * A_K * Q_K).reindex e_sep.symm e_sep.symm = Matrix.fromBlocks A_lt 0 0 A_ge ∧
      (Q_K⁻¹ * B_K).reindex e_sep.symm (Equiv.refl p) = Matrix.fromRows B_lt B_ge ∧
      (C_K * Q_K).reindex (Equiv.refl m) e_sep.symm = Matrix.fromCols C_lt C_ge ∧
      A_lt.IsHurwitzStable ∧
      (∀ s : ℂ, Polynomial.aeval s A_ge.charpoly = 0 → 0 ≤ s.re) ∧
      A_lt.IsControllable B_lt ∧ A_lt.IsObservable C_lt ∧
      A_ge.IsControllable B_ge ∧ A_ge.IsObservable C_ge ∧
      transferMatrix A_K B_K C_K =
        transferMatrix A_lt B_lt C_lt + transferMatrix A_ge B_ge C_ge ∧
      (∀ hnr : n_r ≤ n₁,
        ∃ (e : Fin n_r ⊕ Fin (n₁ - n_r) ≃ Fin n₁)
          (T : Matrix (Fin n₁) (Fin n₁) ℝ) (σ_ord : Fin n₁ → ℝ)
          (σ₁ : Fin n_r → ℝ) (σ₂ : Fin (n₁ - n_r) → ℝ)
          (A_lt_r : Matrix (Fin n_r) (Fin n_r) ℝ)
          (A_lt_12 : Matrix (Fin n_r) (Fin (n₁ - n_r)) ℝ)
          (A_lt_21 : Matrix (Fin (n₁ - n_r)) (Fin n_r) ℝ)
          (A_lt_22 : Matrix (Fin (n₁ - n_r)) (Fin (n₁ - n_r)) ℝ)
          (B_lt_r : Matrix (Fin n_r) p ℝ) (B_lt_2 : Matrix (Fin (n₁ - n_r)) p ℝ)
          (C_lt_r : Matrix m (Fin n_r) ℝ) (C_lt_2 : Matrix m (Fin (n₁ - n_r)) ℝ),
          IsUnit T ∧ Antitone σ_ord ∧ (∀ i, 0 < σ_ord i) ∧
          (Matrix.diagonal σ_ord * Matrix.diagonal σ_ord).charpoly =
            (Matrix.infiniteControllabilityGramian A_lt B_lt *
              Matrix.infiniteControllabilityGramian A_ltᵀ C_ltᵀ).charpoly ∧
          (T * A_lt * T⁻¹).reindex e.symm e.symm =
            Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22 ∧
          (T * B_lt).reindex e.symm (Equiv.refl p) = Matrix.fromRows B_lt_r B_lt_2 ∧
          (C_lt * T⁻¹).reindex (Equiv.refl m) e.symm = Matrix.fromCols C_lt_r C_lt_2 ∧
          transferMatrix (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)
              (Matrix.fromRows B_lt_r B_lt_2) (Matrix.fromCols C_lt_r C_lt_2) =
            transferMatrix A_lt B_lt C_lt ∧
          (∀ i : Fin n_r, σ₁ i = σ_ord ⟨i.1, Nat.lt_of_lt_of_le i.2 hnr⟩) ∧
          (∀ j : Fin (n₁ - n_r), σ₂ j = σ_ord ⟨n_r + j.1, by omega⟩) ∧
          (∀ i, 0 < σ₁ i) ∧ (∀ j, 0 < σ₂ j) ∧
          Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22 *
              Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
              Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
                (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)ᵀ =
            -(Matrix.fromRows B_lt_r B_lt_2 * (Matrix.fromRows B_lt_r B_lt_2)ᵀ) ∧
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
              Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22 +
              (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)ᵀ *
                Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
            -((Matrix.fromCols C_lt_r C_lt_2)ᵀ * Matrix.fromCols C_lt_r C_lt_2) ∧
          let A_Kr := Matrix.fromBlocks A_lt_r 0 0 A_ge
          let B_Kr := Matrix.fromRows B_lt_r B_ge
          let C_Kr := Matrix.fromCols C_lt_r C_ge
          transferMatrix A_Kr B_Kr C_Kr =
            transferMatrix A_lt_r B_lt_r C_lt_r + transferMatrix A_ge B_ge C_ge ∧
          ((∀ i j, σ₁ i ≠ σ₂ j) →
            A_lt_r.IsHurwitzStable ∧
            A_lt_22.IsHurwitzStable ∧
            A_Kr.IsContinuousStabilizable B_Kr ∧
            A_Kr.IsContinuousDetectable C_Kr ∧
            MemRHInf (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) ∧
            hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) ≤
              2 * (Matrix.diagonal σ₂).trace)) := by
  classical
  obtain ⟨n₁, n₂, hn, e_sep, Q_K, A_lt, A_ge, B_lt, B_ge, C_lt, C_ge,
    hQK_u, _, hAsep_blk, hBsep_blk, hCsep_blk, hAlt_hurw, hAge_rhp, _, htr_split, hc_imp, ho_imp⟩ :=
    controller_stable_unstable_separation A_K B_K C_K
  obtain ⟨hAlt_ctrl, hAge_ctrl⟩ := hc_imp hctrl
  obtain ⟨hAlt_obs, hAge_obs⟩ := ho_imp hobs
  refine ⟨n₁, n₂, hn, e_sep, Q_K, A_lt, A_ge, B_lt, B_ge, C_lt, C_ge,
    hQK_u, hAsep_blk, hBsep_blk, hCsep_blk, hAlt_hurw, hAge_rhp,
    hAlt_ctrl, hAlt_obs, hAge_ctrl, hAge_obs, htr_split, ?_⟩
  let G (c : ℕ) : Prop := ∀ hnc : n_r ≤ c,
    ∃ (e : Fin n_r ⊕ Fin (c - n_r) ≃ Fin n₁)
      (T : Matrix (Fin n₁) (Fin n₁) ℝ) (σ_ord : Fin c → ℝ)
      (σ₁ : Fin n_r → ℝ) (σ₂ : Fin (c - n_r) → ℝ)
      (A_lt_r : Matrix (Fin n_r) (Fin n_r) ℝ)
      (A_lt_12 : Matrix (Fin n_r) (Fin (c - n_r)) ℝ)
      (A_lt_21 : Matrix (Fin (c - n_r)) (Fin n_r) ℝ)
      (A_lt_22 : Matrix (Fin (c - n_r)) (Fin (c - n_r)) ℝ)
      (B_lt_r : Matrix (Fin n_r) p ℝ) (B_lt_2 : Matrix (Fin (c - n_r)) p ℝ)
      (C_lt_r : Matrix m (Fin n_r) ℝ) (C_lt_2 : Matrix m (Fin (c - n_r)) ℝ),
      IsUnit T ∧ Antitone σ_ord ∧ (∀ i, 0 < σ_ord i) ∧
      (Matrix.diagonal σ_ord * Matrix.diagonal σ_ord).charpoly =
        (Matrix.infiniteControllabilityGramian A_lt B_lt *
          Matrix.infiniteControllabilityGramian A_ltᵀ C_ltᵀ).charpoly ∧
      (T * A_lt * T⁻¹).reindex e.symm e.symm =
        Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22 ∧
      (T * B_lt).reindex e.symm (Equiv.refl p) = Matrix.fromRows B_lt_r B_lt_2 ∧
      (C_lt * T⁻¹).reindex (Equiv.refl m) e.symm = Matrix.fromCols C_lt_r C_lt_2 ∧
      transferMatrix (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)
          (Matrix.fromRows B_lt_r B_lt_2) (Matrix.fromCols C_lt_r C_lt_2) =
        transferMatrix A_lt B_lt C_lt ∧
      (∀ i : Fin n_r, σ₁ i = σ_ord ⟨i.1, Nat.lt_of_lt_of_le i.2 hnc⟩) ∧
      (∀ j : Fin (c - n_r), σ₂ j = σ_ord ⟨n_r + j.1, by omega⟩) ∧
      (∀ i, 0 < σ₁ i) ∧ (∀ j, 0 < σ₂ j) ∧
      Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22 *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
            (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)ᵀ =
        -(Matrix.fromRows B_lt_r B_lt_2 * (Matrix.fromRows B_lt_r B_lt_2)ᵀ) ∧
      Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22 +
          (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)ᵀ *
            Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
        -((Matrix.fromCols C_lt_r C_lt_2)ᵀ * Matrix.fromCols C_lt_r C_lt_2) ∧
      let A_Kr := Matrix.fromBlocks A_lt_r 0 0 A_ge
      let B_Kr := Matrix.fromRows B_lt_r B_ge
      let C_Kr := Matrix.fromCols C_lt_r C_ge
      transferMatrix A_Kr B_Kr C_Kr =
        transferMatrix A_lt_r B_lt_r C_lt_r + transferMatrix A_ge B_ge C_ge ∧
      ((∀ i j, σ₁ i ≠ σ₂ j) →
        A_lt_r.IsHurwitzStable ∧
        A_lt_22.IsHurwitzStable ∧
        A_Kr.IsContinuousStabilizable B_Kr ∧
        A_Kr.IsContinuousDetectable C_Kr ∧
        MemRHInf (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) ∧
        hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) ≤
          2 * (Matrix.diagonal σ₂).trace)
  have hG : G (Fintype.card (Fin n₁)) := by
    intro hnr_card
    obtain ⟨e, T, σ_ord, σ₁, σ₂, A_lt_r, A_lt_12, A_lt_21, A_lt_22,
      B_lt_r, B_lt_2, C_lt_r, C_lt_2,
      hT_u, hσ_anti, hσ_ord_pos, hchar_ord, hA_blk, hB_blk, hC_blk, htr_blk,
      hσ₁_eq, hσ₂_eq, hσ₁_pos, hσ₂_pos, hLyapC_blk, hLyapO_blk, hdisj_imp⟩ :=
      algorithm_balanced_truncation (0 : Matrix m p ℝ) hAlt_hurw hAlt_ctrl hAlt_obs n_r hnr_card
    have hmap0 : (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ)) = 0 := by
      ext i j; simp
    have htr_lt : transferMatrix (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)
        (Matrix.fromRows B_lt_r B_lt_2) (Matrix.fromCols C_lt_r C_lt_2) =
        transferMatrix A_lt B_lt C_lt := by
      have h1 : transferMatrix (Matrix.fromBlocks A_lt_r A_lt_12 A_lt_21 A_lt_22)
            (Matrix.fromRows B_lt_r B_lt_2) (Matrix.fromCols C_lt_r C_lt_2) +
            (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ)) =
          transferMatrix A_lt B_lt C_lt + (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ)) :=
        htr_blk
      rwa [hmap0, add_zero, add_zero] at h1
    refine ⟨e, T, σ_ord, σ₁, σ₂, A_lt_r, A_lt_12, A_lt_21, A_lt_22,
      B_lt_r, B_lt_2, C_lt_r, C_lt_2,
      hT_u, hσ_anti, hσ_ord_pos, hchar_ord, hA_blk, hB_blk, hC_blk, htr_lt,
      hσ₁_eq, hσ₂_eq, hσ₁_pos, hσ₂_pos, hLyapC_blk, hLyapO_blk, ?_⟩
    intro A_Kr B_Kr C_Kr
    have hKr_split : transferMatrix A_Kr B_Kr C_Kr =
        transferMatrix A_lt_r B_lt_r C_lt_r + transferMatrix A_ge B_ge C_ge :=
      transferMatrix_fromBlocks_diag A_lt_r A_ge B_lt_r B_ge C_lt_r C_ge
    refine ⟨hKr_split, fun hdisj ↦ ?_⟩
    obtain ⟨hAltr_hurw, hAlt22_hurw, hinf_bd⟩ := hdisj_imp hdisj
    have hK_diff : transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K =
        -(transferMatrix A_lt B_lt C_lt - transferMatrix A_lt_r B_lt_r C_lt_r) := by
      rw [hKr_split, htr_split]
      abel
    have hinf_eq : hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) =
        hInfNorm (transferMatrixWithFeedthrough A_lt B_lt C_lt 0 -
          transferMatrixWithFeedthrough A_lt_r B_lt_r C_lt_r 0) := by
      rw [hK_diff, hInfNorm_neg]
      change hInfNorm (transferMatrix A_lt B_lt C_lt - transferMatrix A_lt_r B_lt_r C_lt_r) =
        hInfNorm ((transferMatrix A_lt B_lt C_lt +
            (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ))) -
          (transferMatrix A_lt_r B_lt_r C_lt_r +
            (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ))))
      rw [hmap0, add_zero, add_zero]
    have hΔ_rhinf : MemRHInf (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) := by
      rw [hK_diff]
      exact memRHInf_neg (memRH2_sub (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAlt_hurw)
        (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAltr_hurw)).memRHInf
    refine ⟨hAltr_hurw, hAlt22_hurw,
      isContinuousStabilizable_fromBlocks_diag_of_hurwitz_left B_lt_r hAltr_hurw
        hAge_ctrl.isContinuousStabilizable,
      isContinuousDetectable_fromBlocks_diag_of_hurwitz_left C_lt_r hAltr_hurw
        hAge_obs.isContinuousDetectable,
      hΔ_rhinf, ?_⟩
    rw [hinf_eq]
    exact hinf_bd
  exact (congrArg G (Fintype.card_fin n₁)).mp hG

/-- **`arxiv.tex` Corollary 1** (`corollary:balanced_truncation_LQG_bound`, multiplicative
threshold `2 ‖(I - G K)⁻¹ G‖_{H_∞} trace(Σ₂) < 1`, handling `X = 0` without reciprocal division):
if a minimal controller `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, decomposes as
`K = K_< + K_≥` into Hurwitz-stable `K_<` and closed-RHP `K_≥`, and `K_{<,r}` is a balanced
truncation of `K_<` with no shared singular values between `Σ₁` and `Σ₂` satisfying
`2 ‖(I - G K)⁻¹ G‖_{H_∞} trace(Σ₂) < 1`, then `K_r := K_{<,r} + K_≥` internally stabilizes
`(A, B, C)` and obeys `J(K_r) ≤ (1 - ‖X‖_{H_∞} ‖Δ‖_{H_∞})⁻² (J(K) + S₁ + S₂)`. -/
theorem corollary_balanced_truncation_LQG_bound_of_mul_lt_one
    {n q n_lt n_ge n_r n_trunc m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype n_lt] [DecidableEq n_lt] [Fintype n_ge] [DecidableEq n_ge]
    [Fintype n_r] [DecidableEq n_r] [Fintype n_trunc] [DecidableEq n_trunc]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_lt : Matrix n_lt n_lt ℝ} {B_lt : Matrix n_lt p ℝ} {C_lt : Matrix m n_lt ℝ}
    {A_ge : Matrix n_ge n_ge ℝ} {B_ge : Matrix n_ge p ℝ} {C_ge : Matrix m n_ge ℝ}
    {A_lt_r : Matrix n_r n_r ℝ} {A_12 : Matrix n_r n_trunc ℝ}
    {A_21 : Matrix n_trunc n_r ℝ} {A_22 : Matrix n_trunc n_trunc ℝ}
    {B_lt_r : Matrix n_r p ℝ} {B_2 : Matrix n_trunc p ℝ}
    {C_lt_r : Matrix m n_r ℝ} {C_2 : Matrix m n_trunc ℝ}
    {σ₁ : n_r → ℝ} {σ₂ : n_trunc → ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_split : transferMatrix A_K B_K C_K =
      transferMatrix A_lt B_lt C_lt + transferMatrix A_ge B_ge C_ge)
    (hAge_ctrl : A_ge.IsControllable B_ge) (hAge_obs : A_ge.IsObservable C_ge)
    (hAlt_eq : transferMatrix A_lt B_lt C_lt =
      transferMatrix (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)
        (Matrix.fromRows B_lt_r B_2) (Matrix.fromCols C_lt_r C_2))
    (hAlt_hurw : (Matrix.fromBlocks A_lt_r A_12 A_21 A_22).IsHurwitzStable)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ j, 0 < σ₂ j) (hdisj : ∀ i j, σ₁ i ≠ σ₂ j)
    (hLyapC : Matrix.fromBlocks A_lt_r A_12 A_21 A_22 *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)ᵀ =
      -(Matrix.fromRows B_lt_r B_2 * (Matrix.fromRows B_lt_r B_2)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A_lt_r A_12 A_21 A_22 +
        (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C_lt_r C_2)ᵀ * Matrix.fromCols C_lt_r C_2))
    (hmul_lt : 2 * hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C) * (Matrix.diagonal σ₂).trace < 1) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let A_Kr := Matrix.fromBlocks A_lt_r 0 0 A_ge
    let B_Kr := Matrix.fromRows B_lt_r B_ge
    let C_Kr := Matrix.fromCols C_lt_r C_ge
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K_r - K
    let S₁ := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
      h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁ + S₂) := by
  have hlem := lemma_truncated_distinct_evals_assumption (0 : Matrix m p ℝ) hAlt_hurw hσ₁ hσ₂
    hdisj hLyapC hLyapO
  have hAltr_hurw : A_lt_r.IsHurwitzStable := hlem.1
  have hKr_stab : (Matrix.fromBlocks A_lt_r 0 0 A_ge).IsContinuousStabilizable
      (Matrix.fromRows B_lt_r B_ge) :=
    isContinuousStabilizable_fromBlocks_diag_of_hurwitz_left B_lt_r hAltr_hurw
      hAge_ctrl.isContinuousStabilizable
  have hKr_det : (Matrix.fromBlocks A_lt_r 0 0 A_ge).IsContinuousDetectable
      (Matrix.fromCols C_lt_r C_ge) :=
    isContinuousDetectable_fromBlocks_diag_of_hurwitz_left C_lt_r hAltr_hurw
      hAge_obs.isContinuousDetectable
  have hKr_split : transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
      (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) =
      transferMatrix A_lt_r B_lt_r C_lt_r + transferMatrix A_ge B_ge C_ge :=
    transferMatrix_fromBlocks_diag A_lt_r A_ge B_lt_r B_ge C_lt_r C_ge
  have hΔ_eq : transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
      (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) - transferMatrix A_K B_K C_K =
      -(transferMatrix (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)
          (Matrix.fromRows B_lt_r B_2) (Matrix.fromCols C_lt_r C_2) -
        transferMatrix A_lt_r B_lt_r C_lt_r) := by
    rw [hKr_split, hK_split, hAlt_eq]
    abel
  have hΔ_rhinf : MemRHInf (transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
      (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) -
      transferMatrix A_K B_K C_K) := by
    rw [hΔ_eq]
    exact memRHInf_neg (memRH2_sub (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAlt_hurw)
      (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAltr_hurw)).memRHInf
  have hΔ_hinf : hInfNorm (transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
      (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) -
      transferMatrix A_K B_K C_K) ≤ 2 * (Matrix.diagonal σ₂).trace := by
    rw [hΔ_eq, hInfNorm_neg]
    have hmap0 : (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ)) = 0 := by
      ext i j; simp
    have h2 : hInfNorm ((transferMatrix (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)
          (Matrix.fromRows B_lt_r B_2) (Matrix.fromCols C_lt_r C_2) +
          (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ))) -
        (transferMatrix A_lt_r B_lt_r C_lt_r +
          (0 : Matrix m p ℝ).map (algebraMap ℝ (RatFunc ℝ)))) ≤
        2 * (Matrix.diagonal σ₂).trace := hlem.2.2
    rw [hmap0, add_zero, add_zero] at h2
    exact h2
  have hX_nn : 0 ≤ hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) := by
    have hX_rhinf : MemRHInf ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C) :=
      (closedLoop_blocks_memRH_of_memRHInf (isStrictlyProper_transferMatrix A B C)
        (isStrictlyProper_transferMatrix A_K B_K C_K)
        (lemma_stability_frequency_forward hstab).2).1.memRHInf
    exact hInfNorm_nonneg hX_rhinf.memRLInf
  have hmul_prod_lt :
      hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ * transferMatrix A B C) *
        hInfNorm (transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
          (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) -
          transferMatrix A_K B_K C_K) < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_hinf hX_nn
    linarith
  exact theorem_stable_K_truncation_result_of_mul_lt_one hstab hKr_stab hKr_det hΔ_rhinf
    hmul_prod_lt

/-- **`arxiv.tex` Corollary 1** (`corollary:balanced_truncation_LQG_bound`):
if a minimal controller `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, decomposes as
`K = K_< + K_≥` into Hurwitz-stable `K_<` and closed-RHP `K_≥`, and `K_{<,r}` is a balanced
truncation of `K_<` with no shared singular values between `Σ₁` and `Σ₂` satisfying
`trace(Σ₂) < 1 / (2 ‖(I - G K)⁻¹ G‖_{H_∞})`, then `K_r := K_{<,r} + K_≥` internally stabilizes
`(A, B, C)` and obeys the LQG performance bound
`J(K_r) ≤ (1 - ‖X‖_{H_∞} ‖Δ‖_{H_∞})⁻² (J(K) + S₁ + S₂)`. -/
theorem corollary_balanced_truncation_LQG_bound
    {n q n_lt n_ge n_r n_trunc m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype n_lt] [DecidableEq n_lt] [Fintype n_ge] [DecidableEq n_ge]
    [Fintype n_r] [DecidableEq n_r] [Fintype n_trunc] [DecidableEq n_trunc]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_lt : Matrix n_lt n_lt ℝ} {B_lt : Matrix n_lt p ℝ} {C_lt : Matrix m n_lt ℝ}
    {A_ge : Matrix n_ge n_ge ℝ} {B_ge : Matrix n_ge p ℝ} {C_ge : Matrix m n_ge ℝ}
    {A_lt_r : Matrix n_r n_r ℝ} {A_12 : Matrix n_r n_trunc ℝ}
    {A_21 : Matrix n_trunc n_r ℝ} {A_22 : Matrix n_trunc n_trunc ℝ}
    {B_lt_r : Matrix n_r p ℝ} {B_2 : Matrix n_trunc p ℝ}
    {C_lt_r : Matrix m n_r ℝ} {C_2 : Matrix m n_trunc ℝ}
    {σ₁ : n_r → ℝ} {σ₂ : n_trunc → ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_split : transferMatrix A_K B_K C_K =
      transferMatrix A_lt B_lt C_lt + transferMatrix A_ge B_ge C_ge)
    (hAge_ctrl : A_ge.IsControllable B_ge) (hAge_obs : A_ge.IsObservable C_ge)
    (hAlt_eq : transferMatrix A_lt B_lt C_lt =
      transferMatrix (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)
        (Matrix.fromRows B_lt_r B_2) (Matrix.fromCols C_lt_r C_2))
    (hAlt_hurw : (Matrix.fromBlocks A_lt_r A_12 A_21 A_22).IsHurwitzStable)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ j, 0 < σ₂ j) (hdisj : ∀ i j, σ₁ i ≠ σ₂ j)
    (hLyapC : Matrix.fromBlocks A_lt_r A_12 A_21 A_22 *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)ᵀ =
      -(Matrix.fromRows B_lt_r B_2 * (Matrix.fromRows B_lt_r B_2)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A_lt_r A_12 A_21 A_22 +
        (Matrix.fromBlocks A_lt_r A_12 A_21 A_22)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C_lt_r C_2)ᵀ * Matrix.fromCols C_lt_r C_2))
    (htrace_lt : (Matrix.diagonal σ₂).trace <
      (2 * hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C))⁻¹) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let A_Kr := Matrix.fromBlocks A_lt_r 0 0 A_ge
    let B_Kr := Matrix.fromRows B_lt_r B_ge
    let C_Kr := Matrix.fromCols C_lt_r C_ge
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K_r - K
    let S₁ := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
      h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁ + S₂) := by
  have htrace_nn : 0 ≤ (Matrix.diagonal σ₂).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    exact Finset.sum_nonneg fun j _ ↦ (hσ₂ j).le
  have h2X_pos : 0 < 2 * hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) := inv_pos.mp (lt_of_le_of_lt htrace_nn htrace_lt)
  have hmul_lt : 2 * hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (Matrix.diagonal σ₂).trace < 1 :=
    (mul_lt_mul_of_pos_left htrace_lt h2X_pos).trans_eq (mul_inv_cancel₀ h2X_pos.ne')
  exact corollary_balanced_truncation_LQG_bound_of_mul_lt_one hstab hK_split hAge_ctrl hAge_obs
    hAlt_eq hAlt_hurw hσ₁ hσ₂ hdisj hLyapC hLyapO hmul_lt

end BalancedAlgorithmsAndCorollary

end Papers.arxiv_2211_16291
