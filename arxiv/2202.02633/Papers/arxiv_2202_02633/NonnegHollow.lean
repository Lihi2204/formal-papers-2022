module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Papers.arxiv_2202_02633.DominatingVertex

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Nonnegative Hollow Realizations, Minimum Hollow Rank of $K_n$, and Balanced Tripartite Graphs

This module formalizes the nonnegative hollow realization results for complete graphs, complete
split graphs, and balanced complete tripartite graphs in Section 4.1 of `arXiv:2202.02633v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2202.02633».jm12_completeGraph` and
  `Papers.«arxiv-2202.02633».jm12_completeSplitGraph`: Theorem 4.7 (`\label{JM12thm}`, `[JM12]`),
  proved constructively by bordered Perron induction for $K_n$ ($n \ge 2$) and twin-splitting
  reduction for $\overline{K_{\ell-1}} \vee K_{n-\ell+1}$ ($n \ge \ell \ge 2$).
- `Papers.«arxiv-2202.02633».jm12_cor_completeGraph`,
  `Papers.«arxiv-2202.02633».jm12_cor_completeSplitGraph`,
  `Papers.«arxiv-2202.02633».minHollowDistinctEigenvalues_completeSplitGraph_le_three`, and
  `Papers.«arxiv-2202.02633».minHollowDistinctEigenvalues_completeSplitGraph_two`: Corollaries
  `\label{JM12cor}`, `\label{JM12cor2}`, and Proposition `\label{split2}`.
- `Papers.«arxiv-2202.02633».sqDiffMatrix`: the squared-difference matrix $T_n$, with
  `rank_sqDiffMatrix`, `minHollowRank_top_eq_three`, `eigenvalueMultiplicity_zero_sqDiffMatrix`,
  and `symmSpectrum_sqDiffMatrix` establishing $\mathrm{mr}_0(K_n) = 3$ and the exact sign
  signature of $\mathrm{spec}(T_n)$ for $n \ge 3$.
- `Papers.«arxiv-2202.02633».mem_hollowOrderedMultiplicityLists_completeEquipartiteGraph_three`
  and `Papers.«arxiv-2202.02633».minHollowDistinctEigenvalues_completeEquipartiteGraph_three`:
  Proposition 4.11 realizing $(r, 2r)$ and $(2r, r)$ and showing $q_0(K_{r,r,r}) = 2$ for
  $r \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Section 4.1
(`main.tex`, lines 691--742): Theorem `\label{JM12thm}`, Corollaries `\label{JM12cor}` and
`\label{JM12cor2}`, Proposition `\label{split2}`, the $T_n$ minimum hollow rank analysis at line
715, and Proposition 4.11 (`K_{r,r,r}`) at lines 726--742.

## Formalization notes

- **Proposition 4.11 (`main.tex`, line 726)**: States the hypothesis as `$k \ge 1$` while the
  conclusion uses `$r$`; formalized cleanly with `r ≥ 1` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Shared Multiset and Orthogonal Matrix Helpers -/

section Helpers

private lemma multiset_map_val_eq_sum {α β : Type*} (s : Finset α) (g : α → β) :
    s.val.map g = ∑ i ∈ s, ({g i} : Multiset β) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x t hx ih =>
    rw [Finset.insert_val_of_notMem hx, Multiset.map_cons, Finset.sum_insert hx, ih]; rfl

private lemma multiset_map_fin_add {a b : ℕ} (f : Fin (a + b) → ℝ) :
    Finset.univ.val.map f =
      Finset.univ.val.map (fun i : Fin a ↦ f (Fin.castAdd b i)) +
        Finset.univ.val.map (fun i : Fin b ↦ f (Fin.natAdd a i)) := by
  rw [multiset_map_val_eq_sum, Fin.sum_univ_add, multiset_map_val_eq_sum,
    multiset_map_val_eq_sum]

private lemma multiset_map_fin_succ {a : ℕ} (f : Fin (a + 1) → ℝ) :
    Finset.univ.val.map f = {f 0} + Finset.univ.val.map (fun i : Fin a ↦ f i.succ) := by
  rw [multiset_map_val_eq_sum, Fin.sum_univ_succ, multiset_map_val_eq_sum]

private lemma multiset_map_fin_castSucc {a : ℕ} (f : Fin (a + 1) → ℝ) :
    Finset.univ.val.map f =
      Finset.univ.val.map (fun i : Fin a ↦ f i.castSucc) + {f (Fin.last a)} := by
  rw [multiset_map_val_eq_sum, Fin.sum_univ_castSucc, multiset_map_val_eq_sum]

private lemma orthoMatrix_transpose_mul_self {m : ℕ} {q : Fin m → EuclideanSpace ℝ (Fin m)}
    (hq : Orthonormal ℝ q) :
    (Matrix.of fun i j ↦ (q j).ofLp i)ᵀ * (Matrix.of fun i j ↦ (q j).ofLp i) = 1 := by
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply, ← (orthonormal_iff_ite.mp hq) j₁ j₂]
  simp only [Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma orthoMatrix_transpose_mulVec {m : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin m))
    (v : Fin m → ℝ) (j : Fin m) :
    ((Matrix.of fun i k ↦ (q k).ofLp i)ᵀ *ᵥ v) j = ⟪q j, WithLp.toLp 2 v⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma exists_orthogonal_mulVec_eq_single {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ}
    (hu : u ⬝ᵥ u = 1) :
    ∃ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 ∧ Qᵀ *ᵥ u = Pi.single ⟨0, hk⟩ 1 := by
  let uE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u
  let j₀ : Fin k := ⟨0, hk⟩
  let c₀ : Fin k → EuclideanSpace ℝ (Fin k) := fun j ↦ if j = j₀ then uE else 0
  have hc₀ : Orthonormal ℝ (({j₀} : Set (Fin k)).domRestrict c₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    simp only [Set.mem_singleton_iff] at hj₁ hj₂; subst hj₁ hj₂
    simp only [Set.domRestrict_apply, c₀, ↓reduceIte]
    change u ⬝ᵥ u = 1; exact hu
  obtain ⟨c, hc⟩ := hc₀.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hcj₀ : c j₀ = uE := by simpa [c₀] using hc j₀ (Set.mem_singleton j₀)
  refine ⟨Matrix.of fun i j ↦ (c j).ofLp i, orthoMatrix_transpose_mul_self c.orthonormal, ?_⟩
  ext j
  rw [orthoMatrix_transpose_mulVec]
  change ⟪c j, uE⟫_ℝ = (Pi.single j₀ (1 : ℝ) : Fin k → ℝ) j
  rw [← hcj₀, (orthonormal_iff_ite.mp c.orthonormal) j j₀, Pi.single_apply, eq_comm]

private lemma eq_zero_of_rank_eq_zero {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.rank = 0) : M = 0 := by
  classical
  ext i j
  have hmem : M.mulVecLin (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (V → ℝ)) :=
    (Submodule.finrank_eq_zero.mp hM) ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)
  rw [Submodule.mem_bot] at hmem
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hmem i

end Helpers

/-! ### 1. Theorem 4.7 (`[JM12]`) for Complete Graphs and Complete Split Graphs -/

section JM12

private lemma isIrreducible_of_offDiag_pos {n : ℕ} (hn : 2 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ C i j)
    (hpos : ∀ i j, i ≠ j → 0 < C i j) : C.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · let l : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hil : i ≠ l := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [l] at hv
      split_ifs at hv with hi0 <;> simp at hv <;> omega
    refine ⟨2, by norm_num, ?_⟩
    rw [pow_two, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (hpos i l hil) (hpos l i hil.symm))
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hnn i k) (hnn k i)) (Finset.mem_univ l))
  · exact ⟨1, one_pos, by simpa using hpos i j hij⟩

private lemma exists_positive_perron_eigenvector {m : ℕ} (hm : 2 ≤ m)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : C ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin m)) ℝ)
    (hnn : ∀ i j, 0 ≤ C i j) (hpos : ∀ i j, i ≠ j → 0 < C i j)
    {lam' : Fin m → ℝ} (hneg' : ∀ j : Fin m, j.1 < m - 1 → lam' j < 0)
    (hpos' : 0 < lam' ⟨m - 1, by omega⟩) (hspecC : symmSpectrum C = Finset.univ.val.map lam') :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ w ⬝ᵥ w = 1 ∧ C *ᵥ w = lam' ⟨m - 1, by omega⟩ • w := by
  have hC_sym : C.IsSymm := (mem_hollowSymmPattern_iff.mp hC).1.1
  have hC_herm := isHermitian_of_isSymm hC_sym
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w, hw_pos, hw_norm, hw_eig⟩ :=
    Matrix.exists_unit_perronVec (isIrreducible_of_offDiag_pos hm hnn hpos)
  have hmax_le : ∀ i : Fin m, hC_herm.eigenvalues i ≤ lam' ⟨m - 1, by omega⟩ := fun i ↦ by
    have hmem : hC_herm.eigenvalues i ∈ symmSpectrum C := by
      rw [symmSpectrum_eq_map_eigenvalues hC_sym]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [hspecC, Multiset.mem_map] at hmem; obtain ⟨j, _, hj⟩ := hmem; rw [← hj]
    by_cases hlt : j.1 < m - 1
    · exact (hneg' j hlt).le.trans hpos'.le
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  have hex : ∃ i : Fin m, hC_herm.eigenvalues i = lam' ⟨m - 1, by omega⟩ := by
    have hmem : lam' ⟨m - 1, by omega⟩ ∈ symmSpectrum C := by
      rw [hspecC]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))
    rw [symmSpectrum_eq_map_eigenvalues hC_sym, Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem; exact ⟨i, hi⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty hC_herm.eigenvalues =
      lam' ⟨m - 1, by omega⟩ := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hmax_le i) ?_
    obtain ⟨i, hi⟩ := hex; exact hi ▸ Finset.le_sup' hC_herm.eigenvalues (Finset.mem_univ i)
  have hpr : perronRoot C = lam' ⟨m - 1, by omega⟩ := by
    rw [hC_herm.perronRoot_eq_sup'_eigenvalues hnn, hsup]
  exact ⟨w, hw_pos, hw_norm, hpr ▸ hw_eig⟩

private lemma symmSpectrum_two_by_two_offdiag (a b μ t : ℝ)
    (hsum : a + b = μ) (hsq : t ^ 2 = -a * b) :
    symmSpectrum (!![0, t; t, μ] : Matrix (Fin 2) (Fin 2) ℝ) = {a, b} := by
  have hcp : (!![0, t; t, μ] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, zero_sub, mul_neg, neg_mul,
      sub_neg_eq_add]
    rw [← map_mul, ← sq, hsq, ← hsum]
    simp only [map_add, map_neg, map_mul, map_zero]
    ring
  rw [symmSpectrum_eq_charpoly_roots, hcp,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma symmSpectrum_border_step {m : ℕ} (hm : 2 ≤ m)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC_sym : C.IsSymm)
    {w : Fin m → ℝ} (hw_norm : w ⬝ᵥ w = 1) {μ : ℝ} (hw_eig : C *ᵥ w = μ • w)
    {S_mid : Multiset ℝ} (hμ_not : μ ∉ S_mid)
    (hspecC : symmSpectrum C = {μ} + S_mid) {a b : ℝ} (hsum_ab : a + b = μ)
    {t : ℝ} (ht_sq : t ^ 2 = -a * b) :
    symmSpectrum (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.replicateRow (Fin 1) (t • w))
      (Matrix.replicateCol (Fin 1) (t • w)) C) = {a, b} + S_mid := by
  let hC_herm := isHermitian_of_isSymm hC_sym
  let b_eig := hC_herm.eigenvectorBasis
  have hμ_mem : μ ∈ symmSpectrum C := by rw [hspecC]; simp
  rw [symmSpectrum_eq_map_eigenvalues hC_sym, Multiset.mem_map] at hμ_mem
  obtain ⟨i₀, _, hi₀⟩ := hμ_mem
  have hcount1 : (symmSpectrum C).count μ = 1 := by
    rw [hspecC, Multiset.count_add, Multiset.count_singleton_self,
      Multiset.count_eq_zero.mpr hμ_not, add_zero]
  have hi₀_uniq : ∀ i : Fin m, i ≠ i₀ → hC_herm.eigenvalues i ≠ μ := fun i hne heq ↦ by
    rw [symmSpectrum_eq_map_eigenvalues hC_sym, Multiset.count_map, ← Finset.filter_val,
      Finset.card_val] at hcount1
    have hsub : ({i, i₀} : Finset (Fin m)) ⊆
        Finset.univ.filter fun j ↦ μ = hC_herm.eigenvalues j := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [heq, hi₀]
    have := (Finset.card_pair hne).symm.trans_le ((Finset.card_le_card hsub).trans_eq hcount1)
    omega
  let wE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 w
  have hw_ortho : ∀ i : Fin m, i ≠ i₀ → ⟪b_eig i, wE⟫_ℝ = 0 := fun i hne ↦ by
    have hEq : hC_herm.eigenvalues i * ⟪b_eig i, wE⟫_ℝ = μ * ⟪b_eig i, wE⟫_ℝ := by
      calc hC_herm.eigenvalues i * ⟪b_eig i, wE⟫_ℝ
          = ⟪hC_herm.eigenvalues i • b_eig i, wE⟫_ℝ := (real_inner_smul_left _ _ _).symm
        _ = ⟪C.toEuclideanLin (b_eig i), wE⟫_ℝ := by
            congr 1; ext k; exact (congrFun (hC_herm.mulVec_eigenvectorBasis i) k).symm
        _ = ⟪b_eig i, C.toEuclideanLin wE⟫_ℝ := (isSymmetric_toEuclideanLin_iff.mpr hC_herm) _ _
        _ = ⟪b_eig i, μ • wE⟫_ℝ := by congr 1; ext k; exact congrFun hw_eig k
        _ = μ * ⟪b_eig i, wE⟫_ℝ := real_inner_smul_right _ _ _
    exact (mul_eq_zero.mp (by linarith : (hC_herm.eigenvalues i - μ) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (hi₀_uniq i hne))
  let j₀ : Fin m := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap j₀ i₀
  let q : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦ if j = j₀ then wE else b_eig (σ j)
  have hσ_ne : ∀ j : Fin m, j ≠ j₀ → σ j ≠ i₀ := fun j hj h ↦
    hj (σ.injective (h.trans (Equiv.swap_apply_left j₀ i₀).symm))
  have hq_ortho : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
    · subst h1 h2; simp only [q, ↓reduceIte]; change w ⬝ᵥ w = 1; exact hw_norm
    · subst h1; simp only [q, ↓reduceIte, h2]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h2), real_inner_comm]
      exact hw_ortho (σ j₂) (hσ_ne j₂ h2)
    · subst h2; simp only [q, ↓reduceIte, h1]; exact hw_ortho (σ j₁) (hσ_ne j₁ h1)
    · simp only [q, h1, h2, ↓reduceIte]
      simpa only [σ.injective.eq_iff] using
        (orthonormal_iff_ite.mp b_eig.orthonormal) (σ j₁) (σ j₂)
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (q j).ofLp i
  have hQ_orth : Qᵀ * Q = 1 := orthoMatrix_transpose_mul_self hq_ortho
  have hQ_w : Qᵀ *ᵥ w = Pi.single j₀ 1 := by
    ext j; rw [orthoMatrix_transpose_mulVec, Pi.single_apply]
    by_cases hj : j = j₀
    · subst hj; simp only [q, ↓reduceIte]; change w ⬝ᵥ w = 1; exact hw_norm
    · simp only [q, hj, ↓reduceIte]; exact hw_ortho (σ j) (hσ_ne j hj)
  let d : Fin m → ℝ := fun j ↦ hC_herm.eigenvalues (σ j)
  have hCQ : C * Q = Q * Matrix.diagonal d := by
    ext i j; rw [Matrix.mul_diagonal]; change (C *ᵥ (fun k ↦ Q k j)) i = Q i j * d j
    by_cases hj : j = j₀
    · subst hj
      have hcol : (fun k ↦ Q k j₀) = w := funext fun k ↦ by simp [Q, q, wE]
      rw [hcol, hw_eig, show d j₀ = μ by simp [d, σ, hi₀], Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    · have hcol : (fun k ↦ Q k j) = ⇑(b_eig (σ j)) := funext fun k ↦ by simp [Q, q, hj]
      rw [hcol, hC_herm.mulVec_eigenvectorBasis (σ j), Pi.smul_apply, smul_eq_mul, mul_comm]
      simp [Q, q, hj, d, b_eig]
  have hQCQ : Qᵀ * C * Q = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, hCQ, ← Matrix.mul_assoc, hQ_orth, Matrix.one_mul]
  let B₀ : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 0 (Matrix.replicateRow (Fin 1) (t • w))
      (Matrix.replicateCol (Fin 1) (t • w)) C
  have hB₀_sym : B₀.IsSymm := by
    ext (i | i) (j | j) <;>
      [simp [B₀]; simp [B₀]; simp [B₀]; simpa [B₀] using hC_sym.apply i j]
  let U : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := Matrix.fromBlocks 1 0 0 Q
  have hU_orth : Uᵀ * U = 1 := by
    simp [U, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hQ_orth,
      ← Matrix.fromBlocks_one]
  have h12 : Matrix.replicateRow (Fin 1) (t • w) * Q =
      Matrix.replicateRow (Fin 1) (Pi.single j₀ t) := by
    ext i j
    have : (Matrix.replicateRow (Fin 1) (t • w) * Q) i j = (Qᵀ *ᵥ (t • w)) j := by
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [this, Matrix.mulVec_smul, hQ_w]; simp [Pi.single_apply]
  have h21 : Qᵀ * Matrix.replicateCol (Fin 1) (t • w) =
      Matrix.replicateCol (Fin 1) (Pi.single j₀ t) := by
    have htr : ∀ v : Fin m → ℝ,
        Matrix.replicateCol (Fin 1) v = (Matrix.replicateRow (Fin 1) v)ᵀ := fun _ ↦ by
      ext i j; rfl
    rw [htr, htr, ← Matrix.transpose_mul, h12]
  have hU_conj : Uᵀ * B₀ * U = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.replicateRow (Fin 1) (Pi.single j₀ t))
      (Matrix.replicateCol (Fin 1) (Pi.single j₀ t)) (Matrix.diagonal d) := by
    simp only [U, B₀, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, h12, h21, hQCQ]
  let e : Fin 2 ⊕ Fin (m - 1) ≃ Fin 1 ⊕ Fin m :=
    { toFun := Sum.elim (fun a : Fin 2 ↦ if a = 0 then Sum.inl 0 else Sum.inr j₀)
        (fun k ↦ Sum.inr ⟨k.1 + 1, by omega⟩)
      invFun := Sum.elim (fun _ ↦ Sum.inl 0)
        (fun j ↦ if h : j.1 = 0 then Sum.inl 1 else Sum.inr ⟨j.1 - 1, by omega⟩)
      left_inv := by rintro (a | k) <;> [fin_cases a <;> simp [j₀]; simp]
      right_inv := by
        rintro (a | j)
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · by_cases hj : j.1 = 0
          · simp only [Sum.elim_inr, hj, ↓reduceDIte, Sum.elim_inl, one_ne_zero, ↓reduceIte]
            exact congrArg Sum.inr (Fin.ext (by dsimp [j₀]; omega))
          · simp only [Sum.elim_inr, hj, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let d_rest : Fin (m - 1) → ℝ := fun k ↦ d ⟨k.1 + 1, by omega⟩
  have hsub_eq : (Uᵀ * B₀ * U).submatrix e e =
      Matrix.fromBlocks (!![0, t; t, μ] : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        (Matrix.diagonal d_rest) := by
    rw [hU_conj]; ext (a | k₁) (b | k₂)
    · fin_cases a <;> fin_cases b <;> simp [e, d, σ, hi₀, j₀]
    · fin_cases a <;> simp [e, j₀]
    · fin_cases b <;> simp [e, j₀]
    · have hk_eq : (⟨k₁.1 + 1, by omega⟩ : Fin m) = ⟨k₂.1 + 1, by omega⟩ ↔ k₁ = k₂ := by
        simp [Fin.ext_iff]
      simp [e, d_rest]; simp only [Matrix.diagonal_apply, hk_eq]
  have hd_rest_spec : Finset.univ.val.map d_rest = S_mid := by
    let e_d : Fin (1 + (m - 1)) ≃ Fin m := finCongr (by omega)
    have hmap_d : Finset.univ.val.map d = {μ} + Finset.univ.val.map d_rest := by
      have hperm : Finset.univ.val =
          (Finset.univ : Finset (Fin (1 + (m - 1)))).val.map e_d :=
        (congrArg Finset.val (Finset.map_univ_equiv e_d)).symm
      rw [hperm, Multiset.map_map, multiset_map_fin_add]
      congr 1
      · rw [multiset_map_val_eq_sum, Fin.sum_univ_one]
        have h0 : e_d (Fin.castAdd (m - 1) 0) = j₀ := Fin.ext rfl
        simp [Function.comp_apply, h0, d, σ, hi₀]
      · refine Multiset.map_congr rfl fun k _ ↦ ?_
        have hk : e_d (Fin.natAdd 1 k) = ⟨k.1 + 1, by omega⟩ :=
          Fin.ext (by simp [e_d, Nat.add_comm])
        simp [Function.comp_apply, hk, d_rest]
    have hmap_perm : Finset.univ.val.map d = symmSpectrum C := by
      have hperm : Finset.univ.val.map σ = (Finset.univ : Finset (Fin m)).val :=
        congrArg Finset.val (Finset.map_univ_equiv σ)
      rw [symmSpectrum_eq_map_eigenvalues hC_sym]; conv_rhs => rw [← hperm, Multiset.map_map]
      rfl
    rw [hmap_d, hspecC] at hmap_perm; exact add_left_cancel hmap_perm
  calc symmSpectrum B₀
      = symmSpectrum (Uᵀ * B₀ * U) := (symmSpectrum_conj_of_orthogonal hB₀_sym hU_orth).symm
    _ = symmSpectrum ((Uᵀ * B₀ * U).submatrix e e) := (symmSpectrum_submatrix_equiv e _).symm
    _ = symmSpectrum (!![0, t; t, μ] : Matrix (Fin 2) (Fin 2) ℝ) +
          symmSpectrum (Matrix.diagonal d_rest) := by rw [hsub_eq, symmSpectrum_fromBlocks_zero]
    _ = {a, b} + S_mid := by
        rw [symmSpectrum_two_by_two_offdiag a b μ t hsum_ab ht_sq, symmSpectrum_diagonal,
          hd_rest_spec]

/-- **Theorem 4.7 (`\label{JM12thm}`, complete-graph case `[JM12]`)**: For $n \ge 2$ and real
numbers $\lambda_0 \le \dots \le \lambda_{n-2} < 0 < \lambda_{n-1}$ summing to zero, there exists
an entrywise nonnegative matrix `A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin n)) ℝ` with strictly
positive off-diagonal entries and `symmSpectrum A = Finset.univ.val.map lam`. -/
theorem jm12_completeGraph {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ) (hmono : Monotone lam)
    (hneg : ∀ i : Fin n, i.1 < n - 1 → lam i < 0) (hpos : 0 < lam ⟨n - 1, by omega⟩)
    (hsum : ∑ i : Fin n, lam i = 0) :
    ∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin n)) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, i ≠ j → 0 < A i j) ∧
        symmSpectrum A = Finset.univ.val.map lam := by
  induction n, hn using Nat.le_induction with
  | base =>
    let r : ℝ := lam 1
    have h0_eq : lam 0 = -r := by
      have hs := hsum; rw [Fin.sum_univ_two] at hs; change lam 0 + r = 0 at hs; linarith
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, r; r, 0]
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · rw [mem_hollowSymmPattern_top_iff, isHollow_iff]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
        fun i ↦ by fin_cases i <;> simp [A],
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hpos.ne'⟩
    · intro i j; fin_cases i <;> fin_cases j <;>
        [simp [A]; exact hpos.le; exact hpos.le; simp [A]]
    · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hpos
    · rw [symmSpectrum_two_by_two_offdiag (-r) r 0 r (by ring) (by ring), Fin.univ_val_map,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, h0_eq]
      rfl
  | succ m hm ih =>
    let μ : ℝ := -(∑ j : Fin (m - 1), lam ⟨j.1 + 1, by omega⟩)
    have hμ_pos : 0 < μ := by
      have hne : (Finset.univ : Finset (Fin (m - 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hneg_sum : ∑ j : Fin (m - 1), lam ⟨j.1 + 1, by omega⟩ < 0 :=
        Finset.sum_neg (fun j _ ↦ hneg ⟨j.1 + 1, by omega⟩ (by simp; omega)) hne
      linarith
    let lam' : Fin m → ℝ := fun j ↦ if h : j.1 < m - 1 then lam ⟨j.1 + 1, by omega⟩ else μ
    have hmono' : Monotone lam' := fun i j hij ↦ by
      dsimp only [lam']; split_ifs with hi hj hj
      · exact hmono (by simp only [Fin.le_def]; omega)
      · exact (hneg ⟨i.1 + 1, by omega⟩ (by simp; omega)).le.trans hμ_pos.le
      · have hij' : i.1 ≤ j.1 := hij; omega
      · exact le_rfl
    have hneg' : ∀ j : Fin m, j.1 < m - 1 → lam' j < 0 := fun j hj ↦ by
      dsimp only [lam']; rw [dite_eq_left hj]; exact hneg ⟨j.1 + 1, by omega⟩ (by simp; omega)
    have hpos' : 0 < lam' ⟨m - 1, by omega⟩ := by
      dsimp only [lam']; rw [dite_eq_right (by omega)]; exact hμ_pos
    let e_m : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
    have hsum' : ∑ j : Fin m, lam' j = 0 := by
      rw [← Equiv.sum_comp e_m, Fin.sum_univ_castSucc]
      have h1 : (∑ j : Fin (m - 1), lam' (e_m j.castSucc)) =
          ∑ j : Fin (m - 1), lam ⟨j.1 + 1, by omega⟩ := Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [lam']; rw [dite_eq_left (by simp [e_m])]; rfl
      have h2 : lam' (e_m (Fin.last (m - 1))) = μ := by
        dsimp only [lam']; rw [dite_eq_right (by simp [e_m])]
      rw [h1, h2]; ring
    obtain ⟨C, hC, hC_nn, hC_pos, hspecC⟩ := ih lam' hmono' hneg' hpos' hsum'
    have hC_sym : C.IsSymm := (mem_hollowSymmPattern_iff.mp hC).1.1
    have hC_hol : IsHollow C := (mem_hollowSymmPattern_iff.mp hC).2
    obtain ⟨w, hw_pos, hw_norm, hw_eig⟩ :=
      exists_positive_perron_eigenvector hm hC hC_nn hC_pos hneg' hpos' hspecC
    have hw_eig' : C *ᵥ w = μ • w := by simpa [lam'] using hw_eig
    have hlam0_neg : lam 0 < 0 := hneg 0 (by simp; omega)
    have hlam_sum : lam 0 + lam ⟨m, by omega⟩ = μ := by
      have hs := hsum
      rw [Fin.sum_univ_succ, ← Equiv.sum_comp e_m, Fin.sum_univ_castSucc] at hs
      have hmid : (∑ j : Fin (m - 1), lam (e_m j.castSucc).succ) =
          ∑ j : Fin (m - 1), lam ⟨j.1 + 1, by omega⟩ := rfl
      have hlast : (e_m (Fin.last (m - 1))).succ = ⟨m, by omega⟩ :=
        Fin.ext (by simp [e_m]; omega)
      rw [hmid, hlast] at hs; dsimp only [μ]; linarith
    let t : ℝ := Real.sqrt (-lam 0 * lam ⟨m, by omega⟩)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr hlam0_neg) hpos)
    have ht_sq : t ^ 2 = -lam 0 * lam ⟨m, by omega⟩ :=
      Real.sq_sqrt (mul_pos (neg_pos.mpr hlam0_neg) hpos).le
    let B₀ : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      Matrix.fromBlocks 0 (Matrix.replicateRow (Fin 1) (t • w))
        (Matrix.replicateCol (Fin 1) (t • w)) C
    let e₀ : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := by rintro (a | j) <;> [exact congrArg Sum.inl (Subsingleton.elim _ _); simp]
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := B₀.reindex e₀ e₀
    have hB₀_sym : B₀.IsSymm := by
      ext (i | i) (j | j) <;>
        [simp [B₀]; simp [B₀]; simp [B₀]; simpa [B₀] using hC_sym.apply i j]
    have hB₀_hol : IsHollow B₀ := IsHollow.fromBlocks IsHollow.zero _ _ hC_hol
    have hB₀_pos : ∀ x y : Fin 1 ⊕ Fin m, x ≠ y → 0 < B₀ x y := by
      rintro (i | i) (j | j) hxy <;>
        [exact (hxy (congrArg Sum.inl (Subsingleton.elim i j))).elim;
          simp [B₀, mul_pos ht_pos (hw_pos j)]; simp [B₀, mul_pos ht_pos (hw_pos i)];
          exact hC_pos i j (fun h ↦ hxy (congrArg Sum.inr h))]
    have hB₀_nn : ∀ x y : Fin 1 ⊕ Fin m, 0 ≤ B₀ x y := fun x y ↦
      (eq_or_ne x y).elim (by rintro rfl; exact (isHollow_iff.mp hB₀_hol x).ge)
        (fun h ↦ (hB₀_pos x y h).le)
    refine ⟨A, ?_, fun i j ↦ hB₀_nn _ _,
        fun i j hij ↦ hB₀_pos _ _ (e₀.symm.injective.ne hij), ?_⟩
    · rw [mem_hollowSymmPattern_top_iff]
      exact ⟨hB₀_sym.submatrix e₀.symm, hB₀_hol.submatrix e₀.symm,
        fun i j hij ↦ (hB₀_pos _ _ (e₀.symm.injective.ne hij)).ne'⟩
    · let S_mid : Multiset ℝ :=
        Finset.univ.val.map fun j : Fin (m - 1) ↦ lam ⟨j.1 + 1, by omega⟩
      have hμ_not : μ ∉ S_mid := fun hm_mem ↦ by
        rw [Multiset.mem_map] at hm_mem; obtain ⟨j, _, hj⟩ := hm_mem
        have := hneg ⟨j.1 + 1, by omega⟩ (by simp; omega); linarith
      have hperm_m : Finset.univ.val =
          (Finset.univ : Finset (Fin ((m - 1) + 1))).val.map e_m :=
        (congrArg Finset.val (Finset.map_univ_equiv e_m)).symm
      have hspecC' : symmSpectrum C = {μ} + S_mid := by
        rw [hspecC, hperm_m, Multiset.map_map, multiset_map_fin_castSucc, add_comm]
        have hlast : (lam' ∘ e_m) (Fin.last (m - 1)) = μ := by
          dsimp only [Function.comp_apply, lam']; rw [dite_eq_right (by simp [e_m])]
        rw [hlast]; congr 1
        refine Multiset.map_congr rfl fun j _ ↦ ?_
        dsimp only [Function.comp_apply, lam']; rw [dite_eq_left (by simp [e_m])]; rfl
      have hlam_map : Finset.univ.val.map lam = {lam 0, lam ⟨m, by omega⟩} + S_mid := by
        rw [multiset_map_fin_succ]
        have hsucc : Finset.univ.val.map (fun j : Fin m ↦ lam j.succ) =
            S_mid + {lam ⟨m, by omega⟩} := by
          rw [hperm_m, Multiset.map_map, multiset_map_fin_castSucc]
          congr 2
          rw [Function.comp_apply, show (e_m (Fin.last (m - 1))).succ = ⟨m, by omega⟩ from
            Fin.ext (by dsimp [e_m]; omega)]
        rw [show ({lam 0, lam ⟨m, by omega⟩} : Multiset ℝ) =
          {lam 0} + {lam ⟨m, by omega⟩} from rfl, hsucc]
        abel
      rw [show symmSpectrum A = symmSpectrum B₀ from symmSpectrum_reindex e₀ B₀,
        symmSpectrum_border_step hm hC_sym hw_norm hw_eig' hμ_not hspecC' hlam_sum ht_sq,
        hlam_map]

/-- **Theorem 4.7 (`\label{JM12thm}`, complete-split case `[JM12]`)**: For $n \ge \ell \ge 2$ and
real numbers $\lambda_0 \le \dots \le \lambda_{n-\ell} < \lambda_{n-\ell+1} = \dots =
\lambda_{n-2} = 0 < \lambda_{n-1}$ summing to zero, there exists an entrywise nonnegative matrix
`A ∈ hollowSymmPattern ((⊥ : SimpleGraph (Fin (l - 1))).join
(⊤ : SimpleGraph (Fin (n - l + 1)))) ℝ` with `symmSpectrum A = Finset.univ.val.map lam`. -/
theorem jm12_completeSplitGraph {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) (lam : Fin n → ℝ)
    (hmono : Monotone lam) (hneg : ∀ i : Fin n, i.1 ≤ n - l → lam i < 0)
    (hzero : ∀ i : Fin n, n - l + 1 ≤ i.1 → i.1 < n - 1 → lam i = 0)
    (hpos : 0 < lam ⟨n - 1, by omega⟩) (hsum : ∑ i : Fin n, lam i = 0) :
    ∃ A ∈ hollowSymmPattern
        ((⊥ : SimpleGraph (Fin (l - 1))).join (⊤ : SimpleGraph (Fin (n - l + 1)))) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ symmSpectrum A = Finset.univ.val.map lam := by
  let m : ℕ := n - l + 2
  have hm : 2 ≤ m := by omega
  let mu : Fin m → ℝ := fun j ↦
    if h : j.1 < m - 1 then lam ⟨j.1, by omega⟩ else lam ⟨n - 1, by omega⟩
  have hmono_mu : Monotone mu := fun i j hij ↦ by
    dsimp only [mu]; split_ifs with hi hj hj
    · exact hmono hij
    · exact hmono (by simp only [Fin.le_def]; omega)
    · have hij' : i.1 ≤ j.1 := hij; omega
    · exact le_rfl
  have hneg_mu : ∀ j : Fin m, j.1 < m - 1 → mu j < 0 := fun j hj ↦ by
    dsimp only [mu]; rw [dite_eq_left hj]; exact hneg ⟨j.1, by omega⟩ (by simp; omega)
  have hpos_mu : 0 < mu ⟨m - 1, by omega⟩ := by
    dsimp only [mu]; rw [dite_eq_right (by omega)]; exact hpos
  let e_m : Fin ((n - l + 1) + 1) ≃ Fin m := finCongr (by omega)
  let e_n : Fin ((n - l + 1) + ((l - 2) + 1)) ≃ Fin n := finCongr (by omega)
  have hmu_map : Finset.univ.val.map mu =
      Finset.univ.val.map (fun j : Fin (n - l + 1) ↦ lam ⟨j.1, by omega⟩) +
        {lam ⟨n - 1, by omega⟩} := by
    have hperm : Finset.univ.val = (Finset.univ : Finset (Fin ((n - l + 1) + 1))).val.map e_m :=
      (congrArg Finset.val (Finset.map_univ_equiv e_m)).symm
    rw [hperm, Multiset.map_map, multiset_map_fin_castSucc]; congr 1
    · refine Multiset.map_congr rfl fun j _ ↦ ?_
      dsimp only [Function.comp_apply, mu]; rw [dite_eq_left (by simp [e_m, m]; omega)]; rfl
    · dsimp only [Function.comp_apply, mu]; rw [dite_eq_right (by simp [e_m, m])]
  have hlam_map : Finset.univ.val.map lam =
      Multiset.replicate (l - 2) 0 +
        (Finset.univ.val.map (fun j : Fin (n - l + 1) ↦ lam ⟨j.1, by omega⟩) +
          {lam ⟨n - 1, by omega⟩}) := by
    have hperm : Finset.univ.val =
        (Finset.univ : Finset (Fin ((n - l + 1) + ((l - 2) + 1)))).val.map e_n :=
      (congrArg Finset.val (Finset.map_univ_equiv e_n)).symm
    rw [hperm, Multiset.map_map, multiset_map_fin_add]
    conv_lhs => arg 2; rw [multiset_map_fin_castSucc]
    have h1 : Finset.univ.val.map
          (fun j : Fin (n - l + 1) ↦ (lam ∘ e_n) (Fin.castAdd ((l - 2) + 1) j)) =
        Finset.univ.val.map (fun j : Fin (n - l + 1) ↦ lam ⟨j.1, by omega⟩) :=
      Multiset.map_congr rfl fun j _ ↦ rfl
    have h2 : Finset.univ.val.map
          (fun j : Fin (l - 2) ↦ (lam ∘ e_n) (Fin.natAdd (n - l + 1) j.castSucc)) =
        Multiset.replicate (l - 2) 0 := by
      have hz : ∀ j : Fin (l - 2),
          (lam ∘ e_n) (Fin.natAdd (n - l + 1) j.castSucc) = 0 := fun j ↦
        hzero _ (by simp [e_n]) (by simp [e_n]; omega)
      rw [Multiset.map_congr rfl fun j _ ↦ hz j, Multiset.map_const', ← Finset.card_def,
        Finset.card_univ, Fintype.card_fin]
    have h3 : (lam ∘ e_n) (Fin.natAdd (n - l + 1) (Fin.last (l - 2))) =
        lam ⟨n - 1, by omega⟩ := congrArg lam (Fin.ext (by simp [e_n]; omega))
    rw [h1, h2, h3]; abel
  have hsum_mu : ∑ j : Fin m, mu j = 0 := by
    have hs : (Finset.univ.val.map lam).sum = 0 :=
      (Finset.sum_eq_multiset_sum Finset.univ lam).symm.trans hsum
    rw [hlam_map, Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, zero_add] at hs
    rwa [Finset.sum_eq_multiset_sum, hmu_map]
  obtain ⟨B, hB, hB_nn, hB_pos, hspecB⟩ :=
    jm12_completeGraph hm mu hmono_mu hneg_mu hpos_mu hsum_mu
  have hB_sym : B.IsSymm := (mem_hollowSymmPattern_iff.mp hB).1.1
  have hB_hol : IsHollow B := (mem_hollowSymmPattern_iff.mp hB).2
  let eB : Fin 1 ⊕ Fin (n - l + 1) ≃ Fin m :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun j ↦ ⟨j.1 + 1, by omega⟩)
      invFun := fun i ↦ if h : i.1 = 0 then Sum.inl 0 else Sum.inr ⟨i.1 - 1, by omega⟩
      left_inv := by rintro (a | j) <;> [simp [Subsingleton.elim a 0]; simp]
      right_inv := fun i ↦ by
        by_cases hi : i.1 = 0
        · simp only [hi, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext hi.symm
        · simp only [hi, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  let B' : Matrix (Fin 1 ⊕ Fin (n - l + 1)) (Fin 1 ⊕ Fin (n - l + 1)) ℝ := B.submatrix eB eB
  let b : Fin (n - l + 1) → ℝ := fun j ↦ B 0 ⟨j.1 + 1, by omega⟩
  let B₀ : Matrix (Fin (n - l + 1)) (Fin (n - l + 1)) ℝ :=
    B.submatrix (fun j ↦ ⟨j.1 + 1, by omega⟩) (fun j ↦ ⟨j.1 + 1, by omega⟩)
  have hb_pos : ∀ j, 0 < b j := fun j ↦ hB_pos 0 ⟨j.1 + 1, by omega⟩ (Fin.ne_of_val_ne (by simp))
  have hB₀_mem : B₀ ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin (n - l + 1))) ℝ := by
    rw [mem_hollowSymmPattern_top_iff, isHollow_iff]
    refine ⟨hB_sym.submatrix _, fun i ↦ isHollow_iff.mp hB_hol _, fun i j hij ↦
      (hB_pos _ _ (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))).ne'⟩
  have hB'_eq : B' = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.replicateRow (Fin 1) b) (Matrix.replicateCol (Fin 1) b) B₀ := by
    ext (a | i) (c | j)
    · have ha : a = 0 := Subsingleton.elim a 0; have hc : c = 0 := Subsingleton.elim c 0
      subst ha hc; exact isHollow_iff.mp hB_hol 0
    · simp [B', eB, b]
    · simp [B', eB, b, hB_sym.apply]
    · rfl
  let s : ℝ := (Real.sqrt ((l - 1 : ℕ) : ℝ))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  let u : Fin (l - 1) → ℝ := fun _ ↦ s
  have hu_dot : u ⬝ᵥ u = 1 := by
    have hpos_l : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [dotProduct, u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, s]
    field_simp [hpos_l.ne']; exact (Real.sq_sqrt hpos_l.le).symm
  let A : Matrix (Fin (l - 1) ⊕ Fin (n - l + 1)) (Fin (l - 1) ⊕ Fin (n - l + 1)) ℝ :=
    Matrix.fromBlocks 0 (Matrix.vecMulVec u b) (Matrix.vecMulVec b u) B₀
  have hA_mem : A ∈ hollowSymmPattern
      ((⊥ : SimpleGraph (Fin (l - 1))).join (⊤ : SimpleGraph (Fin (n - l + 1)))) ℝ := by
    have hT : (Matrix.vecMulVec u b)ᵀ = Matrix.vecMulVec b u := Matrix.transpose_vecMulVec u b
    change Matrix.fromBlocks 0 (Matrix.vecMulVec u b) (Matrix.vecMulVec b u) B₀ ∈ _
    rw [← hT]
    exact fromBlocks_mem_hollowSymmPattern_join ((mem_hollowSymmPattern_bot_iff ℝ).mpr rfl)
      hB₀_mem (fun i j ↦ (mul_pos hs_pos (hb_pos j)).ne')
  have hA_nn : ∀ x y, 0 ≤ A x y := by
    rintro (i | i) (j | j) <;>
      [simp [A]; exact mul_nonneg hs_pos.le (hb_pos j).le;
        exact mul_nonneg (hb_pos i).le hs_pos.le; exact hB_nn _ _]
  obtain ⟨Q, hQ_orth, hQ_u⟩ := exists_orthogonal_mulVec_eq_single (by omega : 1 ≤ l - 1) hu_dot
  let j₀ : Fin (l - 1) := ⟨0, by omega⟩
  let P : Matrix (Fin (l - 1) ⊕ Fin (n - l + 1)) (Fin (l - 1) ⊕ Fin (n - l + 1)) ℝ :=
    Matrix.fromBlocks Q 0 0 1
  have hP_orth : Pᵀ * P = 1 := by
    simp [P, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hQ_orth,
      ← Matrix.fromBlocks_one]
  have h12 : Qᵀ * Matrix.vecMulVec u b = Matrix.vecMulVec (Pi.single j₀ 1) b := by
    ext i j
    have : (Qᵀ * Matrix.vecMulVec u b) i j = (Qᵀ *ᵥ u) i * b j := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, hQ_u, Matrix.vecMulVec_apply]
  have h21 : Matrix.vecMulVec b u * Q = Matrix.vecMulVec b (Pi.single j₀ 1) := by
    simpa [Matrix.transpose_vecMulVec] using congrArg Matrix.transpose h12
  have hP_conj : Pᵀ * A * P = Matrix.fromBlocks 0 (Matrix.vecMulVec (Pi.single j₀ 1) b)
      (Matrix.vecMulVec b (Pi.single j₀ 1)) B₀ := by
    simp only [A, P, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, h12, h21]
  let e_split : Fin (l - 2) ⊕ (Fin 1 ⊕ Fin (n - l + 1)) ≃ Fin (l - 1) ⊕ Fin (n - l + 1) :=
    { toFun := Sum.elim (fun k ↦ Sum.inl ⟨k.1 + 1, by omega⟩)
        (Sum.elim (fun _ ↦ Sum.inl j₀) Sum.inr)
      invFun := Sum.elim
        (fun i ↦ if h : i.1 = 0 then Sum.inr (Sum.inl 0) else Sum.inl ⟨i.1 - 1, by omega⟩)
        (fun j ↦ Sum.inr (Sum.inr j))
      left_inv := by
        rintro (k | (a | j)) <;>
          [simp; exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim _ _); rfl]
      right_inv := by
        rintro (i | j)
        · by_cases hi : i.1 = 0
          · simp only [Sum.elim_inl, hi, ↓reduceDIte, Sum.elim_inr]
            exact congrArg Sum.inl (Fin.ext (by dsimp [j₀]; omega))
          · simp only [Sum.elim_inl, hi, ↓reduceDIte]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · rfl }
  have hsub_eq : (Pᵀ * A * P).submatrix e_split e_split =
      Matrix.fromBlocks (0 : Matrix (Fin (l - 2)) (Fin (l - 2)) ℝ) 0 0 B' := by
    rw [hP_conj, hB'_eq]
    ext (k₁ | (a | j₁)) (k₂ | (c | j₂)) <;>
      simp [e_split, Matrix.vecMulVec_apply, j₀]
  have hA_sym : A.IsSymm := (mem_hollowSymmPattern_iff.mp hA_mem).1.1
  have hspecA : symmSpectrum A = Multiset.replicate (l - 2) 0 + symmSpectrum B := by
    calc symmSpectrum A = symmSpectrum (Pᵀ * A * P) :=
          (symmSpectrum_conj_of_orthogonal hA_sym hP_orth).symm
      _ = symmSpectrum ((Pᵀ * A * P).submatrix e_split e_split) :=
          (symmSpectrum_submatrix_equiv e_split _).symm
      _ = symmSpectrum (0 : Matrix (Fin (l - 2)) (Fin (l - 2)) ℝ) + symmSpectrum B' := by
          rw [hsub_eq, symmSpectrum_fromBlocks_zero]
      _ = Multiset.replicate (l - 2) 0 + symmSpectrum B := by
          rw [symmSpectrum_zero, Fintype.card_fin, symmSpectrum_submatrix_equiv eB B]
  exact ⟨A, hA_mem, hA_nn, by rw [hspecA, hspecB, hmu_map, hlam_map]⟩

end JM12

/-! ### 2. Minimum Hollow Rank of $K_n$ via `sqDiffMatrix` ($T_n$) -/

section SqDiffMatrix

/-- The squared-difference matrix $T_n$ with $(i, j)$-entry
$((i : \mathbb{R}) - (j : \mathbb{R}))^2$. -/
def sqDiffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2

theorem sqDiffMatrix_def (n : ℕ) :
    sqDiffMatrix n = Matrix.of fun i j ↦ ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by
  rfl

@[simp, grind =]
theorem sqDiffMatrix_apply (n : ℕ) (i j : Fin n) :
    sqDiffMatrix n i j = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by
  rfl

theorem sqDiffMatrix_isSymm (n : ℕ) : (sqDiffMatrix n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, sqDiffMatrix_apply]; ring

theorem sqDiffMatrix_isHollow (n : ℕ) : IsHollow (sqDiffMatrix n) :=
  isHollow_iff.mpr fun i ↦ by simp [sqDiffMatrix_apply]

theorem sqDiffMatrix_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ sqDiffMatrix n i j := by
  rw [sqDiffMatrix_apply]; positivity

theorem sqDiffMatrix_offDiag_pos (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    0 < sqDiffMatrix n i j := by
  rw [sqDiffMatrix_apply]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij)))

theorem sqDiffMatrix_mem_hollowSymmPattern_top (n : ℕ) :
    sqDiffMatrix n ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin n)) ℝ := by
  rw [mem_hollowSymmPattern_top_iff]
  exact ⟨sqDiffMatrix_isSymm n, sqDiffMatrix_isHollow n,
    fun _ _ hij ↦ (sqDiffMatrix_offDiag_pos n hij).ne'⟩

theorem isPrimitive_sqDiffMatrix {n : ℕ} (hn : 3 ≤ n) : (sqDiffMatrix n).IsPrimitive := by
  rw [Matrix.isPrimitive_iff]
  refine ⟨sqDiffMatrix_nonneg n, 2, by norm_num, fun i j ↦ ?_⟩
  have hex : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_cases h0 : i.1 ≠ 0 ∧ j.1 ≠ 0
    · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne h0.1.symm, Fin.ne_of_val_ne h0.2.symm⟩
    · by_cases h1 : i.1 ≠ 1 ∧ j.1 ≠ 1
      · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne h1.1.symm, Fin.ne_of_val_ne h1.2.symm⟩
      · refine ⟨⟨2, by omega⟩, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩ <;> dsimp <;> omega
  obtain ⟨k, hki, hkj⟩ := hex
  rw [pow_two, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos (sqDiffMatrix_offDiag_pos n hki.symm)
    (sqDiffMatrix_offDiag_pos n hkj)) (Finset.single_le_sum (fun l _ ↦
      mul_nonneg (sqDiffMatrix_nonneg n i l) (sqDiffMatrix_nonneg n l j)) (Finset.mem_univ k))

/-- Every hollow symmetric matrix describing $K_n$ (`n ≥ 3`) has rank at least `3` (its leading
`3 × 3` principal submatrix has determinant `2 A_{01} A_{02} A_{12} ≠ 0`). -/
theorem three_le_rank_of_mem_hollowSymmPattern_top {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin n)) ℝ) :
    3 ≤ A.rank := by
  have ⟨hAsym, hAhol, hAoff⟩ := (mem_hollowSymmPattern_top_iff ℝ).mp hA
  let emb : Fin 3 ↪ Fin n := Fin.castLEEmb hn
  let M : Matrix (Fin 3) (Fin 3) ℝ := A.submatrix emb emb
  have hM_sym : M.IsSymm := hAsym.submatrix emb
  have hM_hol : IsHollow M := hAhol.submatrix emb
  have hdet_eq : M.det = 2 * M 0 1 * M 0 2 * M 1 2 := by
    rw [Matrix.det_fin_three, isHollow_iff.mp hM_hol 0, isHollow_iff.mp hM_hol 1,
      isHollow_iff.mp hM_hol 2, hM_sym.apply 1 0, hM_sym.apply 2 0, hM_sym.apply 2 1]
    ring
  have hM_det : M.det ≠ 0 := by
    have hoff : ∀ {a b : Fin 3}, a ≠ b → M a b ≠ 0 := fun h ↦ hAoff _ _ (emb.injective.ne h)
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hoff (by decide)))
      (hoff (by decide))) (hoff (by decide))
  have hM_rank : M.rank = 3 := by simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hM_det
  exact hM_rank ▸ Matrix.rank_submatrix_le A emb emb

/-- For `n ≥ 3`, `(sqDiffMatrix n).rank = 3`. -/
theorem rank_sqDiffMatrix {n : ℕ} (hn : 3 ≤ n) : (sqDiffMatrix n).rank = 3 := by
  refine le_antisymm ?_ (three_le_rank_of_mem_hollowSymmPattern_top hn
    (sqDiffMatrix_mem_hollowSymmPattern_top n))
  let L : Matrix (Fin n) (Fin 3) ℝ := Matrix.of fun i k ↦
    if k = 0 then (i.1 : ℝ) ^ 2 else if k = 1 then -2 * (i.1 : ℝ) else 1
  let R : Matrix (Fin 3) (Fin n) ℝ := Matrix.of fun k j ↦
    if k = 0 then 1 else if k = 1 then (j.1 : ℝ) else (j.1 : ℝ) ^ 2
  have hfac : sqDiffMatrix n = L * R := by
    ext i j; rw [sqDiffMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [L, R, Matrix.of_apply, Fin.isValue, one_ne_zero, (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]; ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width

/-- **Minimum hollow rank of $K_n$**: `minHollowRank (⊤ : SimpleGraph (Fin n)) = 3` for `n ≥ 3`.
-/
theorem minHollowRank_top_eq_three {n : ℕ} (hn : 3 ≤ n) :
    minHollowRank (⊤ : SimpleGraph (Fin n)) = 3 :=
  le_antisymm
    ((minHollowRank_le (sqDiffMatrix_mem_hollowSymmPattern_top n)).trans_eq
      (rank_sqDiffMatrix hn))
    (le_minHollowRank_iff.mpr fun _ hA ↦ three_le_rank_of_mem_hollowSymmPattern_top hn hA)

theorem eigenvalueMultiplicity_zero_sqDiffMatrix {n : ℕ} (hn : 3 ≤ n) :
    eigenvalueMultiplicity (sqDiffMatrix n) 0 = n - 3 := by
  rw [eigenvalueMultiplicity_zero (sqDiffMatrix_isSymm n), Fintype.card_fin, rank_sqDiffMatrix hn]

private lemma dotProduct_sqDiffMatrix_mulVec_of_sum_eq_zero {n : ℕ} (u : Fin n → ℝ)
    (hu : ∑ i : Fin n, u i = 0) :
    u ⬝ᵥ (sqDiffMatrix n *ᵥ u) = -2 * (∑ i : Fin n, (i.1 : ℝ) * u i) ^ 2 := by
  have hexp : u ⬝ᵥ (sqDiffMatrix n *ᵥ u) =
      (∑ i : Fin n, ∑ j : Fin n, u i * (i.1 : ℝ) ^ 2 * u j) -
        (∑ i : Fin n, ∑ j : Fin n, 2 * ((i.1 : ℝ) * u i) * ((j.1 : ℝ) * u j)) +
        (∑ i : Fin n, ∑ j : Fin n, u i * ((j.1 : ℝ) ^ 2 * u j)) := by
    simp only [dotProduct, Matrix.mulVec, sqDiffMatrix_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : (∑ i : Fin n, ∑ j : Fin n, u i * (i.1 : ℝ) ^ 2 * u j) =
      (∑ i : Fin n, u i * (i.1 : ℝ) ^ 2) * (∑ j : Fin n, u j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have h2 : (∑ i : Fin n, ∑ j : Fin n, u i * ((j.1 : ℝ) ^ 2 * u j)) =
      (∑ i : Fin n, u i) * (∑ j : Fin n, (j.1 : ℝ) ^ 2 * u j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * ((i.1 : ℝ) * u i) * ((j.1 : ℝ) * u j)) =
      2 * (∑ i : Fin n, (i.1 : ℝ) * u i) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, h1, h2, h3, hu, mul_zero, zero_mul]
  ring

private lemma eigenvalues₀_sqDiffMatrix_nonpos_of_pos {n : ℕ} (hn : 3 ≤ n)
    {k : Fin (Fintype.card (Fin n))} (hk : 0 < k.1) :
    (isHermitian_of_isSymm (sqDiffMatrix_isSymm n)).eigenvalues₀ k ≤ 0 := by
  let T := sqDiffMatrix n
  let hT_herm := isHermitian_of_isSymm (sqDiffMatrix_isSymm n)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  let i1 := e k0; let i2 := e k
  have hne : i1 ≠ i2 := e.injective.ne (fun h ↦ hk.ne' (congrArg Fin.val h).symm)
  by_contra! hk_pos
  have h0_eq : hT_herm.eigenvalues i1 = hT_herm.eigenvalues₀ k0 := by
    simp [Matrix.IsHermitian.eigenvalues, i1, e]
  have hk_eq : hT_herm.eigenvalues i2 = hT_herm.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, i2, e]
  have h0_pos : 0 < hT_herm.eigenvalues i1 := h0_eq ▸ lt_of_lt_of_le hk_pos
    (hT_herm.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))
  have hk_pos' : 0 < hT_herm.eigenvalues i2 := hk_eq ▸ hk_pos
  let v1 : Fin n → ℝ := ⇑(hT_herm.eigenvectorBasis i1)
  let v2 : Fin n → ℝ := ⇑(hT_herm.eigenvectorBasis i2)
  let s1 : ℝ := ∑ i : Fin n, v1 i
  let s2 : ℝ := ∑ i : Fin n, v2 i
  let c1 : ℝ := if s1 = 0 ∧ s2 = 0 then 1 else s2
  let c2 : ℝ := if s1 = 0 ∧ s2 = 0 then 0 else -s1
  have hc_ne : 0 < c1 ^ 2 + c2 ^ 2 := by
    dsimp only [c1, c2]; split_ifs with h
    · norm_num
    · rw [not_and_or] at h; rcases h with h1 | h2
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mpr h1))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h2) (sq_nonneg _)
  let u : Fin n → ℝ := c1 • v1 + c2 • v2
  have hu_sum : ∑ i : Fin n, u i = 0 := by
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change c1 * s1 + c2 * s2 = 0
    dsimp only [c1, c2]; split_ifs with h <;> [rw [h.1, h.2]; skip] <;> ring
  have hle0 : u ⬝ᵥ (T *ᵥ u) ≤ 0 := by
    rw [dotProduct_sqDiffMatrix_mulVec_of_sum_eq_zero u hu_sum]
    linarith [sq_nonneg (∑ i : Fin n, (i.1 : ℝ) * u i)]
  have hinner (a b : Fin n) : (⇑(hT_herm.eigenvectorBasis a) : Fin n → ℝ) ⬝ᵥ
      ⇑(hT_herm.eigenvectorBasis b) = if a = b then 1 else 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      (orthonormal_iff_ite.mp hT_herm.eigenvectorBasis.orthonormal) a b
  have hpos_quad : 0 < u ⬝ᵥ (T *ᵥ u) := by
    have hTu : T *ᵥ u = (c1 * hT_herm.eigenvalues i1) • v1 +
        (c2 * hT_herm.eigenvalues i2) • v2 := by
      dsimp only [u]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hT_herm.mulVec_eigenvectorBasis i1, hT_herm.mulVec_eigenvectorBasis i2, smul_smul,
        smul_smul]
    rw [hTu]; dsimp only [u]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      v1, v2, hinner i1 i1, hinner i2 i2, hinner i1 i2, hinner i2 i1, ↓reduceIte, hne, hne.symm]
    have hcalc : c1 * hT_herm.eigenvalues i1 * (c1 * 1 + c2 * 0) +
        c2 * hT_herm.eigenvalues i2 * (c1 * 0 + c2 * 1) =
        c1 ^ 2 * hT_herm.eigenvalues i1 + c2 ^ 2 * hT_herm.eigenvalues i2 := by ring
    rw [hcalc]
    nlinarith [min_le_left (hT_herm.eigenvalues i1) (hT_herm.eigenvalues i2),
      min_le_right (hT_herm.eigenvalues i1) (hT_herm.eigenvalues i2),
      mul_pos (lt_min h0_pos hk_pos') hc_ne, sq_nonneg c1, sq_nonneg c2]
  linarith

/-- **Spectrum and Perron signature of `sqDiffMatrix n`**: for `n ≥ 3`, `sqDiffMatrix n` has zero
eigenvalue multiplicity `n - 3`, two negative eigenvalues `μ₁ ≤ μ₂ < 0`, and a unique positive
eigenvalue `-(μ₁ + μ₂)` equal to `perronRoot (sqDiffMatrix n)` satisfying
`|μ₁| < perronRoot (sqDiffMatrix n)` and `|μ₂| < perronRoot (sqDiffMatrix n)`. -/
theorem symmSpectrum_sqDiffMatrix {n : ℕ} (hn : 3 ≤ n) :
    ∃ μ₁ μ₂ : ℝ, μ₁ ≤ μ₂ ∧ μ₂ < 0 ∧
      symmSpectrum (sqDiffMatrix n) =
        {μ₁, μ₂} + Multiset.replicate (n - 3) 0 + {-(μ₁ + μ₂)} ∧
      perronRoot (sqDiffMatrix n) = -(μ₁ + μ₂) ∧
      |μ₁| < perronRoot (sqDiffMatrix n) ∧ |μ₂| < perronRoot (sqDiffMatrix n) := by
  classical
  let T := sqDiffMatrix n
  have hT_sym : T.IsSymm := sqDiffMatrix_isSymm n
  let hT_herm := isHermitian_of_isSymm hT_sym
  have hT_prim : T.IsPrimitive := isPrimitive_sqDiffMatrix hn
  have hT_nn : ∀ i j, 0 ≤ T i j := sqDiffMatrix_nonneg n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let i_0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  let i_p2 : Fin (Fintype.card (Fin n)) := ⟨n - 2, by simp; omega⟩
  let i_p1 : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp; omega⟩
  let μ₁ : ℝ := hT_herm.eigenvalues₀ i_p1
  let μ₂ : ℝ := hT_herm.eigenvalues₀ i_p2
  have hμ_le : μ₁ ≤ μ₂ :=
    hT_herm.eigenvalues₀_antitone (by simp [Fin.le_def, i_p1, i_p2]; omega)
  have h0_eq_pr : hT_herm.eigenvalues₀ i_0 = perronRoot T :=
    hT_herm.eigenvalues₀_zero_eq_perronRoot hT_nn
  have hnonpos : ∀ k : Fin (Fintype.card (Fin n)), 0 < k.1 → hT_herm.eigenvalues₀ k ≤ 0 :=
    fun k hk ↦ eigenvalues₀_sqDiffMatrix_nonpos_of_pos hn hk
  let Z := Finset.univ.filter fun k : Fin (Fintype.card (Fin n)) ↦ hT_herm.eigenvalues₀ k = 0
  have hc : Z.card = n - 3 := by
    have hm0 := eigenvalueMultiplicity_zero_sqDiffMatrix hn
    rw [eigenvalueMultiplicity_def, symmSpectrum_eq_map_eigenvalues₀ hT_sym,
      Multiset.count_map] at hm0
    simpa [Z, ← Finset.filter_val, Finset.card_val, eq_comm] using hm0
  have hpr_pos : 0 < perronRoot T := by
    let x : Fin n → ℝ := fun _ ↦ 1
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
    have hx_ray : 0 < x ⬝ᵥ (T *ᵥ x) := by
      simp only [x, dotProduct, Matrix.mulVec, mul_one, one_mul]
      exact (sqDiffMatrix_offDiag_pos n h01).trans_le
        ((Finset.single_le_sum (fun j _ ↦ hT_nn ⟨0, by omega⟩ j)
          (Finset.mem_univ ⟨1, by omega⟩)).trans
          (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hT_nn i j)
            (Finset.mem_univ ⟨0, by omega⟩)))
    exact pos_of_mul_pos_left
      (hx_ray.trans_le (hT_herm.dotProduct_mulVec_le_perronRoot_mul_dotProduct x))
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hmid0 : ∀ k : Fin (Fintype.card (Fin n)), 1 ≤ k.1 → k.1 < n - 2 →
      hT_herm.eigenvalues₀ k = 0 := by
    by_contra! hcon; obtain ⟨k, hk1, hk2, hkne⟩ := hcon
    have hk_neg : hT_herm.eigenvalues₀ k < 0 := lt_of_le_of_ne (hnonpos k (by omega)) hkne
    have hZ_sub : Z.image Fin.val ⊆ Finset.Ico 1 k.1 := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj0 := (Finset.mem_filter.mp hj).2
      have hj_ne0 : j.1 ≠ 0 := fun h0 ↦ by
        rw [show j = i_0 from Fin.ext h0, h0_eq_pr] at hj0; linarith
      have hj_lt : j.1 < k.1 := by
        by_contra! hkj
        have := (hT_herm.eigenvalues₀_antitone hkj).trans_lt hk_neg
        linarith
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj_ne0, hj_lt⟩
    have hcard := (Finset.card_image_of_injective Z Fin.val_injective).symm.trans_le
      ((Finset.card_le_card hZ_sub).trans_eq (Nat.card_Ico 1 k.1))
    omega
  have hμ₂_neg : μ₂ < 0 := by
    refine lt_of_le_of_ne (hnonpos i_p2 (by simp [i_p2]; omega)) fun h0 ↦ ?_
    have hsub : Finset.Ico 1 (n - 1) ⊆ Z.image Fin.val := by
      intro x hx; rw [Finset.mem_Ico] at hx
      have hx_lt : x < Fintype.card (Fin n) := by simp; omega
      refine Finset.mem_image.mpr ⟨⟨x, hx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hle : hT_herm.eigenvalues₀ ⟨x, hx_lt⟩ ≤ 0 := hnonpos _ hx.1
      have hge : μ₂ ≤ hT_herm.eigenvalues₀ ⟨x, hx_lt⟩ :=
        hT_herm.eigenvalues₀_antitone (by simp [Fin.le_def, i_p2]; omega)
      linarith
    have hcard := (Nat.card_Ico 1 (n - 1)).symm.trans_le
      ((Finset.card_le_card hsub).trans Finset.card_image_le)
    omega
  let e_split : Fin (1 + ((n - 3) + 2)) ≃ Fin (Fintype.card (Fin n)) :=
    finCongr (by simp; omega)
  have hspecT : symmSpectrum T = {perronRoot T} + Multiset.replicate (n - 3) 0 + {μ₁, μ₂} := by
    have hperm : Finset.univ.val =
        (Finset.univ : Finset (Fin (1 + ((n - 3) + 2)))).val.map e_split :=
      (congrArg Finset.val (Finset.map_univ_equiv e_split)).symm
    rw [symmSpectrum_eq_map_eigenvalues₀ hT_sym, hperm, Multiset.map_map,
      multiset_map_fin_add, multiset_map_fin_add]
    have hL : Finset.univ.val.map
          (fun j : Fin 1 ↦ (hT_herm.eigenvalues₀ ∘ e_split) (Fin.castAdd ((n - 3) + 2) j)) =
        {perronRoot T} := by
      rw [multiset_map_val_eq_sum, Fin.sum_univ_one]
      simp [show e_split (Fin.castAdd ((n - 3) + 2) 0) = i_0 from Fin.ext rfl, h0_eq_pr]
    have hM : Finset.univ.val.map (fun j : Fin (n - 3) ↦
          (hT_herm.eigenvalues₀ ∘ e_split) (Fin.natAdd 1 (Fin.castAdd 2 j))) =
        Multiset.replicate (n - 3) 0 := by
      have hz : ∀ j : Fin (n - 3),
          (hT_herm.eigenvalues₀ ∘ e_split) (Fin.natAdd 1 (Fin.castAdd 2 j)) = 0 := fun j ↦
        hmid0 _ (by simp [e_split]) (by simp [e_split]; omega)
      rw [Multiset.map_congr rfl fun j _ ↦ hz j, Multiset.map_const', ← Finset.card_def,
        Finset.card_univ, Fintype.card_fin]
    have hR : Finset.univ.val.map (fun j : Fin 2 ↦
          (hT_herm.eigenvalues₀ ∘ e_split) (Fin.natAdd 1 (Fin.natAdd (n - 3) j))) =
        {μ₁, μ₂} := by
      rw [multiset_map_val_eq_sum, Fin.sum_univ_two]
      simp only [Function.comp_apply,
        show e_split (Fin.natAdd 1 (Fin.natAdd (n - 3) 0)) = i_p2 from
          Fin.ext (by simp [e_split, i_p2]; omega),
        show e_split (Fin.natAdd 1 (Fin.natAdd (n - 3) 1)) = i_p1 from
          Fin.ext (by simp [e_split, i_p1]; omega)]
      exact add_comm ({μ₂} : Multiset ℝ) {μ₁}
    rw [hL, hM, hR, add_assoc]
  have hpr_eq : perronRoot T = -(μ₁ + μ₂) := by
    have hsum0 := sum_symmSpectrum_eq_zero_of_isHollow hT_sym (sqDiffMatrix_isHollow n)
    rw [hspecT] at hsum0; simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_zero,
      add_zero, Multiset.sum_singleton, Multiset.insert_eq_cons, Multiset.sum_cons] at hsum0
    linarith
  have hlt1 : |μ₁| < perronRoot T :=
    hT_herm.abs_eigenvalues₀_lt_perronRoot_of_isPrimitive hT_prim (by simp [i_p1]; omega)
  have hlt2 : |μ₂| < perronRoot T :=
    hT_herm.abs_eigenvalues₀_lt_perronRoot_of_isPrimitive hT_prim (by simp [i_p2]; omega)
  refine ⟨μ₁, μ₂, hμ_le, hμ₂_neg, ?_, hpr_eq, hlt1, hlt2⟩
  rw [hspecT, hpr_eq]; abel

end SqDiffMatrix

/-! ### 3. Corollaries of Theorem 4.7 for Complete and Complete Split Graphs -/

section JM12Corollaries

private lemma exists_neg_zero_pos_spectrum {n s : ℕ} (hs : 1 ≤ s) (m : Fin s → ℕ)
    (hm : ∀ i, 0 < m i) (z : ℕ) (hn : (∑ i : Fin s, m i) + z + 1 = n) :
    ∃ lam : Fin n → ℝ, Monotone lam ∧ (∀ i : Fin n, i.1 < ∑ i, m i → lam i < 0) ∧
      (∀ i : Fin n, ∑ i, m i ≤ i.1 → i.1 < (∑ i, m i) + z → lam i = 0) ∧
      0 < lam ⟨n - 1, by omega⟩ ∧ ∑ i : Fin n, lam i = 0 ∧
      Finset.univ.val.map lam =
        (∑ i : Fin s, Multiset.replicate (m i) (-((s : ℝ) - i.1))) +
          Multiset.replicate z 0 + {∑ i : Fin s, (m i : ℝ) * ((s : ℝ) - i.1)} := by
  let μ : Fin s → ℝ := fun i ↦ -((s : ℝ) - i.1)
  let M : ℝ := ∑ i : Fin s, (m i : ℝ) * ((s : ℝ) - i.1)
  have hμ_neg : ∀ i : Fin s, μ i < 0 := fun i ↦ by
    have : (i.1 : ℝ) < s := Nat.cast_lt.mpr i.isLt; dsimp only [μ]; linarith
  have hμ_mono : StrictMono μ := fun i j hij ↦ by
    have : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr hij; dsimp only [μ]; linarith
  have hM_pos : 0 < M := Finset.sum_pos
    (fun i _ ↦ mul_pos (Nat.cast_pos.mpr (hm i)) (sub_pos.mpr (Nat.cast_lt.mpr i.isLt)))
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let L_neg : List ℝ := (List.finRange s).flatMap fun i ↦ List.replicate (m i) (μ i)
  let L : List ℝ := L_neg ++ List.replicate z 0 ++ [M]
  have hL_neg_len : L_neg.length = ∑ i : Fin s, m i := by
    have hlen : ∀ l : List (Fin s),
        (l.flatMap fun i ↦ List.replicate (m i) (μ i)).length = (l.map m).sum := fun l ↦
      List.recOn l rfl fun _ _ ih ↦ by simp [List.flatMap_cons, ih]
    rw [hlen]; exact (Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin s)) m).symm
  have hL_len : L.length = n := by simp [L, hL_neg_len]; omega
  have hL_neg_pair : L_neg.Pairwise (· ≤ ·) := by
    have hpair : ∀ l : List (Fin s), l.Pairwise (· < ·) →
        (l.flatMap fun i ↦ List.replicate (m i) (μ i)).Pairwise (· ≤ ·) := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons a bs ih =>
        obtain ⟨ha, hbs⟩ := List.pairwise_cons.mp hl
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hbs, fun x hx y hy ↦ ?_⟩
        obtain rfl := List.eq_of_mem_replicate hx; rw [List.mem_flatMap] at hy
        obtain ⟨b, hb, hyb⟩ := hy; obtain rfl := List.eq_of_mem_replicate hyb
        exact (hμ_mono (ha b hb)).le
    exact hpair (List.finRange s) (List.pairwise_lt_finRange s)
  have hL_neg_lt0 : ∀ x ∈ L_neg, x < 0 := fun x hx ↦ by
    rw [List.mem_flatMap] at hx; obtain ⟨i, _, hxi⟩ := hx
    exact (List.eq_of_mem_replicate hxi) ▸ hμ_neg i
  have hL_pair : L.Pairwise (· ≤ ·) := by
    dsimp only [L]; rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hL_neg_pair, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦
        (List.eq_of_mem_replicate hy ▸ (hL_neg_lt0 x hx).le)⟩,
      List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact (hL_neg_lt0 x hx1).le.trans hM_pos.le
    · exact (List.eq_of_mem_replicate hx2 ▸ hM_pos.le)
  let lam : Fin n → ℝ := fun k ↦ L[k.1]'(k.isLt.trans_eq hL_len.symm)
  have hof : List.ofFn lam = L :=
    List.ext_getElem (by simp [hL_len]) fun i _ _ ↦ by rw [List.getElem_ofFn]
  have hlt1 : (L_neg ++ List.replicate z 0).length = (∑ i : Fin s, m i) + z := by
    simp [hL_neg_len]
  refine ⟨lam, fun a b hab ↦ ?_, fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, ?_, ?_, ?_⟩
  · by_cases heq : a = b
    · subst heq; exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL_pair a.1 b.1 (a.isLt.trans_eq hL_len.symm)
        (b.isLt.trans_eq hL_len.symm) (lt_of_le_of_ne hab (fun h ↦ heq (Fin.ext h)))
  · have hiL : i.1 < L_neg.length := by omega
    have hmem : lam i = L_neg[i.1]'hiL := by
      dsimp only [lam, L]; simp only [List.append_assoc, List.getElem_append_left hiL]
    exact hL_neg_lt0 _ (hmem ▸ List.getElem_mem hiL)
  · dsimp only [lam, L]
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]; simp
  · dsimp only [lam, L]
    rw [List.getElem_append_right (by omega)]; simp [hlt1, hM_pos]
  · have hsum_neg : ∀ l : List (Fin s),
        (l.flatMap fun i ↦ List.replicate (m i) (μ i)).sum =
          (l.map fun i ↦ -((m i : ℝ) * ((s : ℝ) - i.1))).sum := fun l ↦
      List.recOn l rfl fun a bs ih ↦ by
        rw [List.flatMap_cons, List.sum_append, List.sum_replicate, nsmul_eq_mul, ih]
        simp [μ]; ring
    have hsumL : L_neg.sum = -M := by
      rw [hsum_neg]
      change ((Finset.univ : Finset (Fin s)).val.map
        (fun i ↦ -((m i : ℝ) * ((s : ℝ) - i.1)))).sum = -M
      rw [← Finset.sum_eq_multiset_sum, Finset.sum_neg_distrib]
    rw [← List.sum_ofFn, hof]; simp [L, hsumL, List.sum_replicate]
  · rw [Fin.univ_val_map, hof]
    have hcoe : ∀ l : List (Fin s),
        ((l.flatMap fun i ↦ List.replicate (m i) (μ i)) : Multiset ℝ) =
          ((l : Multiset (Fin s)).map fun i ↦ Multiset.replicate (m i) (μ i)).sum := fun l ↦
      List.recOn l rfl fun a bs ih ↦ by
        rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.coe_replicate, ih]; rfl
    have hcoe_neg : (L_neg : Multiset ℝ) = ∑ i : Fin s, Multiset.replicate (m i) (μ i) := by
      rw [hcoe]; exact (Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin s)) _).symm
    simp only [L, ← Multiset.coe_add, hcoe_neg, Multiset.coe_replicate]; rfl

/-- **Corollary 4.8 (`\label{JM12cor}`, part 1)**: For any positive integers `m : Fin s → ℕ`
(`s ≥ 1`) summing to `n - 1`, both `List.ofFn m ++ [1]` and `1 :: (List.ofFn m).reverse` belong to
`hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n))`. -/
theorem jm12_cor_completeGraph {n s : ℕ} (hs : 1 ≤ s) {m : Fin s → ℕ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i : Fin s, m i = n - 1) :
    List.ofFn m ++ [1] ∈ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n)) ∧
      1 :: (List.ofFn m).reverse ∈ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n)) := by
  have hsum_pos : 0 < ∑ i : Fin s, m i :=
    Finset.sum_pos (fun i _ ↦ hm_pos i) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨lam, hmono, hneg, _, hpos, hsum, hmap⟩ :=
    exists_neg_zero_pos_spectrum (n := n) hs m hm_pos 0 (by omega)
  obtain ⟨A, hA, _, _, hspecA⟩ :=
    jm12_completeGraph hn lam hmono (fun i hi ↦ hneg i (by omega)) hpos hsum
  let M : ℝ := ∑ i : Fin s, (m i : ℝ) * ((s : ℝ) - i.1)
  have hM_pos : 0 < M := Finset.sum_pos
    (fun i _ ↦ mul_pos (Nat.cast_pos.mpr (hm_pos i)) (sub_pos.mpr (Nat.cast_lt.mpr i.isLt)))
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let μ : Fin (s + 1) → ℝ := fun k ↦ if h : k.1 < s then -((s : ℝ) - k.1) else M
  let m' : Fin (s + 1) → ℕ := fun k ↦ if h : k.1 < s then m ⟨k.1, h⟩ else 1
  have hμ_mono : StrictMono μ := fun a b hab ↦ by
    dsimp only [μ]; split_ifs with ha hb hb <;>
      first | omega | (have : (a.1 : ℝ) < b.1 := Nat.cast_lt.mpr hab; linarith) |
        (have : (a.1 : ℝ) < s := Nat.cast_lt.mpr ha; linarith)
  have hspec_rep : symmSpectrum A = ∑ i : Fin (s + 1), Multiset.replicate (m' i) (μ i) := by
    rw [hspecA, hmap, Multiset.replicate_zero, add_zero, Fin.sum_univ_castSucc]; congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [m', μ, j.isLt]
    · simp [m', μ, M]
  have homl := (orderedMultiplicityList_eq_of_symmSpectrum_eq hμ_mono (fun i ↦ by
    dsimp only [m']; split_ifs <;> [exact hm_pos _; exact one_pos]) hspec_rep).2
  have hlist : List.ofFn m' = List.ofFn m ++ [1] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; rw [List.getElem_ofFn]
    by_cases his : i < s
    · rw [List.getElem_append_left (by simp [his]), List.getElem_ofFn]; simp [m', his]
    · have hi_eq : i = s := by simp at hi; omega
      subst hi_eq; rw [List.getElem_append_right (by simp)]; simp [m']
  rw [hlist] at homl
  have hmem1 : List.ofFn m ++ [1] ∈ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n)) :=
    mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, homl⟩
  exact ⟨hmem1, by simpa using reverse_mem_hollowOrderedMultiplicityLists hmem1⟩

/-- **Corollary 4.8 (`\label{JM12cor}`, part 2)**: For `2 ≤ r < n` and positive integers
`m : Fin s → ℕ` (`s ≥ 1`) summing to `n - r`, both `List.ofFn m ++ [r - 1, 1]` and
`1 :: (r - 1) :: (List.ofFn m).reverse` belong to
`hollowOrderedMultiplicityLists ((⊥ : SimpleGraph (Fin r)).join
(⊤ : SimpleGraph (Fin (n - r))))`. -/
theorem jm12_cor_completeSplitGraph {n r s : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs : 1 ≤ s)
    {m : Fin s → ℕ} (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i : Fin s, m i = n - r) :
    List.ofFn m ++ [r - 1, 1] ∈
        hollowOrderedMultiplicityLists
          ((⊥ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin (n - r)))) ∧
      1 :: (r - 1) :: (List.ofFn m).reverse ∈
        hollowOrderedMultiplicityLists
          ((⊥ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin (n - r)))) := by
  let l : ℕ := r + 1
  obtain ⟨lam, hmono, hneg, hzero, hpos, hsum, hmap⟩ :=
    exists_neg_zero_pos_spectrum (n := n) hs m hm_pos (r - 1) (by omega)
  obtain ⟨A, hA, _, hspecA⟩ := jm12_completeSplitGraph (by omega : 2 ≤ l) (by omega : l ≤ n)
    lam hmono (fun i hi ↦ hneg i (by omega)) (fun i hi1 hi2 ↦ hzero i (by omega) (by omega))
    hpos hsum
  let M : ℝ := ∑ i : Fin s, (m i : ℝ) * ((s : ℝ) - i.1)
  have hM_pos : 0 < M := Finset.sum_pos
    (fun i _ ↦ mul_pos (Nat.cast_pos.mpr (hm_pos i)) (sub_pos.mpr (Nat.cast_lt.mpr i.isLt)))
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let μ : Fin (s + 2) → ℝ := fun k ↦
    if h : k.1 < s then -((s : ℝ) - k.1) else if k.1 = s then 0 else M
  let m' : Fin (s + 2) → ℕ := fun k ↦
    if h : k.1 < s then m ⟨k.1, h⟩ else if k.1 = s then r - 1 else 1
  have hμ_mono : StrictMono μ := fun a b hab ↦ by
    have hlt : a.1 < b.1 := hab; dsimp only [μ]
    by_cases hb : b.1 < s
    · simp only [lt_trans hlt hb, hb, ↓reduceDIte]
      have : (a.1 : ℝ) < b.1 := Nat.cast_lt.mpr hlt; linarith
    · by_cases ha : a.1 < s
      · simp only [ha, hb, ↓reduceDIte]; split_ifs <;>
          (have : (a.1 : ℝ) < s := Nat.cast_lt.mpr ha; linarith)
      · simp [hb, show a.1 = s by omega, show b.1 ≠ s by omega, hM_pos]
  have hspec_rep : symmSpectrum A = ∑ i : Fin (s + 2), Multiset.replicate (m' i) (μ i) := by
    rw [hspecA, hmap, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [m', μ, j.isLt]
      · simp [m', μ]
    · simp [m', μ, M]
  have homl := (orderedMultiplicityList_eq_of_symmSpectrum_eq hμ_mono (fun i ↦ by
    dsimp only [m']; split_ifs <;> [exact hm_pos _; omega; exact one_pos]) hspec_rep).2
  have hlist : List.ofFn m' = List.ofFn m ++ [r - 1, 1] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; rw [List.getElem_ofFn]
    by_cases his : i < s
    · rw [List.getElem_append_left (by simp [his]), List.getElem_ofFn]; simp [m', his]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn] at hi ⊢
      rcases (by omega : i = s ∨ i = s + 1) with rfl | rfl <;> simp [m']
  rw [hlist] at homl
  have hmem1 : List.ofFn m ++ [r - 1, 1] ∈ hollowOrderedMultiplicityLists
      ((⊥ : SimpleGraph (Fin (l - 1))).join (⊤ : SimpleGraph (Fin (n - l + 1)))) :=
    mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, homl⟩
  have hmem2 : 1 :: (r - 1) :: (List.ofFn m).reverse ∈ hollowOrderedMultiplicityLists
      ((⊥ : SimpleGraph (Fin (l - 1))).join (⊤ : SimpleGraph (Fin (n - l + 1)))) := by
    simpa [List.append_assoc] using reverse_mem_hollowOrderedMultiplicityLists hmem1
  let eG : (⊥ : SimpleGraph (Fin (l - 1))).join (⊤ : SimpleGraph (Fin (n - l + 1))) ≃g
      (⊥ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin (n - r))) :=
    { toEquiv := Equiv.sumCongr (finCongr (by omega)) (finCongr (by omega))
      map_rel_iff' := by rintro (a | a) (b | b) <;> simp [Fin.ext_iff] }
  rw [← hollowOrderedMultiplicityLists_iso_eq eG]
  exact ⟨hmem1, hmem2⟩

/-- **Corollary 4.9 (`\label{JM12cor2}`)**: For `2 ≤ r < n`,
`minHollowDistinctEigenvalues ((⊥ : SimpleGraph (Fin r)).join
(⊤ : SimpleGraph (Fin (n - r)))) ≤ 3`. -/
theorem minHollowDistinctEigenvalues_completeSplitGraph_le_three {n r : ℕ} (hr : 2 ≤ r)
    (hrn : r < n) :
    minHollowDistinctEigenvalues
      ((⊥ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin (n - r)))) ≤ 3 := by
  obtain ⟨hmem, -⟩ := jm12_cor_completeSplitGraph hr hrn (s := 1) le_rfl (m := ![n - r])
    (fun i ↦ by fin_cases i; simp; omega) (by simp)
  obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  refine (minHollowDistinctEigenvalues_le hA).trans_eq ?_
  rw [← length_orderedMultiplicityList, homl]; simp

private lemma rank_add_le {m n : Type*} [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  refine (Submodule.finrank_mono (s := LinearMap.range (A + B).mulVecLin)
    (t := LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ?_).trans ?_
  · rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  · have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    have hle : Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ≤
        Module.finrank ℝ ↥(LinearMap.range A.mulVecLin) +
          Module.finrank ℝ ↥(LinearMap.range B.mulVecLin) := by omega
    exact hle

/-- **Proposition 4.10 (`\label{split2}`)**: For `n ≥ 5`,
`minHollowDistinctEigenvalues ((⊥ : SimpleGraph (Fin (n - 2))).join
(⊤ : SimpleGraph (Fin 2))) = 3`. -/
theorem minHollowDistinctEigenvalues_completeSplitGraph_two {n : ℕ} (hn : 5 ≤ n) :
    minHollowDistinctEigenvalues
      ((⊥ : SimpleGraph (Fin (n - 2))).join (⊤ : SimpleGraph (Fin 2))) = 3 := by
  let eG : (⊥ : SimpleGraph (Fin (n - 2))).join (⊤ : SimpleGraph (Fin (n - (n - 2)))) ≃g
      (⊥ : SimpleGraph (Fin (n - 2))).join (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.sumCongr (Equiv.refl _) (finCongr (by omega))
      map_rel_iff' := by rintro (a | a) (b | b) <;> simp [Fin.ext_iff] }
  have hle : minHollowDistinctEigenvalues
      ((⊥ : SimpleGraph (Fin (n - 2))).join (⊤ : SimpleGraph (Fin 2))) ≤ 3 := by
    rw [← minHollowDistinctEigenvalues_iso_eq eG]
    exact minHollowDistinctEigenvalues_completeSplitGraph_le_three (n := n) (r := n - 2)
      (by omega) (by omega)
  refine le_antisymm hle ?_
  rw [le_minHollowDistinctEigenvalues_iff]
  intro A hA
  have ⟨hApat, hAhol⟩ := mem_hollowSymmPattern_iff.mp hA
  have hAsym : A.IsSymm := hApat.1
  have hA11 : A.toBlocks₁₁ = 0 := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · exact isHollow_iff.mp hAhol (Sum.inl i)
    · exact not_ne_iff.mp ((hApat.2 (Sum.inl i) (Sum.inl j)
        (Sum.inl_injective.ne hij)).not.mpr (by simp [SimpleGraph.join_adj]))
  let R : Finset (Fin (n - 2) ⊕ Fin 2) :=
    (Finset.univ : Finset (Fin 2)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hR_card : R.card ≤ 2 := by simp [R]
  have hA_split : A = Matrix.fromBlocks 0 A.toBlocks₁₂ 0 0 +
      Matrix.fromBlocks 0 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, hA11]
    rw [Matrix.fromBlocks_add]; simp
  have hr1 : (Matrix.fromBlocks 0 A.toBlocks₁₂
      (0 : Matrix (Fin 2) (Fin (n - 2)) ℝ) 0).rank ≤ 2 := by
    rw [← Matrix.rank_transpose]
    refine (Matrix.rank_le_card_of_support_subset _ R ?_).trans hR_card
    rintro (i | i) hi <;> [exact absurd (by ext (j | j) <;> simp) hi; simp [R]]
  have hr2 : (Matrix.fromBlocks (0 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ)
      0 A.toBlocks₂₁ A.toBlocks₂₂).rank ≤ 2 := by
    refine (Matrix.rank_le_card_of_support_subset _ R ?_).trans hR_card
    rintro (i | i) hi <;> [exact absurd (by ext (j | j) <;> simp) hi; simp [R]]
  have hArank : A.rank ≤ 4 := (hA_split ▸ rank_add_le _ _).trans (by omega)
  have h0_mem : (0 : ℝ) ∈ symmSpectrum A := by
    rw [← eigenvalueMultiplicity_pos_iff, eigenvalueMultiplicity_zero hAsym, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]; omega
  have hAne : A ≠ 0 := fun h0 ↦ by
    have hadj : ((⊥ : SimpleGraph (Fin (n - 2))).join (⊤ : SimpleGraph (Fin 2))).Adj
        (Sum.inr 0) (Sum.inr 1) := by simp [SimpleGraph.join_adj]
    have hnz := (hApat.2 (Sum.inr 0) (Sum.inr 1) (Sum.inr_injective.ne (by decide))).mpr hadj
    simp [h0] at hnz
  have hrank_pos : 0 < A.rank := by
    by_contra! h0
    exact hAne (eq_zero_of_rank_eq_zero (Nat.eq_zero_of_le_zero h0))
  rw [rank_eq_countP_symmSpectrum_ne_zero hAsym, Multiset.countP_pos] at hrank_pos
  obtain ⟨ν, hν_mem, hν_ne⟩ := hrank_pos
  have hsum0 := sum_symmSpectrum_eq_zero_of_isHollow hAsym hAhol
  have hpos_neg : (∃ μ₁ ∈ symmSpectrum A, μ₁ < 0) ∧ (∃ μ₂ ∈ symmSpectrum A, 0 < μ₂) := by
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hν_mem
    have hnot_nn : ¬ ∀ x ∈ symmSpectrum A, 0 ≤ x := fun hnn ↦ hν_ne (by
      have hs_nn : 0 ≤ s.sum := Multiset.sum_nonneg fun y hy ↦
        hnn y (hs ▸ Multiset.mem_cons_of_mem hy)
      rw [hs, Multiset.sum_cons] at hsum0; linarith [hnn ν hν_mem])
    have hnot_np : ¬ ∀ x ∈ symmSpectrum A, x ≤ 0 := fun hnp ↦ hν_ne (by
      have h_np : ∀ t : Multiset ℝ, (∀ y ∈ t, y ≤ 0) → t.sum ≤ 0 := fun t ↦
        Multiset.induction_on t (fun _ ↦ le_rfl) fun a u ih htu ↦ by
          rw [Multiset.sum_cons]
          linarith [htu a (Multiset.mem_cons_self _ _), ih fun y hy ↦
            htu y (Multiset.mem_cons_of_mem hy)]
      have hs_np : s.sum ≤ 0 := h_np s fun y hy ↦ hnp y (hs ▸ Multiset.mem_cons_of_mem hy)
      rw [hs, Multiset.sum_cons] at hsum0; linarith [hnp ν hν_mem])
    push Not at hnot_nn hnot_np; exact ⟨hnot_nn, hnot_np⟩
  obtain ⟨⟨μ₁, hμ₁, hμ₁_neg⟩, ⟨μ₂, hμ₂, hμ₂_pos⟩⟩ := hpos_neg
  rw [distinctEigenvalueCount_def]
  have hsub : ({μ₁, 0, μ₂} : Finset ℝ) ⊆ (symmSpectrum A).toFinset := by
    simp [Finset.insert_subset_iff, hμ₁, h0_mem, hμ₂]
  exact (Finset.card_eq_three.mpr
    ⟨μ₁, 0, μ₂, hμ₁_neg.ne, (hμ₁_neg.trans hμ₂_pos).ne, hμ₂_pos.ne, rfl⟩).symm.trans_le
    (Finset.card_le_card hsub)

end JM12Corollaries

/-! ### 4. Balanced Complete Tripartite Graphs $K_{r,r,r}$ (Proposition 4.11) -/

section BalancedTripartite

/-- **Proposition 4.11 (`K_{r,r,r}`, part 1)**: For `r ≥ 1`, both `[r, 2 * r]` and `[2 * r, r]`
belong to `hollowOrderedMultiplicityLists (completeEquipartiteGraph 3 r)`. -/
theorem mem_hollowOrderedMultiplicityLists_completeEquipartiteGraph_three {r : ℕ} (hr : 1 ≤ r) :
    [r, 2 * r] ∈ hollowOrderedMultiplicityLists (completeEquipartiteGraph 3 r) ∧
      [2 * r, r] ∈ hollowOrderedMultiplicityLists (completeEquipartiteGraph 3 r) := by
  obtain ⟨V, W, hV, hW, hV_ne, hW_ne, hVW_ne⟩ := exists_orthogonal_pair_all_ne_zero r
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hWW : W * Wᵀ = 1 := mul_eq_one_comm.mp hW
  let B : Fin 3 → Matrix (Fin r) (Fin r) ℝ := ![V, 1, W]
  have hB_left : (B 0)ᵀ * B 0 + (B 1)ᵀ * B 1 + (B 2)ᵀ * B 2 =
      3 • (1 : Matrix (Fin r) (Fin r) ℝ) := by simp [B, hV, hW]; norm_num
  have hB_diag : ∀ k : Fin 3, B k * (B k)ᵀ = 1 := fun k ↦ by fin_cases k <;> simp [B, hVV, hWW]
  let s : ℝ := (Real.sqrt 3)⁻¹
  have hs_sq : s ^ 2 = (1 : ℝ) / 3 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  let Y : Matrix (Fin 3 × Fin r) (Fin r) ℝ := Matrix.of fun p j ↦ s * B p.1 p.2 j
  have hY_orth : Yᵀ * Y = 1 := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hblk : ∀ k : Fin 3, (∑ a : Fin r, Yᵀ i (k, a) * Y (k, a) j) =
        s ^ 2 * ((B k)ᵀ * B k) i j := fun k ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Y, Matrix.transpose_apply]; ring
    have hsum3 : ((B 0)ᵀ * B 0) i j + ((B 1)ᵀ * B 1) i j + ((B 2)ᵀ * B 2) i j =
        3 * (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        congrFun (congrFun hB_left i) j
    rw [hblk 0, hblk 1, hblk 2, ← mul_add, ← mul_add, hsum3, ← mul_assoc, hs_sq]; norm_num
  let P : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) ℝ := Y * Yᵀ
  have hP_sym : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : P * P = P := by
    rw [show P * P = Y * (Yᵀ * Y) * Yᵀ by simp only [P, Matrix.mul_assoc],
      hY_orth, Matrix.mul_one]
  have hP_trace : P.trace = r := by
    rw [Matrix.trace_mul_comm Y Yᵀ, hY_orth, Matrix.trace_one, Fintype.card_fin]
  have hP_eigs : ∀ μ ∈ symmSpectrum P, μ = 0 ∨ μ = 1 := fun μ hμ ↦ by
    obtain ⟨v, hv, hPv⟩ := (mem_symmSpectrum_iff hP_sym).mp hμ
    have hP2v : (P * P) *ᵥ v = μ ^ 2 • v := by
      rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_smul, hPv, smul_smul, sq]
    rw [hP_idem, hPv] at hP2v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have heq := congrFun hP2v i; simp only [Pi.smul_apply, smul_eq_mul] at heq
    have hfac : μ * (μ - 1) = 0 := by
      have := (mul_eq_zero.mp (by linarith : (μ ^ 2 - μ) * v i = 0)).resolve_right hi; linarith
    exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
  let a := (symmSpectrum P).count (0 : ℝ)
  let b := (symmSpectrum P).count (1 : ℝ)
  have hP_split : symmSpectrum P = Multiset.replicate a 0 + Multiset.replicate b 1 := by
    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h0 : (0 : ℝ) = x <;> by_cases h1 : (1 : ℝ) = x
    · linarith
    · subst h0; simp [a]
    · subst h1; simp [b]
    · simp only [h0, h1, ↓reduceIte, add_zero]
      exact Multiset.count_eq_zero.mpr fun hx ↦
        (hP_eigs x hx).elim (Ne.symm h0) (Ne.symm h1)
  have hcardP : a + b = 3 * r := by
    have := card_symmSpectrum hP_sym
    rwa [hP_split, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  have hb_eq : b = r := by
    have htr := sum_symmSpectrum hP_sym
    rw [hP_split, hP_trace, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      nsmul_zero, zero_add, nsmul_eq_mul, mul_one] at htr
    exact Nat.cast_injective (R := ℝ) htr
  have ha_eq : a = 2 * r := by omega
  let M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) ℝ := (-3 : ℝ) • P + (1 : ℝ) • 1
  have hM_sym : M.IsSymm := (hP_sym.smul (-3)).add (Matrix.isSymm_one.smul 1)
  have hM_mem : M ∈ hollowSymmPattern (completeEquipartiteGraph 3 r) ℝ := by
    have hP_blk : ∀ (k₁ k₂ : Fin 3) (i j : Fin r),
        P (k₁, i) (k₂, j) = s ^ 2 * (B k₁ * (B k₂)ᵀ) i j := fun k₁ k₂ i j ↦ by
      simp only [P, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [Y, Matrix.transpose_apply]; ring
    have hM_blk : ∀ (k₁ k₂ : Fin 3) (i j : Fin r), M (k₁, i) (k₂, j) =
        -(B k₁ * (B k₂)ᵀ) i j + (if k₁ = k₂ ∧ i = j then 1 else 0) := fun k₁ k₂ i j ↦ by
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_mul,
        hP_blk, Prod.mk.injEq]
      have h3s2 : (-3 : ℝ) * s ^ 2 = -1 := by rw [hs_sq]; ring
      rw [← mul_assoc, h3s2, neg_one_mul]
    rw [mem_hollowSymmPattern_iff, SimpleGraph.mem_symmPattern_iff, isHollow_iff]
    refine ⟨⟨hM_sym, fun p q _ ↦ ?_⟩, fun ⟨k, i⟩ ↦ by simp [hM_blk, hB_diag k]⟩
    rcases p with ⟨k₁, i⟩; rcases q with ⟨k₂, j⟩
    rw [hM_blk, completeEquipartiteGraph_adj]
    by_cases hk : k₁ = k₂
    · subst hk; simp [hB_diag k₁, Matrix.one_apply]
    · simp only [hk, false_and, ↓reduceIte, add_zero, ne_eq, not_false_eq_true, iff_true,
        neg_ne_zero]
      have hWV : (W * Vᵀ) i j = (V * Wᵀ) j i := by
        rw [← Matrix.transpose_apply (V * Wᵀ) i j, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      fin_cases k₁ <;> fin_cases k₂ <;> first
        | exact absurd rfl hk
        | simpa [B, hWV] using hV_ne i j | simpa [B, hWV] using hV_ne j i
        | simpa [B, hWV] using hW_ne i j | simpa [B, hWV] using hW_ne j i
        | simpa [B, hWV] using hVW_ne i j | simpa [B, hWV] using hVW_ne j i
  have hM_spec : symmSpectrum M = Multiset.replicate r (-2) + Multiset.replicate (2 * r) 1 := by
    rw [show M = (-3 : ℝ) • P + (1 : ℝ) • 1 from rfl,
      symmSpectrum_add_smul_one (hP_sym.smul (-3)) 1, symmSpectrum_smul hP_sym (-3),
      hP_split, ha_eq, hb_eq, Multiset.map_add, Multiset.map_add, Multiset.map_replicate,
      Multiset.map_replicate, Multiset.map_replicate, Multiset.map_replicate]
    norm_num; exact add_comm _ _
  have homl : orderedMultiplicityList M = [r, 2 * r] := by
    have hμ : StrictMono (![-2, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
    have hm : ∀ i : Fin 2, 0 < (![r, 2 * r] : Fin 2 → ℕ) i := fun i ↦ by
      fin_cases i <;> simp <;> omega
    have hsp : symmSpectrum M = ∑ i : Fin 2,
        Multiset.replicate ((![r, 2 * r] : Fin 2 → ℕ) i) ((![-2, 1] : Fin 2 → ℝ) i) := by
      rw [hM_spec, Fin.sum_univ_two]; rfl
    simpa using (orderedMultiplicityList_eq_of_symmSpectrum_eq hμ hm hsp).2
  have hmem1 : [r, 2 * r] ∈ hollowOrderedMultiplicityLists (completeEquipartiteGraph 3 r) :=
    mem_hollowOrderedMultiplicityLists_iff.mpr ⟨M, hM_mem, homl⟩
  exact ⟨hmem1, by simpa using reverse_mem_hollowOrderedMultiplicityLists hmem1⟩

/-- **Proposition 4.11 (`K_{r,r,r}`, part 2)**: For `r ≥ 1`,
`minHollowDistinctEigenvalues (completeEquipartiteGraph 3 r) = 2`. -/
theorem minHollowDistinctEigenvalues_completeEquipartiteGraph_three {r : ℕ} (hr : 1 ≤ r) :
    minHollowDistinctEigenvalues (completeEquipartiteGraph 3 r) = 2 := by
  have : Nonempty (Fin 3 × Fin r) := ⟨(0, ⟨0, hr⟩)⟩
  obtain ⟨hmem, -⟩ := mem_hollowOrderedMultiplicityLists_completeEquipartiteGraph_three hr
  obtain ⟨M, hM, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  refine le_antisymm ((minHollowDistinctEigenvalues_le hM).trans_eq (by
    rw [← length_orderedMultiplicityList, homl]; rfl)) ?_
  rw [le_minHollowDistinctEigenvalues_iff]
  intro A hA
  have ⟨hApat, _⟩ := mem_hollowSymmPattern_iff.mp hA
  have hpos := distinctEigenvalueCount_pos hApat.1
  by_contra! hlt
  have hq1 : distinctEigenvalueCount A = 1 := by omega
  rw [distinctEigenvalueCount_def] at hq1
  obtain ⟨μ, hset⟩ := Finset.card_eq_one.mp hq1
  have hmult : eigenvalueMultiplicity A μ = Fintype.card (Fin 3 × Fin r) := by
    rw [eigenvalueMultiplicity_def, ← card_symmSpectrum hApat.1, Multiset.count_eq_card]
    exact fun x hx ↦ (Finset.mem_singleton.mp (hset ▸ Multiset.mem_toFinset.mpr hx)).symm
  classical
  rw [eigenvalueMultiplicity_eq_sub_rank hApat.1 μ] at hmult
  have hle_c := (A - μ • (1 : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) ℝ)).rank_le_card_width
  have hrank0 : (A - μ • (1 : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) ℝ)).rank = 0 := by omega
  have hA_eq : A = μ • (1 : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) ℝ) :=
    sub_eq_zero.mp (eq_zero_of_rank_eq_zero hrank0)
  have hne : ((0 : Fin 3), (⟨0, hr⟩ : Fin r)) ≠ (1, ⟨0, hr⟩) := by simp [Prod.ext_iff]
  have hnz := (hApat.2 _ _ hne).mpr (by simp [completeEquipartiteGraph] :
    (completeEquipartiteGraph 3 r).Adj (0, ⟨0, hr⟩) (1, ⟨0, hr⟩))
  simp [hA_eq, hne] at hnz

end BalancedTripartite

end Papers.arxiv_2202_02633
