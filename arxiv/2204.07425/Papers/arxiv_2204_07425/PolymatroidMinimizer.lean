module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07425.ApproxPolytope
public import Papers.arxiv_2204_07425.ExtremeStable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Row-Marginal Vector and Sinkhorn Block-Diagonalization

Formalizes `p*` (`ρ*`), KKT optimality over `approxRowPolytope A c` for the reversed KL objective
`p ↦ klDivWithTop p r` (Proposition 3.3, ), and Theorem 3.4 /
block-diagonalization of `(M*, N*)` from Section 3 of Hayashi–Hirai–Sakabe,
*"Finding Hall Blockers by Matrix Scaling"*
(`matrixscaling_rev.tex`, `arXiv:2204.07425v2`, lines 975–1041),
under standard Lean axioms.

## Main declarations & source correspondence
- `extremeRowBlockOf`, `extremeColBlockOf`, `optRowMarginal`, `optRowMarginal_pos`,
  `sum_optRowMarginal_block`, `sum_optRowMarginal_extremeRowSet`, `sum_optRowMarginal_eq`:
  block assignments and `ρ*` (`eqn:r*`, `matrixscaling_rev.tex:975-988`).
- `optRowMarginal_mem_approxRowPolytope`, `kkt_grad_kl_rev_eq_sum_indicator`,
  `sum_grad_kl_rev_mul_sub_nonneg`, `isMinOn_klDivWithTop_rev_optRowMarginal`,
  `eq_optRowMarginal_of_isMinOn_klDivWithTop_rev`: Proposition 3.3 (,
  Eq. `(3.8)` , `matrixscaling_rev.tex:992-1026`).
- `sinkhornLimit_snd_rowSum_eq_optRowMarginal`, `sum_sinkhornLimit_snd_rowBlock_nonadj`,
  `sinkhornLimit_snd_offDiag_zero`, `sinkhornLimit_fst_offDiag_zero`,
  `sinkhornLimit_snd_diagBlock_rowSum`, `sinkhornLimit_snd_diagBlock_colSum`,
  `sinkhornLimit_fst_diagBlock_rowSum`, `sinkhornLimit_fst_diagBlock_colSum`: Theorem 3.4 and
  block-diagonalization of `(M*, N*)` (, `matrixscaling_rev.tex:1029-1041`).
-/

public section

namespace Papers.arxiv_2204_07425

open Matrix

private lemma nonempty_of_col_pos {ι κ : Type*} [Fintype ι] [Nonempty κ] {A : Matrix ι κ ℝ}
    (h : ∀ j, 0 < ∑ i, A i j) : Nonempty ι :=
  not_isEmpty_iff.mp fun _ ↦ let ⟨j⟩ := ‹Nonempty κ›; (h j).ne' (by simp)
private lemma sum_eq_sum_extremeRowBlock {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (f : ι → ℝ) :
    ∑ i, f i = ∑ k : Fin (extremeCount A r c), ∑ i ∈ extremeRowBlock A r c k, f i := by
  classical
  rw [← biUnion_extremeRowBlock_eq_univ hA_row hA_col hr hc]
  exact Finset.sum_biUnion fun _ _ _ _ hne ↦
    pairwise_disjoint_extremeRowBlock hA_row hA_col hr hc hne
private lemma sum_eq_sum_extremeColBlock {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (g : κ → ℝ) :
    ∑ j, g j = ∑ k : Fin (extremeCount A r c), ∑ j ∈ extremeColBlock A r c k, g j := by
  classical
  rw [← biUnion_extremeColBlock_eq_univ hA_row hA_col hr hc]
  exact Finset.sum_biUnion fun _ _ _ _ hne ↦
    pairwise_disjoint_extremeColBlock hA_row hA_col hr hc hne
private lemma sum_eq_diag_add_gt {n : ℕ} (k : Fin n) (f : Fin n → ℝ) (h0 : ∀ l < k, f l = 0) :
    ∑ l, f l = f k + ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), f l := by
  classical rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; congr 1
  refine (Finset.sum_subset (fun l hl ↦ Finset.mem_erase.mpr
    ⟨(Finset.mem_filter.mp hl).2.ne', Finset.mem_univ _⟩) fun l hl hnot ↦ ?_).symm
  exact h0 l (lt_of_le_of_ne (not_lt.mp fun h ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (Finset.ne_of_mem_erase hl))

/-! ### Optimal row-marginal vector `p*` (`eqn:r*`, `matrixscaling_rev.tex:975-988`) -/

section OptimalRowMarginal
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Unique DM row-block index `k` with `i ∈ extremeRowBlock A r c k`. -/
noncomputable def extremeRowBlockOf {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (i : ι) : Fin (extremeCount A r c) :=
  have : Nonempty ι := ⟨i⟩
  Classical.choose (exists_unique_mem_extremeRowBlock hA_row hA_col hr hc i).exists
/-- Every row index `i` lies in `extremeRowBlock A r c (extremeRowBlockOf ... i)`. -/
theorem extremeRowBlockOf_mem {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (i : ι) :
    i ∈ extremeRowBlock A r c (extremeRowBlockOf hA_row hA_col hr hc i) :=
  have : Nonempty ι := ⟨i⟩
  (exists_unique_mem_extremeRowBlock hA_row hA_col hr hc i).exists.choose_spec
/-- If `i ∈ extremeRowBlock A r c k`, then `extremeRowBlockOf ... i = k`. -/
theorem extremeRowBlockOf_eq_of_mem {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {k : Fin (extremeCount A r c)} {i : ι}
    (hi : i ∈ extremeRowBlock A r c k) : extremeRowBlockOf hA_row hA_col hr hc i = k :=
  have : Nonempty ι := ⟨i⟩
  (exists_unique_mem_extremeRowBlock hA_row hA_col hr hc i).unique
    (extremeRowBlockOf_mem hA_row hA_col hr hc i) hi
/-- Unique DM column-block index `k` with `j ∈ extremeColBlock A r c k`. -/
noncomputable def extremeColBlockOf {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (j : κ) : Fin (extremeCount A r c) :=
  have : Nonempty κ := ⟨j⟩; have : Nonempty ι := nonempty_of_col_pos hA_col
  Classical.choose (exists_unique_mem_extremeColBlock hA_row hA_col hr hc j).exists
/-- Every column index `j` lies in `extremeColBlock A r c (extremeColBlockOf ... j)`. -/
theorem extremeColBlockOf_mem {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (j : κ) :
    j ∈ extremeColBlock A r c (extremeColBlockOf hA_row hA_col hr hc j) :=
  have : Nonempty κ := ⟨j⟩; have : Nonempty ι := nonempty_of_col_pos hA_col
  (exists_unique_mem_extremeColBlock hA_row hA_col hr hc j).exists.choose_spec
/-- If `j ∈ extremeColBlock A r c k`, then `extremeColBlockOf ... j = k`. -/
theorem extremeColBlockOf_eq_of_mem {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {k : Fin (extremeCount A r c)} {j : κ}
    (hj : j ∈ extremeColBlock A r c k) : extremeColBlockOf hA_row hA_col hr hc j = k :=
  have : Nonempty κ := ⟨j⟩; have : Nonempty ι := nonempty_of_col_pos hA_col
  (exists_unique_mem_extremeColBlock hA_row hA_col hr hc j).unique
    (extremeColBlockOf_mem hA_row hA_col hr hc j) hj
/-- Optimal row-marginal vector `p*`, equal to `(C_k / R_k) * r i` on each DM row block `I_k`. -/
noncomputable def optRowMarginal (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (i : ι) : ℝ := by
  classical exact if h : ∃ k : Fin (extremeCount A r c), i ∈ extremeRowBlock A r c k then
    (extremeColWeight A r c h.choose / extremeRowWeight A r c h.choose) * r i else 0
/-- Definitional equality for `optRowMarginal`. -/
theorem optRowMarginal_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    optRowMarginal A r c = fun i ↦ by
      classical exact if h : ∃ k : Fin (extremeCount A r c), i ∈ extremeRowBlock A r c k then
        (extremeColWeight A r c h.choose / extremeRowWeight A r c h.choose) * r i else 0 := by
  rfl
/-- On block `I_k`, `optRowMarginal A r c i` equals `(C_k / R_k) * r i`. -/
theorem optRowMarginal_eq_of_mem {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {k : Fin (extremeCount A r c)} {i : ι}
    (hi : i ∈ extremeRowBlock A r c k) :
    optRowMarginal A r c i = (extremeColWeight A r c k / extremeRowWeight A r c k) * r i := by
  classical have : Nonempty ι := ⟨i⟩
  have hex : ∃ l : Fin (extremeCount A r c), i ∈ extremeRowBlock A r c l := ⟨k, hi⟩
  rw [optRowMarginal_def]; dsimp only; rw [dite_eq_left hex,
    (exists_unique_mem_extremeRowBlock hA_row hA_col hr hc i).unique hex.choose_spec hi]
/-- Block-index form of `optRowMarginal A r c i` using `extremeRowBlockOf`. -/
theorem optRowMarginal_eq {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (i : ι) :
    let k := extremeRowBlockOf hA_row hA_col hr hc i
    optRowMarginal A r c i = (extremeColWeight A r c k / extremeRowWeight A r c k) * r i :=
  optRowMarginal_eq_of_mem hA_row hA_col hr hc (extremeRowBlockOf_mem hA_row hA_col hr hc i)
/-- Every coordinate of `optRowMarginal A r c` is strictly positive. -/
theorem optRowMarginal_pos {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (i : ι) : 0 < optRowMarginal A r c i := by
  have : Nonempty ι := ⟨i⟩; rw [optRowMarginal_eq hA_row hA_col hr hc i]
  exact mul_pos (div_pos (extremeColWeight_pos hA_row hA_col hr hc _)
    (extremeRowWeight_pos hA_row hA_col hr hc _)) (hr i)
/-- Under the standing hypotheses, `0 < extremeCount A r c`. -/
theorem extremeCount_pos [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) : 0 < extremeCount A r c :=
  let ⟨k, _, _⟩ := exists_unique_mem_extremeRowBlock hA_row hA_col hr hc (Classical.arbitrary ι)
  lt_of_le_of_lt (Nat.zero_le k.1) k.isLt
/-- The sum of `optRowMarginal A r c` over row block `I_k` equals `C_k = c(J_k)`. -/
theorem sum_optRowMarginal_block [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : Fin (extremeCount A r c)) :
    ∑ i ∈ extremeRowBlock A r c k, optRowMarginal A r c i = extremeColWeight A r c k := by
  rw [Finset.sum_congr rfl fun i hi ↦ optRowMarginal_eq_of_mem hA_row hA_col hr hc hi,
    ← Finset.mul_sum, ← extremeRowWeight_apply,
    div_mul_cancel₀ _ (extremeRowWeight_pos hA_row hA_col hr hc k).ne']
/-- On every extreme row set `X_k`, `optRowMarginal` attains tightness: `p*(X_k) = c(Γ(X_k))`. -/
theorem sum_optRowMarginal_extremeRowSet [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : Fin (extremeCount A r c + 1)) :
    ∑ i ∈ extremeRowSet A r c k, optRowMarginal A r c i =
      neighborColWeight A c (extremeRowSet A r c k) := by
  classical
  have hpart : extremeRowSet A r c k = (Finset.univ.filter fun l : Fin (extremeCount A r c) ↦
      k ≤ l.castSucc).biUnion (extremeRowBlock A r c) := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ ⟨extremeRowBlockOf hA_row hA_col hr hc i, by
      by_contra! hlt
      exact (mem_extremeRowBlock_iff.mp (extremeRowBlockOf_mem hA_row hA_col hr hc i)).2
        ((strictAnti_extremeRowSet hA_row hA_col hr hc).antitone (Nat.succ_le_of_lt hlt) hi),
      extremeRowBlockOf_mem hA_row hA_col hr hc i⟩,
      fun ⟨_, hkl, hil⟩ ↦ (strictAnti_extremeRowSet hA_row hA_col hr hc).antitone hkl
        (mem_extremeRowBlock_iff.mp hil).1⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion fun _ _ _ _ hne ↦
    pairwise_disjoint_extremeRowBlock hA_row hA_col hr hc hne]
  simp_rw [sum_optRowMarginal_block hA_row hA_col hr hc]
  exact sum_extremeColBlock_eq_sum_from hA_row hA_col hr hc k
/-- The total sum of `optRowMarginal A r c` equals `∑ j, c j`. -/
theorem sum_optRowMarginal_eq [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) : ∑ i, optRowMarginal A r c i = ∑ j, c j := by
  have h := sum_optRowMarginal_extremeRowSet hA_row hA_col hr hc 0
  rwa [extremeRowSet_zero hA_row hA_col hr hc, neighborColWeight_univ_of_col_pos hA_col c] at h
end OptimalRowMarginal

/-! ### KKT optimality of `p*` (, `matrixscaling_rev.tex:992-1026`) -/

section PropMinimizer
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- `optRowMarginal A r c` belongs to `approxRowPolytope A c`. -/
theorem optRowMarginal_mem_approxRowPolytope [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    optRowMarginal A r c ∈ approxRowPolytope A c := by
  have hex : ∀ k : Fin (extremeCount A r c),
      ∃ Q : Matrix (extremeRowBlock A r c k) (extremeColBlock A r c k) ℝ,
        Q ∈ supportCone (A.submatrix Subtype.val Subtype.val) ∧
        HasMarginals Q (fun i ↦ r i.1 / extremeRowWeight A r c k)
          (fun j ↦ c j.1 / extremeColWeight A r c k) := fun k ↦ by
    have hdm := dm_block_approxScalable hA_row hA_col hr hc hA k
    rwa [approxScalable_iff_exists_hasMarginals (K := A.submatrix Subtype.val Subtype.val)
      fun i j ↦ hA i.1 j.1] at hdm
  choose B hB_cone hB_marg using hex
  let rowOf := extremeRowBlockOf hA_row hA_col hr hc
  let colOf := extremeColBlockOf hA_row hA_col hr hc
  let N : Matrix ι κ ℝ := of fun i j ↦ if hkl : rowOf i = colOf j then
    extremeColWeight A r c (rowOf i) * B (rowOf i)
      ⟨i, extremeRowBlockOf_mem hA_row hA_col hr hc i⟩
      ⟨j, hkl ▸ extremeColBlockOf_mem hA_row hA_col hr hc j⟩ else 0
  have hcast : ∀ {k₁ k₂ : Fin (extremeCount A r c)} (_ : k₁ = k₂)
      {i : ι} hi₁ hi₂ {j : κ} hj₁ hj₂, extremeColWeight A r c k₁ * B k₁ ⟨i, hi₁⟩ ⟨j, hj₁⟩ =
        extremeColWeight A r c k₂ * B k₂ ⟨i, hi₂⟩ ⟨j, hj₂⟩ := by rintro _ _ rfl _ _ _ _ _ _; rfl
  have hN_cone : N ∈ supportCone A := mem_supportCone_iff.mpr ⟨fun i j ↦ by
    dsimp only [N, of_apply]; split_ifs
    exacts [mul_nonneg (extremeColWeight_pos hA_row hA_col hr hc _).le
      ((mem_supportCone_iff.mp (hB_cone _)).1 _ _), le_rfl], fun i j hij ↦ by
    dsimp only [N, of_apply]; split_ifs
    · rw [(mem_supportCone_iff.mp (hB_cone _)).2 _ _ (by simpa using hij), mul_zero]
    · rfl⟩
  have hN_col : ∀ j, ∑ i, N i j = c j := fun j ↦ by
    let l := colOf j
    have hsub : ∑ i, N i j = ∑ i ∈ extremeRowBlock A r c l, N i j :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        dsimp only [N, of_apply]; split_ifs with hkl
        · exact (hi (by
            dsimp only [l]; rw [← hkl]; exact extremeRowBlockOf_mem hA_row hA_col hr hc i)).elim
        · rfl).symm
    rw [hsub, ← Finset.sum_attach (s := extremeRowBlock A r c l), ← Finset.univ_eq_attach]
    have hterm (i : extremeRowBlock A r c l) : N i.1 j = extremeColWeight A r c l *
        B l i ⟨j, extremeColBlockOf_mem hA_row hA_col hr hc j⟩ := by
      have hrow : rowOf i.1 = l := extremeRowBlockOf_eq_of_mem hA_row hA_col hr hc i.2
      dsimp only [N, of_apply]; rw [dite_eq_left hrow]; exact hcast hrow _ _ _ _
    simp_rw [hterm, ← Finset.mul_sum, ((hasMarginals_def _ _ _).mp (hB_marg l)).2 _]
    exact mul_div_cancel₀ _ (extremeColWeight_pos hA_row hA_col hr hc l).ne'
  have hN_row : (fun i ↦ ∑ j, N i j) = optRowMarginal A r c := by
    ext i; let k := rowOf i
    have hsub : ∑ j, N i j = ∑ j ∈ extremeColBlock A r c k, N i j :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        dsimp only [N, of_apply]; split_ifs with hkl
        · exact (hj (by
            dsimp only [k]; rw [hkl]; exact extremeColBlockOf_mem hA_row hA_col hr hc j)).elim
        · rfl).symm
    rw [hsub, ← Finset.sum_attach (s := extremeColBlock A r c k), ← Finset.univ_eq_attach]
    have hterm (j : extremeColBlock A r c k) : N i j.1 = extremeColWeight A r c k *
        B k ⟨i, extremeRowBlockOf_mem hA_row hA_col hr hc i⟩ j := by
      dsimp only [N, of_apply]
      rw [dite_eq_left (extremeColBlockOf_eq_of_mem hA_row hA_col hr hc j.2).symm]
    simp_rw [hterm, ← Finset.mul_sum, ((hasMarginals_def _ _ _).mp (hB_marg k)).1 _]
    rw [optRowMarginal_eq hA_row hA_col hr hc i]; ring
  rw [← hN_row]
  exact rowSum_mem_approxRowPolytope_of_mem_colMarginSlice hA
    (mem_colMarginSlice_iff.mpr ⟨hN_cone, hN_col⟩)
/-- KKT gradient decomposition of `1 - log (r i / p* i)` in terms of `1 - log (R_0 / C_0)` and
indicators of the extreme row sets `X_{k+1}`. -/
theorem kkt_grad_kl_rev_eq_sum_indicator [Nonempty ι] [DecidableEq ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (i : ι) :
    let hpos : 0 < extremeCount A r c := extremeCount_pos hA_row hA_col hr hc;
    let n := extremeCount A r c;
    1 - Real.log (r i / optRowMarginal A r c i) =
      (1 - Real.log (extremeRowWeight A r c ⟨0, hpos⟩ / extremeColWeight A r c ⟨0, hpos⟩)) -
        ∑ k : Fin (n - 1),
          (Real.log (extremeRowWeight A r c ⟨k.1 + 1, by omega⟩ /
              extremeColWeight A r c ⟨k.1 + 1, by omega⟩) -
            Real.log (extremeRowWeight A r c ⟨k.1, by omega⟩ /
              extremeColWeight A r c ⟨k.1, by omega⟩)) *
            (if i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩ then 1 else 0) := by
  intro hpos n; let m := extremeRowBlockOf hA_row hA_col hr hc i
  have hm_mem : i ∈ extremeRowBlock A r c m := extremeRowBlockOf_mem hA_row hA_col hr hc i
  have hratio : r i / optRowMarginal A r c i =
      extremeRowWeight A r c m / extremeColWeight A r c m := by
    rw [optRowMarginal_eq_of_mem hA_row hA_col hr hc hm_mem]
    field_simp [(hr i).ne', (extremeRowWeight_pos hA_row hA_col hr hc m).ne',
      (extremeColWeight_pos hA_row hA_col hr hc m).ne']
  let g : ℕ → ℝ := fun k ↦ if hk : k < n then
    Real.log (extremeRowWeight A r c ⟨k, hk⟩ / extremeColWeight A r c ⟨k, hk⟩) else 0
  have hmem (k : ℕ) (hk : k + 1 < n) : i ∈ extremeRowSet A r c ⟨k + 1, by omega⟩ ↔ k < m.1 :=
    ⟨fun hi ↦ not_le.mp fun hle ↦ (mem_extremeRowBlock_iff.mp hm_mem).2
        ((strictAnti_extremeRowSet hA_row hA_col hr hc).antitone
          (Fin.mk_le_mk.mpr (Nat.succ_le_succ hle)) hi),
      fun hlt ↦ (strictAnti_extremeRowSet hA_row hA_col hr hc).antitone
        (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)) (mem_extremeRowBlock_iff.mp hm_mem).1⟩
  have hsum_nat : (∑ k : Fin (n - 1),
      (Real.log (extremeRowWeight A r c ⟨k.1 + 1, by omega⟩ /
          extremeColWeight A r c ⟨k.1 + 1, by omega⟩) -
        Real.log (extremeRowWeight A r c ⟨k.1, by omega⟩ /
          extremeColWeight A r c ⟨k.1, by omega⟩)) *
        (if i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩ then 1 else 0)) =
      ∑ k ∈ Finset.range (n - 1), (if k < m.1 then g (k + 1) - g k else 0) := by
    rw [← Fin.sum_univ_eq_sum_range fun k ↦ if k < m.1 then g (k + 1) - g k else 0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : k.1 + 1 < n := by omega
    rw [show g (k.1 + 1) = _ from dite_eq_left hk1,
      show g k.1 = _ from dite_eq_left (Nat.lt_of_succ_lt hk1)]
    split_ifs with h₁ h₂ h₂
    exacts [by ring, absurd ((hmem k.1 hk1).mp h₁) h₂, absurd ((hmem k.1 hk1).mpr h₂) h₁, by ring]
  have hfilt : (∑ k ∈ Finset.range (n - 1), if k < m.1 then g (k + 1) - g k else 0) =
      ∑ k ∈ Finset.range m.1, (g (k + 1) - g k) := by
    rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨lt_of_lt_of_le hm (Nat.le_pred_of_lt m.isLt), hm⟩⟩
  rw [hratio, hsum_nat, hfilt, Finset.sum_range_sub g m.1,
    show g 0 = _ from dite_eq_left hpos, show g m.1 = _ from dite_eq_left m.isLt]; ring
/-- First-order KKT optimality for `p ↦ klDivWithTop p r` over `approxRowPolytope A c`:
`0 ≤ ∑ i, (1 - Real.log (r i / p* i)) * (p i - p* i)` for all `p ∈ approxRowPolytope A c`. -/
theorem sum_grad_kl_rev_mul_sub_nonneg [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {p : ι → ℝ}
    (hp : p ∈ approxRowPolytope A c) :
    0 ≤ ∑ i, (1 - Real.log (r i / optRowMarginal A r c i)) * (p i - optRowMarginal A r c i) := by
  classical
  have hp_base : p ∈ basePolyhedron (neighborColWeight A c) := by
    rw [← approxRowPolytope_eq_basePolyhedron hA hA_col fun j ↦ (hc j).le]; exact hp
  obtain ⟨hp_poly, hp_tot⟩ := mem_basePolyhedron_iff.mp hp_base
  rw [mem_extendedPolymatroid_iff] at hp_poly
  rw [neighborColWeight_univ_of_col_pos hA_col] at hp_tot
  let n := extremeCount A r c; let k0 : Fin n := ⟨0, extremeCount_pos hA_row hA_col hr hc⟩
  let s (k : Fin n) : ℝ :=
    Real.log (extremeRowWeight A r c k / extremeColWeight A r c k)
  have hkkt (i : ι) : 1 - Real.log (r i / optRowMarginal A r c i) = (1 - s k0) -
      ∑ k : Fin (n - 1), (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩) *
        (if i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩ then 1 else 0) :=
    kkt_grad_kl_rev_eq_sum_indicator hA_row hA_col hr hc i
  have hsplit : ∑ i, (1 - Real.log (r i / optRowMarginal A r c i)) *
        (p i - optRowMarginal A r c i) =
      (1 - s k0) * ∑ i, (p i - optRowMarginal A r c i) - ∑ k : Fin (n - 1),
        (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩) *
          ∑ i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩, (p i - optRowMarginal A r c i) := by
    have h1 : ∑ i, (1 - Real.log (r i / optRowMarginal A r c i)) *
          (p i - optRowMarginal A r c i) =
        (1 - s k0) * (∑ i, (p i - optRowMarginal A r c i)) -
          ∑ i, (∑ k : Fin (n - 1), (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩) *
            (if i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩ then 1 else 0)) *
            (p i - optRowMarginal A r c i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hkkt i, sub_mul]
    rw [h1]; congr 1
    calc ∑ i, (∑ k : Fin (n - 1), (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩) *
            (if i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩ then 1 else 0)) *
            (p i - optRowMarginal A r c i)
        = ∑ i, ∑ k : Fin (n - 1), (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩) *
            ((if i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩ then 1 else 0) *
              (p i - optRowMarginal A r c i)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      _ = ∑ k : Fin (n - 1), (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩) *
            ∑ i ∈ extremeRowSet A r c ⟨k.1 + 1, by omega⟩, (p i - optRowMarginal A r c i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsplit, show ∑ i, (p i - optRowMarginal A r c i) = 0 from by
    rw [Finset.sum_sub_distrib, hp_tot, sum_optRowMarginal_eq hA_row hA_col hr hc, sub_self],
    mul_zero, zero_sub, neg_nonneg]
  refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (Real.log_le_log
      (div_pos (extremeRowWeight_pos hA_row hA_col hr hc _)
        (extremeColWeight_pos hA_row hA_col hr hc _))
      (dm_slope_strictMono hA_row hA_col hr hc
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))).le)) ?_
  rw [Finset.sum_sub_distrib,
    sum_optRowMarginal_extremeRowSet hA_row hA_col hr hc ⟨k.1 + 1, by omega⟩]
  exact sub_nonpos.mpr (hp_poly _)
/-- `optRowMarginal A r c` minimizes `p ↦ klDivWithTop p r` over `approxRowPolytope A c`. -/
theorem isMinOn_klDivWithTop_rev_optRowMarginal [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    IsMinOn (fun p ↦ InformationTheory.klDivWithTop p r) (approxRowPolytope A c)
      (optRowMarginal A r c) := by
  rw [isMinOn_iff]; intro p hp
  have hr_ne : ∀ i, r i ≠ 0 := fun i ↦ (hr i).ne'
  have hps_pos := optRowMarginal_pos hA_row hA_col hr hc
  rw [InformationTheory.klDivWithTop_eq_coe (fun i hi ↦ absurd hi (hr_ne i)),
    InformationTheory.klDivWithTop_eq_coe (fun i hi ↦ absurd hi (hr_ne i)),
    WithTop.coe_le_coe]
  have hsum_eq : ∑ i, p i = ∑ i, optRowMarginal A r c i := by
    rw [sum_eq_of_mem_approxRowPolytope hp, sum_optRowMarginal_eq hA_row hA_col hr hc]
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv p (optRowMarginal A r c) :=
    InformationTheory.discreteKLDiv_nonneg_of_sum_le
      (nonneg_of_mem_approxRowPolytope hA hp) (fun i ↦ (hps_pos i).le) hsum_eq.symm.le
      fun i hi ↦ absurd hi (hps_pos i).ne'
  have hdiff : InformationTheory.discreteKLDiv p r -
        InformationTheory.discreteKLDiv (optRowMarginal A r c) r =
      InformationTheory.discreteKLDiv p (optRowMarginal A r c) +
        ∑ i, (1 - Real.log (r i / optRowMarginal A r c i)) * (p i - optRowMarginal A r c i) := by
    rw [InformationTheory.discreteKLDiv_eq_sum_sub (fun i hi ↦ absurd hi (hr_ne i)),
      InformationTheory.discreteKLDiv_eq_sum_sub (fun i hi ↦ absurd hi (hr_ne i)),
      InformationTheory.discreteKLDiv_eq_sum_sub (fun i hi ↦ absurd hi (hps_pos i).ne'),
      ← Finset.sum_sub_distrib]
    have hzero : ∑ i, (p i - optRowMarginal A r c i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hterm (i : ι) : (p i * Real.log (p i) - p i * Real.log (r i)) -
        (optRowMarginal A r c i * Real.log (optRowMarginal A r c i) -
          optRowMarginal A r c i * Real.log (r i)) =
        (p i * Real.log (p i) - p i * Real.log (optRowMarginal A r c i)) +
          (1 - Real.log (r i / optRowMarginal A r c i)) * (p i - optRowMarginal A r c i) -
          (p i - optRowMarginal A r c i) := by
      rw [Real.log_div (hr_ne i) (hps_pos i).ne']; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hzero, sub_zero, Finset.sum_add_distrib]
  linarith [sum_grad_kl_rev_mul_sub_nonneg hA hA_row hA_col hr hc hp]
/-- Uniqueness of the KL minimizer: any minimizer of `p ↦ klDivWithTop p r` on
`approxRowPolytope A c` equals `optRowMarginal A r c`. -/
theorem eq_optRowMarginal_of_isMinOn_klDivWithTop_rev [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {p : ι → ℝ}
    (hp : p ∈ approxRowPolytope A c)
    (hmin : IsMinOn (fun q ↦ InformationTheory.klDivWithTop q r) (approxRowPolytope A c) p) :
    p = optRowMarginal A r c :=
  unique_isMinOn_klDivWithTop_rev_approxRowPolytope hA hr hp hmin
    (optRowMarginal_mem_approxRowPolytope hA hA_row hA_col hr hc)
    (isMinOn_klDivWithTop_rev_optRowMarginal hA hA_row hA_col hr hc)
end PropMinimizer

/-! ### Block-diagonalization (, `matrixscaling_rev.tex:1029-1041`) -/

section BlockDiagonalization
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Row marginals `N* 1` of the Sinkhorn limit equal the optimal row-marginal vector `p*`. -/
theorem sinkhornLimit_snd_rowSum_eq_optRowMarginal [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) = optRowMarginal A r c :=
  (eq_sinkhornLimit_snd_rowSum_of_isMinOn_rev hA hA_row hA_col hr hc
    (optRowMarginal_mem_approxRowPolytope hA hA_row hA_col hr hc)
    (isMinOn_klDivWithTop_rev_optRowMarginal hA hA_row hA_col hr hc)).symm
/-- Row-block mass of `N*` on `I_k × ([m] \ Y_{k.castSucc})` and `I_k × Y_{k.castSucc}`:
the former equals `C_k` and the latter equals `0`. -/
theorem sum_sinkhornLimit_snd_rowBlock_nonadj [Nonempty ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (k : Fin (extremeCount A r c)) :
    (∑ i ∈ extremeRowBlock A r c k,
        ∑ j ∈ Finset.univ \ extremeColSet A r c k.castSucc, (sinkhornLimit A r c).2 i j =
      extremeColWeight A r c k) ∧
      ∑ i ∈ extremeRowBlock A r c k,
        ∑ j ∈ extremeColSet A r c k.castSucc, (sinkhornLimit A r c).2 i j = 0 := by
  have hN_cone := (mem_colMarginSlice_iff.mp
    (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1
  have hstab := isSupportStable_iff.mp (isExtremeStable_iff.mp
    (isExtremeStable_extremeRowSet_extremeColSet hA_row hA_col hr hc k.castSucc)).1
  have hzero : ∑ i ∈ extremeRowBlock A r c k,
      ∑ j ∈ extremeColSet A r c k.castSucc, (sinkhornLimit A r c).2 i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
      (mem_supportCone_iff.mp hN_cone).2 i j (hstab i (mem_extremeRowBlock_iff.mp hi).1 j hj)
  refine ⟨?_, hzero⟩
  have htot : ∑ i ∈ extremeRowBlock A r c k,
      ∑ j, (sinkhornLimit A r c).2 i j = extremeColWeight A r c k := by
    simp_rw [congrFun (sinkhornLimit_snd_rowSum_eq_optRowMarginal hA hA_row hA_col hr hc)]
    exact sum_optRowMarginal_block hA_row hA_col hr hc k
  simp_rw [← Finset.sum_sdiff (Finset.subset_univ (extremeColSet A r c k.castSucc))] at htot
  rw [Finset.sum_add_distrib, hzero, add_zero] at htot; exact htot
private lemma sinkhornLimit_snd_upperRight_zero [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    ∀ (m : ℕ) (k : Fin (extremeCount A r c)), k.1 = m → ∀ l : Fin (extremeCount A r c), k < l →
      ∑ i ∈ extremeRowBlock A r c k,
        ∑ j ∈ extremeColBlock A r c l, (sinkhornLimit A r c).2 i j = 0 := by
  classical
  obtain ⟨hN_nonneg, hN_supp⟩ := mem_supportCone_iff.mp (mem_colMarginSlice_iff.mp
    (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hkm l hkl
    have hdiag : ∑ i ∈ extremeRowBlock A r c k,
        ∑ j ∈ extremeColBlock A r c k, (sinkhornLimit A r c).2 i j =
        extremeColWeight A r c k := by
      have hcol : ∑ i : ι, ∑ j ∈ extremeColBlock A r c k, (sinkhornLimit A r c).2 i j =
          extremeColWeight A r c k := by
        rw [Finset.sum_comm (f := fun i j ↦ (sinkhornLimit A r c).2 i j)]
        simp_rw [sum_sinkhornLimit_snd_col hA hA_row hA_col hr hc, extremeColWeight_apply]
      rw [sum_eq_sum_extremeRowBlock hA_row hA_col hr hc,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hcol
      have hother : ∑ g ∈ Finset.univ.erase k, ∑ i ∈ extremeRowBlock A r c g,
          ∑ j ∈ extremeColBlock A r c k, (sinkhornLimit A r c).2 i j = 0 :=
        Finset.sum_eq_zero fun g hg ↦ (lt_or_gt_of_ne (Finset.ne_of_mem_erase hg)).elim
          (fun hgk ↦ ih g.1 (hkm ▸ hgk) g rfl k hgk)
          (fun hkg ↦ Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
            hN_supp i j (extremeBlock_lowerLeft_zero hA_row hA_col hr hc hkg hi hj))
      rwa [hother, add_zero] at hcol
    have hrow : ∑ i ∈ extremeRowBlock A r c k,
        ∑ j : κ, (sinkhornLimit A r c).2 i j = extremeColWeight A r c k := by
      simp_rw [congrFun (sinkhornLimit_snd_rowSum_eq_optRowMarginal hA hA_row hA_col hr hc)]
      exact sum_optRowMarginal_block hA_row hA_col hr hc k
    rw [Finset.sum_congr rfl fun i _ ↦
      sum_eq_sum_extremeColBlock hA_row hA_col hr hc fun j ↦ (sinkhornLimit A r c).2 i j,
      Finset.sum_comm, sum_eq_diag_add_gt k _ fun l' hl' ↦
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
          hN_supp i j (extremeBlock_lowerLeft_zero hA_row hA_col hr hc hl' hi hj),
      hdiag] at hrow
    have hsum_all : (∑ l' ∈ Finset.univ.filter (k < ·), ∑ i ∈ extremeRowBlock A r c k,
        ∑ j ∈ extremeColBlock A r c l', (sinkhornLimit A r c).2 i j) = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hN_nonneg i j).mp hsum_all l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩)
/-- Every off-diagonal block entry of `N* = (sinkhornLimit A r c).2` is zero. -/
theorem sinkhornLimit_snd_offDiag_zero [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {k₁ k₂ : Fin (extremeCount A r c)} (hne : k₁ ≠ k₂)
    {i : ι} (hi : i ∈ extremeRowBlock A r c k₁) {j : κ} (hj : j ∈ extremeColBlock A r c k₂) :
    (sinkhornLimit A r c).2 i j = 0 := by
  have hN_cone := (mem_colMarginSlice_iff.mp
    (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1
  have hN_nonneg := (mem_supportCone_iff.mp hN_cone).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsum0 := sinkhornLimit_snd_upperRight_zero hA hA_row hA_col hr hc k₁.1 k₁ rfl k₂ hlt
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hN_nonneg i' j').mp hsum0 i hi
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hN_nonneg i j').mp hi0 j hj
  · exact (mem_supportCone_iff.mp hN_cone).2 i j
      (extremeBlock_lowerLeft_zero hA_row hA_col hr hc hgt hi hj)
/-- Every off-diagonal block entry of `M* = (sinkhornLimit A r c).1` is zero. -/
theorem sinkhornLimit_fst_offDiag_zero [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {k₁ k₂ : Fin (extremeCount A r c)} (hne : k₁ ≠ k₂)
    {i : ι} (hi : i ∈ extremeRowBlock A r c k₁) {j : κ} (hj : j ∈ extremeColBlock A r c k₂) :
    (sinkhornLimit A r c).1 i j = 0 :=
  (sinkhornLimit_eq_zero_iff hA hA_row hA_col hr hc i j).mpr
    (sinkhornLimit_snd_offDiag_zero hA hA_row hA_col hr hc hne hi hj)
/-- Within diagonal block `k`, row `i ∈ I_k` of `N*` sums to `(C_k / R_k) * r i`. -/
theorem sinkhornLimit_snd_diagBlock_rowSum [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    {k : Fin (extremeCount A r c)} {i : ι} (hi : i ∈ extremeRowBlock A r c k) :
    ∑ j ∈ extremeColBlock A r c k, (sinkhornLimit A r c).2 i j =
      (extremeColWeight A r c k / extremeRowWeight A r c k) * r i := by
  rw [Finset.sum_subset (Finset.subset_univ (extremeColBlock A r c k)) fun j _ hj ↦ by
      refine sinkhornLimit_snd_offDiag_zero hA hA_row hA_col hr hc ?_ hi
        (extremeColBlockOf_mem hA_row hA_col hr hc j)
      exact fun h ↦ hj (h.symm ▸ extremeColBlockOf_mem hA_row hA_col hr hc j),
    congrFun (sinkhornLimit_snd_rowSum_eq_optRowMarginal hA hA_row hA_col hr hc) i,
    optRowMarginal_eq_of_mem hA_row hA_col hr hc hi]
/-- Within diagonal block `k`, column `j ∈ J_k` of `N*` sums to `c j`. -/
theorem sinkhornLimit_snd_diagBlock_colSum [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    {k : Fin (extremeCount A r c)} {j : κ} (hj : j ∈ extremeColBlock A r c k) :
    ∑ i ∈ extremeRowBlock A r c k, (sinkhornLimit A r c).2 i j = c j := by
  rw [Finset.sum_subset (Finset.subset_univ (extremeRowBlock A r c k)) fun i _ hi ↦ by
      refine sinkhornLimit_snd_offDiag_zero hA hA_row hA_col hr hc ?_
        (extremeRowBlockOf_mem hA_row hA_col hr hc i) hj
      exact fun h ↦ hi (h ▸ extremeRowBlockOf_mem hA_row hA_col hr hc i),
    sum_sinkhornLimit_snd_col hA hA_row hA_col hr hc]
/-- Within diagonal block `k`, row `i ∈ I_k` of `M*` sums to `r i`. -/
theorem sinkhornLimit_fst_diagBlock_rowSum [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    {k : Fin (extremeCount A r c)} {i : ι} (hi : i ∈ extremeRowBlock A r c k) :
    ∑ j ∈ extremeColBlock A r c k, (sinkhornLimit A r c).1 i j = r i := by
  rw [Finset.sum_subset (Finset.subset_univ (extremeColBlock A r c k)) fun j _ hj ↦ by
      refine sinkhornLimit_fst_offDiag_zero hA hA_row hA_col hr hc ?_ hi
        (extremeColBlockOf_mem hA_row hA_col hr hc j)
      exact fun h ↦ hj (h.symm ▸ extremeColBlockOf_mem hA_row hA_col hr hc j),
    sum_sinkhornLimit_fst_row hA hA_row hA_col hr hc]
/-- Within diagonal block `k`, column `j ∈ J_k` of `M*` sums to `(R_k / C_k) * c j`. -/
theorem sinkhornLimit_fst_diagBlock_colSum [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    {k : Fin (extremeCount A r c)} {j : κ} (hj : j ∈ extremeColBlock A r c k) :
    ∑ i ∈ extremeRowBlock A r c k, (sinkhornLimit A r c).1 i j =
      (extremeRowWeight A r c k / extremeColWeight A r c k) * c j := by
  have hM := sinkhornLimit_fst_eq_rowMargScale hA hA_row hA_col hr hc
  have hterm : ∀ i ∈ extremeRowBlock A r c k, (sinkhornLimit A r c).1 i j =
      (extremeRowWeight A r c k / extremeColWeight A r c k) * (sinkhornLimit A r c).2 i j := by
    intro i hi
    have hsum : ∑ j', (sinkhornLimit A r c).2 i j' =
        (extremeColWeight A r c k / extremeRowWeight A r c k) * r i := by
      rw [congrFun (sinkhornLimit_snd_rowSum_eq_optRowMarginal hA hA_row hA_col hr hc) i,
        optRowMarginal_eq_of_mem hA_row hA_col hr hc hi]
    rw [hM, rowMargScale_apply_of_sum_ne_zero
      (sum_sinkhornLimit_snd_row_pos hA hA_row hA_col hr hc i).ne' j, hsum]
    field_simp [(hr i).ne', (extremeRowWeight_pos hA_row hA_col hr hc k).ne',
      (extremeColWeight_pos hA_row hA_col hr hc k).ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sinkhornLimit_snd_diagBlock_colSum hA hA_row hA_col hr hc hj]
end BlockDiagonalization

end Papers.arxiv_2204_07425
