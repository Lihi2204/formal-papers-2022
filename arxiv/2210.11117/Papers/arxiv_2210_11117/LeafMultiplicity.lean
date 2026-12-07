module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.Basic

import Papers.arxiv_2210_11117.DGGBijection
import Papers.arxiv_2210_11117.Determinant
import Papers.arxiv_2210_11117.UniqueCNMCount

/-!
# Leaf Multiplicity Counts `b(n, k)`, Lower Bound, and Open Conjectures

This module formalizes the leaf multiplicity counts `b(n, k)` counting permutations on `Fin n`
realized by exactly `k` complete non-ambiguous matrices (`CNM n`), proves the lower bound
`2 * b(n, k) ≤ b(n + 1, k)` for `2 ≤ n` (together with its sharpness failure at `n = 1, k = 1`),
verifies the small-size table entries for `n = 1, 2, 3`, and states the open multiplicity
conjectures of Section 5 as explicit `Prop` predicates inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmCountOfPerm`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmCountOfPerm_def`: number of `n × n` CNMs having
  associated permutation `σ`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.permCountWithCNMCount`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.permCountWithCNMCount_def`: `b(n, k)`, the number of
  permutations on `Fin n` realized by exactly `k` CNMs.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.perm_last_ne_last_of_cnm`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.perm_zero_ne_zero_of_cnm`: for `2 ≤ n`, `M.perm`
  fixes neither `n - 1` nor `0`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmCountOfPerm_symm`: invariance of
  `cnmCountOfPerm` under permutation inversion via `CNM.transpose`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.embedPerm`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.extRow`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.extCol`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmCountOfPerm_extRow`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmCountOfPerm_extCol`: permutation extensions to
  `Fin (n + 1)` preserving `cnmCountOfPerm` for `2 ≤ n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.two_mul_permCountWithCNMCount_le`: Theorem 5.2,
  `2 * b(n, k) ≤ b(n + 1, k)` for `2 ≤ n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.permCountWithCNMCount_one_one`,
  `permCountWithCNMCount_two_one`, `not_two_mul_permCountWithCNMCount_le_one`,
  `permCountWithCNMCount_three_zero`, `permCountWithCNMCount_three_one`,
  `permCountWithCNMCount_three_two`, `one_le_permCountWithCNMCount_factorial`,
  `permCountWithCNMCount_one_eq_two_pow`: exact values for `n = 1, 2, 3`, sharpness witness at
  `n = 1`, `1 ≤ b(n, (n - 1)!)` (`0 < n`), and `b(n, 1) = 2 ^ (n - 2)` (`2 ≤ n`).
- `Papers.arxiv_2210_11117.NonAmbiguousTree.MaxCNATsConjecture`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.ShiftMultiplicityConjecture`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.NoFiveCNATsConjecture`: open conjectures of Section 5
  with `_def` lemmas.

## Source correspondence

Corresponds to Section 5 (`main.tex`, lines 965–1051) of Chen and Ohlig,
`arXiv:2210.11117v6` (`MaxCNATsConjecture` states "on `n` letters" explicitly as `0 < n`):
- Definition 5.1: `cnmCountOfPerm`, `permCountWithCNMCount`.
- Theorem 5.2 (lower bound on `b(n, k)`): `perm_last_ne_last_of_cnm`, `extRow`, `extCol`,
  `cnmCountOfPerm_extRow`, `cnmCountOfPerm_extCol`, and `two_mul_permCountWithCNMCount_le`.
- Table 5.1: `permCountWithCNMCount_two_one`,
  `permCountWithCNMCount_three_zero`, `permCountWithCNMCount_three_one`, and
  `permCountWithCNMCount_three_two`.
- Conjecture 5.3: `MaxCNATsConjecture`.
- Conjecture 5.4: `ShiftMultiplicityConjecture`.
- Conjecture 5.5: `NoFiveCNATsConjecture`.

## Formalization Notes

- Theorem 5.2 (`main.tex`, lines 970–973) states `b(n + 1, k) ≥ 2 * b(n, k)` without the
  hypothesis `2 ≤ n`. At `n = 1, k = 1`, `b(1, 1) = 1` and `b(2, 1) = 1` (since the unique leaf
  `(0, 0)` of `CNM.one` lies on both the last row and last column), witnessed by
  `not_two_mul_permCountWithCNMCount_le_one`.
- Line 999 of `main.tex` writes `b(n, 0) = 2^{n - 2}` when summarizing Corollary 3.12; as
  confirmed by Table 5.1 (`main.tex`, lines 1015–1039, column `k = 1`, and row `n = 3` where
  `b(3, 0) = 3` and `b(3, 1) = 2`), this refers to `b(n, 1) = 2^{n - 2}`.
- Conjecture 5.4 (`main.tex`, line 1008) writes "For all `k ≥ 1`,
  `b(n, 2) = b(n + 1, 3)`", a variable-name typo for `n ≥ 1` (`0 < n`), as `k` does not appear in
  the identity; `ShiftMultiplicityConjecture` quantifies over `0 < n`.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Leaf multiplicity counts `b(n, k)` -/

/-- The number of `n × n` complete non-ambiguous matrices whose associated permutation equals
`σ`. -/
def cnmCountOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun M : CNM n ↦ M.perm = σ).card

/-- Definitional unfolding of `cnmCountOfPerm`. -/
theorem cnmCountOfPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cnmCountOfPerm σ = (Finset.univ.filter fun M : CNM n ↦ M.perm = σ).card := by
  rw [cnmCountOfPerm]

private lemma cnmCountOfPerm_eq_card_subtype {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cnmCountOfPerm σ = Fintype.card {M : CNM n // M.perm = σ} := by
  rw [cnmCountOfPerm_def, Fintype.card_subtype]

/-- `b(n, k)`: the number of permutations `σ` on `Fin n` that arise as the associated
permutation of exactly `k` complete non-ambiguous matrices of size `n`. -/
def permCountWithCNMCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ cnmCountOfPerm σ = k).card

/-- Definitional unfolding of `permCountWithCNMCount`. -/
theorem permCountWithCNMCount_def (n k : ℕ) :
    permCountWithCNMCount n k =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ cnmCountOfPerm σ = k).card := by
  rw [permCountWithCNMCount]

/-! ### Fixed-point exclusions at `(0, 0)` and `(n - 1, n - 1)` -/

/-- For `2 ≤ n`, the bottom-right corner `(n - 1, n - 1)` is never a leaf of an `n × n` complete
non-ambiguous matrix; equivalently, `M.perm` never fixes `n - 1`. -/
theorem perm_last_ne_last_of_cnm {n : ℕ} (hn : 2 ≤ n) (M : CNM n) :
    M.perm ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ := by
  intro hfix
  set last : Fin n := ⟨n - 1, by omega⟩
  have hmem : (last, last) ∈ M.vertices := by
    have hp := M.perm_mem_vertices last
    rwa [hfix] at hp
  have hne : (last, last) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := by
    intro heq
    have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
    dsimp only [last] at h1
    omega
  rcases M.nonAmbiguous (last, last) hmem hne with ⟨⟨⟨r1, r2⟩, hr, hr1, hr2⟩, _⟩ |
      ⟨⟨⟨r1, r2⟩, hr, hr2, hr1⟩, _⟩
  · have hle : last ≤ M.perm.symm r2 :=
      M.le_perm_symm_of_mem (by rwa [← show r1 = last from hr1])
    have hge : M.perm.symm r2 ≤ last :=
      Fin.le_iff_val_le_val.mpr (by have := (M.perm.symm r2).isLt; dsimp only [last]; omega)
    have hr2_eq : r2 = last := by
      calc r2 = M.perm (M.perm.symm r2) := (M.perm.apply_symm_apply r2).symm
        _ = M.perm last := by rw [le_antisymm hge hle]
        _ = last := hfix
    exact lt_irrefl last (hr2_eq ▸ hr2)
  · have hle : last ≤ M.perm r1 := M.le_perm_of_mem (by rwa [← show r2 = last from hr2])
    have hge : M.perm r1 ≤ last :=
      Fin.le_iff_val_le_val.mpr (by have := (M.perm r1).isLt; dsimp only [last]; omega)
    exact lt_irrefl last ((M.perm.injective ((le_antisymm hge hle).trans hfix.symm)) ▸ hr1)

/-- For `2 ≤ n`, the root `(0, 0)` is never a leaf of an `n × n` complete non-ambiguous matrix;
equivalently, `M.perm` never fixes `0`. -/
theorem perm_zero_ne_zero_of_cnm {n : ℕ} (hn : 2 ≤ n) (M : CNM n) :
    M.perm ⟨0, M.pos⟩ ≠ ⟨0, M.pos⟩ := by
  intro hfix
  have hleaf0 : M.isLeaf (⟨0, M.pos⟩, ⟨0, M.pos⟩) := CNM.isLeaf_iff_perm_eq.mpr hfix
  have hleaf0' := (CNM.isLeaf_def M (⟨0, M.pos⟩, ⟨0, M.pos⟩)).mp hleaf0
  let i₁ : Fin n := ⟨1, by omega⟩
  let S := M.vertices.filter (fun p ↦ p.1 = i₁)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := M.row_nonempty i₁
    exact ⟨(i₁, j), Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image Prod.snd hS
  rcases Finset.mem_filter.mp hpS with ⟨hpM, hp1⟩
  have hpne : p ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun heq ↦ by
    have hv := congrArg (fun q : Fin n × Fin n ↦ q.1.val) heq
    rw [hp1] at hv
    simp only [i₁] at hv
    omega
  have hnoL : ¬ ∃ r ∈ M.vertices, r.1 = p.1 ∧ r.2 < p.2 := fun ⟨r, hr, hr1, hr2⟩ ↦
    not_le_of_gt hr2 (hmin r (Finset.mem_filter.mpr ⟨hr, hr1.trans hp1⟩))
  rcases M.nonAmbiguous p hpM hpne with ⟨hL, _⟩ | ⟨⟨r, hrM, hr2, hr1⟩, _⟩
  · exact hnoL hL
  · have hr0 : r.1 = ⟨0, M.pos⟩ := by
      rw [hp1, Fin.lt_def] at hr1
      exact Fin.ext (by simp only [i₁] at hr1 ⊢; omega)
    have hr20 : r.2 = ⟨0, M.pos⟩ := Fin.ext (Nat.le_zero.mp (hleaf0'.2.1 r hrM hr0))
    have hprow : p.1 ≤ ⟨0, M.pos⟩ := hleaf0'.2.2 p hpM (hr2.symm.trans hr20)
    rw [hp1, Fin.le_def] at hprow
    simp only [i₁] at hprow
    omega

/-! ### Transpose symmetry -/

/-- Transposition shows that `σ` and `σ.symm` arise from equally many CNMs. -/
theorem cnmCountOfPerm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cnmCountOfPerm σ.symm = cnmCountOfPerm σ := by
  rw [cnmCountOfPerm_eq_card_subtype, cnmCountOfPerm_eq_card_subtype]
  exact Fintype.card_congr
    ⟨fun ⟨M, hM⟩ ↦ ⟨M.transpose, by rw [CNM.transpose_perm, hM, Equiv.symm_symm]⟩,
     fun ⟨M, hM⟩ ↦ ⟨M.transpose, by rw [CNM.transpose_perm, hM]⟩,
     fun ⟨M, _⟩ ↦ Subtype.ext M.transpose_transpose,
     fun ⟨M, _⟩ ↦ Subtype.ext M.transpose_transpose⟩

/-- The anti-diagonal reversal `Fin.revPerm` is realized precisely by the upper-diagonal CNMs. -/
theorem cnmCountOfPerm_revPerm_eq_card_upperDiagonal (n : ℕ) :
    cnmCountOfPerm (Fin.revPerm : Equiv.Perm (Fin n)) =
      Fintype.card {M : CNM n // M.IsUpperDiagonal} := by
  rw [cnmCountOfPerm_eq_card_subtype]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨M, hM⟩ ↦ ⟨M, (CNM.isUpperDiagonal_def M).mpr fun i ↦ by
        rw [hM]
        rfl⟩
      invFun := fun ⟨M, hUD⟩ ↦ ⟨M, Equiv.Perm.ext fun i ↦
        ((CNM.isUpperDiagonal_def M).mp hUD i)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-! ### Embedding and row/column extensions of permutations -/

/-- Embed a permutation `σ` on `Fin n` into `Equiv.Perm (Fin (n + 1))` by fixing `Fin.last n`. -/
def embedPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) fun i ↦ (σ i).castSucc
  invFun := Fin.lastCases (Fin.last n) fun i ↦ (σ.symm i).castSucc
  left_inv x := by cases x using Fin.lastCases <;> simp
  right_inv x := by cases x using Fin.lastCases <;> simp

@[simp]
theorem embedPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    embedPerm σ i.castSucc = (σ i).castSucc := by
  rw [embedPerm]
  simp

@[simp]
theorem embedPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedPerm σ (Fin.last n) = Fin.last n := by
  rw [embedPerm]
  simp

@[simp]
theorem embedPerm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (embedPerm σ).symm = embedPerm σ.symm :=
  Equiv.Perm.ext fun x ↦ by
    cases x using Fin.lastCases <;> simp [Equiv.symm_apply_eq]

theorem embedPerm_injective {n : ℕ} : Function.Injective (@embedPerm n) := fun _ _ h ↦
  Equiv.Perm.ext fun i ↦ Fin.castSucc_inj.mp (by
    simpa using congrArg (fun τ : Equiv.Perm (Fin (n + 1)) ↦ τ i.castSucc) h)

/-- Row extension of `σ : Equiv.Perm (Fin n)` (`1 ≤ n`) to `Fin (n + 1)`, swapping inputs `n - 1`
and `n`: mapping `n - 1 ↦ n`, `n ↦ σ (n - 1)`, and `i < n - 1 ↦ σ i`. -/
def extRow {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  embedPerm σ * Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n)

/-- Definitional unfolding of `extRow`. -/
theorem extRow_def {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    extRow hn σ = embedPerm σ * Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n) := by
  rw [extRow]

/-- Column extension of `σ : Equiv.Perm (Fin n)` (`1 ≤ n`) to `Fin (n + 1)`, swapping outputs
`n - 1` and `n`: mapping `σ⁻¹ (n - 1) ↦ n`, `n ↦ n - 1`, and other `i < n ↦ σ i`. -/
def extCol {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n) * embedPerm σ

/-- Definitional unfolding of `extCol`. -/
theorem extCol_def {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    extCol hn σ = Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n) * embedPerm σ := by
  rw [extCol]

@[simp]
theorem extRow_symm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (extRow hn σ).symm = extCol hn σ.symm := by
  change (extRow hn σ)⁻¹ = extCol hn σ.symm
  rw [extRow_def, extCol_def, mul_inv_rev]
  simp only [Equiv.Perm.inv_def, Equiv.symm_swap, embedPerm_symm]

@[simp]
theorem extCol_symm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (extCol hn σ).symm = extRow hn σ.symm := by
  change (extCol hn σ)⁻¹ = extRow hn σ.symm
  rw [extCol_def, extRow_def, mul_inv_rev]
  simp only [Equiv.Perm.inv_def, Equiv.symm_swap, embedPerm_symm]

@[simp]
theorem extRow_last {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    extRow hn σ (Fin.last n) = (σ ⟨n - 1, by omega⟩).castSucc := by
  rw [extRow_def, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  change embedPerm σ (⟨n - 1, by omega⟩ : Fin n).castSucc = _
  rw [embedPerm_castSucc]

theorem extRow_penult {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    extRow hn σ (⟨n - 1, by omega⟩ : Fin n).castSucc = Fin.last n := by
  rw [extRow_def, Equiv.Perm.mul_apply]
  change embedPerm σ (Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n) ⟨n - 1, by omega⟩) = Fin.last n
  rw [Equiv.swap_apply_left, embedPerm_last]

theorem extRow_castSucc_of_ne {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : i ≠ ⟨n - 1, by omega⟩) : extRow hn σ i.castSucc = (σ i).castSucc := by
  have h1 : i.castSucc ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) :=
    fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
  rw [extRow_def, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne h1 (Fin.castSucc_lt_last i).ne, embedPerm_castSucc]

@[simp]
theorem extCol_last {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    extCol hn σ (Fin.last n) = ⟨n - 1, by omega⟩ := by
  rw [extCol_def, Equiv.Perm.mul_apply, embedPerm_last, Equiv.swap_apply_right]

theorem extRow_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (extRow hn) := fun _ _ h ↦ by
  rw [extRow_def, extRow_def] at h
  exact embedPerm_injective (mul_right_cancel h)

theorem extCol_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (extCol hn) := fun _ _ h ↦ by
  rw [extCol_def, extCol_def] at h
  exact embedPerm_injective (mul_left_cancel h)

/-! ### CNM bijection under `extRow` and `extCol` (`2 ≤ n`) -/

private def extendRowVerts {n : ℕ} (hn : 1 ≤ n) (M : CNM n) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  insert ((⟨n - 1, by omega⟩ : Fin n).castSucc, Fin.last n)
    (insert (Fin.last n, (M.perm ⟨n - 1, by omega⟩).castSucc)
      (M.vertices.image fun p ↦ (p.1.castSucc, p.2.castSucc)))

private lemma mem_extendRowVerts_iff {n : ℕ} (hn : 1 ≤ n) (M : CNM n) (x y : Fin (n + 1)) :
    (x, y) ∈ extendRowVerts hn M ↔
      (x = (⟨n - 1, by omega⟩ : Fin n).castSucc ∧ y = Fin.last n) ∨
      (x = Fin.last n ∧ y = (M.perm ⟨n - 1, by omega⟩).castSucc) ∨
      ∃ i j : Fin n, (i, j) ∈ M.vertices ∧ i.castSucc = x ∧ j.castSucc = y := by
  simp only [extendRowVerts, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq, Prod.exists]

private lemma mem_extendRowVerts_castSucc {n : ℕ} (hn : 1 ≤ n) (M : CNM n) (i j : Fin n) :
    (i.castSucc, j.castSucc) ∈ extendRowVerts hn M ↔ (i, j) ∈ M.vertices := by
  rw [mem_extendRowVerts_iff]
  refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩)⟩
  rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨a, b, hab, h1, h2⟩)
  · exact False.elim ((Fin.castSucc_lt_last j).ne h2)
  · exact False.elim ((Fin.castSucc_lt_last i).ne h1)
  · exact (Fin.castSucc_inj.mp h1) ▸ (Fin.castSucc_inj.mp h2) ▸ hab

private lemma mem_extendRowVerts_last_left {n : ℕ} (hn : 1 ≤ n) (M : CNM n) (y : Fin (n + 1)) :
    (Fin.last n, y) ∈ extendRowVerts hn M ↔ y = (M.perm ⟨n - 1, by omega⟩).castSucc := by
  rw [mem_extendRowVerts_iff]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩)⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨a, _, _, h1, _⟩)
  · exact False.elim ((Fin.castSucc_lt_last (⟨n - 1, by omega⟩ : Fin n)).ne h1.symm)
  · exact h2
  · exact False.elim ((Fin.castSucc_lt_last a).ne h1)

private lemma mem_extendRowVerts_last_right {n : ℕ} (hn : 1 ≤ n) (M : CNM n) (x : Fin (n + 1)) :
    (x, Fin.last n) ∈ extendRowVerts hn M ↔ x = (⟨n - 1, by omega⟩ : Fin n).castSucc := by
  rw [mem_extendRowVerts_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨h, rfl⟩⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, b, _, _, h2⟩)
  · exact h1
  · exact False.elim ((Fin.castSucc_lt_last (M.perm ⟨n - 1, by omega⟩)).ne h2.symm)
  · exact False.elim ((Fin.castSucc_lt_last b).ne h2)

private def extendRowCNM {n : ℕ} (hn : 1 ≤ n) (M : CNM n) : CNM (n + 1) :=
  let penultN : Fin n := ⟨n - 1, by omega⟩
  let penult : Fin (n + 1) := penultN.castSucc
  let c : Fin (n + 1) := (M.perm penultN).castSucc
  let verts := extendRowVerts hn M
  { pos := Nat.succ_pos n
    vertices := verts
    root_mem := (mem_extendRowVerts_castSucc hn M ⟨0, M.pos⟩ ⟨0, M.pos⟩).mpr M.root_mem
    nonAmbiguous := fun ⟨x, y⟩ hp hne ↦ by
      rw [mem_extendRowVerts_iff] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
      · refine Or.inl ⟨⟨(penult, c), (mem_extendRowVerts_castSucc hn M _ _).mpr
            (M.perm_mem_vertices penultN), rfl, Fin.castSucc_lt_last _⟩, ?_⟩
        rintro ⟨⟨rx, ry⟩, hr, hr2, hr1⟩
        dsimp only at hr1 hr2
        have hrx : rx = penult := (mem_extendRowVerts_last_right hn M rx).mp (hr2 ▸ hr)
        rw [hrx] at hr1
        exact lt_irrefl _ hr1
      · refine Or.inr ⟨⟨(penult, c), (mem_extendRowVerts_castSucc hn M _ _).mpr
            (M.perm_mem_vertices penultN), rfl, Fin.castSucc_lt_last _⟩, ?_⟩
        rintro ⟨⟨rx, ry⟩, hr, hr1, hr2⟩
        dsimp only at hr1 hr2
        have hry : ry = c := (mem_extendRowVerts_last_left hn M ry).mp (hr1 ▸ hr)
        rw [hry] at hr2
        exact lt_irrefl _ hr2
      · have hne' : (i, j) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun heq ↦ hne (by
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          exact Prod.ext (congrArg Fin.castSucc h1) (congrArg Fin.castSucc h2))
        have hL : (∃ r ∈ verts, r.1 = i.castSucc ∧ r.2 < j.castSucc) ↔
            (∃ r ∈ M.vertices, r.1 = i ∧ r.2 < j) := by
          refine ⟨fun ⟨⟨rx, ry⟩, hr, h1, h2⟩ ↦ ?_, fun ⟨⟨a, b⟩, hab, h1, h2⟩ ↦
            ⟨(a.castSucc, b.castSucc), (mem_extendRowVerts_castSucc hn M a b).mpr hab,
              congrArg Fin.castSucc h1, h2⟩⟩
          dsimp only at h1 h2
          rw [mem_extendRowVerts_iff] at hr
          rcases hr with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨a, b, hab, rfl, rfl⟩
          · exact False.elim (not_lt_of_ge (Fin.le_last j.castSucc) h2)
          · exact False.elim ((Fin.castSucc_lt_last i).ne h1.symm)
          · exact ⟨(a, b), hab, Fin.castSucc_inj.mp h1, h2⟩
        have hU : (∃ r ∈ verts, r.2 = j.castSucc ∧ r.1 < i.castSucc) ↔
            (∃ r ∈ M.vertices, r.2 = j ∧ r.1 < i) := by
          refine ⟨fun ⟨⟨rx, ry⟩, hr, h2, h1⟩ ↦ ?_, fun ⟨⟨a, b⟩, hab, h2, h1⟩ ↦
            ⟨(a.castSucc, b.castSucc), (mem_extendRowVerts_castSucc hn M a b).mpr hab,
              congrArg Fin.castSucc h2, h1⟩⟩
          dsimp only at h1 h2
          rw [mem_extendRowVerts_iff] at hr
          rcases hr with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨a, b, hab, rfl, rfl⟩
          · exact False.elim ((Fin.castSucc_lt_last j).ne h2.symm)
          · exact False.elim (not_lt_of_ge (Fin.le_last i.castSucc) h1)
          · exact ⟨(a, b), hab, Fin.castSucc_inj.mp h2, h1⟩
        dsimp only at hL hU ⊢
        rw [hL, hU]
        exact M.nonAmbiguous (i, j) hij hne'
    complete := fun ⟨x, y⟩ hp ↦ by
      rw [mem_extendRowVerts_iff] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
      · refine iff_of_false (fun ⟨q, _, _, h2⟩ ↦ not_lt_of_ge (Fin.le_last q.2) h2) ?_
        rintro ⟨⟨qx, qy⟩, hq, h2, h1⟩
        dsimp only at h1 h2
        have hqx : qx = penult := (mem_extendRowVerts_last_right hn M qx).mp (h2 ▸ hq)
        rw [hqx] at h1
        exact lt_irrefl _ h1
      · refine iff_of_false ?_ (fun ⟨q, _, _, h1⟩ ↦ not_lt_of_ge (Fin.le_last q.1) h1)
        rintro ⟨⟨qx, qy⟩, hq, h1, h2⟩
        dsimp only at h1 h2
        have hqy : qy = c := (mem_extendRowVerts_last_left hn M qy).mp (h1 ▸ hq)
        rw [hqy] at h2
        exact lt_irrefl _ h2
      · by_cases hleaf : M.isLeaf (i, j)
        · have hj_eq : M.perm i = j := CNM.isLeaf_iff_perm_eq.mp hleaf
          subst hj_eq
          by_cases hi : i = penultN
          · subst hi
            exact iff_of_true
              ⟨(penult, Fin.last n), (mem_extendRowVerts_last_right hn M penult).mpr rfl,
                rfl, Fin.castSucc_lt_last _⟩
              ⟨(Fin.last n, c), (mem_extendRowVerts_last_left hn M c).mpr rfl,
                rfl, Fin.castSucc_lt_last _⟩
          · refine iff_of_false ?_ ?_
            · rintro ⟨⟨qx, qy⟩, hq, h1, h2⟩
              dsimp only at h1 h2
              rw [mem_extendRowVerts_iff] at hq
              rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
              · exact hi (Fin.castSucc_inj.mp h1).symm
              · exact (Fin.castSucc_lt_last i).ne h1.symm
              · exact not_lt_of_ge (M.le_perm_of_mem ((Fin.castSucc_inj.mp h1) ▸ hab)) h2
            · rintro ⟨⟨qx, qy⟩, hq, h2, h1⟩
              dsimp only at h1 h2
              rw [mem_extendRowVerts_iff] at hq
              rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
              · exact (Fin.castSucc_lt_last (M.perm i)).ne h2.symm
              · exact hi (M.perm.injective (Fin.castSucc_inj.mp h2).symm)
              · exact not_lt_of_ge (((CNM.isLeaf_def M (i, M.perm i)).mp hleaf).2.2
                  (a, b) hab (Fin.castSucc_inj.mp h2)) h1
        · have hI : (i, j) ∈ M.internals := CNM.mem_internals.mpr ⟨hij, hleaf⟩
          obtain ⟨qR, hqR, hqR1, hqR2⟩ := (M.mem_internals_iff_exists_right hij).mp hI
          obtain ⟨qD, hqD, hqD2, hqD1⟩ := (M.mem_internals_iff_exists_down hij).mp hI
          exact iff_of_true
            ⟨(qR.1.castSucc, qR.2.castSucc), (mem_extendRowVerts_castSucc hn M _ _).mpr hqR,
              congrArg Fin.castSucc hqR1, hqR2⟩
            ⟨(qD.1.castSucc, qD.2.castSucc), (mem_extendRowVerts_castSucc hn M _ _).mpr hqD,
              congrArg Fin.castSucc hqD2, hqD1⟩
    row_nonempty := fun x ↦ by
      cases x using Fin.lastCases with
      | last => exact ⟨c, (mem_extendRowVerts_last_left hn M c).mpr rfl⟩
      | cast i =>
        obtain ⟨j, hj⟩ := M.row_nonempty i
        exact ⟨j.castSucc, (mem_extendRowVerts_castSucc hn M i j).mpr hj⟩
    col_nonempty := fun y ↦ by
      cases y using Fin.lastCases with
      | last => exact ⟨penult, (mem_extendRowVerts_last_right hn M penult).mpr rfl⟩
      | cast j =>
        obtain ⟨i, hi⟩ := M.col_nonempty j
        exact ⟨i.castSucc, (mem_extendRowVerts_castSucc hn M i j).mpr hi⟩ }

private lemma extendRowCNM_perm {n : ℕ} (hn : 1 ≤ n) (M : CNM n) :
    (extendRowCNM hn M).perm = extRow hn M.perm := by
  let penultN : Fin n := ⟨n - 1, by omega⟩
  refine Equiv.Perm.ext fun x ↦ ?_
  cases x using Fin.lastCases with
  | last =>
    rw [extRow_last, ← CNM.isLeaf_iff_perm_eq,
      CNM.isLeaf_iff_rightmost ((mem_extendRowVerts_last_left hn M _).mpr rfl)]
    rintro ⟨qx, qy⟩ hq hq1
    exact le_of_eq ((mem_extendRowVerts_last_left hn M qy).mp
      ((show qx = Fin.last n from hq1) ▸ hq))
  | cast i =>
    by_cases hi : i = penultN
    · subst hi
      rw [extRow_penult, ← CNM.isLeaf_iff_perm_eq,
        CNM.isLeaf_iff_rightmost ((mem_extendRowVerts_last_right hn M _).mpr rfl)]
      exact fun q _ _ ↦ Fin.le_last q.2
    · rw [extRow_castSucc_of_ne hn M.perm hi, ← CNM.isLeaf_iff_perm_eq,
        CNM.isLeaf_iff_rightmost ((mem_extendRowVerts_castSucc hn M _ _).mpr
          (M.perm_mem_vertices i))]
      rintro ⟨qx, qy⟩ hq hq1
      dsimp only at hq1
      change (qx, qy) ∈ extendRowVerts hn M at hq
      rw [mem_extendRowVerts_iff] at hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · exact False.elim (hi (Fin.castSucc_inj.mp hq1).symm)
      · exact False.elim ((Fin.castSucc_lt_last i).ne hq1.symm)
      · exact M.le_perm_of_mem ((Fin.castSucc_inj.mp hq1) ▸ hab)

private lemma extRow_row_last_mem_iff {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (M' : CNM (n + 1)) (hM' : M'.perm = extRow hn σ) (j : Fin (n + 1)) :
    (Fin.last n, j) ∈ M'.vertices ↔ j = (σ ⟨n - 1, by omega⟩).castSucc := by
  have hc : (Fin.last n, (σ ⟨n - 1, by omega⟩).castSucc) ∈ M'.vertices := by
    have hp := M'.perm_mem_vertices (Fin.last n)
    rwa [hM', extRow_last] at hp
  refine ⟨fun hj ↦ (show j ≤ (σ ⟨n - 1, by omega⟩).castSucc by
      have := M'.le_perm_of_mem hj
      rwa [hM', extRow_last] at this).eq_or_lt.resolve_right
    fun hlt ↦ let ⟨q, _, _, hq1⟩ := (M'.complete (Fin.last n, j) hj).mp ⟨_, hc, rfl, hlt⟩
      not_lt_of_ge (Fin.le_last q.1) hq1, fun h ↦ h ▸ hc⟩

private lemma extRow_col_last_mem_iff {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (M' : CNM (n + 1)) (hM' : M'.perm = extRow hn σ) (i : Fin (n + 1)) :
    (i, Fin.last n) ∈ M'.vertices ↔ i = (⟨n - 1, by omega⟩ : Fin n).castSucc := by
  let penult : Fin (n + 1) := (⟨n - 1, by omega⟩ : Fin n).castSucc
  have hpen : M'.perm penult = Fin.last n := by rw [hM', extRow_penult]
  have hpl : (penult, Fin.last n) ∈ M'.vertices := hpen ▸ M'.perm_mem_vertices penult
  refine ⟨fun hi ↦ (show i ≤ penult by
      have := M'.le_perm_symm_of_mem hi
      rwa [show M'.perm.symm (Fin.last n) = penult by rw [← hpen, Equiv.symm_apply_apply]] at this
    ).eq_or_lt.resolve_right fun hlt ↦
      let ⟨q, _, _, hq2⟩ := (M'.complete (i, Fin.last n) hi).mpr ⟨_, hpl, rfl, hlt⟩
      not_lt_of_ge (Fin.le_last q.2) hq2, fun h ↦ h ▸ hpl⟩

private lemma extRow_row_penult_mem_iff {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (M' : CNM (n + 1)) (hM' : M'.perm = extRow (by omega) σ) (j : Fin (n + 1)) :
    ((⟨n - 1, by omega⟩ : Fin n).castSucc, j) ∈ M'.vertices ↔
      j = (σ ⟨n - 1, by omega⟩).castSucc ∨ j = Fin.last n := by
  set penult : Fin (n + 1) := (⟨n - 1, by omega⟩ : Fin n).castSucc
  set c : Fin (n + 1) := (σ ⟨n - 1, by omega⟩).castSucc
  have hpl : (penult, Fin.last n) ∈ M'.vertices :=
    (extRow_col_last_mem_iff (by omega) σ M' hM' penult).mpr rfl
  have hne : (penult, Fin.last n) ≠ (⟨0, M'.pos⟩, ⟨0, M'.pos⟩) := fun h ↦ by
    have h1 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.val) h
    simp only [penult, Fin.val_castSucc] at h1
    omega
  have hnoUp : ¬ ∃ r ∈ M'.vertices, r.2 = Fin.last n ∧ r.1 < penult := by
    rintro ⟨⟨rx, ry⟩, hr, hr2, hr1⟩
    have hreq : rx = penult :=
      (extRow_col_last_mem_iff (by omega) σ M' hM' rx).mp (by rwa [← show ry = Fin.last n from hr2])
    exact lt_irrefl penult (hreq ▸ hr1)
  have hL : ∃ r ∈ M'.vertices, r.1 = penult ∧ r.2 < Fin.last n :=
    (M'.nonAmbiguous (penult, Fin.last n) hpl hne).elim And.left fun h ↦ False.elim (hnoUp h.1)
  have hj_eq_c : ∀ k : Fin (n + 1), (penult, k) ∈ M'.vertices → k < Fin.last n → k = c := by
    intro k hk hkl
    obtain ⟨⟨qx, qy⟩, hq, hq2, hq1⟩ :=
      (M'.complete (penult, k) hk).mp ⟨(penult, Fin.last n), hpl, rfl, hkl⟩
    have hq1_lt : n - 1 < qx.val := by
      have : penult.val < qx.val := hq1
      simpa [penult] using this
    have hq1_eq : qx = Fin.last n := Fin.ext (by have := qx.isLt; simp; omega)
    exact (extRow_row_last_mem_iff (by omega) σ M' hM' k).mp
      (by rwa [← hq1_eq, ← show qy = k from hq2])
  have hpc : (penult, c) ∈ M'.vertices := by
    obtain ⟨⟨rx, ry⟩, hr, hr1, hr2⟩ := hL
    have hr1' : rx = penult := hr1
    rwa [← hr1', ← hj_eq_c ry (by rwa [← hr1']) hr2]
  exact ⟨fun hj ↦ (Fin.le_last j).lt_or_eq.imp (hj_eq_c j hj) id,
    by rintro (rfl | rfl) <;> assumption⟩

private def restrictRowCNM {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (M' : CNM (n + 1))
    (hM' : M'.perm = extRow (by omega) σ) : CNM n :=
  let penultN : Fin n := ⟨n - 1, by omega⟩
  let penult : Fin (n + 1) := penultN.castSucc
  let c : Fin (n + 1) := (σ penultN).castSucc
  let verts : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ (p.1.castSucc, p.2.castSucc) ∈ M'.vertices
  have hmem : ∀ i j : Fin n, (i, j) ∈ verts ↔ (i.castSucc, j.castSucc) ∈ M'.vertices :=
    fun i j ↦ by simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpc : (penult, c) ∈ M'.vertices :=
    (extRow_row_penult_mem_iff hn σ M' hM' c).mpr (Or.inl rfl)
  have eq_last : ∀ z : Fin (n + 1), ¬ z.val < n → z = Fin.last n := fun z hz ↦
    Fin.ext (by have := z.isLt; simp; omega)
  { pos := by omega
    vertices := verts
    root_mem := (hmem _ _).mpr M'.root_mem
    nonAmbiguous := fun ⟨i, j⟩ hp hne ↦ by
      have hne' : (i.castSucc, j.castSucc) ≠ (⟨0, M'.pos⟩, ⟨0, M'.pos⟩) := fun heq ↦ hne (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
          (Fin.ext (by simpa using congrArg Fin.val h2)))
      have hL : (∃ r ∈ verts, r.1 = i ∧ r.2 < j) ↔
          (∃ r ∈ M'.vertices, r.1 = i.castSucc ∧ r.2 < j.castSucc) :=
        ⟨fun ⟨⟨a, b⟩, hab, h1, h2⟩ ↦
          ⟨(a.castSucc, b.castSucc), (hmem a b).mp hab, congrArg Fin.castSucc h1, h2⟩,
         fun ⟨⟨a, b⟩, hab, h1, h2⟩ ↦ ⟨(i, ⟨b.val, lt_trans h2 j.isLt⟩),
          (hmem i _).mpr (h1 ▸ hab), rfl, h2⟩⟩
      have hU : (∃ r ∈ verts, r.2 = j ∧ r.1 < i) ↔
          (∃ r ∈ M'.vertices, r.2 = j.castSucc ∧ r.1 < i.castSucc) :=
        ⟨fun ⟨⟨a, b⟩, hab, h2, h1⟩ ↦
          ⟨(a.castSucc, b.castSucc), (hmem a b).mp hab, congrArg Fin.castSucc h2, h1⟩,
         fun ⟨⟨a, b⟩, hab, h2, h1⟩ ↦ ⟨(⟨a.val, lt_trans h1 i.isLt⟩, j),
          (hmem _ j).mpr (h2 ▸ hab), rfl, h1⟩⟩
      dsimp only at hL hU ⊢
      rw [hL, hU]
      exact M'.nonAmbiguous (i.castSucc, j.castSucc) ((hmem i j).mp hp) hne'
    complete := fun ⟨i, j⟩ hp ↦ by
      have hij : (i.castSucc, j.castSucc) ∈ M'.vertices := (hmem i j).mp hp
      by_cases hi : i = penultN
      · subst hi
        have hjc : j.castSucc = c := ((extRow_row_penult_mem_iff hn σ M' hM' j.castSucc).mp
          hij).resolve_right (Fin.castSucc_lt_last j).ne
        refine iff_of_false ?_ (fun ⟨⟨a, _⟩, _, _, hia⟩ ↦ by have : n - 1 < a.val := hia; omega)
        rintro ⟨⟨a, b⟩, hab, ha, hjb⟩
        have ha_eq : a = penultN := ha
        subst ha_eq
        have hbc : b.castSucc = c := ((extRow_row_penult_mem_iff hn σ M' hM' b.castSucc).mp
          ((hmem _ _).mp hab)).resolve_right (Fin.castSucc_lt_last b).ne
        have hjb' : j.castSucc < b.castSucc := hjb
        rw [hjc, hbc] at hjb'
        exact lt_irrefl _ hjb'
      · have hR : (∃ q ∈ verts, q.1 = i ∧ j < q.2) ↔
            (∃ q ∈ M'.vertices, q.1 = i.castSucc ∧ j.castSucc < q.2) :=
          ⟨fun ⟨⟨a, b⟩, hab, h1, h2⟩ ↦
            ⟨(a.castSucc, b.castSucc), (hmem a b).mp hab, congrArg Fin.castSucc h1, h2⟩,
           fun ⟨⟨a, b⟩, hab, h1, h2⟩ ↦ by
            have hb_lt : b.val < n := by
              by_contra hge
              have ha_eq : a = penult :=
                (extRow_col_last_mem_iff (by omega) σ M' hM' a).mp ((eq_last b hge) ▸ hab)
              exact hi (Fin.ext (by simpa [penult] using congrArg Fin.val (h1.symm.trans ha_eq)))
            exact ⟨(i, ⟨b.val, hb_lt⟩), (hmem i _).mpr (h1 ▸ hab), rfl, h2⟩⟩
        have hD : (∃ q ∈ verts, q.2 = j ∧ i < q.1) ↔
            (∃ q ∈ M'.vertices, q.2 = j.castSucc ∧ i.castSucc < q.1) :=
          ⟨fun ⟨⟨a, b⟩, hab, h2, h1⟩ ↦
            ⟨(a.castSucc, b.castSucc), (hmem a b).mp hab, congrArg Fin.castSucc h2, h1⟩,
           fun ⟨⟨a, b⟩, hab, h2, h1⟩ ↦ by
            by_cases ha_lt : a.val < n
            · exact ⟨(⟨a.val, ha_lt⟩, j), (hmem _ j).mpr (h2 ▸ hab), rfl, h1⟩
            · have hbc : b = c :=
                (extRow_row_last_mem_iff (by omega) σ M' hM' b).mp ((eq_last a ha_lt) ▸ hab)
              have hjc : j = σ penultN :=
                Fin.ext (by simpa [c] using congrArg Fin.val (h2.symm.trans hbc))
              have hip : i < penultN := Fin.lt_def.mpr (by
                have := i.isLt
                have : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h)
                dsimp only [penultN]
                omega)
              exact ⟨(penultN, j), (hmem penultN j).mpr (hjc ▸ hpc), rfl, hip⟩⟩
        dsimp only at hR hD ⊢
        rw [hR, hD]
        exact M'.complete (i.castSucc, j.castSucc) hij
    row_nonempty := fun i ↦ by
      obtain ⟨y, hy⟩ := M'.row_nonempty i.castSucc
      by_cases hy_lt : y.val < n
      · exact ⟨⟨y.val, hy_lt⟩, (hmem i _).mpr hy⟩
      · have hip : i.castSucc = penult :=
          (extRow_col_last_mem_iff (by omega) σ M' hM' i.castSucc).mp ((eq_last y hy_lt) ▸ hy)
        have hi_eq : i = penultN := Fin.ext (by simpa [penult] using congrArg Fin.val hip)
        subst hi_eq
        exact ⟨σ penultN, (hmem penultN (σ penultN)).mpr hpc⟩
    col_nonempty := fun j ↦ by
      obtain ⟨x, hx⟩ := M'.col_nonempty j.castSucc
      by_cases hx_lt : x.val < n
      · exact ⟨⟨x.val, hx_lt⟩, (hmem _ j).mpr hx⟩
      · have hjc : j.castSucc = c :=
          (extRow_row_last_mem_iff (by omega) σ M' hM' j.castSucc).mp ((eq_last x hx_lt) ▸ hx)
        exact ⟨penultN, (hmem penultN j).mpr (hjc ▸ hpc)⟩ }

private lemma mem_restrictRowCNM_iff {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (M' : CNM (n + 1)) (hM' : M'.perm = extRow (by omega) σ) (i j : Fin n) :
    (i, j) ∈ (restrictRowCNM hn σ M' hM').vertices ↔ (i.castSucc, j.castSucc) ∈ M'.vertices := by
  change (i, j) ∈ Finset.univ.filter _ ↔ _
  simp

private lemma restrictRowCNM_perm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (M' : CNM (n + 1)) (hM' : M'.perm = extRow (by omega) σ) :
    (restrictRowCNM hn σ M' hM').perm = σ := by
  let M := restrictRowCNM hn σ M' hM'
  let penultN : Fin n := ⟨n - 1, by omega⟩
  refine Equiv.Perm.ext fun i ↦ ?_
  rw [← CNM.isLeaf_iff_perm_eq]
  by_cases hi : i = penultN
  · subst hi
    have hmem : (penultN, σ penultN) ∈ M.vertices :=
      (mem_restrictRowCNM_iff hn σ M' hM' _ _).mpr
        ((extRow_row_penult_mem_iff hn σ M' hM' _).mpr (Or.inl rfl))
    rw [M.isLeaf_iff_rightmost hmem]
    rintro ⟨qx, qy⟩ hq hq1
    have hq' : (penultN.castSucc, qy.castSucc) ∈ M'.vertices :=
      (mem_restrictRowCNM_iff hn σ M' hM' penultN qy).mp (by rwa [← show qx = penultN from hq1])
    exact le_of_eq (Fin.castSucc_inj.mp
      (((extRow_row_penult_mem_iff hn σ M' hM' qy.castSucc).mp hq').resolve_right
        (Fin.castSucc_lt_last qy).ne))
  · have hperm : M'.perm i.castSucc = (σ i).castSucc := by
      rw [hM', extRow_castSucc_of_ne (by omega) σ hi]
    have hmem : (i, σ i) ∈ M.vertices :=
      (mem_restrictRowCNM_iff hn σ M' hM' i (σ i)).mpr (hperm ▸ M'.perm_mem_vertices i.castSucc)
    rw [M.isLeaf_iff_rightmost hmem]
    rintro ⟨qx, qy⟩ hq hq1
    have hle := M'.le_perm_of_mem
      ((mem_restrictRowCNM_iff hn σ M' hM' i qy).mp (by rwa [← show qx = i from hq1]))
    rwa [hperm] at hle

private def equivExtRowCNM {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    {M' : CNM (n + 1) // M'.perm = extRow (by omega) σ} ≃ {M : CNM n // M.perm = σ} where
  toFun M' := ⟨restrictRowCNM hn σ M'.1 M'.2, restrictRowCNM_perm hn σ M'.1 M'.2⟩
  invFun M := ⟨extendRowCNM (by omega) M.1, by rw [extendRowCNM_perm, M.2]⟩
  left_inv M' := by
    apply Subtype.ext
    ext ⟨x, y⟩
    let M := restrictRowCNM hn σ M'.1 M'.2
    have hperm : M.perm = σ := restrictRowCNM_perm hn σ M'.1 M'.2
    change (x, y) ∈ extendRowVerts (by omega) M ↔ (x, y) ∈ M'.1.vertices
    cases x using Fin.lastCases with
    | last =>
      rw [mem_extendRowVerts_last_left, hperm, extRow_row_last_mem_iff (by omega) σ M'.1 M'.2 y]
    | cast i =>
      cases y using Fin.lastCases with
      | last =>
        rw [mem_extendRowVerts_last_right, extRow_col_last_mem_iff (by omega) σ M'.1 M'.2 _]
      | cast j => rw [mem_extendRowVerts_castSucc, mem_restrictRowCNM_iff]
  right_inv M := by
    apply Subtype.ext
    ext ⟨i, j⟩
    rw [mem_restrictRowCNM_iff]
    change (i.castSucc, j.castSucc) ∈ extendRowVerts (by omega) M.1 ↔ _
    rw [mem_extendRowVerts_castSucc]

/-- For `2 ≤ n`, the row-extended permutation `extRow hn σ` is realized by the same number of
CNMs as `σ`. -/
theorem cnmCountOfPerm_extRow {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    cnmCountOfPerm (extRow (by omega) σ) = cnmCountOfPerm σ := by
  rw [cnmCountOfPerm_eq_card_subtype, cnmCountOfPerm_eq_card_subtype]
  exact Fintype.card_congr (equivExtRowCNM hn σ)

/-- For `2 ≤ n`, the column-extended permutation `extCol hn σ` is realized by the same number of
CNMs as `σ`. -/
theorem cnmCountOfPerm_extCol {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    cnmCountOfPerm (extCol (by omega) σ) = cnmCountOfPerm σ := by
  rw [← cnmCountOfPerm_symm (extCol (by omega) σ), extCol_symm,
    cnmCountOfPerm_extRow hn σ.symm, cnmCountOfPerm_symm]

/-! ### Lower bound on `b(n, k)` -/

private lemma two_mul_card_le_of_two_inj {α β : Type*} {S : Finset α} {T : Finset β}
    (f g : α → β) (hf : Function.Injective f) (hg : Function.Injective g)
    (hf_sub : ∀ x ∈ S, f x ∈ T) (hg_sub : ∀ x ∈ S, g x ∈ T)
    (hdisj : ∀ x ∈ S, ∀ y ∈ S, f x ≠ g y) : 2 * S.card ≤ T.card := by
  classical
  have hsub : S.image f ∪ S.image g ⊆ T :=
    Finset.union_subset (Finset.image_subset_iff.mpr hf_sub) (Finset.image_subset_iff.mpr hg_sub)
  have hdisj' : Disjoint (S.image f) (S.image g) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hz2
    exact hdisj x hx y hy heq.symm
  calc 2 * S.card = (S.image f).card + (S.image g).card := by
        rw [Finset.card_image_of_injective S hf, Finset.card_image_of_injective S hg]
        ring
    _ = (S.image f ∪ S.image g).card := (Finset.card_union_of_disjoint hdisj').symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- Doubling lower bound on `b(n, k)`: for `2 ≤ n` and any `k : ℕ`,
`2 * permCountWithCNMCount n k ≤ permCountWithCNMCount (n + 1) k`. -/
theorem two_mul_permCountWithCNMCount_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    2 * permCountWithCNMCount n k ≤ permCountWithCNMCount (n + 1) k := by
  rw [permCountWithCNMCount_def, permCountWithCNMCount_def]
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ cnmCountOfPerm σ = k
  let T := Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦ cnmCountOfPerm τ = k
  change 2 * S.card ≤ T.card
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine two_mul_card_le_of_two_inj (extRow (by omega)) embedPerm
      (extRow_injective (by omega)) embedPerm_injective ?_ ?_ ?_
    · intro σ hσ
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [cnmCountOfPerm_extRow hn, hσ]
    · intro σ _
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hne
      obtain ⟨M', hM'⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun M' : CNM (n + 1) ↦
        M'.perm = embedPerm σ).card by rw [← cnmCountOfPerm_def]; exact Nat.pos_of_ne_zero hne)
      have hfix : M'.perm ⟨(n + 1) - 1, by omega⟩ = ⟨(n + 1) - 1, by omega⟩ := by
        change M'.perm (Fin.last n) = Fin.last n
        rw [(Finset.mem_filter.mp hM').2, embedPerm_last]
      exact perm_last_ne_last_of_cnm (by omega : 2 ≤ n + 1) M' hfix
    · intro σ _ τ _ h
      have hl := congrArg (fun ρ : Equiv.Perm (Fin (n + 1)) ↦ ρ (Fin.last n)) h
      rw [extRow_last, embedPerm_last] at hl
      exact (Fin.castSucc_lt_last _).ne hl
  · refine two_mul_card_le_of_two_inj (extRow (by omega)) (extCol (by omega))
      (extRow_injective (by omega)) (extCol_injective (by omega)) ?_ ?_ ?_
    · intro σ hσ
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [cnmCountOfPerm_extRow hn, hσ]
    · intro τ hτ
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [cnmCountOfPerm_extCol hn, hτ]
    · intro σ hσ τ _ h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨M, hM⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun M : CNM n ↦
        M.perm = σ).card by rw [← cnmCountOfPerm_def, hσ]; exact hk)
      have hl := congrArg (fun ρ : Equiv.Perm (Fin (n + 1)) ↦ ρ (Fin.last n)) h
      rw [extRow_last, extCol_last] at hl
      exact perm_last_ne_last_of_cnm hn M (by
        rw [(Finset.mem_filter.mp hM).2]
        exact Fin.ext (by simpa using congrArg Fin.val hl))

/-! ### Exact values for `n = 1, 2, 3` and sharpness at `n = 1` -/

/-- `b(1, 1) = 1`: the unique permutation on `Fin 1` arises from the unique `1 × 1` CNM. -/
theorem permCountWithCNMCount_one_one : permCountWithCNMCount 1 1 = 1 := by
  have huniv_cnm : (Finset.univ : Finset (CNM 1)) = {CNM.one} := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact (Fintype.card_le_one_iff_subsingleton.mp (by rw [card_cnm_one])).elim M CNM.one
  have hcount : cnmCountOfPerm (1 : Equiv.Perm (Fin 1)) = 1 := by
    rw [cnmCountOfPerm_def, huniv_cnm, Finset.filter_singleton]
    simp [CNM.one_perm]
  have huniv_perm : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim σ 1
  rw [permCountWithCNMCount_def, huniv_perm, Finset.filter_singleton]
  simp [hcount]

/-- `b(2, 1) = 1`: among the two permutations on `Fin 2`, only `Equiv.swap 0 1` arises from a
`2 × 2` CNM (`CNM.two`). -/
theorem permCountWithCNMCount_two_one : permCountWithCNMCount 2 1 = 1 := by
  have huniv_cnm : (Finset.univ : Finset (CNM 2)) = {CNM.two} := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact (Fintype.card_le_one_iff_subsingleton.mp (by rw [card_cnm_two])).elim M CNM.two
  have hcount_swap : cnmCountOfPerm (Equiv.swap (0 : Fin 2) 1) = 1 := by
    rw [cnmCountOfPerm_def, huniv_cnm, Finset.filter_singleton]
    simp [CNM.two_perm]
  have hcount_one : cnmCountOfPerm (1 : Equiv.Perm (Fin 2)) = 0 := by
    have hne : CNM.two.perm ≠ (1 : Equiv.Perm (Fin 2)) := by
      rw [CNM.two_perm]
      intro h
      have h0 := congrArg (fun ρ : Equiv.Perm (Fin 2) ↦ ρ 0) h
      simp at h0
    rw [cnmCountOfPerm_def, huniv_cnm, Finset.filter_singleton]
    simp
  have huniv_perm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have ha : (σ 0).val < 2 := (σ 0).isLt
    have hb : (σ 1).val < 2 := (σ 1).isLt
    have hne : (σ 1).val ≠ (σ 0).val := fun hv ↦ absurd (σ.injective (Fin.ext hv)) (by decide)
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0
    · left
      refine Equiv.Perm.ext fun i ↦ ?_
      fin_cases i <;> exact Fin.ext (by simp; omega)
    · right
      refine Equiv.Perm.ext fun i ↦ ?_
      fin_cases i <;> exact Fin.ext (by simp; omega)
  rw [permCountWithCNMCount_def, huniv_perm]
  have hf : ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))).filter
      (fun σ ↦ cnmCountOfPerm σ = 1) = {Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun h1 ↦ by rw [h1, hcount_one] at hc; omega) id,
      fun h ↦ ⟨Or.inr h, h ▸ hcount_swap⟩⟩
  rw [hf, Finset.card_singleton]

/-- Sharpness witness for `two_mul_permCountWithCNMCount_le`: the lower bound
`2 * b(n, k) ≤ b(n + 1, k)` fails at `n = 1, k = 1`, since `2 * b(1, 1) = 2 > 1 = b(2, 1)`. -/
theorem not_two_mul_permCountWithCNMCount_le_one :
    ¬ (2 * permCountWithCNMCount 1 1 ≤ permCountWithCNMCount 2 1) := by
  rw [permCountWithCNMCount_one_one, permCountWithCNMCount_two_one]
  omega

/-- Second upper-diagonal `3 × 3` CNM (`CNM.three.transpose`, with `(0, 1)` occupied instead of
`(1, 0)`). -/
private abbrev threeTop : CNM 3 := CNM.three.transpose

private lemma threeTop_perm : threeTop.perm = Equiv.swap 0 2 := by
  rw [CNM.transpose_perm, CNM.three_perm]
  rfl

private lemma three_ne_threeTop : CNM.three ≠ threeTop := by
  intro h
  have := congrArg (fun M : CNM 3 ↦ ((1, 0) : Fin 3 × Fin 3) ∈ M.vertices) h
  simp [CNM.mem_transpose_iff, CNM.three_vertices] at this

private lemma univ_cnm_three_list :
    (Finset.univ : Finset (CNM 3)) =
      {CNM.three, threeTop, CNM.threeCycle, CNM.threeCycle.transpose} := by
  have hsub :
      ({CNM.three, threeTop, CNM.threeCycle, CNM.threeCycle.transpose} : Finset (CNM 3)) ⊆
        Finset.univ := Finset.subset_univ _
  have hne :
      CNM.three ≠ threeTop ∧ CNM.three ≠ CNM.threeCycle ∧
      CNM.three ≠ CNM.threeCycle.transpose ∧ threeTop ≠ CNM.threeCycle ∧
      threeTop ≠ CNM.threeCycle.transpose ∧ CNM.threeCycle ≠ CNM.threeCycle.transpose := by
    refine ⟨three_ne_threeTop, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have := congrArg CNM.perm h
      rw [CNM.three_perm, CNM.threeCycle_perm] at this
      have h0 := congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ 0) this
      revert h0; decide
    · have := congrArg CNM.perm h
      rw [CNM.three_perm, CNM.transpose_perm, CNM.threeCycle_perm] at this
      have h1 := congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ 1) this
      revert h1; decide
    · have := congrArg CNM.perm h
      rw [threeTop_perm, CNM.threeCycle_perm] at this
      have h0 := congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ 0) this
      revert h0; decide
    · have := congrArg CNM.perm h
      rw [threeTop_perm, CNM.transpose_perm, CNM.threeCycle_perm] at this
      have h1 := congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ 1) this
      revert h1; decide
    · have := congrArg CNM.perm h
      rw [CNM.transpose_perm, CNM.threeCycle_perm] at this
      have h0 := congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ 0) this
      revert h0; decide
  rcases hne with ⟨h12, h13, h14, h23, h24, h34⟩
  have hcard :
      ({CNM.three, threeTop, CNM.threeCycle, CNM.threeCycle.transpose} : Finset (CNM 3)).card =
        (Finset.univ : Finset (CNM 3)).card := by
    rw [Finset.card_univ, card_cnm_three,
      Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm

private abbrev p3_102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev p3_021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private abbrev p3_210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private abbrev p3_120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev p3_201 : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm

private lemma univ_perm_three :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, p3_102, p3_021, p3_210, p3_120, p3_201} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hv0 := (σ 0).isLt
  have hv1 := (σ 1).isLt
  have hv2 := (σ 2).isLt
  have h01 : (σ 0).val ≠ (σ 1).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  have h02 : (σ 0).val ≠ (σ 2).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  have h12 : (σ 1).val ≠ (σ 2).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1 ∨ (σ 0).val = 2) with h0 | h0 | h0 <;>
  rcases (by omega : (σ 1).val = 0 ∨ (σ 1).val = 1 ∨ (σ 1).val = 2) with h1 | h1 | h1 <;>
  rcases (by omega : (σ 2).val = 0 ∨ (σ 2).val = 1 ∨ (σ 2).val = 2) with h2 | h2 | h2
  all_goals try omega
  · left; refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i <;> exact Fin.ext (by simp; omega)
  · right; right; left
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i
    · exact Fin.ext (h0.trans (by decide))
    · exact Fin.ext (h1.trans (by decide))
    · exact Fin.ext (h2.trans (by decide))
  · right; left
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i
    · exact Fin.ext (h0.trans (by decide))
    · exact Fin.ext (h1.trans (by decide))
    · exact Fin.ext (h2.trans (by decide))
  · right; right; right; right; left
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i
    · exact Fin.ext (h0.trans (by decide))
    · exact Fin.ext (h1.trans (by decide))
    · exact Fin.ext (h2.trans (by decide))
  · right; right; right; right; right
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i
    · exact Fin.ext (h0.trans (by decide))
    · exact Fin.ext (h1.trans (by decide))
    · exact Fin.ext (h2.trans (by decide))
  · right; right; right; left
    refine Equiv.Perm.ext fun i ↦ ?_
    fin_cases i
    · exact Fin.ext (h0.trans (by decide))
    · exact Fin.ext (h1.trans (by decide))
    · exact Fin.ext (h2.trans (by decide))

private lemma perm3_ne_of_apply {ρ τ : Equiv.Perm (Fin 3)} (i : Fin 3) (h : ρ i ≠ τ i) :
    ρ ≠ τ := fun heq ↦ h (congrArg (fun f : Equiv.Perm (Fin 3) ↦ f i) heq)

private lemma cnmCountOfPerm_three_values :
    cnmCountOfPerm (1 : Equiv.Perm (Fin 3)) = 0 ∧
    cnmCountOfPerm p3_102 = 0 ∧
    cnmCountOfPerm p3_021 = 0 ∧
    cnmCountOfPerm p3_210 = 2 ∧
    cnmCountOfPerm p3_120 = 1 ∧
    cnmCountOfPerm p3_201 = 1 := by
  have h3 : CNM.three.perm = p3_210 := CNM.three_perm
  have ht : threeTop.perm = p3_210 := threeTop_perm
  have hc : CNM.threeCycle.perm = p3_120 := CNM.threeCycle_perm
  have hct : CNM.threeCycle.transpose.perm = p3_201 := by
    rw [CNM.transpose_perm, CNM.threeCycle_perm]
  have hne_3t : CNM.three ≠ threeTop := three_ne_threeTop
  have h210_ne_1 : p3_210 ≠ (1 : Equiv.Perm (Fin 3)) := perm3_ne_of_apply 0 (by decide)
  have h120_ne_1 : p3_120 ≠ (1 : Equiv.Perm (Fin 3)) := perm3_ne_of_apply 0 (by decide)
  have h201_ne_1 : p3_201 ≠ (1 : Equiv.Perm (Fin 3)) := perm3_ne_of_apply 0 (by decide)
  have h210_ne_102 : p3_210 ≠ p3_102 := perm3_ne_of_apply 0 (by decide)
  have h120_ne_102 : p3_120 ≠ p3_102 := perm3_ne_of_apply 1 (by decide)
  have h201_ne_102 : p3_201 ≠ p3_102 := perm3_ne_of_apply 0 (by decide)
  have h210_ne_021 : p3_210 ≠ p3_021 := perm3_ne_of_apply 0 (by decide)
  have h120_ne_021 : p3_120 ≠ p3_021 := perm3_ne_of_apply 0 (by decide)
  have h201_ne_021 : p3_201 ≠ p3_021 := perm3_ne_of_apply 0 (by decide)
  have h120_ne_210 : p3_120 ≠ p3_210 := perm3_ne_of_apply 0 (by decide)
  have h201_ne_210 : p3_201 ≠ p3_210 := perm3_ne_of_apply 1 (by decide)
  have h201_ne_120 : p3_201 ≠ p3_120 := perm3_ne_of_apply 0 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cnmCountOfPerm_def, univ_cnm_three_list]
    simp only [Finset.filter_insert, Finset.filter_singleton, h3, ht, hc, hct,
      h210_ne_1, h120_ne_1, h201_ne_1, ↓reduceIte, Finset.card_empty]
  · rw [cnmCountOfPerm_def, univ_cnm_three_list]
    simp only [Finset.filter_insert, Finset.filter_singleton, h3, ht, hc, hct,
      h210_ne_102, h120_ne_102, h201_ne_102, ↓reduceIte, Finset.card_empty]
  · rw [cnmCountOfPerm_def, univ_cnm_three_list]
    simp only [Finset.filter_insert, Finset.filter_singleton, h3, ht, hc, hct,
      h210_ne_021, h120_ne_021, h201_ne_021, ↓reduceIte, Finset.card_empty]
  · rw [cnmCountOfPerm_def, univ_cnm_three_list]
    simp only [Finset.filter_insert, Finset.filter_singleton, h3, ht, hc, hct,
      h120_ne_210, h201_ne_210, ↓reduceIte]
    exact Finset.card_pair hne_3t
  · rw [cnmCountOfPerm_def, univ_cnm_three_list]
    simp only [Finset.filter_insert, Finset.filter_singleton, h3, ht, hc, hct,
      h120_ne_210.symm, h201_ne_120, ↓reduceIte]
    exact Finset.card_singleton _
  · rw [cnmCountOfPerm_def, univ_cnm_three_list]
    simp only [Finset.filter_insert, Finset.filter_singleton, h3, ht, hc, hct,
      h201_ne_210.symm, h201_ne_120.symm, ↓reduceIte, Finset.card_singleton]

private lemma perm3_pairwise_ne :
    (1 : Equiv.Perm (Fin 3)) ≠ p3_102 ∧ (1 : Equiv.Perm (Fin 3)) ≠ p3_021 ∧
    (1 : Equiv.Perm (Fin 3)) ≠ p3_210 ∧ (1 : Equiv.Perm (Fin 3)) ≠ p3_120 ∧
    (1 : Equiv.Perm (Fin 3)) ≠ p3_201 ∧ p3_102 ≠ p3_021 ∧ p3_102 ≠ p3_210 ∧
    p3_102 ≠ p3_120 ∧ p3_102 ≠ p3_201 ∧ p3_021 ≠ p3_210 ∧ p3_021 ≠ p3_120 ∧
    p3_021 ≠ p3_201 ∧ p3_210 ≠ p3_120 ∧ p3_210 ≠ p3_201 ∧ p3_120 ≠ p3_201 :=
  ⟨perm3_ne_of_apply 0 (by decide), perm3_ne_of_apply 1 (by decide),
   perm3_ne_of_apply 0 (by decide), perm3_ne_of_apply 0 (by decide),
   perm3_ne_of_apply 0 (by decide), perm3_ne_of_apply 0 (by decide),
   perm3_ne_of_apply 0 (by decide), perm3_ne_of_apply 1 (by decide),
   perm3_ne_of_apply 0 (by decide), perm3_ne_of_apply 0 (by decide),
   perm3_ne_of_apply 0 (by decide), perm3_ne_of_apply 0 (by decide),
   perm3_ne_of_apply 0 (by decide), perm3_ne_of_apply 1 (by decide),
   perm3_ne_of_apply 0 (by decide)⟩

/-- `b(3, 0) = 3`: three of the six permutations in `S_3` (`1`, `(0 1)`, and `(1 2)`) arise from
zero `3 × 3` CNMs. -/
theorem permCountWithCNMCount_three_zero : permCountWithCNMCount 3 0 = 3 := by
  rcases cnmCountOfPerm_three_values with ⟨h0, h102, h021, h210, h120, h201⟩
  rcases perm3_pairwise_ne with ⟨n1, n2, _, _, _, n6, _, _, _, _, _, _, _, _, _⟩
  rw [permCountWithCNMCount_def, univ_perm_three]
  simp only [Finset.filter_insert, Finset.filter_singleton, h0, h102, h021, h210, h120, h201,
    ↓reduceIte, show 2 ≠ 0 by decide, show 1 ≠ 0 by decide]
  rw [Finset.card_insert_of_notMem (by simp [n1, n2])]
  have hpair : (insert p3_102 (insert p3_021 (∅ : Finset (Equiv.Perm (Fin 3))))).card = 2 :=
    Finset.card_pair n6
  omega

/-- `b(3, 1) = 2`: two permutations in `S_3` (the two `3`-cycles) arise from a unique `3 × 3`
CNM. -/
theorem permCountWithCNMCount_three_one : permCountWithCNMCount 3 1 = 2 := by
  rcases cnmCountOfPerm_three_values with ⟨h0, h102, h021, h210, h120, h201⟩
  rcases perm3_pairwise_ne with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, n15⟩
  rw [permCountWithCNMCount_def, univ_perm_three]
  simp only [Finset.filter_insert, Finset.filter_singleton, h0, h102, h021, h210, h120, h201,
    ↓reduceIte, show 0 ≠ 1 by decide, show 2 ≠ 1 by decide]
  exact Finset.card_pair n15

/-- `b(3, 2) = 1`: one permutation in `S_3` (`(0 2)`) arises from two `3 × 3` CNMs. -/
theorem permCountWithCNMCount_three_two : permCountWithCNMCount 3 2 = 1 := by
  rcases cnmCountOfPerm_three_values with ⟨h0, h102, h021, h210, h120, h201⟩
  rw [permCountWithCNMCount_def, univ_perm_three]
  simp only [Finset.filter_insert, Finset.filter_singleton, h0, h102, h021, h210, h120, h201,
    ↓reduceIte, show 0 ≠ 2 by decide, show 1 ≠ 2 by decide]
  exact Finset.card_singleton _

/-- For all `0 < n`, the anti-diagonal permutation `Fin.revPerm` realizes `(n - 1)!` CNMs (namely
all upper-diagonal CNMs of size `n`), so `1 ≤ b(n, (n - 1)!)`. -/
theorem one_le_permCountWithCNMCount_factorial {n : ℕ} (hn : 0 < n) :
    1 ≤ permCountWithCNMCount n (n - 1).factorial := by
  rw [permCountWithCNMCount_def]
  refine Finset.card_pos.mpr ⟨Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [cnmCountOfPerm_revPerm_eq_card_upperDiagonal, card_upperDiagonalCNM n hn]

/-- For all `2 ≤ n`, `b(n, 1) = 2 ^ (n - 2)`: the number of permutations on `Fin n` realized by
exactly `1` CNM equals `2 ^ (n - 2)`. -/
theorem permCountWithCNMCount_one_eq_two_pow {n : ℕ} (hn : 2 ≤ n) :
    permCountWithCNMCount n 1 = 2 ^ (n - 2) := by
  rw [permCountWithCNMCount_def, ← card_perm_existsUnique_cnm hn]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cnmCountOfPerm_def, Finset.card_eq_one]
  constructor
  · rintro ⟨M, hM⟩
    have hmem : M ∈ Finset.univ.filter (fun M' : CNM n ↦ M'.perm = σ) := by simp [hM]
    refine ⟨M, (Finset.mem_filter.mp hmem).2, fun M' hM' ↦ ?_⟩
    have hmem' : M' ∈ Finset.univ.filter (fun M'' : CNM n ↦ M''.perm = σ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩
    rw [hM, Finset.mem_singleton] at hmem'
    exact hmem'
  · rintro ⟨M, hM, huniq⟩
    exact ⟨M, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩,
        fun M' hM' ↦ huniq M' (Finset.mem_filter.mp hM').2⟩⟩

/-! ### Open multiplicity conjectures of Section 5 -/

/-- **Maximum CNAT Multiplicity Conjecture** (Chen and Ohlig, `arXiv:2210.11117v6`): for `0 < n`,
every permutation on `Fin n` is realized by at most `(n - 1)!` CNMs, with equality if and only if
the permutation is the anti-diagonal reversal `i ↦ i.rev`. -/
def MaxCNATsConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ σ : Equiv.Perm (Fin n),
    cnmCountOfPerm σ ≤ (n - 1).factorial ∧
      (cnmCountOfPerm σ = (n - 1).factorial ↔ ∀ i : Fin n, σ i = i.rev)

/-- Definitional unfolding of `MaxCNATsConjecture`. -/
theorem maxCNATsConjecture_def :
    MaxCNATsConjecture ↔
      ∀ n : ℕ, 0 < n → ∀ σ : Equiv.Perm (Fin n),
        cnmCountOfPerm σ ≤ (n - 1).factorial ∧
          (cnmCountOfPerm σ = (n - 1).factorial ↔ ∀ i : Fin n, σ i = i.rev) := by
  rw [MaxCNATsConjecture]

/-- **Shift Multiplicity Conjecture** (Chen and Ohlig, `arXiv:2210.11117v6`): for every positive
integer `n`, `b(n, 2) = b(n + 1, 3)`. -/
def ShiftMultiplicityConjecture : Prop :=
  ∀ n : ℕ, 0 < n → permCountWithCNMCount n 2 = permCountWithCNMCount (n + 1) 3

/-- Definitional unfolding of `ShiftMultiplicityConjecture`. -/
theorem shiftMultiplicityConjecture_def :
    ShiftMultiplicityConjecture ↔
      ∀ n : ℕ, 0 < n → permCountWithCNMCount n 2 = permCountWithCNMCount (n + 1) 3 := by
  rw [ShiftMultiplicityConjecture]

/-- **No-Five-CNATs Conjecture** (Chen and Ohlig, `arXiv:2210.11117v6`): no permutation on `n`
letters is realized by exactly `5` CNMs, i.e., `b(n, 5) = 0` for all `n`. -/
def NoFiveCNATsConjecture : Prop :=
  ∀ n : ℕ, permCountWithCNMCount n 5 = 0

/-- Definitional unfolding of `NoFiveCNATsConjecture`. -/
theorem noFiveCNATsConjecture_def :
    NoFiveCNATsConjecture ↔ ∀ n : ℕ, permCountWithCNMCount n 5 = 0 := by
  rw [NoFiveCNATsConjecture]

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
