/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.Defs
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianOperations
public import PaperLib.Combinatorics.SpectralGraph.MerrisFengYu
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Preliminaries and Extremal Graph Bounds

This module formalizes the preliminary spectral lemmas (`lem::2.1`–`lem::2.6`) and the exact
Q-index formulas / bounds for `K_n - e` (`completeMinusEdge`) and `G_n^e` (`doublePendantComplete`)
used in Zhang–Lou (`arXiv:2202.09569`).

## Main declarations

- `Papers.arxiv_2202_09569.completeMinusEdge_signlessLapSpectralRadius`: exact closed-form
  formula `q₁(K_n - e) = (3/2) * n - 3 + √(n^2 + 4n - 12) / 2` for `n ≥ 2` (`lem::2.3`).
- `Papers.arxiv_2202_09569.two_mul_sub_three_le_completeMinusEdge_signlessLapSpectralRadius`:
  sharp lower bound `2 * n - 3 ≤ q₁(K_n - e)` for `n ≥ 3` (`lem::3.1`).
- `Papers.arxiv_2202_09569.doublePendantCharpoly`: cubic polynomial
  `x^3 - (3n - 4)x^2 + (n - 2)(2n - 1)x - 2(n - 2)(n - 3)`.
- `Papers.arxiv_2202_09569.isGreatest_isRoot_doublePendantCharpoly_signlessLapSpectralRadius`:
  `q₁(G_n^e)` is the greatest real root of `doublePendantCharpoly n` (`lem::2.4`).
- `Papers.arxiv_2202_09569.doublePendantComplete_signlessLapSpectralRadius_gt`: strict bound
  `2n - 2 - 2/(n - 1) < q₁(G_n^e)` for `n ≥ 3` (`lem::3.1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `lem::2.1` (`main.tex:151-157`): `SimpleGraph.signlessLapSpectralRadius_le_two_mul_maxDegree`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff`.
- `lem::2.2` (`main.tex:159-161`): `SimpleGraph.Connected.signlessLapSpectralRadius_lt_of_lt_right`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso`.
- `lem::2.3` (`main.tex:163-168`): `completeMinusEdge_signlessLapSpectralRadius`.
- `lem::2.4` (`main.tex:170-175`): `doublePendantCharpoly`,
  `isGreatest_isRoot_doublePendantCharpoly_signlessLapSpectralRadius`.
- `lem::2.5` (`main.tex:177-183`): `SimpleGraph.Connected.signlessLapSpectralRadius_le_sup'_merris`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_eq_sup'_merris_iff`.
- `lem::2.6` (`main.tex:185-187`): `SimpleGraph.Connected.signlessLapSpectralRadius_lt_rotateEdges`.

## Formalization Notes

None for the statements in this file.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2202_09569

open SimpleGraph

/-! ### 1. Signless Laplacian Spectrum of `K_n - e` (Lemma 2.3) -/

section CompleteMinusEdgeSpectrum

private lemma sum_filter_signlessLapMatrix_completeMinusEdge_left {n : ℕ} (hn : 3 ≤ n)
    {i : Fin n} (hi : i.val < 2) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 0),
      (completeMinusEdge n).signlessLapMatrix ℝ i j = (n : ℝ) - 2 := by
  let p : Fin n := ⟨1 - i.val, by omega⟩
  have hpi : p ≠ i := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
  have hflt :
      Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 0) =
        {i, p} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, p]
    by_cases hj : j.val < 2 <;> simp [hj] <;> omega
  have hnot_adj : ¬ (completeMinusEdge n).Adj i p := by
    simp only [completeMinusEdge_adj, not_and, not_not, p]
    intro _
    omega
  rw [hflt, Finset.sum_pair hpi.symm, signlessLapMatrix_apply_eq,
    signlessLapMatrix_apply_ne _ _ hpi.symm, degree_completeMinusEdge (by omega) i]
  simp only [hnot_adj, ↓reduceIte, add_zero, hi, Nat.cast_sub (by omega : 2 ≤ n)]
  norm_num

private lemma sum_filter_signlessLapMatrix_completeMinusEdge_left_right {n : ℕ} (hn : 3 ≤ n)
    {i : Fin n} (hi : i.val < 2) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 1),
      (completeMinusEdge n).signlessLapMatrix ℝ i j = (n : ℝ) - 2 := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.val
  have hflt :
      Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 1) = S := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.val < 2
    · simp [hj]
    · simp [hj]; omega
  have hS_card : S.card = n - 2 := by
    let P0 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hP0_eq : S = Finset.univ \ P0 := by
      ext j
      simp only [S, P0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hpair : P0.card = 2 := Finset.card_pair (Fin.ext_iff.not.mpr (by simp))
    have hsub : P0 ⊆ Finset.univ := Finset.subset_univ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin, hpair] at hsdiff
    rw [hP0_eq]
    omega
  rw [hflt]
  have hterm : ∀ j ∈ S, (completeMinusEdge n).signlessLapMatrix ℝ i j = (1 : ℝ) := fun j hj ↦ by
    have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := Fin.ext_iff.not.mpr (by omega)
    have hadj : (completeMinusEdge n).Adj i j :=
      completeMinusEdge_adj.mpr ⟨hij, by omega⟩
    rw [signlessLapMatrix_apply_ne _ _ hij]
    simp only [hadj, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card,
    Nat.cast_sub (by omega), Nat.cast_ofNat]

private lemma sum_filter_signlessLapMatrix_completeMinusEdge_right_left {n : ℕ} (hn : 3 ≤ n)
    {i : Fin n} (hi : ¬ i.val < 2) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 0),
      (completeMinusEdge n).signlessLapMatrix ℝ i j = 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := Fin.ext_iff.not.mpr (by simp [a, b])
  have hflt :
      Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 0) =
        {a, b} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, a, b]
    by_cases hj : j.val < 2 <;> simp [hj] <;> omega
  have hia : i ≠ a := Fin.ext_iff.not.mpr (by dsimp [a]; omega)
  have hib : i ≠ b := Fin.ext_iff.not.mpr (by dsimp [b]; omega)
  have hadj_a : (completeMinusEdge n).Adj i a :=
    completeMinusEdge_adj.mpr ⟨hia, by dsimp [a]; omega⟩
  have hadj_b : (completeMinusEdge n).Adj i b :=
    completeMinusEdge_adj.mpr ⟨hib, by dsimp [b]; omega⟩
  rw [hflt, Finset.sum_pair hab, signlessLapMatrix_apply_ne _ _ hia,
    signlessLapMatrix_apply_ne _ _ hib]
  simp only [hadj_a, hadj_b, ↓reduceIte]
  norm_num

private lemma sum_filter_signlessLapMatrix_completeMinusEdge_right_right {n : ℕ} (hn : 3 ≤ n)
    {i : Fin n} (hi : ¬ i.val < 2) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 1),
      (completeMinusEdge n).signlessLapMatrix ℝ i j = 2 * (n : ℝ) - 4 := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.val
  have hflt :
      Finset.univ.filter (fun j : Fin n ↦ (if j.val < 2 then (0 : Fin 2) else 1) = 1) = S := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.val < 2
    · simp [hj]
    · simp [hj]; omega
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
  have hS_card : S.card = n - 2 := by
    let P0 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hP0_eq : S = Finset.univ \ P0 := by
      ext j
      simp only [S, P0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hpair : P0.card = 2 := Finset.card_pair (Fin.ext_iff.not.mpr (by simp))
    have hsub : P0 ⊆ Finset.univ := Finset.subset_univ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin, hpair] at hsdiff
    rw [hP0_eq]
    omega
  rw [hflt, ← Finset.add_sum_erase S _ hiS, signlessLapMatrix_apply_eq,
    degree_completeMinusEdge (by omega) i]
  simp only [hi, ↓reduceIte]
  have hterm : ∀ j ∈ S.erase i, (completeMinusEdge n).signlessLapMatrix ℝ i j = (1 : ℝ) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    have hadj : (completeMinusEdge n).Adj i j := completeMinusEdge_adj.mpr ⟨hne.symm, by omega⟩
    rw [signlessLapMatrix_apply_ne _ _ hne.symm]
    simp only [hadj, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hiS, hS_card, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_one]
  norm_num
  ring

/-- **Lemma 2.3** (`lem::2.3`, `main.tex:163-168`): for `n ≥ 2`,
`q₁(K_n - e) = (3 / 2) * n - 3 + √(n^2 + 4 * n - 12) / 2`. -/
theorem completeMinusEdge_signlessLapSpectralRadius {n : ℕ} (hn : 2 ≤ n) :
    (completeMinusEdge n).signlessLapSpectralRadius =
      (3 : ℝ) / 2 * (n : ℝ) - 3 + Real.sqrt ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 12) / 2 := by
  by_cases hn2 : n = 2
  · subst hn2
    have hbot : completeMinusEdge 2 = ⊥ := by
      ext i j
      simp only [completeMinusEdge_adj, bot_adj]
      fin_cases i <;> fin_cases j <;> simp
    let e : completeMinusEdge 2 ≃g (⊥ : SimpleGraph (Fin 2)) :=
      { Equiv.refl (Fin 2) with map_rel_iff' := by simp [hbot] }
    rw [e.signlessLapSpectralRadius_eq, signlessLapSpectralRadius_bot]
    norm_num
  · have hn3_nat : 3 ≤ n := by omega
    let π : Fin n → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(n : ℝ) - 2, (n : ℝ) - 2; 2, 2 * (n : ℝ) - 4]
    have hπ : Function.Surjective π := fun
      | 0 => ⟨⟨0, by omega⟩, by simp [π]⟩
      | 1 => ⟨⟨2, by omega⟩, by simp [π]⟩
    have hEq : Matrix.IsEquitablePartition π M ((completeMinusEdge n).signlessLapMatrix ℝ) := by
      intro i b
      by_cases hi : i.val < 2
      · have hπi : π i = 0 := by dsimp [π]; simp only [hi, ↓reduceIte]
        rw [hπi]
        fin_cases b
        · simpa [π, M] using sum_filter_signlessLapMatrix_completeMinusEdge_left hn3_nat hi
        · simpa [π, M] using sum_filter_signlessLapMatrix_completeMinusEdge_left_right hn3_nat hi
      · have hπi : π i = 1 := by dsimp [π]; simp only [hi, ↓reduceIte]
        rw [hπi]
        fin_cases b
        · simpa [π, M] using sum_filter_signlessLapMatrix_completeMinusEdge_right_left hn3_nat hi
        · simpa [π, M] using sum_filter_signlessLapMatrix_completeMinusEdge_right_right hn3_nat hi
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hgreat := hEq.isGreatest_isRoot_charpoly_maxEigenvalue hπ
      ((completeMinusEdge n).isHermitian_signlessLapMatrix ℝ)
      (completeMinusEdge n).signlessLapMatrix_nonneg
    rw [← (completeMinusEdge n).signlessLapSpectralRadius_eq_maxEigenvalue] at hgreat
    have hcp : M.charpoly =
        Polynomial.X ^ 2 - Polynomial.C (3 * (n : ℝ) - 6) * Polynomial.X +
          Polynomial.C (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 12) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [Matrix.charmatrix, M, map_ofNat]
      ring
    let D : ℝ := (n : ℝ) ^ 2 + 4 * (n : ℝ) - 12
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3_nat
    have hD_nn : 0 ≤ D := by dsimp [D]; nlinarith
    let r : ℝ := (3 : ℝ) / 2 * (n : ℝ) - 3 + Real.sqrt D / 2
    have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
    have hr_root : M.charpoly.IsRoot r := by
      rw [Polynomial.IsRoot.def, hcp]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      dsimp [r, D] at hsqrt_sq ⊢
      linarith [hsqrt_sq]
    have hgreat_r : IsGreatest {μ : ℝ | M.charpoly.IsRoot μ} r := by
      refine ⟨hr_root, fun μ hμ ↦ ?_⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hcp] at hμ
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C] at hμ
      have hsq : (2 * μ - (3 * (n : ℝ) - 6)) ^ 2 ≤ D := by
        dsimp [D]
        nlinarith
      have hle := Real.le_sqrt_of_sq_le hsq
      dsimp [r]
      linarith
    exact hgreat.unique hgreat_r

/-- Lower bound `2 * n - 3 ≤ q₁(K_n - e)` for `n ≥ 3` (`lem::3.1`, `main.tex:203`). -/
theorem two_mul_sub_three_le_completeMinusEdge_signlessLapSpectralRadius {n : ℕ} (hn : 3 ≤ n) :
    2 * (n : ℝ) - 3 ≤ (completeMinusEdge n).signlessLapSpectralRadius := by
  rw [completeMinusEdge_signlessLapSpectralRadius (by omega)]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 4 * (n : ℝ) - 12 := by nlinarith
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  linarith

end CompleteMinusEdgeSpectrum

/-! ### 2. Signless Laplacian Characteristic Polynomial and Bound for `G_n^e` (Lemmas 2.4 & 3.1) -/

section DoublePendantSpectrum

/-- The cubic quotient characteristic polynomial `g_n(x)` of `G_n^e` (`lem::2.4`):
`x^3 - (3n - 4)x^2 + (n - 2)(2n - 1)x - 2(n - 2)(n - 3)`. -/
noncomputable def doublePendantCharpoly (n : ℕ) : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.C (3 * (n : ℝ) - 4) * Polynomial.X ^ 2 +
    Polynomial.C (((n : ℝ) - 2) * (2 * (n : ℝ) - 1)) * Polynomial.X -
    Polynomial.C (2 * ((n : ℝ) - 2) * ((n : ℝ) - 3))

lemma doublePendantCharpoly_def (n : ℕ) :
    doublePendantCharpoly n =
      Polynomial.X ^ 3 - Polynomial.C (3 * (n : ℝ) - 4) * Polynomial.X ^ 2 +
        Polynomial.C (((n : ℝ) - 2) * (2 * (n : ℝ) - 1)) * Polynomial.X -
        Polynomial.C (2 * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  unfold doublePendantCharpoly
  rfl

@[simp]
lemma eval_doublePendantCharpoly (n : ℕ) (x : ℝ) :
    (doublePendantCharpoly n).eval x =
      x ^ 3 - (3 * (n : ℝ) - 4) * x ^ 2 +
        ((n : ℝ) - 2) * (2 * (n : ℝ) - 1) * x -
        2 * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  simp [doublePendantCharpoly_def]

private def doublePendantQuotient (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(n : ℝ) - 1, (n : ℝ) - 2, 1;
     2, 2 * (n : ℝ) - 4, 0;
     1, 0, 1]

private def doublePendantPart (n : ℕ) : Fin n ⊕ Fin 2 → Fin 3
  | .inl i => if i.val < 2 then 0 else 1
  | .inr _ => 2

private lemma degree_doublePendantComplete {n : ℕ} (hn : 2 ≤ n) (x : Fin n ⊕ Fin 2) :
    (doublePendantComplete n).degree x =
      match x with
      | .inl _ => n - 1
      | .inr _ => 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  rcases x with i | k
  · by_cases hi : i.val < 2
    · let p : Fin n := ⟨1 - i.val, by omega⟩
      let k₀ : Fin 2 := ⟨i.val, by omega⟩
      let Srest : Finset (Fin n ⊕ Fin 2) :=
        ((Finset.univ.erase i).erase p).map ⟨Sum.inl, Sum.inl_injective⟩
      have hset : (doublePendantComplete n).neighborFinset (.inl i) = insert (.inr k₀) Srest := by
        ext (j | l)
        · simp only [mem_neighborFinset, doublePendantComplete_adj_inl_inl, Finset.mem_insert,
            Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, reduceCtorEq, false_or, Srest]
          constructor
          · intro hij
            have hne_i : j ≠ i := ((completeMinusEdge n).ne_of_adj hij).symm
            have hne_p : j ≠ p := by
              intro hjp
              subst hjp
              have hbad := (completeMinusEdge_adj.mp hij).2
              dsimp [p] at hbad
              omega
            exact ⟨j, ⟨hne_p, hne_i⟩, rfl⟩
          · rintro ⟨j', ⟨hjp, hji⟩, rfl⟩
            have hne_p : j'.val ≠ 1 - i.val := by
              have hval := Fin.val_ne_of_ne hjp
              dsimp [p] at hval
              exact hval
            exact completeMinusEdge_adj.mpr ⟨hji.symm, by omega⟩
        · simp only [mem_neighborFinset, doublePendantComplete_adj_inl_inr, Finset.mem_insert,
            Sum.inr.injEq, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, or_false, Fin.ext_iff, k₀, Srest]
          exact eq_comm
      have hnotMem : Sum.inr k₀ ∉ Srest := by
        simp only [Srest, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
          exists_false, not_false_eq_true]
      have hpi : p ≠ i := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
      have hp_mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ _⟩
      rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_map,
        Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      dsimp only
      omega
    · let Srest : Finset (Fin n ⊕ Fin 2) :=
        (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
      have hset : (doublePendantComplete n).neighborFinset (.inl i) = Srest := by
        ext (j | l)
        · simp only [mem_neighborFinset, doublePendantComplete_adj_inl_inl, completeMinusEdge_adj,
            Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, Srest]
          constructor
          · rintro ⟨hij, _⟩; exact ⟨j, hij.symm, rfl⟩
          · rintro ⟨j', hji, rfl⟩; exact ⟨hji.symm, by omega⟩
        · simp only [mem_neighborFinset, doublePendantComplete_adj_inl_inr, Finset.mem_map,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, Srest]
          have := l.isLt
          exact ⟨fun h ↦ by omega, False.elim⟩
      rw [hset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
  · let i₀ : Fin n := ⟨k.val, by omega⟩
    have hset : (doublePendantComplete n).neighborFinset (.inr k) = {.inl i₀} := by
      ext (j | l)
      · simp only [mem_neighborFinset, doublePendantComplete_adj_inr_inl, Finset.mem_singleton,
          Sum.inl.injEq, Fin.ext_iff, i₀]
      · simp only [mem_neighborFinset, doublePendantComplete_adj_inr_inr, Finset.mem_singleton,
          reduceCtorEq]
    rw [hset, Finset.card_singleton]

private lemma isEquitablePartition_doublePendant {n : ℕ} (hn : 3 ≤ n) :
    Matrix.IsEquitablePartition (doublePendantPart n) (doublePendantQuotient n)
      ((doublePendantComplete n).signlessLapMatrix ℝ) := by
  classical
  let S₀ : Finset (Fin n ⊕ Fin 2) := {.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩}
  let S₁ : Finset (Fin n ⊕ Fin 2) :=
    (Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.val).map ⟨Sum.inl, Sum.inl_injective⟩
  let S₂ : Finset (Fin n ⊕ Fin 2) := {.inr 0, .inr 1}
  have hfib0 : Finset.univ.filter (fun y ↦ doublePendantPart n y = 0) = S₀ := by
    ext (j | l)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀,
        Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
      dsimp only [doublePendantPart]
      by_cases hj : j.val < 2 <;> simp [hj] <;> omega
    · simp [doublePendantPart, S₀]
  have hfib1 : Finset.univ.filter (fun y ↦ doublePendantPart n y = 1) = S₁ := by
    ext (j | l)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁,
        Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq]
      dsimp only [doublePendantPart]
      by_cases hj : j.val < 2
      · simp only [hj, ↓reduceIte, Fin.isValue, zero_ne_one, false_iff, not_exists, not_and]
        intro j' hj' hjj'
        subst hjj'
        omega
      · simp only [hj, ↓reduceIte, Fin.isValue, true_iff]
        exact ⟨j, by omega, rfl⟩
    · simp [doublePendantPart, S₁]
  have hfib2 : Finset.univ.filter (fun y ↦ doublePendantPart n y = 2) = S₂ := by
    ext (j | l)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or]
      dsimp only [doublePendantPart]
      split_ifs <;> decide
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂,
        Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq]
      dsimp only [doublePendantPart]
      fin_cases l <;> simp
  have hS₁_card : S₁.card = n - 2 := by
    dsimp only [S₁]
    rw [Finset.card_map]
    let P0 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hP0_eq : (Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.val) = Finset.univ \ P0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, P0,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hpair : P0.card = 2 := Finset.card_pair (Fin.ext_iff.not.mpr (by simp))
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P0)
    rw [Finset.card_univ, Fintype.card_fin, hpair] at hsdiff
    rw [hP0_eq]
    omega
  intro x b
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases x with i | k
  · by_cases hi : i.val < 2
    · have hπx : doublePendantPart n (.inl i) = 0 := by
        dsimp only [doublePendantPart]
        simp only [hi, ↓reduceIte]
      rw [hπx]
      rcases hb with rfl | rfl | rfl
      · rw [hfib0]
        let p : Fin n := ⟨1 - i.val, by omega⟩
        have hS₀_eq : S₀ = {.inl i, .inl p} := by
          ext (j | l)
          · simp only [S₀, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff, p]
            omega
          · simp [S₀]
        have hne : Sum.inl i ≠ (Sum.inl p : Fin n ⊕ Fin 2) :=
          Sum.inl_injective.ne (Fin.ext_iff.not.mpr (by dsimp [p]; omega))
        have hnot_adj : ¬ (doublePendantComplete n).Adj (.inl i) (.inl p) := by
          simp only [doublePendantComplete_adj_inl_inl, completeMinusEdge_adj, not_and, not_not, p]
          intro _
          omega
        rw [hS₀_eq, Finset.sum_pair hne, signlessLapMatrix_apply_eq,
          signlessLapMatrix_apply_ne _ _ hne, degree_doublePendantComplete (by omega) (.inl i)]
        simp only [hnot_adj, ↓reduceIte, add_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        simp [doublePendantQuotient]
      · rw [hfib1]
        have hterm : ∀ y ∈ S₁,
            (doublePendantComplete n).signlessLapMatrix ℝ (.inl i) y = (1 : ℝ) := by
          rintro (j | l) hy
          · simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Sum.inl.injEq] at hy
            obtain ⟨j', hj', rfl⟩ := hy
            have hij : (Sum.inl i : Fin n ⊕ Fin 2) ≠ .inl j' :=
              Sum.inl_injective.ne (Fin.ext_iff.not.mpr (by omega))
            have hadj : (doublePendantComplete n).Adj (.inl i) (.inl j') :=
              doublePendantComplete_adj_inl_inl.mpr
                (completeMinusEdge_adj.mpr ⟨Fin.ext_iff.not.mpr (by omega), by omega⟩)
            rw [signlessLapMatrix_apply_ne _ _ hij]
            simp only [hadj, ↓reduceIte]
          · simp [S₁] at hy
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hS₁_card,
          Nat.cast_sub (by omega), Nat.cast_ofNat]
        simp [doublePendantQuotient]
      · rw [hfib2]
        have h01 : (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2) ≠ .inr 1 := by simp
        have hS₂_sum :
            ∑ y ∈ S₂, (doublePendantComplete n).signlessLapMatrix ℝ (.inl i) y = 1 := by
          rw [show S₂ = {.inr 0, .inr 1} from rfl, Finset.sum_pair h01,
            signlessLapMatrix_apply_ne _ _ (by simp),
            signlessLapMatrix_apply_ne _ _ (by simp)]
          by_cases hi0 : i.val = 0
          · simp [hi0]
          · have hi1 : i.val = 1 := by omega
            simp [hi1]
        exact hS₂_sum.trans (by simp [doublePendantQuotient])
    · have hπx : doublePendantPart n (.inl i) = 1 := by
        dsimp only [doublePendantPart]
        simp only [hi, ↓reduceIte]
      rw [hπx]
      rcases hb with rfl | rfl | rfl
      · rw [hfib0]
        have h01 : (Sum.inl ⟨0, by omega⟩ : Fin n ⊕ Fin 2) ≠ .inl ⟨1, by omega⟩ :=
          Sum.inl_injective.ne (Fin.ext_iff.not.mpr (by simp))
        have hi0 : i ≠ ⟨0, by omega⟩ := Fin.ext_iff.not.mpr (by dsimp; omega)
        have hi1 : i ≠ ⟨1, by omega⟩ := Fin.ext_iff.not.mpr (by dsimp; omega)
        have hne0 : (Sum.inl i : Fin n ⊕ Fin 2) ≠ .inl ⟨0, by omega⟩ :=
          Sum.inl_injective.ne hi0
        have hne1 : (Sum.inl i : Fin n ⊕ Fin 2) ≠ .inl ⟨1, by omega⟩ :=
          Sum.inl_injective.ne hi1
        have hadj0 : (doublePendantComplete n).Adj (.inl i) (.inl ⟨0, by omega⟩) :=
          doublePendantComplete_adj_inl_inl.mpr
            (completeMinusEdge_adj.mpr ⟨hi0, by dsimp; omega⟩)
        have hadj1 : (doublePendantComplete n).Adj (.inl i) (.inl ⟨1, by omega⟩) :=
          doublePendantComplete_adj_inl_inl.mpr
            (completeMinusEdge_adj.mpr ⟨hi1, by dsimp; omega⟩)
        rw [show S₀ = {.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩} from rfl, Finset.sum_pair h01,
          signlessLapMatrix_apply_ne _ _ hne0, signlessLapMatrix_apply_ne _ _ hne1]
        simp only [hadj0, hadj1, ↓reduceIte, doublePendantQuotient]
        norm_num
      · rw [hfib1]
        have hiS₁ : Sum.inl i ∈ S₁ := by
          simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Sum.inl.injEq]
          exact ⟨i, by omega, rfl⟩
        rw [← Finset.add_sum_erase S₁ _ hiS₁, signlessLapMatrix_apply_eq,
          degree_doublePendantComplete (by omega) (.inl i)]
        have hterm : ∀ y ∈ S₁.erase (.inl i),
            (doublePendantComplete n).signlessLapMatrix ℝ (.inl i) y = (1 : ℝ) := by
          rintro (j | l) hy
          · have hne : (Sum.inl j : Fin n ⊕ Fin 2) ≠ .inl i := (Finset.mem_erase.mp hy).1
            have hyS := (Finset.mem_erase.mp hy).2
            simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Sum.inl.injEq] at hyS
            obtain ⟨j', hj', hj_eq⟩ := hyS
            subst hj_eq
            have hadj : (doublePendantComplete n).Adj (.inl i) (.inl j') :=
              doublePendantComplete_adj_inl_inl.mpr (completeMinusEdge_adj.mpr
                ⟨fun h ↦ hne (congrArg Sum.inl h.symm), by omega⟩)
            rw [signlessLapMatrix_apply_ne _ _ hne.symm]
            simp only [hadj, ↓reduceIte]
          · have hyS := (Finset.mem_erase.mp hy).2
            simp [S₁] at hyS
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hiS₁, hS₁_card, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_one]
        norm_num
        simp only [doublePendantQuotient, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · rw [hfib2]
        have h01 : (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2) ≠ .inr 1 := by simp
        have hadj0 : ¬ (doublePendantComplete n).Adj (.inl i) (.inr 0) := by simp; omega
        have hadj1 : ¬ (doublePendantComplete n).Adj (.inl i) (.inr 1) := by simp; omega
        rw [show S₂ = {.inr 0, .inr 1} from rfl, Finset.sum_pair h01,
          signlessLapMatrix_apply_ne _ _ (by simp),
          signlessLapMatrix_apply_ne _ _ (by simp)]
        simp [hadj0, hadj1, doublePendantQuotient]
  · have hπx : doublePendantPart n (.inr k) = 2 := rfl
    rw [hπx]
    rcases hb with rfl | rfl | rfl
    · rw [hfib0]
      have h01 : (Sum.inl ⟨0, by omega⟩ : Fin n ⊕ Fin 2) ≠ .inl ⟨1, by omega⟩ :=
        Sum.inl_injective.ne (Fin.ext_iff.not.mpr (by simp))
      rw [show S₀ = {.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩} from rfl, Finset.sum_pair h01,
        signlessLapMatrix_apply_ne _ _ (by simp), signlessLapMatrix_apply_ne _ _ (by simp)]
      fin_cases k <;> simp [doublePendantQuotient]
    · rw [hfib1]
      have hterm : ∀ y ∈ S₁,
          (doublePendantComplete n).signlessLapMatrix ℝ (.inr k) y = (0 : ℝ) := by
        rintro (j | l) hy
        · simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Sum.inl.injEq] at hy
          obtain ⟨j', hj', rfl⟩ := hy
          have hnot : ¬ (doublePendantComplete n).Adj (.inr k) (.inl j') := by simp; omega
          rw [signlessLapMatrix_apply_ne _ _ (by simp)]
          simp only [hnot, ↓reduceIte]
        · simp [S₁] at hy
      rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
      simp [doublePendantQuotient]
    · rw [hfib2]
      have h01 : (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2) ≠ .inr 1 := by simp
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · rw [show S₂ = {.inr 0, .inr 1} from rfl, Finset.sum_pair h01, signlessLapMatrix_apply_eq,
          signlessLapMatrix_apply_ne _ _ h01, degree_doublePendantComplete (by omega) (.inr 0)]
        simp [doublePendantQuotient]
      · rw [show S₂ = {.inr 0, .inr 1} from rfl, Finset.sum_pair h01,
          signlessLapMatrix_apply_ne _ _ h01.symm, signlessLapMatrix_apply_eq,
          degree_doublePendantComplete (by omega) (.inr 1)]
        simp [doublePendantQuotient]

/-- **Lemma 2.4** (`lem::2.4`, `main.tex:170-175`): for `n ≥ 3`, `q₁(G_n^e)` is the greatest real
root of `doublePendantCharpoly n`. -/
theorem isGreatest_isRoot_doublePendantCharpoly_signlessLapSpectralRadius {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {μ : ℝ | (doublePendantCharpoly n).IsRoot μ}
      (doublePendantComplete n).signlessLapSpectralRadius := by
  have hπ : Function.Surjective (doublePendantPart n) := fun
    | 0 => ⟨.inl ⟨0, by omega⟩, by simp [doublePendantPart]⟩
    | 1 => ⟨.inl ⟨2, by omega⟩, by simp [doublePendantPart]⟩
    | 2 => ⟨.inr 0, rfl⟩
  have : Nonempty (Fin n ⊕ Fin 2) := ⟨.inr 0⟩
  have hgreat := (isEquitablePartition_doublePendant hn).isGreatest_isRoot_charpoly_maxEigenvalue hπ
    ((doublePendantComplete n).isHermitian_signlessLapMatrix ℝ)
    (doublePendantComplete n).signlessLapMatrix_nonneg
  rw [← (doublePendantComplete n).signlessLapSpectralRadius_eq_maxEigenvalue] at hgreat
  have hcp : (doublePendantQuotient n).charpoly = doublePendantCharpoly n := by
    rw [Matrix.charpoly, Matrix.det_fin_three, doublePendantCharpoly_def]
    simp [Matrix.charmatrix, doublePendantQuotient, map_ofNat]
    ring
  rwa [hcp] at hgreat

/-- **Lemma 3.1 (cubic bound)** (`lem::3.1`, `main.tex:209-224`): for `n ≥ 3`,
`2n - 2 - 2/(n - 1) < q₁(G_n^e)`. -/
theorem doublePendantComplete_signlessLapSpectralRadius_gt {n : ℕ} (hn : 3 ≤ n) :
    2 * (n : ℝ) - 2 - 2 / ((n : ℝ) - 1) < (doublePendantComplete n).signlessLapSpectralRadius := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let x₀ : ℝ := 2 * (n : ℝ) - 2 - 2 / ((n : ℝ) - 1)
  let x₁ : ℝ := 2 * (n : ℝ) - 2
  have hx₀_lt : x₀ < x₁ := by
    dsimp [x₀, x₁]
    have hdiv : 0 < 2 / ((n : ℝ) - 1) := div_pos two_pos hden
    linarith
  have heval0 : (doublePendantCharpoly n).eval x₀ < 0 := by
    rw [eval_doublePendantCharpoly]
    dsimp [x₀]
    have hmul :
        (2 * (n : ℝ) - 2 - 2 / ((n : ℝ) - 1)) ^ 3 -
            (3 * (n : ℝ) - 4) * (2 * (n : ℝ) - 2 - 2 / ((n : ℝ) - 1)) ^ 2 +
            ((n : ℝ) - 2) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2 - 2 / ((n : ℝ) - 1)) -
            2 * ((n : ℝ) - 2) * ((n : ℝ) - 3) =
          (-2 * ((n : ℝ) - 2) * (5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 3)) / ((n : ℝ) - 1) ^ 3 := by
      have hne : (n : ℝ) - 1 ≠ 0 := hden.ne'
      field_simp
      ring
    rw [hmul, div_neg_iff]
    refine Or.inr ⟨?_, pow_pos hden 3⟩
    have hquad : 0 < 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 3 := by nlinarith
    nlinarith
  have heval1 : 0 < (doublePendantCharpoly n).eval x₁ := by
    rw [eval_doublePendantCharpoly]
    dsimp [x₁]
    have hid :
        (2 * (n : ℝ) - 2) ^ 3 - (3 * (n : ℝ) - 4) * (2 * (n : ℝ) - 2) ^ 2 +
            ((n : ℝ) - 2) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) -
            2 * ((n : ℝ) - 2) * ((n : ℝ) - 3) =
          4 * ((n : ℝ) - 2) := by
      ring
    rw [hid]
    linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ (doublePendantCharpoly n).eval x) (Set.Icc x₀ x₁) := by
    refine Continuous.continuousOn ?_
    simp_rw [eval_doublePendantCharpoly]
    fun_prop
  have hmem :
      (0 : ℝ) ∈ Set.Ioo ((doublePendantCharpoly n).eval x₀) ((doublePendantCharpoly n).eval x₁) :=
    ⟨heval0, heval1⟩
  obtain ⟨r, ⟨hr0, _⟩, hr_root⟩ := intermediate_value_Ioo hx₀_lt.le hcont hmem
  have hgreat := isGreatest_isRoot_doublePendantCharpoly_signlessLapSpectralRadius hn
  have hle : r ≤ (doublePendantComplete n).signlessLapSpectralRadius := hgreat.2 hr_root
  exact hr0.trans_le hle

end DoublePendantSpectrum

end Papers.arxiv_2202_09569
