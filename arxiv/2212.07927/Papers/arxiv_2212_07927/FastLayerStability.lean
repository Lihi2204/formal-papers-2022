/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshuai Wu, Meng Zhang, Dimos V.
   Dimarogonas, "On Disturbance Propagation in Vehicular Platoons with Different Communication
   Ranges", arXiv:2212.07927 (v1), https://arxiv.org/abs/2212.07927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Papers.arxiv_2212_07927.PlatoonDynamics
public import Papers.arxiv_2212_07927.StarNorm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fast Boundary-Layer Contractivity and Tridiagonal Spectrum

Formalizes Proposition 2 and Example 1 of Wu, Zhang, and
Dimarogonas (`arXiv:2212.07927v1`, Section 4):

1. **Proposition 2**: under `\eqref{eq:cntj}`--`\eqref{eq:cntj1}` and
   `\eqref{eq:conlem2}` (`-k̄_i + 2 ε̄ c (r - 1) < 0`), constructs explicit diagonal weights
   `q_p = α^p > 0` and contraction rate `η₂ > 0` such that `μ_*(J̄(x)) ≤ -η₂` for all
   `ε ∈ (0, ε̄]` and all `x ∈ ℝⁿ`.
2. **Example 1**: for identical gains `k̄_i = 1` and `ε = 0`, proves the exact
   eigenvalue formula `λ_k = -1 + cos(k π / (m + 1))` (`k = 1, ..., m`) for the symmetric part of
   the block comparison matrix `B` and concludes `μ_2(B) = -1 + cos(π / (m + 1)) < 0`.

## Main declarations

* `barJacobian`, `exists_starNorm_contraction_rate`: Proposition 2.
* `unitShiftB`, `half_unitShiftB_add_transpose_eq_symTridiag`, `unitShiftB_sym_eigenvalue`,
  `lpLogNorm_two_unitShiftB_eq`: Example 1.

## Source correspondence

* `platoon.tex`, Section 4:
  - , , : `barJacobian`,
    `exists_starNorm_contraction_rate`.
  - , : `unitShiftB`, `unitShiftB_sym_eigenvalue`,
    `lpLogNorm_two_unitShiftB_eq`.
-/

public section

open Filter Finset Matrix Set Topology
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_2212_07927

section FastLayerProposition2

/-- Fast boundary-layer Jacobian `J̄(x) = A - ε (∂h/∂x(x)) G` (`Proposition 2`). -/
@[expose] noncomputable def barJacobian {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (kBar : Fin n → ℝ)
    (r : ℕ) (eps : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  matA kBar r - eps • (jacobianH d x * matG n)

private lemma jacobianH_mul_matG_apply {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    (jacobianH d x * matG n) i j =
      -jacobianH d x i j + (if h : j.1 + 1 < n then jacobianH d x i ⟨j.1 + 1, h⟩ else 0) := by
  simp only [Matrix.mul_apply, matG_apply]
  by_cases hj : j.1 + 1 < n
  · simp only [hj, ↓reduceDIte]
    let jnext : Fin n := ⟨j.1 + 1, hj⟩
    have hne : j ≠ jnext := fun h ↦ by have := congrArg Fin.val h; dsimp [jnext] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jnext⟩)]
    have h1 : (if j = j then (-1 : ℝ) else if j.1 = j.1 + 1 then 1 else 0) = -1 := by simp
    have h2 : (if jnext = j then (-1 : ℝ) else if jnext.1 = j.1 + 1 then 1 else 0) = 1 := by
      have hval : jnext.1 = j.1 + 1 := rfl
      simp [hne.symm, hval]
    rw [h1, h2]
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase jnext,
        jacobianH d x i k * (if k = j then (-1 : ℝ) else if k.1 = j.1 + 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ jnext := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hval : k.1 ≠ j.1 + 1 := fun hv ↦ hk1 (Fin.ext hv)
      simp [hk2, hval]
    rw [hrest, add_zero]
    ring
  · simp only [hj, ↓reduceDIte, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase j,
        jacobianH d x i k * (if k = j then (-1 : ℝ) else if k.1 = j.1 + 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hval : k.1 ≠ j.1 + 1 := by omega
      simp [hk2, hval]
    rw [hrest, add_zero]
    ring

private lemma jacobianH_apply_eq_zero_of_lt {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    {i k : Fin n} (hik : i.1 < k.1) : jacobianH d x i k = 0 := by
  simp only [jacobianH_apply]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hli : l.1 < i.1 := (Finset.mem_filter.mp hl).2
  have h1 : l ≠ k := fun h ↦ by subst h; omega
  have h2 : k.1 ≠ l.1 + 1 := by omega
  simp [h1, h2]

private lemma jacobianH_apply_bounds {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ}
    {η₁ c : ℝ} (hd : IsContractiveFormation d e η₁ c) (x : Fin n → ℝ) (i k : Fin n) :
    -c ≤ jacobianH d x i k ∧ jacobianH d x i k ≤ c := by
  by_cases hik_lt : i.1 < k.1
  · rw [jacobianH_apply_eq_zero_of_lt d x hik_lt]
    exact ⟨by linarith [hd.c_pos], hd.c_pos.le⟩
  · by_cases hik_eq : i = k
    · subst hik_eq
      simp only [jacobianH_apply]
      by_cases hi0 : i.1 = 0
      · have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1),
            (if l = i then dPartial₁ d l (x l) (nextCoord x l)
             else if i.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hli : l.1 < i.1 := (Finset.mem_filter.mp hl).2
          omega
        rw [h0]; exact ⟨by linarith [hd.c_pos], hd.c_pos.le⟩
      · let ipred : Fin n := ⟨i.1 - 1, by omega⟩
        have hipred_ne : ipred ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp [ipred] at this; omega
        have hipred_mem : ipred ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ipred]; omega⟩
        rw [← Finset.add_sum_erase _ _ hipred_mem]
        have hval : i.1 = ipred.1 + 1 := by dsimp [ipred]; omega
        have hrest : ∑ l ∈ (Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1)).erase ipred,
            (if l = i then dPartial₁ d l (x l) (nextCoord x l)
             else if i.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hl1 : l ≠ ipred := (Finset.mem_erase.mp hl).1
          have hli : l.1 < i.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
          have hl2 : l ≠ i := fun h ↦ by subst h; omega
          have hv : i.1 ≠ l.1 + 1 := fun hq ↦ hl1 (Fin.ext (by dsimp [ipred]; omega))
          simp [hl2, hv]
        rw [hrest, add_zero]
        simp only [hipred_ne, ↓reduceIte, hval]
        exact abs_le.mp (hd.partial₂_abs_le ipred (x ipred) (nextCoord x ipred))
    · simp only [jacobianH_apply]
      have hk_lt : k.1 < i.1 := by have : i.1 ≠ k.1 := Fin.val_ne_of_ne hik_eq; omega
      have hk_mem : k ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      simp only [↓reduceIte]
      have hp1 := abs_le.mp (hd.partial₁_abs_le k (x k) (nextCoord x k))
      by_cases hk0 : k.1 = 0
      · have hrest : ∑ l ∈ (Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1)).erase k,
            (if l = k then dPartial₁ d l (x l) (nextCoord x l)
             else if k.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hne : l ≠ k := (Finset.mem_erase.mp hl).1
          have hval : k.1 ≠ l.1 + 1 := by omega
          simp [hne, hval]
        rw [hrest, add_zero]; exact hp1
      · let kpred : Fin n := ⟨k.1 - 1, by omega⟩
        have hkpred_ne : kpred ≠ k := fun h ↦ by
          have := congrArg Fin.val h; dsimp [kpred] at this; omega
        have hkpred_mem : kpred ∈ (Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1)).erase k :=
          Finset.mem_erase.mpr
            ⟨hkpred_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [kpred]; omega⟩⟩
        rw [← Finset.add_sum_erase _ _ hkpred_mem]
        have hval : k.1 = kpred.1 + 1 := by dsimp [kpred]; omega
        have hrest : ∑ l ∈ ((Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1)).erase k).erase kpred,
            (if l = k then dPartial₁ d l (x l) (nextCoord x l)
             else if k.1 = l.1 + 1 then dPartial₂ d l (x l) (nextCoord x l)
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hl1 : l ≠ kpred := (Finset.mem_erase.mp hl).1
          have hl2 : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hv : k.1 ≠ l.1 + 1 := fun hq ↦ hl1 (Fin.ext (by dsimp [kpred]; omega))
          simp [hl2, hv]
        rw [hrest, add_zero]
        simp only [hkpred_ne, ↓reduceIte, hval]
        have hp1_pos := hd.partial₁_pos k (x k) (nextCoord x k)
        have hp2_neg :=
          hd.partial₂_neg kpred (by dsimp [kpred]; omega) (x kpred) (nextCoord x kpred)
        have hp2 := abs_le.mp (hd.partial₂_abs_le kpred (x kpred) (nextCoord x kpred))
        exact ⟨by linarith, by linarith⟩

private lemma jacobianH_mul_matG_zero_of_lt {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    {i j : Fin n} (hij : i.1 < j.1) : (jacobianH d x * matG n) i j = 0 := by
  rw [jacobianH_mul_matG_apply d x, jacobianH_apply_eq_zero_of_lt d x hij]
  split_ifs with h
  · rw [jacobianH_apply_eq_zero_of_lt d x (by dsimp; omega)]; ring
  · ring

private lemma abs_jacobianH_mul_matG_le {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ}
    {η₁ c : ℝ} (hd : IsContractiveFormation d e η₁ c) (x : Fin n → ℝ) (i j : Fin n) :
    |(jacobianH d x * matG n) i j| ≤ 2 * c := by
  rw [jacobianH_mul_matG_apply d x]
  obtain ⟨h1lo, h1hi⟩ := jacobianH_apply_bounds hd x i j
  by_cases h : j.1 + 1 < n
  · simp only [h, ↓reduceDIte]
    obtain ⟨h2lo, h2hi⟩ := jacobianH_apply_bounds hd x i ⟨j.1 + 1, h⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · simp only [h, ↓reduceDIte, add_zero, abs_neg]
    rw [abs_le]; exact ⟨by linarith [hd.c_pos], by linarith [hd.c_pos]⟩

private lemma jacobianH_mul_matG_diag_nonneg {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ}
    {η₁ c : ℝ} (hd : IsContractiveFormation d e η₁ c) (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ (jacobianH d x * matG n) i i := by
  rw [jacobianH_mul_matG_apply d x]
  have h0 : (if h : i.1 + 1 < n then jacobianH d x i ⟨i.1 + 1, h⟩ else 0) = 0 := by
    split_ifs with h
    · exact jacobianH_apply_eq_zero_of_lt d x (by dsimp; omega)
    · rfl
  rw [h0, add_zero, neg_nonneg]
  simp only [jacobianH_apply]
  refine Finset.sum_nonpos fun l hl ↦ ?_
  have hli : l.1 < i.1 := (Finset.mem_filter.mp hl).2
  have hne : l ≠ i := fun h ↦ by subst h; omega
  simp only [hne, ↓reduceIte]
  split_ifs with hval
  · exact (hd.partial₂_neg l (by omega) (x l) (nextCoord x l)).le
  · exact le_rfl

/-- **Proposition 2**: under Conditions `\eqref{eq:cntj}`--`\eqref{eq:cntj1}`
and `\eqref{eq:conlem2}` (`-k̄_i + 2 ε̄ c (r - 1) < 0` for all `i`), there exist positive
diagonal weights `q : Fin ⌈n / r⌉ → ℝ` and a contraction rate `η₂ > 0` such that the matrix
measure `μ_*(J̄(x))` induced by `|·|_*` satisfies `μ_*(J̄(x)) ≤ -η₂` for all `ε ∈ (0, ε̄]` and all
`x ∈ ℝⁿ`. -/
theorem exists_starNorm_contraction_rate {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c)
    {kBar : Fin n → ℝ} (hkBar : ∀ i, 1 ≤ kBar i)
    {r : ℕ} (hr : 1 ≤ r) {epsBar : ℝ} (hepsBar : 0 < epsBar)
    (hcon : ∀ i : Fin n, -kBar i + 2 * epsBar * c * ((r : ℝ) - 1) < 0) :
    ∃ (q : Fin (numBlocks n r) → ℝ) (_ : Fact (ValidStarWeights n r q)) (η₂ : ℝ),
      0 < η₂ ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ epsBar → ∀ x : Fin n → ℝ,
        (starNormCLM n r q (barJacobian d kBar r eps x)).logNorm ≤ -η₂ := by
  let m := numBlocks n r
  have hm_pos : 1 ≤ m := numBlocks_pos hr
  let c₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin n ↦ kBar i - 2 * epsBar * c * ((r : ℝ) - 1))
  have hc₁_pos : 0 < c₁ := by
    rw [Finset.lt_inf'_iff]; intro i _; linarith [hcon i]
  let kMax : ℝ := Finset.univ.sup' Finset.univ_nonempty kBar
  have hkMax_ge : 1 ≤ kMax :=
    le_trans (hkBar ⟨0, NeZero.pos n⟩) (Finset.le_sup' kBar (Finset.mem_univ _))
  let M₀ : ℝ := (r : ℝ) * (kMax + 2 * epsBar * c)
  have hM₀_pos : 0 < M₀ := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hc_pos := hd.c_pos
    positivity
  let α : ℝ := min 1 (c₁ / (2 * ((m : ℝ) * M₀)))
  have hα_pos : 0 < α := by
    refine lt_min zero_lt_one (div_pos hc₁_pos ?_)
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hα_le_one : α ≤ 1 := min_le_left _ _
  let q : Fin m → ℝ := fun p ↦ α ^ p.1
  have hvalid : ValidStarWeights n r q := ⟨hr, fun p ↦ pow_pos hα_pos p.1⟩
  let inst : Fact (ValidStarWeights n r q) := ⟨hvalid⟩
  refine ⟨q, ⟨hvalid⟩, c₁ / 2, half_pos hc₁_pos, ?_⟩
  intro eps heps_pos heps_le x
  let Jbar := barJacobian d kBar r eps x
  have hJ_diag : ∀ i : Fin n, Jbar i i ≤ -kBar i := by
    intro i
    simp only [Jbar, barJacobian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matA_apply,
      ↓reduceIte]
    have hnonneg := jacobianH_mul_matG_diag_nonneg hd x i
    nlinarith
  have hJ_diag_lower : ∀ i : Fin n, -(kMax + 2 * epsBar * c) ≤ Jbar i i := by
    intro i
    simp only [Jbar, barJacobian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matA_apply,
      ↓reduceIte]
    have hk_le : kBar i ≤ kMax := Finset.le_sup' kBar (Finset.mem_univ i)
    have hF := abs_le.mp (abs_jacobianH_mul_matG_le hd x i i)
    nlinarith
  have hJ_upper : ∀ {i j : Fin n}, i.1 < j.1 → Jbar i j = 0 := by
    intro i j hij
    simp only [Jbar, barJacobian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matA_apply]
    have hne : i ≠ j := fun h ↦ by rw [h] at hij; omega
    have hnr : i.1 ≠ j.1 + r := by omega
    simp only [hne, ↓reduceIte, hnr, jacobianH_mul_matG_zero_of_lt d x hij, mul_zero, sub_zero]
  have hJ_in_block : ∀ (p : Fin m) {i j : Fin n},
      i ∈ blockIndices n r p → j ∈ blockIndices n r p → i ≠ j → |Jbar i j| ≤ 2 * eps * c := by
    intro p i j hi hj hij
    obtain ⟨hilo, hihi⟩ := mem_blockIndices_bounds hr hi
    obtain ⟨hjlo, hjhi⟩ := mem_blockIndices_bounds hr hj
    have hle_j : p.1 * r + r ≤ j.1 + r := Nat.add_le_add_right hjlo r
    have hlt_i : i.1 < p.1 * r + r := by
      have : (p.1 + 1) * r = p.1 * r + r := by ring
      omega
    have hnr : i.1 ≠ j.1 + r := by omega
    simp only [Jbar, barJacobian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matA_apply,
      hij, ↓reduceIte, hnr, zero_sub, abs_neg, abs_mul, abs_of_pos heps_pos]
    calc eps * |(jacobianH d x * matG n) i j|
        ≤ eps * (2 * c) :=
          mul_le_mul_of_nonneg_left (abs_jacobianH_mul_matG_le hd x i j) heps_pos.le
      _ = 2 * eps * c := by ring
  have hJ_off_block : ∀ {i j : Fin n}, i ≠ j → |Jbar i j| ≤ kMax + 2 * epsBar * c := by
    intro i j hij
    simp only [Jbar, barJacobian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matA_apply,
      hij, ↓reduceIte]
    have hk_le : kBar i ≤ kMax := Finset.le_sup' kBar (Finset.mem_univ i)
    have hk_ge : 1 ≤ kBar i := hkBar i
    have hF := abs_le.mp (abs_jacobianH_mul_matG_le hd x i j)
    have hc_pos := hd.c_pos
    have h1 : eps * (jacobianH d x * matG n) i j ≤ epsBar * (2 * c) := by nlinarith
    have h2 : -(epsBar * (2 * c)) ≤ eps * (jacobianH d x * matG n) i j := by nlinarith
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  let T : StarNormSpace n r q →L[ℝ] StarNormSpace n r q := starNormCLM n r q Jbar
  refine le_of_tendsto (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT T) ?_
  let h₀ : ℝ := 1 / (kMax + 2 * epsBar * c)
  have hh₀_pos : 0 < h₀ := one_div_pos.mpr (by have := hd.c_pos; positivity)
  filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h hh
  rcases hh with ⟨hh_pos, hh_lt⟩
  have h1_diag_nonneg : ∀ i : Fin n, 0 ≤ 1 + h * Jbar i i := by
    intro i
    have hlo := hJ_diag_lower i
    have hprod : h * (kMax + 2 * epsBar * c) < 1 :=
      (lt_div_iff₀ (by have := hd.c_pos; positivity)).mp hh_lt
    nlinarith
  rw [div_le_iff₀ hh_pos]
  suffices hop : ‖(1 : StarNormSpace n r q →L[ℝ] StarNormSpace n r q) + h • T‖ ≤ 1 - h * (c₁ / 2) by
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have h1 : c₁ ≤ kMax := le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, NeZero.pos n⟩))
      (by have hc_pos := hd.c_pos
          have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hr)
          have hcr : 0 ≤ 2 * epsBar * c * ((r : ℝ) - 1) := by positivity
          have hk0 : kBar ⟨0, NeZero.pos n⟩ ≤ kMax := Finset.le_sup' kBar (Finset.mem_univ _)
          linarith)
    have hprod : h * (kMax + 2 * epsBar * c) < 1 :=
      (lt_div_iff₀ (by have := hd.c_pos; positivity)).mp hh_lt
    have hc_pos := hd.c_pos
    have h2 : 0 ≤ 2 * epsBar * c := by positivity
    nlinarith) fun a ↦ ?_
  let u : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun p ↦ q p * blockLInfNorm n r hr a.val p
  let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hu_norm : ‖u‖ = ‖a‖ := by
    rw [EuclideanSpace.norm_eq, norm_starNormSpace_def]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [u, Real.norm_eq_abs, sq_abs]
  have hones_norm : ‖ones‖ = Real.sqrt m := by
    rw [EuclideanSpace.norm_eq]
    simp [ones]
  have hc₁_le_kMax : c₁ ≤ kMax := by
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have hinf : c₁ ≤ kBar i₀ - 2 * epsBar * c * ((r : ℝ) - 1) :=
      Finset.inf'_le _ (Finset.mem_univ i₀)
    have hk0 : kBar i₀ ≤ kMax := Finset.le_sup' kBar (Finset.mem_univ i₀)
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hr)
    have hc_pos := hd.c_pos
    have hnonneg : 0 ≤ 2 * epsBar * c * ((r : ℝ) - 1) := by positivity
    linarith
  have hblock_bound : ∀ p : Fin m,
      q p * blockLInfNorm n r hr
        (((1 : StarNormSpace n r q →L[ℝ] StarNormSpace n r q) + h • T) a).val p ≤
        (1 - h * c₁) * u.ofLp p + h * M₀ * α * (∑ b : Fin m, u.ofLp b) := by
    intro p
    have h1mc₁ : 0 ≤ 1 - h * c₁ := by
      have hprod : h * (kMax + 2 * epsBar * c) < 1 :=
        (lt_div_iff₀ (by have := hd.c_pos; positivity)).mp hh_lt
      have hc_pos := hd.c_pos
      have heps_c_nn : 0 ≤ 2 * epsBar * c := by positivity
      nlinarith
    have hb_le : blockLInfNorm n r hr
        (((1 : StarNormSpace n r q →L[ℝ] StarNormSpace n r q) + h • T) a).val p ≤
        (1 - h * c₁) * blockLInfNorm n r hr a.val p +
          h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
            blockLInfNorm n r hr a.val b := by
      refine Finset.sup'_le (blockIndices_nonempty hr p) _ fun i hi ↦ ?_
      have hentry : (((1 : StarNormSpace n r q →L[ℝ] StarNormSpace n r q) + h • T) a).val i =
          (1 + h * Jbar i i) * a.val i +
            ∑ j ∈ Finset.univ.erase i, (h * Jbar i j) * a.val j := by
        change a.val i + h * (Jbar *ᵥ a.val) i = _
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum, ← add_assoc]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hentry]
      have htri : |(1 + h * Jbar i i) * a.val i +
          ∑ j ∈ Finset.univ.erase i, (h * Jbar i j) * a.val j| ≤
          (1 + h * Jbar i i) * |a.val i| +
            ∑ j ∈ Finset.univ.erase i, h * |Jbar i j| * |a.val j| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (h1_diag_nonneg i)]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_pos hh_pos]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
        (fun j : Fin n ↦ j ∈ blockIndices n r p) (fun j ↦ h * |Jbar i j| * |a.val j|)
      have hsame : ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p),
          h * |Jbar i j| * |a.val j| ≤
          h * (2 * eps * c * ((r : ℝ) - 1)) * blockLInfNorm n r hr a.val p := by
        have hterm_le : ∀ j ∈ (Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p),
            h * |Jbar i j| * |a.val j| ≤
              h * (2 * eps * c) * blockLInfNorm n r hr a.val p := by
          intro j hj
          obtain ⟨hnei, hjp⟩ := Finset.mem_filter.mp hj
          have hne : i ≠ j := (Finset.mem_erase.mp hnei).1.symm
          have hjb := hJ_in_block p hi hjp hne
          have hab := Finset.le_sup' (fun k ↦ |a.val k|) hjp
          have h0 : 0 ≤ h * (2 * eps * c) := by have := hd.c_pos; positivity
          calc h * |Jbar i j| * |a.val j|
              ≤ h * (2 * eps * c) * |a.val j| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hjb hh_pos.le) (abs_nonneg _)
            _ ≤ h * (2 * eps * c) * blockLInfNorm n r hr a.val p :=
                mul_le_mul_of_nonneg_left hab h0
        refine (Finset.sum_le_sum hterm_le).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hsub : (Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p) ⊆
            (blockIndices n r p).erase i := by
          intro j hj
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1).1, h2⟩
        have hcard : (((Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p)).card : ℝ) ≤
            (r : ℝ) - 1 := by
          have hc1 : ((Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p)).card ≤
              (blockIndices n r p).card - 1 := by
            rw [← Finset.card_erase_of_mem hi]; exact Finset.card_le_card hsub
          have hc2 := blockIndices_card_le hr p
          have hc3 : (((Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p)).card : ℝ) ≤
              ((r - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rwa [Nat.cast_sub hr, Nat.cast_one] at hc3
        have h0 : 0 ≤ h * (2 * eps * c) * blockLInfNorm n r hr a.val p := by
          have := hd.c_pos; have := blockLInfNorm_nonneg hr a.val p; positivity
        calc (((Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p)).card : ℝ) *
              (h * (2 * eps * c) * blockLInfNorm n r hr a.val p)
            ≤ ((r : ℝ) - 1) * (h * (2 * eps * c) * blockLInfNorm n r hr a.val p) :=
              mul_le_mul_of_nonneg_right hcard h0
          _ = h * (2 * eps * c * ((r : ℝ) - 1)) * blockLInfNorm n r hr a.val p := by ring
      have hdiag_same : (1 + h * Jbar i i) * |a.val i| +
          ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p),
            h * |Jbar i j| * |a.val j| ≤
          (1 - h * c₁) * blockLInfNorm n r hr a.val p := by
        have hai := Finset.le_sup' (fun k ↦ |a.val k|) hi
        have hJd := hJ_diag i
        have hc₁_le : c₁ ≤ kBar i - 2 * epsBar * c * ((r : ℝ) - 1) :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have heps_term : 2 * eps * c * ((r : ℝ) - 1) ≤ 2 * epsBar * c * ((r : ℝ) - 1) := by
          have hc_pos := hd.c_pos
          have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hr)
          have hcr_nn : 0 ≤ c * ((r : ℝ) - 1) := mul_nonneg hc_pos.le hr1
          nlinarith
        calc (1 + h * Jbar i i) * |a.val i| +
              ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j ∈ blockIndices n r p),
                h * |Jbar i j| * |a.val j|
            ≤ (1 + h * (-kBar i)) * blockLInfNorm n r hr a.val p +
                h * (2 * eps * c * ((r : ℝ) - 1)) * blockLInfNorm n r hr a.val p :=
              add_le_add
                (mul_le_mul (by nlinarith) hai (abs_nonneg _)
                  (by nlinarith [h1_diag_nonneg i, hJd]))
                hsame
          _ = (1 - h * (kBar i - 2 * eps * c * ((r : ℝ) - 1))) * blockLInfNorm n r hr a.val p := by
              ring
          _ ≤ (1 - h * c₁) * blockLInfNorm n r hr a.val p :=
              mul_le_mul_of_nonneg_right (by nlinarith) (blockLInfNorm_nonneg hr a.val p)
      have hother : ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j ∉ blockIndices n r p),
          h * |Jbar i j| * |a.val j| ≤
          h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
            blockLInfNorm n r hr a.val b := by
        have hbi : ∀ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
            ∑ j ∈ blockIndices n r b, h * |Jbar i j| * |a.val j| ≤
              h * M₀ * blockLInfNorm n r hr a.val b := by
          intro b _
          have hterm : ∀ j ∈ blockIndices n r b,
              h * |Jbar i j| * |a.val j| ≤
                h * (kMax + 2 * epsBar * c) * blockLInfNorm n r hr a.val b := by
            intro j hjb
            have hne : i ≠ j := fun h ↦ by
              subst h
              simp only [blockIndices_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi hjb
              have hp_eq : p = b := Fin.ext (hi.symm.trans hjb)
              subst hp_eq
              simp at *
            have hab := Finset.le_sup' (fun k ↦ |a.val k|) hjb
            have hJ := hJ_off_block hne
            have h0 : 0 ≤ h * (kMax + 2 * epsBar * c) := by have := hd.c_pos; positivity
            calc h * |Jbar i j| * |a.val j|
                ≤ h * (kMax + 2 * epsBar * c) * |a.val j| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hJ hh_pos.le) (abs_nonneg _)
              _ ≤ h * (kMax + 2 * epsBar * c) * blockLInfNorm n r hr a.val b :=
                  mul_le_mul_of_nonneg_left hab h0
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((blockIndices n r b).card : ℝ) ≤ (r : ℝ) :=
            Nat.cast_le.mpr (blockIndices_card_le hr b)
          have h0 : 0 ≤ h * (kMax + 2 * epsBar * c) * blockLInfNorm n r hr a.val b := by
            have := hd.c_pos; have := blockLInfNorm_nonneg hr a.val b; positivity
          calc ((blockIndices n r b).card : ℝ) *
                (h * (kMax + 2 * epsBar * c) * blockLInfNorm n r hr a.val b)
              ≤ (r : ℝ) * (h * (kMax + 2 * epsBar * c) * blockLInfNorm n r hr a.val b) :=
                mul_le_mul_of_nonneg_right hcard h0
            _ = h * M₀ * blockLInfNorm n r hr a.val b := by dsimp [M₀]; ring
        have hsplit_gt := Finset.sum_filter_add_sum_filter_not
          ((Finset.univ.erase i).filter (fun j ↦ j ∉ blockIndices n r p))
          (fun j : Fin n ↦ j.1 / r < p.1) (fun j ↦ h * |Jbar i j| * |a.val j|)
        have hgt_zero : ∑ j ∈ ((Finset.univ.erase i).filter (fun j ↦ j ∉ blockIndices n r p)).filter
            (fun j : Fin n ↦ ¬j.1 / r < p.1), h * |Jbar i j| * |a.val j| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          obtain ⟨hj1, hge⟩ := Finset.mem_filter.mp hj
          obtain ⟨_, hjnp⟩ := Finset.mem_filter.mp hj1
          simp only [blockIndices_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi hjnp
          have hgt : p.1 < j.1 / r := by omega
          have hij : i.1 < j.1 := by
            have h1 := Nat.lt_mul_div_succ i.1 (by omega : 0 < r)
            have h2 := Nat.div_mul_le_self j.1 r
            rw [hi] at h1
            have hp1 : (p.1 + 1) * r ≤ (j.1 / r) * r := Nat.mul_le_mul_right r (by omega)
            have hcomm : r * (p.1 + 1) = (p.1 + 1) * r := mul_comm _ _
            omega
          simp [hJ_upper hij]
        have hlt_sub : ((Finset.univ.erase i).filter (fun j ↦ j ∉ blockIndices n r p)).filter
            (fun j : Fin n ↦ j.1 / r < p.1) ⊆
            (Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1)).biUnion (blockIndices n r) := by
          intro j hj
          obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_biUnion.mpr ⟨blockOf hr j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        have hdisj :
            ((Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1)) : Set (Fin m)).PairwiseDisjoint
              (blockIndices n r) := by
          intro b₁ _ b₂ _ hne
          refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
          simp only [blockIndices_def, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact Fin.ext (hj₁.symm.trans hj₂)
        rw [← hsplit_gt, hgt_zero, add_zero]
        calc ∑ j ∈ ((Finset.univ.erase i).filter (fun j ↦ j ∉ blockIndices n r p)).filter
                (fun j : Fin n ↦ j.1 / r < p.1), h * |Jbar i j| * |a.val j|
            ≤ ∑ j ∈ (Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1)).biUnion (blockIndices n r),
                h * |Jbar i j| * |a.val j| :=
              Finset.sum_le_sum_of_subset_of_nonneg hlt_sub fun j _ _ ↦ by positivity
          _ = ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
                ∑ j ∈ blockIndices n r b, h * |Jbar i j| * |a.val j| :=
              Finset.sum_biUnion hdisj
          _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
                h * M₀ * blockLInfNorm n r hr a.val b :=
              Finset.sum_le_sum hbi
          _ = h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
                blockLInfNorm n r hr a.val b := by rw [Finset.mul_sum]
      linarith
    calc q p * blockLInfNorm n r hr
            (((1 : StarNormSpace n r q →L[ℝ] StarNormSpace n r q) + h • T) a).val p
        ≤ q p * ((1 - h * c₁) * blockLInfNorm n r hr a.val p +
            h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
              blockLInfNorm n r hr a.val b) :=
          mul_le_mul_of_nonneg_left hb_le (hvalid.2 p).le
      _ = (1 - h * c₁) * u.ofLp p +
            h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
              α ^ (p.1 - b.1) * u.ofLp b := by
          dsimp [u, q]
          rw [mul_add, ← mul_assoc, mul_comm (α ^ p.1) (1 - h * c₁), mul_assoc,
            ← mul_assoc (α ^ p.1), mul_comm (α ^ p.1) (h * M₀), mul_assoc (h * M₀),
            Finset.mul_sum, Finset.mul_sum]
          have hsum_eq : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
              h * M₀ * (α ^ p.1 * blockLInfNorm n r hr a.val b) =
              h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1),
                α ^ (p.1 - b.1) * (α ^ b.1 * blockLInfNorm n r hr a.val b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hpow : α ^ p.1 = α ^ (p.1 - b.1) * α ^ b.1 := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]; ring
          rw [hsum_eq]
      _ ≤ (1 - h * c₁) * u.ofLp p +
            h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1), α * u.ofLp b := by
          have hsum_le :
              ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1), α ^ (p.1 - b.1) * u.ofLp b ≤
              ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1), α * u.ofLp b := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hpow_le : α ^ (p.1 - b.1) ≤ α :=
              pow_le_of_le_one hα_pos.le hα_le_one (by omega : p.1 - b.1 ≠ 0)
            exact mul_le_mul_of_nonneg_right hpow_le
              (mul_nonneg (hvalid.2 b).le (blockLInfNorm_nonneg _ _ _))
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hh_pos.le hM₀_pos.le))
            ((1 - h * c₁) * u.ofLp p)
      _ ≤ (1 - h * c₁) * u.ofLp p + h * M₀ * α * ∑ b : Fin m, u.ofLp b := by
          have hsub_le : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1), u.ofLp b ≤
              ∑ b : Fin m, u.ofLp b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun b _ _ ↦ mul_nonneg (hvalid.2 b).le (blockLInfNorm_nonneg _ _ _)
          have hpos_coeff : 0 ≤ h * M₀ * α := by positivity
          calc (1 - h * c₁) * u.ofLp p +
                h * M₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1), α * u.ofLp b
              = (1 - h * c₁) * u.ofLp p + (h * M₀ * α) *
                  ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.1 < p.1), u.ofLp b := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (1 - h * c₁) * u.ofLp p + (h * M₀ * α) * ∑ b : Fin m, u.ofLp b := by
                gcongr
            _ = (1 - h * c₁) * u.ofLp p + h * M₀ * α * ∑ b : Fin m, u.ofLp b := by ring
  have hcs : ∑ b : Fin m, u.ofLp b ≤ Real.sqrt m * ‖u‖ := by
    have hinner := real_inner_le_norm ones u
    have hdot : ⟪ones, u⟫_ℝ = ∑ b : Fin m, u.ofLp b := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ones]
    rw [hdot, hones_norm] at hinner
    exact hinner
  let S : ℝ := h * M₀ * α * (∑ b : Fin m, u.ofLp b)
  have hS_nonneg : 0 ≤ S := by
    have : 0 ≤ ∑ b : Fin m, u.ofLp b :=
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (hvalid.2 b).le (blockLInfNorm_nonneg _ _ _)
    dsimp [S]; positivity
  let wVec : EuclideanSpace ℝ (Fin m) := (1 - h * c₁) • u + S • ones
  have h1mc₁ : 0 ≤ 1 - h * c₁ := by
    have hprod : h * (kMax + 2 * epsBar * c) < 1 :=
      (lt_div_iff₀ (by have := hd.c_pos; positivity)).mp hh_lt
    have hc_pos := hd.c_pos
    have heps_c_nn : 0 ≤ 2 * epsBar * c := by positivity
    nlinarith
  have hw_norm : ‖wVec‖ = Real.sqrt (∑ p : Fin m, ((1 - h * c₁) * u.ofLp p + S) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [wVec, ones, Real.norm_eq_abs, sq_abs]
  have hnorm_le_w : ‖((1 : StarNormSpace n r q →L[ℝ] StarNormSpace n r q) + h • T) a‖ ≤ ‖wVec‖ := by
    rw [norm_starNormSpace_def, hw_norm]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ ↦ ?_)
    have h0 : 0 ≤ q p * blockLInfNorm n r hr
        (((1 : StarNormSpace n r q →L[ℝ] StarNormSpace n r q) + h • T) a).val p :=
      mul_nonneg (hvalid.2 p).le (blockLInfNorm_nonneg _ _ _)
    have hb := hblock_bound p
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans hb)])
  have hw_bound : ‖wVec‖ ≤ (1 - h * (c₁ / 2)) * ‖a‖ := by
    have htri : ‖wVec‖ ≤ (1 - h * c₁) * ‖u‖ + S * ‖ones‖ := by
      calc ‖(1 - h * c₁) • u + S • ones‖ ≤ ‖(1 - h * c₁) • u‖ + ‖S • ones‖ := norm_add_le _ _
        _ = (1 - h * c₁) * ‖u‖ + S * ‖ones‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mc₁, Real.norm_of_nonneg hS_nonneg]
    have hS_le : S * ‖ones‖ ≤ h * (c₁ / 2) * ‖u‖ := by
      have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hα_bound : α * (m : ℝ) * M₀ ≤ c₁ / 2 := by
        have h1 : α ≤ c₁ / (2 * ((m : ℝ) * M₀)) := min_le_right _ _
        have hden : 0 < 2 * ((m : ℝ) * M₀) := by positivity
        have h2 := (le_div_iff₀ hden).mp h1
        linarith
      calc S * ‖ones‖ = h * M₀ * α * (∑ b : Fin m, u.ofLp b) * Real.sqrt m := by rw [hones_norm]
        _ ≤ h * M₀ * α * (Real.sqrt m * ‖u‖) * Real.sqrt m := by gcongr
        _ = h * (α * (m : ℝ) * M₀) * ‖u‖ := by
          have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc h * M₀ * α * (Real.sqrt m * ‖u‖) * Real.sqrt m
              = h * (α * (Real.sqrt m * Real.sqrt m) * M₀) * ‖u‖ := by ring
            _ = h * (α * (m : ℝ) * M₀) * ‖u‖ := by rw [hsq]
        _ ≤ h * (c₁ / 2) * ‖u‖ := by gcongr
    rw [← hu_norm]
    linarith
  exact hnorm_le_w.trans hw_bound

end FastLayerProposition2

section Example1Tridiagonal

/-- Unit-shift lower bidiagonal matrix `B` in Example 1: `B_{ii} = -1`,
`B_{i+1, i} = 1`, `0` otherwise. -/
@[expose] def unitShiftB (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else if i.1 = j.1 + 1 then 1 else 0

/-- Symmetric part `B_sym = (1/2) • (B + Bᵀ)` equals `Matrix.symTridiag m (-1) (1/2)`. -/
theorem half_unitShiftB_add_transpose_eq_symTridiag (m : ℕ) :
    ((1 / 2 : ℝ) • (unitShiftB m + (unitShiftB m)ᵀ)) =
      Matrix.symTridiag m (fun _ ↦ -1) (fun _ ↦ (1 / 2 : ℝ)) := by
  ext ⟨iv, hi⟩ ⟨jv, hj⟩
  rw [Matrix.symTridiag_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, unitShiftB,
    Matrix.of_apply, smul_eq_mul, Fin.mk.injEq]
  by_cases hij : iv = jv
  · subst hij; simp; ring
  · have hji : jv ≠ iv := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    split_ifs <;> first | (ring; done) | (exfalso; omega)

private noncomputable def dirichletSineMode (m : ℕ) (k : ℕ) (j : Fin m) : ℝ :=
  Real.sin (((j.1 + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)))

private lemma symTridiag_unitShiftB_mulVec_mode {m : ℕ} (k : ℕ) :
    Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) *ᵥ dirichletSineMode m k =
      (-1 + Real.cos ((k : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) • dirichletSineMode m k := by
  ext j
  set θ : ℝ := (k : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)
  have htrig : ∀ s : ℝ,
      -Real.sin (s * θ) + (1 / 2 : ℝ) * (Real.sin ((s - 1) * θ) + Real.sin ((s + 1) * θ)) =
        (-1 + Real.cos θ) * Real.sin (s * θ) := by
    intro s
    have h1 : (s - 1) * θ = s * θ - θ := by ring
    have h2 : (s + 1) * θ = s * θ + θ := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dirichletSineMode]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Matrix.symTridiag_apply_self]
  by_cases hj0 : j.1 = 0
  · by_cases hjm : j.1 + 1 < m
    · let jnext : Fin m := ⟨j.1 + 1, hjm⟩
      have hne : jnext ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [jnext] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ jnext⟩)]
      have hent : Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) j jnext = 1 / 2 :=
        Matrix.symTridiag_succ _ _ ⟨j.1, by omega⟩
      have hrest : ∑ l ∈ (Finset.univ.erase j).erase jnext,
          Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) j l *
            Real.sin (((l.1 + 1 : ℕ) : ℝ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl1 : l ≠ jnext := (Finset.mem_erase.mp hl).1
        have hl2 : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hv1 : j.1 + 1 ≠ l.1 := fun h ↦ hl1 (Fin.ext h.symm)
        have hv2 : l.1 + 1 ≠ j.1 := by omega
        rw [Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hl2.symm hv1 hv2, zero_mul]
      rw [hent, hrest, add_zero]
      have h0 : Real.sin (((((j.1 + 1 : ℕ) : ℝ) - 1) * θ)) = 0 := by simp [hj0]
      have hnext : (((jnext.1 + 1 : ℕ) : ℝ)) = ((j.1 + 1 : ℕ) : ℝ) + 1 := by
        dsimp [jnext]; push_cast; ring
      rw [hnext]
      linarith [htrig ((j.1 + 1 : ℕ) : ℝ)]
    · have hm1 : m = 1 := by have := j.isLt; omega
      have herase : Finset.univ.erase j = ∅ := by
        ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
          iff_false, not_not]; ext; omega
      rw [herase, Finset.sum_empty, add_zero]
      have h0 : Real.sin (((((j.1 + 1 : ℕ) : ℝ) - 1) * θ)) = 0 := by simp [hj0]
      have htop : Real.sin (((((j.1 + 1 : ℕ) : ℝ) + 1) * θ)) = 0 := by
        have harg : (((j.1 + 1 : ℕ) : ℝ) + 1) * θ = (k : ℝ) * Real.pi := by
          dsimp [θ]; have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hj_eq : (((j.1 + 1 : ℕ) : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by
            norm_cast; omega
          rw [hj_eq]; field_simp
        rw [harg, Real.sin_nat_mul_pi]
      linarith [htrig ((j.1 + 1 : ℕ) : ℝ)]
  · let jprev : Fin m := ⟨j.1 - 1, by omega⟩
    have hne_prev : jprev ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp [jprev] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ jprev⟩)]
    have hent_prev :
        Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) j jprev = 1 / 2 := by
      have hp := Matrix.symTridiag_pred (N := m) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
        ⟨j.1 - 1, by omega⟩
      have heq : (⟨j.1 - 1 + 1, by omega⟩ : Fin m) = j := by ext; dsimp; omega
      rwa [heq] at hp
    rw [hent_prev]
    by_cases hjm : j.1 + 1 < m
    · let jnext : Fin m := ⟨j.1 + 1, hjm⟩
      have hne1 : jnext ≠ jprev := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jnext, jprev] at this; omega
      have hne2 : jnext ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jnext] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne1,
        Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ jnext⟩⟩)]
      have hent_next :
          Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) j jnext = 1 / 2 :=
        Matrix.symTridiag_succ _ _ ⟨j.1, by omega⟩
      have hrest : ∑ l ∈ ((Finset.univ.erase j).erase jprev).erase jnext,
          Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) j l *
            Real.sin (((l.1 + 1 : ℕ) : ℝ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl1 : l ≠ jnext := (Finset.mem_erase.mp hl).1
        have hl2 : l ≠ jprev := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hl3 : l ≠ j :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
        have hv1 : j.1 + 1 ≠ l.1 := fun h ↦ hl1 (Fin.ext h.symm)
        have hv2 : l.1 + 1 ≠ j.1 := fun h ↦ hl2 (Fin.ext (by dsimp [jprev]; omega))
        rw [Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hl3.symm hv1 hv2, zero_mul]
      rw [hent_next, hrest, add_zero]
      have hprev_eq : (((jprev.1 + 1 : ℕ) : ℝ)) = ((j.1 + 1 : ℕ) : ℝ) - 1 := by
        dsimp [jprev]; have : 1 ≤ j.1 := by omega
        rw [Nat.sub_add_cancel this]; push_cast; ring
      have hnext_eq : (((jnext.1 + 1 : ℕ) : ℝ)) = ((j.1 + 1 : ℕ) : ℝ) + 1 := by
        dsimp [jnext]; push_cast; ring
      rw [hprev_eq, hnext_eq]
      linarith [htrig ((j.1 + 1 : ℕ) : ℝ)]
    · have hrest : ∑ l ∈ (Finset.univ.erase j).erase jprev,
          Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) j l *
            Real.sin (((l.1 + 1 : ℕ) : ℝ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl1 : l ≠ jprev := (Finset.mem_erase.mp hl).1
        have hl2 : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hv1 : j.1 + 1 ≠ l.1 := by omega
        have hv2 : l.1 + 1 ≠ j.1 := fun h ↦ hl1 (Fin.ext (by dsimp [jprev]; omega))
        rw [Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hl2.symm hv1 hv2, zero_mul]
      rw [hrest, add_zero]
      have hprev_eq : (((jprev.1 + 1 : ℕ) : ℝ)) = ((j.1 + 1 : ℕ) : ℝ) - 1 := by
        dsimp [jprev]; have : 1 ≤ j.1 := by omega
        rw [Nat.sub_add_cancel this]; push_cast; ring
      have htop : Real.sin (((((j.1 + 1 : ℕ) : ℝ) + 1) * θ)) = 0 := by
        have harg : (((j.1 + 1 : ℕ) : ℝ) + 1) * θ = (k : ℝ) * Real.pi := by
          dsimp [θ]; have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hj_eq : (((j.1 + 1 : ℕ) : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by
            have := j.isLt; norm_cast; omega
          rw [hj_eq]; field_simp
        rw [harg, Real.sin_nat_mul_pi]
      rw [hprev_eq]
      linarith [htrig ((j.1 + 1 : ℕ) : ℝ)]

/-- **Example 1 — Tridiagonal eigenvalue-eigenvector relation**:
for every `k ∈ {1, ..., m}`, `λ_k = -1 + cos(k π / (m + 1))` is an eigenvalue of the symmetric
part `B_sym = (B + Bᵀ)/2` with nonzero eigenvector `v_j = sin((j + 1) k π / (m + 1))`. -/
theorem unitShiftB_sym_eigenvalue {m : ℕ} [NeZero m] {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    let Bsym := (1 / 2 : ℝ) • (unitShiftB m + (unitShiftB m)ᵀ)
    let v : Fin m → ℝ := fun j ↦
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)))
    v ≠ 0 ∧ Bsym *ᵥ v = (-1 + Real.cos ((k : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) • v := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hv0
    have h0 := congrFun hv0 ⟨0, NeZero.pos m⟩
    dsimp at h0
    simp only [Nat.cast_one, one_mul] at h0
    have hpos : 0 < (k : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by positivity
    have hlt : (k : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hkm' : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' h0
  · rw [half_unitShiftB_add_transpose_eq_symTridiag]
    exact symTridiag_unitShiftB_mulVec_mode k

/-- **Example 1 (, `\eqref{eq:mu2b}`)**: the `ℓ^2` matrix logarithmic norm of the
unit-shift lower bidiagonal matrix `B ∈ ℝ^{m × m}` satisfies
`μ_2(B) = λ_max((B + Bᵀ)/2) = -1 + cos(π / (m + 1)) < 0`. -/
theorem lpLogNorm_two_unitShiftB_eq (m : ℕ) [NeZero m] :
    Matrix.lpLogNorm 2 (unitShiftB m) = -1 + Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) ∧
      Matrix.lpLogNorm 2 (unitShiftB m) < 0 := by
  have hm_pos : 1 ≤ m := NeZero.pos m
  let Bsym := Matrix.symTridiag m (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
  have hBsym : Bsym.IsHermitian := Matrix.isHermitian_symTridiag m _ _
  let θ₁ : ℝ := Real.pi / ((m + 1 : ℕ) : ℝ)
  let lam₁ : ℝ := -1 + Real.cos θ₁
  let v₁ : Fin m → ℝ := dirichletSineMode m 1
  have hv₁_pos : ∀ j : Fin m, 0 < v₁ j := by
    intro j
    dsimp [v₁, dirichletSineMode]
    have hpos : 0 < (((j.1 + 1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) := by
      positivity
    have hlt : (((j.1 + 1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) < Real.pi := by
      have hj_lt : (((j.1 + 1 : ℕ) : ℝ)) < ((m + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc (((j.1 + 1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)))
          = (((j.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.pi := by ring
        _ < 1 * Real.pi := mul_lt_mul_of_pos_right ((div_lt_one hden).mpr hj_lt) Real.pi_pos
        _ = Real.pi := one_mul _
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have heig₁ : Bsym *ᵥ v₁ = lam₁ • v₁ := by
    simpa [Bsym, lam₁, θ₁, v₁] using symTridiag_unitShiftB_mulVec_mode (m := m) 1
  have hquad_sym : ∀ w : Fin m → ℝ, w ⬝ᵥ (unitShiftB m *ᵥ w) = w ⬝ᵥ (Bsym *ᵥ w) := by
    intro w
    have hhalf := half_unitShiftB_add_transpose_eq_symTridiag m
    have h1 : w ⬝ᵥ (Bsym *ᵥ w) = (1 / 2 : ℝ) * (w ⬝ᵥ (unitShiftB m *ᵥ w) +
        w ⬝ᵥ ((unitShiftB m)ᵀ *ᵥ w)) := by
      dsimp [Bsym]
      rw [← hhalf, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul]
    have h2 : w ⬝ᵥ ((unitShiftB m)ᵀ *ᵥ w) = w ⬝ᵥ (unitShiftB m *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    linarith
  have hquad_le : ∀ w : Fin m → ℝ, w ⬝ᵥ (unitShiftB m *ᵥ w) ≤ lam₁ * (w ⬝ᵥ w) := by
    intro w
    rw [hquad_sym]
    let y : Fin m → ℝ := fun j ↦ w j / v₁ j
    have hyw : ∀ j : Fin m, w j = v₁ j * y j := fun j ↦ by
      dsimp [y]; field_simp [(hv₁_pos j).ne']
    have hdirichlet :
        2 * (w ⬝ᵥ (Bsym *ᵥ w) - lam₁ * (w ⬝ᵥ w)) =
          -∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i - y j) ^ 2 := by
      have h1 : w ⬝ᵥ (Bsym *ᵥ w) =
          ∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i * y j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hyw i, hyw j]; ring
      have h2 : lam₁ * (w ⬝ᵥ w) =
          ∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i) ^ 2 := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heig_i : (Bsym *ᵥ v₁) i = lam₁ * v₁ i := congrFun heig₁ i
        simp only [Matrix.mulVec, dotProduct] at heig_i
        calc lam₁ * (w i * w i) = (lam₁ * v₁ i) * v₁ i * (y i) ^ 2 := by rw [hyw i]; ring
          _ = (∑ j : Fin m, Bsym i j * v₁ j) * v₁ i * (y i) ^ 2 := by rw [← heig_i]
          _ = ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i) ^ 2 := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h3 : (∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y j) ^ 2) =
          ∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym_ij : Bsym j i = Bsym i j := congrFun (congrFun hBsym.eq i) j
        rw [hsym_ij]; ring
      rw [h1, h2]
      calc 2 * ((∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i * y j)) -
              ∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i) ^ 2)
          = 2 * (∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i * y j)) -
              (∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i) ^ 2) -
              (∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y j) ^ 2) := by
            rw [h3]; ring
        _ = -∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i - y j) ^ 2 := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_nonneg :
        0 ≤ ∑ i : Fin m, ∑ j : Fin m, Bsym i j * v₁ i * v₁ j * (y i - y j) ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hBij : 0 ≤ Bsym i j := by
          dsimp [Bsym]
          rw [Matrix.symTridiag_def]
          simp only [Matrix.of_apply]
          split_ifs <;> norm_num
        have hv_i := (hv₁_pos i).le
        have hv_j := (hv₁_pos j).le
        have hsq : 0 ≤ (y i - y j) ^ 2 := sq_nonneg _
        positivity
    linarith
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toLpCLM 2 (unitShiftB m)
  have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin m),
      ⟪z, T z⟫_ℝ = z.ofLp ⬝ᵥ (unitShiftB m *ᵥ z.ofLp) := by
    intro z
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpCLM_apply, dotProduct_comm]
  have hdot_norm : ∀ z : EuclideanSpace ℝ (Fin m), z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [dotProduct, sq]
  let z₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v₁
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, NeZero.pos m⟩
    exact (hv₁_pos ⟨0, NeZero.pos m⟩).ne' h0
  let u₁ : EuclideanSpace ℝ (Fin m) := ‖z₁‖⁻¹ • z₁
  have hu₁_mem : u₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    simp [u₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₁_ne)]
  have hlog : Matrix.lpLogNorm 2 (unitShiftB m) = lam₁ := by
    rw [Matrix.lpLogNorm_def]
    change T.logNorm = lam₁
    rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    apply le_antisymm
    · refine csSup_le ⟨⟪u₁, T u₁⟫_ℝ, u₁, hu₁_mem, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      have hz1 : ‖z‖ = 1 := by simpa using hz
      rw [hinner_eq]
      calc z.ofLp ⬝ᵥ (unitShiftB m *ᵥ z.ofLp)
          ≤ lam₁ * (z.ofLp ⬝ᵥ z.ofLp) := hquad_le z.ofLp
        _ = lam₁ * ‖z‖ ^ 2 := by rw [hdot_norm]
        _ = lam₁ := by rw [hz1]; ring
    · have hu₁_inner : ⟪u₁, T u₁⟫_ℝ = lam₁ := by
        rw [hinner_eq]
        have hu₁_ofLp : u₁.ofLp = ‖z₁‖⁻¹ • v₁ := rfl
        rw [hu₁_ofLp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hquad_sym, heig₁,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hnz : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.mpr hz₁_ne
        have hdot1 : v₁ ⬝ᵥ v₁ = ‖z₁‖ ^ 2 := hdot_norm z₁
        rw [hdot1]
        field_simp [hnz]
      rw [← hu₁_inner]
      exact le_csSup ⟨‖T‖, by
        rintro _ ⟨z, hz, rfl⟩
        have hz1 : ‖z‖ = 1 := by simpa using hz
        exact (real_inner_le_norm z (T z)).trans (by simpa [hz1] using T.le_opNorm z)⟩
        ⟨u₁, hu₁_mem, rfl⟩
  refine ⟨hlog, ?_⟩
  rw [hlog]
  dsimp [lam₁]
  have hθ_pos : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ_lt : θ₁ < Real.pi := by
    dsimp [θ₁]
    rw [div_lt_iff₀ (by positivity)]
    have hm1' : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.one_lt_cast.mpr (by omega)
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ₁ < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt.le hθ_pos
  linarith

end Example1Tridiagonal

end Papers.arxiv_2212_07927
