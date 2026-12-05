module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller, "Broadcasting solutions on
   networked systems of phase oscillators", arXiv:2209.05970 (v2),
   https://arxiv.org/abs/2209.05970, DOI: https://doi.org/10.1016/j.chaos.2023.113166. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2209_05970.Broadcast
public import Papers.arxiv_2209_05970.Laplacian

/-!
# Network Topologies, Ring Twisted States, Quartic Routh–Hurwitz, and Directed Witness

Graph topologies, nearest-neighbor ring twisted-state equilibria and Jacobian Laplacians, the
quartic Routh–Hurwitz criterion for transverse linear stability, and an exact rational-trigonometric
`Fin 5` positive-weight directed Kuramoto witness for `arXiv:2209.05970v2`. All declarations
reside in `namespace Papers.«arxiv-2209.05970»`.

## Main declarations (`Papers.«arxiv-2209.05970»`)

- **Cyclic distance and neighbors on `Fin`**:
  - `cycleDist`, `cycleDist_def`, `cycleDist_comm`, `cycleDist_self`, `cycleDist_eq_zero_iff`.
  - `cycleNext`, `cycleNext_def`, `val_cycleNext`, `cyclePrev`, `cyclePrev_def`, `val_cyclePrev`,
    `cycleNext_cyclePrev`, `cyclePrev_cycleNext`, `cycleNext_ne_self`, `cyclePrev_ne_self`,
    `cycleNext_ne_cyclePrev`.
- **All-to-all, circulant ring, and cycle adjacency matrices**:
  - `IsUndirectedConnectedWeighted.smul`, `outLaplacian_smul`.
  - `allToAllAdj`, `allToAllAdj_def`, `allToAllAdj_apply`, `isSymm_allToAllAdj`,
    `isRowRegularWith_allToAllAdj`, `isUndirectedConnectedWeighted_allToAllAdj`,
    `three_mul_mem_complexSpectrum_smul_outLaplacian_allToAllAdj`,
    `three_mul_mem_complexSpectrum_outLaplacian_smul_allToAllAdj`,
    `three_mul_div_two_mem_complexSpectrum_allToAllAdj_three`.
  - `circulantRingAdj`, `circulantRingAdj_def`, `circulantRingAdj_apply`,
    `isSymm_circulantRingAdj`, `isUndirectedConnectedWeighted_circulantRingAdj`,
    `isRowRegularWith_circulantRingAdj`.
  - `cycleGraphAdj`, `cycleGraphAdj_def`, `cycleGraphAdj_apply`,
    `cycleGraphAdj_eq_circulantRingAdj_one`, `cycleGraphAdj_three_eq_allToAllAdj`,
    `isSymm_cycleGraphAdj`, `isUndirectedConnectedWeighted_cycleGraphAdj`,
    `isRowRegularWith_cycleGraphAdj`, `cycleGraphAdj_apply_eq_ite_cycleNext_cyclePrev`,
    `cycleGraphAdj_ne_zero_iff`, `sum_cycleGraphAdj_mul`.
- **Twisted states on nearest-neighbor rings**:
  - `sin_twistedState_cycleNext_sub`, `sin_twistedState_cyclePrev_sub`,
    `cos_twistedState_cycleNext_sub`, `cos_twistedState_cyclePrev_sub`,
    `cos_twistedState_sub_of_cycleGraphAdj_ne_zero`,
    `isKuramotoEquilibrium_twistedState_smul_cycleGraphAdj`,
    `jacobian_twistedState_smul_cycleGraphAdj`.
  - `cos_two_pi_mul_one_div_three`, `cos_two_pi_mul_one_div_pos`,
    `not_isTransverselyStable_twistedState_cycleGraphAdj_three`,
    `isTransverselyStable_neg_mul_cos_smul_outLaplacian_cycleGraphAdj`.
- **Quartic Routh–Hurwitz criterion**:
  - `re_neg_of_aeval_quartic_eq_zero`, `isTransverselyStable_of_charpoly_eq_X_mul_quartic`.
- **All-positive directed `Fin 5` Kuramoto equilibrium and Jacobian witness**:
  - `directedWitnessPhase`, `directedWitnessPhase_def`, `directedWitnessPhase_mem_Icc`,
    `cos_directedWitnessPhase`, `sin_directedWitnessPhase`.
  - `directedWitnessReducedAdj`, `directedWitnessReducedAdj_def`,
    `directedWitnessReducedAdj_apply`, `directedWitnessInterCoupling`,
    `directedWitnessInterCoupling_def`, `directedWitnessInterCoupling_apply`,
    `directedWitnessInterCoupling_diag`, `directedWitnessInterCoupling_pos_of_ne`,
    `isKuramotoEquilibrium_directedWitnessPhase`.
  - `directedWitnessJacobian`, `directedWitnessJacobian_def`, `directedWitnessJacobian_apply`,
    `directedWitnessJacobian_eq_kuramoto_formula`,
    `sum_erase_zero_directedWitnessReducedAdj_mul_cos`, `directedWitnessJacobian_mulVec_one`,
    `charpoly_directedWitnessJacobian`, `isTransverselyStable_directedWitnessJacobian`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2209.05970v2`):
- Section `\label{sec:stability_analysis}` (unlabelled linear-stability proposition on lines
  510–523, directed inter-area Jacobian witness and quartic Routh–Hurwitz certificate):
  `IsUndirectedConnectedWeighted.smul`, `re_neg_of_aeval_quartic_eq_zero`,
  `isTransverselyStable_of_charpoly_eq_X_mul_quartic`, `directedWitnessPhase`,
  `directedWitnessReducedAdj`, `directedWitnessInterCoupling`,
  `isKuramotoEquilibrium_directedWitnessPhase`, `directedWitnessJacobian`,
  `directedWitnessJacobian_eq_kuramoto_formula`,
  `sum_erase_zero_directedWitnessReducedAdj_mul_cos`, `charpoly_directedWitnessJacobian`,
  `isTransverselyStable_directedWitnessJacobian`.
- Section `\label{sec:simulations}` (all-to-all inter-area coupling, stable $M \ge 5$
  nearest-neighbor ring twisted states around `\label{eq:twisted_states}`, and connected
  circulant-ring intra-area witness topologies):
  `cycleDist`, `allToAllAdj`, `circulantRingAdj`, `cycleGraphAdj`,
  `cos_twistedState_sub_of_cycleGraphAdj_ne_zero`,
  `isKuramotoEquilibrium_twistedState_smul_cycleGraphAdj`,
  `jacobian_twistedState_smul_cycleGraphAdj`, `cos_two_pi_mul_one_div_three`,
  `cos_two_pi_mul_one_div_pos`, `not_isTransverselyStable_twistedState_cycleGraphAdj_three`,
  `isTransverselyStable_neg_mul_cos_smul_outLaplacian_cycleGraphAdj`.

## Formalization notes

In Section `\label{sec:stability_analysis}` of `arXiv:2209.05970v2` (lines 510–523), the
unlabelled linear-stability equivalence proposition omits symmetry of the reduced Jacobian when
inter-area couplings are asymmetric; `directedWitnessJacobian` provides the transversely stable
5-layer positive-weight directed reduced Jacobian with positive diagonal entry `5029`
(`\lambda_1 = -5029 < 0`) used to witness this discrepancy.
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Polynomial Matrix
open Matrix

/-! ### 1. Cyclic Distance and Cyclic Neighbors on `Fin` -/

/-- Cyclic distance $\min(|i - j|, N - |i - j|)$ between two vertices $i, j \in \mathrm{Fin}\,N$
along an $N$-cycle with periodic boundary conditions. -/
def cycleDist {N : ℕ} (i j : Fin N) : ℕ :=
  min (Nat.dist i.1 j.1) (N - Nat.dist i.1 j.1)

theorem cycleDist_def {N : ℕ} (i j : Fin N) :
    cycleDist i j = min (Nat.dist i.1 j.1) (N - Nat.dist i.1 j.1) := by
  rw [cycleDist]

/-- `cycleDist` is symmetric. -/
theorem cycleDist_comm {N : ℕ} (i j : Fin N) : cycleDist i j = cycleDist j i := by
  simp [cycleDist_def, Nat.dist_comm]

@[simp, grind =]
theorem cycleDist_self {N : ℕ} (i : Fin N) : cycleDist i i = 0 := by
  simp [cycleDist_def]

@[simp]
theorem cycleDist_eq_zero_iff {N : ℕ} {i j : Fin N} : cycleDist i j = 0 ↔ i = j := by
  rw [cycleDist_def, Nat.min_eq_zero_iff, Fin.ext_iff, Nat.dist]
  have hi := i.2
  have hj := j.2
  omega

/-- Forward cyclic neighbor $(i + 1) \bmod M$ on $\mathrm{Fin}\,M$. -/
def cycleNext {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.1 + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

theorem cycleNext_def {M : ℕ} (i : Fin M) :
    cycleNext i = ⟨(i.1 + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ := by
  rw [cycleNext]

@[simp, grind =]
theorem val_cycleNext {M : ℕ} (i : Fin M) : (cycleNext i).1 = (i.1 + 1) % M := by
  rw [cycleNext]

/-- Backward cyclic neighbor $(i - 1) \bmod M$ on $\mathrm{Fin}\,M$. -/
def cyclePrev {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.1 + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

theorem cyclePrev_def {M : ℕ} (i : Fin M) :
    cyclePrev i = ⟨(i.1 + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ := by
  rw [cyclePrev]

@[simp, grind =]
theorem val_cyclePrev {M : ℕ} (i : Fin M) : (cyclePrev i).1 = (i.1 + M - 1) % M := by
  rw [cyclePrev]

@[simp]
theorem cycleNext_cyclePrev {M : ℕ} (i : Fin M) : cycleNext (cyclePrev i) = i := by
  ext
  simp only [val_cycleNext, val_cyclePrev]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hm1 : (M - 1) % M = M - 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
    rw [hi0, zero_add, hm1, Nat.sub_add_cancel (by have := i.2; omega), Nat.mod_self]
  · have h1 : (i.1 + M - 1) % M = i.1 - 1 := by
      calc
        (i.1 + M - 1) % M = ((i.1 - 1) + M) % M := by congr 1; omega
        _ = i.1 - 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.2; omega)]
    rw [h1, Nat.sub_add_cancel hipos, Nat.mod_eq_of_lt i.2]

@[simp]
theorem cyclePrev_cycleNext {M : ℕ} (i : Fin M) : cyclePrev (cycleNext i) = i := by
  ext
  simp only [val_cyclePrev, val_cycleNext]
  by_cases hlt : i.1 + 1 < M
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : i.1 + 1 + M - 1 = i.1 + M := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have htop : i.1 + 1 = M := by have := i.2; omega
    rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- For $2 \le M$, `cycleNext i` is distinct from `i`. -/
theorem cycleNext_ne_self {M : ℕ} (hM : 2 ≤ M) (i : Fin M) : cycleNext i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_cycleNext] at hval
  by_cases hlt : i.1 + 1 < M
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have htop : i.1 + 1 = M := by have := i.2; omega
    rw [htop, Nat.mod_self] at hval; omega

/-- For $2 \le M$, `cyclePrev i` is distinct from `i`. -/
theorem cyclePrev_ne_self {M : ℕ} (hM : 2 ≤ M) (i : Fin M) : cyclePrev i ≠ i := by
  intro h
  have h2 := congrArg cycleNext h
  rw [cycleNext_cyclePrev] at h2
  exact cycleNext_ne_self hM i h2.symm

/-- For $3 \le M$, the two cyclic neighbors `cycleNext i` and `cyclePrev i` are distinct. -/
theorem cycleNext_ne_cyclePrev {M : ℕ} (hM : 3 ≤ M) (i : Fin M) :
    cycleNext i ≠ cyclePrev i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_cycleNext, val_cyclePrev] at hval
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · have hprev : (i.1 + M - 1) % M = i.1 - 1 := by
      have heq : i.1 + M - 1 = (i.1 - 1) + M := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.2; omega)]
    rw [hprev] at hval
    by_cases hlt : i.1 + 1 < M
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have htop : i.1 + 1 = M := by have := i.2; omega
      rw [htop, Nat.mod_self] at hval; omega

private def cycleShiftEquiv {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : Fin N ≃ Fin N where
  toFun x := ⟨(i.1 + x.1) % N, Nat.mod_lt _ hN⟩
  invFun y := ⟨(y.1 + N - i.1) % N, Nat.mod_lt _ hN⟩
  left_inv x := by
    ext
    simp only
    by_cases hlt : i.1 + x.1 < N
    · rw [Nat.mod_eq_of_lt hlt]
      have heq : i.1 + x.1 + N - i.1 = x.1 + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    · have hge : N ≤ i.1 + x.1 := by omega
      have hsub_lt : i.1 + x.1 - N < N := by have := i.2; have := x.2; omega
      have hmod : (i.1 + x.1) % N = i.1 + x.1 - N := by
        calc
          (i.1 + x.1) % N = ((i.1 + x.1 - N) + N) % N := by congr 1; omega
          _ = i.1 + x.1 - N := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod]
      have heq2 : i.1 + x.1 - N + N - i.1 = x.1 := by omega
      rw [heq2, Nat.mod_eq_of_lt x.2]
  right_inv y := by
    ext
    simp only
    by_cases hlt : y.1 < i.1
    · have hsub_lt : y.1 + N - i.1 < N := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have heq : i.1 + (y.1 + N - i.1) = y.1 + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
    · have hmod : (y.1 + N - i.1) % N = y.1 - i.1 := by
        calc
          (y.1 + N - i.1) % N = ((y.1 - i.1) + N) % N := by congr 1; omega
          _ = y.1 - i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := y.2; omega)]
      rw [hmod]
      have heq2 : i.1 + (y.1 - i.1) = y.1 := by omega
      rw [heq2, Nat.mod_eq_of_lt y.2]

private lemma cycleDist_cycleShiftEquiv {N : ℕ} (hN : 1 ≤ N) (i x : Fin N) :
    cycleDist i (cycleShiftEquiv hN i x) = min x.1 (N - x.1) := by
  have hval : (cycleShiftEquiv hN i x).1 = (i.1 + x.1) % N := rfl
  rw [cycleDist_def, hval]
  by_cases hlt : i.1 + x.1 < N
  · rw [Nat.mod_eq_of_lt hlt, show Nat.dist i.1 (i.1 + x.1) = x.1 by rw [Nat.dist]; omega]
  · have hsub_lt : i.1 + x.1 - N < N := by have := i.2; have := x.2; omega
    have hmod : (i.1 + x.1) % N = i.1 + x.1 - N := by
      calc
        (i.1 + x.1) % N = ((i.1 + x.1 - N) + N) % N := by congr 1; omega
        _ = i.1 + x.1 - N := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod, show Nat.dist i.1 (i.1 + x.1 - N) = N - x.1 by
        have := i.2; have := x.2; rw [Nat.dist]; omega,
      show N - (N - x.1) = x.1 by have := x.2; omega, Nat.min_comm]

private lemma ne_cycleShiftEquiv_iff {N : ℕ} (hN : 1 ≤ N) (i x : Fin N) :
    i ≠ cycleShiftEquiv hN i x ↔ x.1 ≠ 0 := by
  refine ⟨fun h hx0 ↦ h ?_, fun hx0 h ↦ hx0 ?_⟩
  · ext; simp [cycleShiftEquiv, hx0, Nat.mod_eq_of_lt i.2]
  · have hx : cycleShiftEquiv hN i ⟨0, hN⟩ = i := by
      ext; simp [cycleShiftEquiv, Nat.mod_eq_of_lt i.2]
    have hinj := (cycleShiftEquiv hN i).injective (h.symm.trans hx.symm)
    exact congrArg Fin.val hinj

/-! ### 2. All-to-All, Circulant Ring, and Cycle Adjacency Matrices -/

/-- Positive scalar multiples preserve `IsUndirectedConnectedWeighted`. -/
theorem IsUndirectedConnectedWeighted.smul {V : Type*} {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) {r : ℝ} (hr : 0 < r) :
    IsUndirectedConnectedWeighted (r • B) := by
  rw [isUndirectedConnectedWeighted_iff]
  have hsupp : (r • B).supportDigraph = B.supportDigraph := by
    ext i j
    simp [mul_pos_iff_of_pos_left hr]
  exact ⟨hB.isSymm.smul r, fun i j hij ↦ mul_nonneg hr.le (hB.offDiag_nonneg hij),
    by rw [hsupp]; exact hB.connected⟩

theorem outLaplacian_smul {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℝ) (B : Matrix V V ℝ) :
    (r • B).outLaplacian = r • B.outLaplacian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [outWeight_def, Finset.mul_sum, mul_sub]
  · simp [hij]

/-- Loopless unit-weight complete graph adjacency matrix on $\mathrm{Fin}\,M$. -/
def allToAllAdj (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem allToAllAdj_def (M : ℕ) :
    allToAllAdj M = Matrix.of fun i j ↦ if i = j then 0 else 1 := by
  rw [allToAllAdj]

@[simp, grind =]
theorem allToAllAdj_apply (M : ℕ) (i j : Fin M) :
    allToAllAdj M i j = if i = j then 0 else 1 := by
  rw [allToAllAdj, Matrix.of_apply]

/-- `allToAllAdj M` is symmetric. -/
theorem isSymm_allToAllAdj (M : ℕ) : (allToAllAdj M).IsSymm := by
  ext i j
  simp [transpose_apply, eq_comm]

/-- For $1 \le M$, `allToAllAdj M` is row-regular with row sum $M - 1$. -/
theorem isRowRegularWith_allToAllAdj {M : ℕ} (hM : 1 ≤ M) :
    IsRowRegularWith (allToAllAdj M) (M - 1 : ℝ) := by
  rw [isRowRegularWith_iff]
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have herase : ∑ j ∈ Finset.univ.erase i, allToAllAdj M i j = ((M - 1 : ℕ) : ℝ) := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, allToAllAdj M i j =
        ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdiag : allToAllAdj M i i = 0 := by simp
  rw [hdiag, zero_add, herase, Nat.cast_sub hM, Nat.cast_one]

/-- For $1 \le M$, `allToAllAdj M` represents an undirected connected weighted graph. -/
theorem isUndirectedConnectedWeighted_allToAllAdj {M : ℕ} (hM : 1 ≤ M) :
    IsUndirectedConnectedWeighted (allToAllAdj M) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [isUndirectedConnectedWeighted_iff]
  refine ⟨isSymm_allToAllAdj M, fun i j hij ↦ by simp [hij], ⟨fun i j ↦ ?_⟩⟩
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl i
  · exact SimpleGraph.Adj.reachable (by simp [Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj, hij])

/-- On `Fin 3`, `(3 * r : ℂ)` belongs to `complexSpectrum (r • (allToAllAdj 3).outLaplacian)`,
witnessed by eigenvector `![1, -1, 0]`. -/
theorem three_mul_mem_complexSpectrum_smul_outLaplacian_allToAllAdj (r : ℝ) :
    (3 * r : ℂ) ∈ complexSpectrum (r • (allToAllAdj 3).outLaplacian) := by
  rw [mem_complexSpectrum_iff_exists_eigenvector]
  refine ⟨![(1 : ℂ), -1, 0], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
  ext i
  rw [mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;>
    simp [outWeight_def, Fin.sum_univ_three, RCLike.algebraMap_eq_ofReal] <;>
    ring

/-- On `Fin 3`, `(3 * r : ℂ)` belongs to `complexSpectrum ((r • allToAllAdj 3).outLaplacian)`. -/
theorem three_mul_mem_complexSpectrum_outLaplacian_smul_allToAllAdj (r : ℝ) :
    (3 * r : ℂ) ∈ complexSpectrum ((r • allToAllAdj 3).outLaplacian) := by
  rw [outLaplacian_smul]
  exact three_mul_mem_complexSpectrum_smul_outLaplacian_allToAllAdj r

/-- On `Fin 3`, `(3 * r / 2 : ℂ)` belongs to
`complexSpectrum ((r / 2) • (allToAllAdj 3).outLaplacian)`. -/
theorem three_mul_div_two_mem_complexSpectrum_allToAllAdj_three (r : ℝ) :
    (3 * r / 2 : ℂ) ∈ complexSpectrum ((r / 2) • (allToAllAdj 3).outLaplacian) := by
  have h := three_mul_mem_complexSpectrum_smul_outLaplacian_allToAllAdj (r / 2)
  convert h using 1
  push_cast
  ring

/-- Circulant $K$-nearest-neighbor undirected ring adjacency matrix on $\mathrm{Fin}\,N$, where
distinct vertices $i \ne j$ are linked with weight $1$ iff $\mathrm{cycleDist}(i, j) \le K$. -/
def circulantRingAdj (N K : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ cycleDist i j ≤ K then 1 else 0

theorem circulantRingAdj_def (N K : ℕ) :
    circulantRingAdj N K =
      Matrix.of fun i j ↦ if i ≠ j ∧ cycleDist i j ≤ K then 1 else 0 := by
  rw [circulantRingAdj]

@[simp, grind =]
theorem circulantRingAdj_apply (N K : ℕ) (i j : Fin N) :
    circulantRingAdj N K i j = if i ≠ j ∧ cycleDist i j ≤ K then 1 else 0 := by
  rw [circulantRingAdj, Matrix.of_apply]

/-- `circulantRingAdj N K` is symmetric. -/
theorem isSymm_circulantRingAdj (N K : ℕ) : (circulantRingAdj N K).IsSymm := by
  ext i j
  simp [transpose_apply, ne_comm, cycleDist_comm]

/-- For $1 \le N$ and $1 \le K$, `circulantRingAdj N K` represents an undirected connected
weighted graph. -/
theorem isUndirectedConnectedWeighted_circulantRingAdj {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    IsUndirectedConnectedWeighted (circulantRingAdj N K) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [isUndirectedConnectedWeighted_iff]
  refine ⟨isSymm_circulantRingAdj N K, fun i j _ ↦ ?_, ?_⟩
  · simp only [circulantRingAdj_apply]; split_ifs <;> norm_num
  · let G := (circulantRingAdj N K).supportDigraph.toSimpleGraphInclusive
    let v₀ : Fin N := ⟨0, hN⟩
    have hreach0 : ∀ (m : ℕ) (hm : m < N), G.Reachable v₀ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl v₀
      | succ m ih =>
        intro hm
        have hm' : m < N := Nat.lt_of_succ_lt hm
        refine (ih hm').trans (SimpleGraph.Adj.reachable ?_)
        have hne : (⟨m, hm'⟩ : Fin N) ≠ ⟨m + 1, hm⟩ := fun h ↦ by
          simp only [Fin.ext_iff] at h; omega
        have hdist : cycleDist (⟨m, hm'⟩ : Fin N) ⟨m + 1, hm⟩ ≤ K := by
          have hv1 : (⟨m, hm'⟩ : Fin N).1 = m := rfl
          have hv2 : (⟨m + 1, hm⟩ : Fin N).1 = m + 1 := rfl
          rw [cycleDist_def, hv1, hv2, show Nat.dist m (m + 1) = 1 by rw [Nat.dist]; omega]
          exact (Nat.min_le_left 1 (N - 1)).trans hK
        simp [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hne, hdist]
    exact SimpleGraph.Connected.mk fun i j ↦ (hreach0 i.1 i.2).symm.trans (hreach0 j.1 j.2)

/-- When $2K + 1 \le N$, every vertex in `circulantRingAdj N K` has $K$ forward and $K$
backward neighbors, so the matrix is row-regular with row sum $2K$. -/
theorem isRowRegularWith_circulantRingAdj {N K : ℕ} (hN : 2 * K + 1 ≤ N) :
    IsRowRegularWith (circulantRingAdj N K) (2 * K : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  rw [isRowRegularWith_iff]
  intro i
  rw [← Equiv.sum_comp (cycleShiftEquiv hN1 i)]
  have hterm : ∀ x : Fin N,
      circulantRingAdj N K i (cycleShiftEquiv hN1 i x) =
        if x.1 ≠ 0 ∧ min x.1 (N - x.1) ≤ K then 1 else 0 := fun x ↦ by
    simp only [circulantRingAdj_apply, ne_cycleShiftEquiv_iff, cycleDist_cycleShiftEquiv]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ≠ 0 ∧ min m (N - m) ≤ K then (1 : ℝ) else 0)]
  let S : Finset ℕ := Finset.Ico 1 (K + 1) ∪ Finset.Ico (N - K) N
  have hsub : S ⊆ Finset.range N := by
    intro m hm
    simp only [S, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hm ⊢
    omega
  have hiff : ∀ m ∈ Finset.range N, (m ≠ 0 ∧ min m (N - m) ≤ K) ↔ m ∈ S := by
    intro m hm
    simp only [Finset.mem_range] at hm
    simp only [S, Finset.mem_union, Finset.mem_Ico, min_le_iff]
    omega
  have hsum_eq :
      (∑ m ∈ Finset.range N, if m ≠ 0 ∧ min m (N - m) ≤ K then (1 : ℝ) else 0) =
        ∑ m ∈ Finset.range N, if m ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun m hm ↦ if_congr (hiff m hm) rfl rfl
  rw [hsum_eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdisj : Disjoint (Finset.Ico 1 (K + 1)) (Finset.Ico (N - K) N) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Ico] at hm1 hm2
    omega
  have hcard : S.card = 2 * K := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
    omega
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]

/-- Nearest-neighbor undirected cycle graph adjacency matrix on $\mathrm{Fin}\,M$. -/
def cycleGraphAdj (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ cycleDist i j ≤ 1 then 1 else 0

theorem cycleGraphAdj_def (M : ℕ) :
    cycleGraphAdj M = Matrix.of fun i j ↦ if i ≠ j ∧ cycleDist i j ≤ 1 then 1 else 0 := by
  rw [cycleGraphAdj]

@[simp, grind =]
theorem cycleGraphAdj_apply (M : ℕ) (i j : Fin M) :
    cycleGraphAdj M i j = if i ≠ j ∧ cycleDist i j ≤ 1 then 1 else 0 := by
  rw [cycleGraphAdj, Matrix.of_apply]

/-- `cycleGraphAdj M` is the $K = 1$ specialization of `circulantRingAdj M K`. -/
theorem cycleGraphAdj_eq_circulantRingAdj_one (M : ℕ) :
    cycleGraphAdj M = circulantRingAdj M 1 := by
  rw [cycleGraphAdj, circulantRingAdj]

/-- On $3$ vertices, the nearest-neighbor cycle coincides with the all-to-all graph. -/
theorem cycleGraphAdj_three_eq_allToAllAdj : cycleGraphAdj 3 = allToAllAdj 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycleDist_def, Nat.dist]

/-- `cycleGraphAdj M` is symmetric. -/
theorem isSymm_cycleGraphAdj (M : ℕ) : (cycleGraphAdj M).IsSymm := by
  rw [cycleGraphAdj_eq_circulantRingAdj_one]
  exact isSymm_circulantRingAdj M 1

/-- For $1 \le M$, `cycleGraphAdj M` represents an undirected connected weighted graph. -/
theorem isUndirectedConnectedWeighted_cycleGraphAdj {M : ℕ} (hM : 1 ≤ M) :
    IsUndirectedConnectedWeighted (cycleGraphAdj M) := by
  rw [cycleGraphAdj_eq_circulantRingAdj_one]
  exact isUndirectedConnectedWeighted_circulantRingAdj hM (le_refl 1)

/-- For $3 \le M$, `cycleGraphAdj M` is $2$-regular. -/
theorem isRowRegularWith_cycleGraphAdj {M : ℕ} (hM : 3 ≤ M) :
    IsRowRegularWith (cycleGraphAdj M) 2 := by
  rw [cycleGraphAdj_eq_circulantRingAdj_one]
  simpa using isRowRegularWith_circulantRingAdj (N := M) (K := 1) hM

/-- For $3 \le M$, the neighbors of `i : Fin M` in `cycleGraphAdj M` are precisely
`cycleNext i` and `cyclePrev i`. -/
theorem cycleGraphAdj_apply_eq_ite_cycleNext_cyclePrev {M : ℕ} (hM : 3 ≤ M) (i j : Fin M) :
    cycleGraphAdj M i j = if j = cycleNext i ∨ j = cyclePrev i then 1 else 0 := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨x, rfl⟩ := (cycleShiftEquiv hM1 i).surjective j
  simp only [cycleGraphAdj_apply, ne_cycleShiftEquiv_iff, cycleDist_cycleShiftEquiv]
  have hnext : cycleShiftEquiv hM1 i ⟨1, by omega⟩ = cycleNext i := rfl
  have hprev : cycleShiftEquiv hM1 i ⟨M - 1, by omega⟩ = cyclePrev i := by
    ext; simp [cycleShiftEquiv]; congr 1; omega
  have hcond : (x.1 ≠ 0 ∧ min x.1 (M - x.1) ≤ 1) ↔
      (cycleShiftEquiv hM1 i x = cycleNext i ∨
        cycleShiftEquiv hM1 i x = cyclePrev i) := by
    rw [← hnext, ← hprev, (cycleShiftEquiv hM1 i).injective.eq_iff,
      (cycleShiftEquiv hM1 i).injective.eq_iff, Fin.ext_iff, Fin.ext_iff, min_le_iff]
    dsimp only
    have hx := x.2
    omega
  exact if_congr hcond rfl rfl

/-- For $3 \le M$, `cycleGraphAdj M i j ≠ 0` iff `j` is `cycleNext i` or `cyclePrev i`. -/
theorem cycleGraphAdj_ne_zero_iff {M : ℕ} (hM : 3 ≤ M) {i j : Fin M} :
    cycleGraphAdj M i j ≠ 0 ↔ j = cycleNext i ∨ j = cyclePrev i := by
  rw [cycleGraphAdj_apply_eq_ite_cycleNext_cyclePrev hM]
  split_ifs with h <;> simp [h]

/-- Summing against row `i` of `cycleGraphAdj M` ($3 \le M$) picks out `cycleNext i` and
`cyclePrev i`. -/
theorem sum_cycleGraphAdj_mul {M : ℕ} (hM : 3 ≤ M) (i : Fin M) (f : Fin M → ℝ) :
    ∑ j : Fin M, cycleGraphAdj M i j * f j = f (cycleNext i) + f (cyclePrev i) := by
  have hrew : ∀ j : Fin M, cycleGraphAdj M i j * f j =
      if j ∈ ({cycleNext i, cyclePrev i} : Finset (Fin M)) then f j else 0 := fun j ↦ by
    simp only [cycleGraphAdj_apply_eq_ite_cycleNext_cyclePrev hM, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs <;> ring
  simp_rw [hrew]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_pair (cycleNext_ne_cyclePrev hM i)]

/-! ### 3. Twisted States on Nearest-Neighbor Rings -/

private lemma exists_twistedState_cycleNext_sub {M : ℕ} (p : ℤ) (i : Fin M) :
    ∃ q : ℤ, twistedState M p (cycleNext i) - twistedState M p i =
      -(2 * Real.pi * (p : ℝ) / (M : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.2).ne'
  by_cases hlt : i.1 + 1 < M
  · refine ⟨0, ?_⟩
    have hnext : cycleNext i = ⟨i.1 + 1, hlt⟩ := by ext; simp [Nat.mod_eq_of_lt hlt]
    rw [hnext, twistedState_succ_sub p i hlt, Int.cast_zero, zero_mul, add_zero]
    ring
  · refine ⟨p, ?_⟩
    have htop : i.1 + 1 = M := by have := i.2; omega
    have hnext0 : (cycleNext i).1 = 0 := by simp [htop]
    have hi_cast : (i.1 : ℝ) = (M : ℝ) - 1 := by
      have hcast : (i.1 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast htop
      linarith
    rw [twistedState_apply, twistedState_apply, hnext0, hi_cast]
    field_simp [hM_ne]
    ring

/-- Sine of the forward nearest-neighbor phase difference in `twistedState M p`. -/
theorem sin_twistedState_cycleNext_sub {M : ℕ} (p : ℤ) (i : Fin M) :
    Real.sin (twistedState M p (cycleNext i) - twistedState M p i) =
      -Real.sin (2 * Real.pi * (p : ℝ) / (M : ℝ)) := by
  obtain ⟨q, hq⟩ := exists_twistedState_cycleNext_sub p i
  rw [hq, Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- Sine of the backward nearest-neighbor phase difference in `twistedState M p`. -/
theorem sin_twistedState_cyclePrev_sub {M : ℕ} (p : ℤ) (i : Fin M) :
    Real.sin (twistedState M p (cyclePrev i) - twistedState M p i) =
      Real.sin (2 * Real.pi * (p : ℝ) / (M : ℝ)) := by
  have hsub : twistedState M p (cyclePrev i) - twistedState M p i =
      -(twistedState M p (cycleNext (cyclePrev i)) - twistedState M p (cyclePrev i)) := by
    rw [cycleNext_cyclePrev]; ring
  rw [hsub, Real.sin_neg, sin_twistedState_cycleNext_sub, neg_neg]

/-- Cosine of the forward nearest-neighbor phase difference in `twistedState M p`. -/
theorem cos_twistedState_cycleNext_sub {M : ℕ} (p : ℤ) (i : Fin M) :
    Real.cos (twistedState M p (cycleNext i) - twistedState M p i) =
      Real.cos (2 * Real.pi * (p : ℝ) / (M : ℝ)) := by
  obtain ⟨q, hq⟩ := exists_twistedState_cycleNext_sub p i
  rw [hq, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Cosine of the backward nearest-neighbor phase difference in `twistedState M p`. -/
theorem cos_twistedState_cyclePrev_sub {M : ℕ} (p : ℤ) (i : Fin M) :
    Real.cos (twistedState M p (cyclePrev i) - twistedState M p i) =
      Real.cos (2 * Real.pi * (p : ℝ) / (M : ℝ)) := by
  have hsub : twistedState M p (cyclePrev i) - twistedState M p i =
      -(twistedState M p (cycleNext (cyclePrev i)) - twistedState M p (cyclePrev i)) := by
    rw [cycleNext_cyclePrev]; ring
  rw [hsub, Real.cos_neg, cos_twistedState_cycleNext_sub]

/-- Along every edge of `cycleGraphAdj M` ($3 \le M$), the cosine of the phase difference of
`twistedState M p` equals $\cos(2\pi p / M)$. -/
theorem cos_twistedState_sub_of_cycleGraphAdj_ne_zero {M : ℕ} (hM : 3 ≤ M) (p : ℤ) {i j : Fin M}
    (hij : cycleGraphAdj M i j ≠ 0) :
    Real.cos (twistedState M p j - twistedState M p i) =
      Real.cos (2 * Real.pi * (p : ℝ) / (M : ℝ)) := by
  rcases (cycleGraphAdj_ne_zero_iff hM).mp hij with rfl | rfl
  · exact cos_twistedState_cycleNext_sub p i
  · exact cos_twistedState_cyclePrev_sub p i

/-- Every twisted state `twistedState M p` is an equilibrium of the zero-frequency homogeneous
Kuramoto model on a scaled nearest-neighbor cycle `r • cycleGraphAdj M` ($3 \le M$). -/
theorem isKuramotoEquilibrium_twistedState_smul_cycleGraphAdj {M : ℕ} (hM : 3 ≤ M) (p : ℤ)
    (r : ℝ) :
    IsKuramotoEquilibrium 0 (r • cycleGraphAdj M) (twistedState M p) := by
  rw [isKuramotoEquilibrium_iff, homKuramotoVecField_zero_smul]
  suffices h0 : homKuramotoVecField 0 (cycleGraphAdj M) (twistedState M p) = 0 by
    rw [h0, smul_zero]
  ext i
  rw [homKuramotoVecField_apply, zero_add, sum_cycleGraphAdj_mul hM,
    sin_twistedState_cycleNext_sub, sin_twistedState_cyclePrev_sub, neg_add_cancel, Pi.zero_apply]

/-- On a scaled nearest-neighbor cycle `r • cycleGraphAdj M` ($3 \le M$), the Kuramoto Jacobian at
`twistedState M p` equals $-(r \cos(2\pi p / M)) L_{\mathrm{cycleGraphAdj}\,M}$. -/
theorem jacobian_twistedState_smul_cycleGraphAdj {M : ℕ} (hM : 3 ≤ M) (p : ℤ) (r : ℝ) :
    (Matrix.of fun i j ↦
      if i = j then
        - ∑ k ∈ Finset.univ.erase i,
            (r • cycleGraphAdj M) i k * Real.cos (twistedState M p k - twistedState M p i)
      else
        (r • cycleGraphAdj M) i j * Real.cos (twistedState M p j - twistedState M p i)) =
      -(r * Real.cos (2 * Real.pi * (p : ℝ) / (M : ℝ))) •
        (cycleGraphAdj M).outLaplacian := by
  have hedge : ∀ i k : Fin M,
      (r • cycleGraphAdj M) i k * Real.cos (twistedState M p k - twistedState M p i) =
        (r * Real.cos (2 * Real.pi * (p : ℝ) / (M : ℝ))) * cycleGraphAdj M i k := by
    intro i k
    by_cases hik : cycleGraphAdj M i k = 0
    · rw [Matrix.smul_apply, smul_eq_mul, hik, mul_zero, zero_mul, mul_zero]
    · rw [Matrix.smul_apply, smul_eq_mul, cos_twistedState_sub_of_cycleGraphAdj_ne_zero hM p hik]
      ring
  ext i j
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hedge]
    rw [← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, Matrix.outLaplacian_diag,
      Matrix.outWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : cycleGraphAdj M i i = 0 := by simp
    rw [hdiag, zero_add, sub_zero]
    ring
  · simp only [hij, ↓reduceIte]
    rw [hedge i j, Matrix.smul_apply, smul_eq_mul, Matrix.outLaplacian_apply_of_ne _ hij]
    ring

/-- Exact cosine value $\cos(2\pi \cdot 1 / 3) = -1/2$ for the $p = 1$ twisted state on $M = 3$
layers. -/
theorem cos_two_pi_mul_one_div_three :
    Real.cos (2 * Real.pi * (1 : ℝ) / (3 : ℝ)) = -(1 / 2 : ℝ) := by
  have harg : 2 * Real.pi * (1 : ℝ) / (3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- For $5 \le M$, the $p = 1$ twisted-state phase-difference cosine $\cos(2\pi / M)$ is strictly
positive. -/
theorem cos_two_pi_mul_one_div_pos {M : ℕ} (hM : 5 ≤ M) :
    0 < Real.cos (2 * Real.pi * (1 : ℝ) / (M : ℝ)) := by
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : 0 < (M : ℝ) := by linarith
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hpos : 0 < 2 * Real.pi * (1 : ℝ) / (M : ℝ) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ hM_pos]
    nlinarith [Real.pi_pos]

/-- For $r > 0$, the $p = 1$ twisted-state Jacobian on `cycleGraphAdj 3` fails to be transversely
linearly stable because it possesses the positive eigenvalue $3r/2$. -/
theorem not_isTransverselyStable_twistedState_cycleGraphAdj_three {r : ℝ} (hr : 0 < r) :
    ¬ IsTransverselyStable (-(r * Real.cos (2 * Real.pi * (1 : ℝ) / (3 : ℝ))) •
        (cycleGraphAdj 3).outLaplacian) := by
  have hmat : -(r * Real.cos (2 * Real.pi * (1 : ℝ) / (3 : ℝ))) •
      (cycleGraphAdj 3).outLaplacian =
      (r / 2) • (allToAllAdj 3).outLaplacian := by
    rw [cos_two_pi_mul_one_div_three, cycleGraphAdj_three_eq_allToAllAdj]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmat]
  exact not_isTransverselyStable_of_nonneg_re
    (three_mul_div_two_mem_complexSpectrum_allToAllAdj_three r)
    (by exact_mod_cast (show (3 * r / 2 : ℝ) ≠ 0 by positivity))
    (by simpa using (show (0 : ℝ) ≤ 3 * r / 2 by positivity))

/-- For $5 \le M$ and $r > 0$, the $p = 1$ twisted-state Jacobian
$-(r \cos(2\pi / M)) L_{\mathrm{cycleGraphAdj}\,M}$ on the nearest-neighbor ring is transversely
linearly stable. -/
theorem isTransverselyStable_neg_mul_cos_smul_outLaplacian_cycleGraphAdj {M : ℕ} (hM : 5 ≤ M)
    {r : ℝ} (hr : 0 < r) :
    IsTransverselyStable (-(r * Real.cos (2 * Real.pi * (1 : ℝ) / (M : ℝ))) •
        (cycleGraphAdj M).outLaplacian) := by
  rw [neg_smul]
  have hconn := isUndirectedConnectedWeighted_cycleGraphAdj (M := M) (by omega)
  exact hconn.isTransverselyStable_neg_smul_outLaplacian
    (mul_pos hr (cos_two_pi_mul_one_div_pos hM))

/-! ### 4. Quartic Routh–Hurwitz Criterion -/

/-- **Quartic Routh–Hurwitz criterion**: if the four Hurwitz conditions $c_3 > 0$, $c_0 > 0$,
$c_3 c_2 - c_1 > 0$, and $c_1(c_3 c_2 - c_1) - c_3^2 c_0 > 0$ hold, then every complex root
$z \in \mathbb{C}$ of $X^4 + c_3 X^3 + c_2 X^2 + c_1 X + c_0$ satisfies $\mathrm{Re}(z) < 0$. -/
theorem re_neg_of_aeval_quartic_eq_zero {c₃ c₂ c₁ c₀ : ℝ}
    (hc₃ : 0 < c₃) (hc₀ : 0 < c₀)
    (h₁₂ : 0 < c₃ * c₂ - c₁) (h₁₂₃ : 0 < c₁ * (c₃ * c₂ - c₁) - c₃ ^ 2 * c₀)
    {z : ℂ}
    (hz : Polynomial.aeval z (Polynomial.X ^ 4 + Polynomial.C c₃ * Polynomial.X ^ 3 +
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) = 0) :
    z.re < 0 := by
  have hc₁ : 0 < c₁ := by
    by_contra hle
    have hnp : c₁ * (c₃ * c₂ - c₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) h₁₂.le
    have hc₃₀ : 0 < c₃ ^ 2 * c₀ := by positivity
    linarith
  have hc₂ : 0 < c₂ := by
    by_contra hle
    have hnp : c₃ * c₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₃.le (not_lt.mp hle)
    linarith
  by_contra hre_nonneg
  push Not at hre_nonneg
  set x : ℝ := z.re
  set y : ℝ := z.im
  have hzx : z = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have halg (r : ℝ) : (algebraMap ℝ ℂ) r = (r : ℂ) := rfl
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, halg] at hz
  rw [hzx] at hz
  have hre : y ^ 4 - (6 * x ^ 2 + 3 * c₃ * x + c₂) * y ^ 2 +
      (x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) = 0 := by
    have h := congrArg Complex.re hz
    simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re] at h
    linear_combination h
  have him : y * (-(4 * x + c₃) * y ^ 2 + (4 * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁)) = 0 := by
    have h := congrArg Complex.im hz
    simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im] at h
    linear_combination h
  by_cases hy : y = 0
  · rw [hy] at hre
    have hpos : 0 < x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ := by positivity
    linarith
  · have hU : (4 * x + c₃) * y ^ 2 = 4 * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by
      have hfac := (mul_eq_zero.mp him).resolve_left hy
      linarith
    set d₃ : ℝ := c₁ * (c₃ * c₂ - c₁) - c₃ ^ 2 * c₀
    set E : ℝ := c₃ ^ 2 * d₃ +
      x * (2 * c₃ * (c₃ * c₂ - 2 * c₁) ^ 2 + 2 * c₃ ^ 4 * c₁ + 8 * c₃ * d₃) +
      x ^ 2 * (4 * (c₃ * c₂ - 2 * c₁) ^ 2 + 4 * c₃ ^ 3 * c₁ + 8 * c₃ ^ 4 * c₂ + 16 * d₃) +
      x ^ 3 * (8 * c₃ ^ 5 + 32 * c₃ ^ 3 * c₂) +
      x ^ 4 * (32 * c₃ ^ 2 * c₂ + 48 * c₃ ^ 4) +
      x ^ 5 * (96 * c₃ ^ 3) +
      x ^ 6 * (64 * c₃ ^ 2)
    set L : ℝ := -c₃ ^ 2 * ((4 * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁) ^ 2 -
      (4 * x + c₃) * (6 * x ^ 2 + 3 * c₃ * x + c₂) *
        (4 * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁) +
      (4 * x + c₃) ^ 2 * (x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀))
    have hL0 : L = 0 := by
      dsimp only [L]; rw [← hU]; linear_combination -c₃ ^ 2 * (4 * x + c₃) ^ 2 * hre
    have hLE : L = E := by dsimp only [L, E, d₃]; ring
    have hEpos : 0 < E := by dsimp only [E]; positivity
    linarith

/-- **Quartic Routh–Hurwitz transverse linear stability criterion**: if `J.charpoly` factors as
$X (X^4 + c_3 X^3 + c_2 X^2 + c_1 X + c_0)$ with positive Routh–Hurwitz determinants $c_3 > 0$,
$c_0 > 0$, $c_3 c_2 - c_1 > 0$, and $c_1(c_3 c_2 - c_1) - c_3^2 c_0 > 0$, then
`IsTransverselyStable J` holds. -/
theorem isTransverselyStable_of_charpoly_eq_X_mul_quartic {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} {c₃ c₂ c₁ c₀ : ℝ}
    (hcp : J.charpoly = Polynomial.X *
      (Polynomial.X ^ 4 + Polynomial.C c₃ * Polynomial.X ^ 3 +
        Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀))
    (hc₃ : 0 < c₃) (hc₀ : 0 < c₀)
    (h₁₂ : 0 < c₃ * c₂ - c₁) (h₁₂₃ : 0 < c₁ * (c₃ * c₂ - c₁) - c₃ ^ 2 * c₀) :
    IsTransverselyStable J := by
  set q : ℝ[X] := Polynomial.X ^ 4 + Polynomial.C c₃ * Polynomial.X ^ 3 +
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hq0 : q.eval 0 ≠ 0 := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linarith
  have hq_ne : q ≠ 0 := fun h0 ↦ hq0 (by simp [h0])
  have hX_mult : Polynomial.rootMultiplicity (0 : ℝ) Polynomial.X = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
  rw [isTransverselyStable_iff]
  refine ⟨?_, fun z hz hzne ↦ ?_⟩
  · rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hq_ne),
      hX_mult, Polynomial.rootMultiplicity_eq_zero hq0]
  · rw [mem_complexSpectrum_iff, hcp, map_mul, Polynomial.aeval_X, mul_eq_zero] at hz
    rcases hz with rfl | hqz
    · exact absurd rfl hzne
    · exact re_neg_of_aeval_quartic_eq_zero hc₃ hc₀ h₁₂ h₁₂₃ hqz

/-! ### 5. Exact All-Positive Directed `Fin 5` Kuramoto Equilibrium and Jacobian Witness -/

/-- Exact Pythagorean-triple phase vector on `Fin 5` in $[-\pi, \pi]$ for the positive-weight
directed 5-layer Kuramoto witness. -/
noncomputable def directedWitnessPhase : Fin 5 → ℝ :=
  ![0, -Real.arccos (-5 / 13), -Real.arccos (3 / 5), -Real.arccos (-24 / 25),
    Real.arccos (-5 / 13)]

theorem directedWitnessPhase_def :
    directedWitnessPhase =
      ![0, -Real.arccos (-5 / 13), -Real.arccos (3 / 5), -Real.arccos (-24 / 25),
        Real.arccos (-5 / 13)] := by
  rw [directedWitnessPhase]

/-- Every component of `directedWitnessPhase` lies in $[-\pi, \pi]$. -/
theorem directedWitnessPhase_mem_Icc (l : Fin 5) :
    directedWitnessPhase l ∈ Set.Icc (-Real.pi) Real.pi := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [directedWitnessPhase_def]
  fin_cases l
  · change (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi; exact ⟨by linarith, hpi⟩
  · change -Real.arccos (-5 / 13) ∈ Set.Icc (-Real.pi) Real.pi
    exact ⟨neg_le_neg (Real.arccos_le_pi _), (neg_nonpos.mpr (Real.arccos_nonneg _)).trans hpi⟩
  · change -Real.arccos (3 / 5) ∈ Set.Icc (-Real.pi) Real.pi
    exact ⟨neg_le_neg (Real.arccos_le_pi _), (neg_nonpos.mpr (Real.arccos_nonneg _)).trans hpi⟩
  · change -Real.arccos (-24 / 25) ∈ Set.Icc (-Real.pi) Real.pi
    exact ⟨neg_le_neg (Real.arccos_le_pi _), (neg_nonpos.mpr (Real.arccos_nonneg _)).trans hpi⟩
  · change Real.arccos (-5 / 13) ∈ Set.Icc (-Real.pi) Real.pi
    exact ⟨(neg_nonpos.mpr hpi).trans (Real.arccos_nonneg _), Real.arccos_le_pi _⟩

/-- Exact rational cosines `(1, -5/13, 3/5, -24/25, -5/13)` of `directedWitnessPhase`. -/
theorem cos_directedWitnessPhase (l : Fin 5) :
    Real.cos (directedWitnessPhase l) = ![1, -5 / 13, 3 / 5, -24 / 25, -5 / 13] l := by
  rw [directedWitnessPhase_def]
  fin_cases l
  · change Real.cos 0 = 1; exact Real.cos_zero
  · change Real.cos (-Real.arccos (-5 / 13)) = -5 / 13
    rw [Real.cos_neg]; exact Real.cos_arccos (by norm_num) (by norm_num)
  · change Real.cos (-Real.arccos (3 / 5)) = 3 / 5
    rw [Real.cos_neg]; exact Real.cos_arccos (by norm_num) (by norm_num)
  · change Real.cos (-Real.arccos (-24 / 25)) = -24 / 25
    rw [Real.cos_neg]; exact Real.cos_arccos (by norm_num) (by norm_num)
  · change Real.cos (Real.arccos (-5 / 13)) = -5 / 13
    exact Real.cos_arccos (by norm_num) (by norm_num)

/-- Exact rational sines `(0, -12/13, -4/5, -7/25, 12/13)` of `directedWitnessPhase`. -/
theorem sin_directedWitnessPhase (l : Fin 5) :
    Real.sin (directedWitnessPhase l) = ![0, -12 / 13, -4 / 5, -7 / 25, 12 / 13] l := by
  rw [directedWitnessPhase_def]
  fin_cases l
  · change Real.sin 0 = 0; exact Real.sin_zero
  · change Real.sin (-Real.arccos (-5 / 13)) = -12 / 13
    rw [Real.sin_neg, Real.sin_arccos, show 1 - (-5 / 13 : ℝ) ^ 2 = (12 / 13) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
    norm_num
  · change Real.sin (-Real.arccos (3 / 5)) = -4 / 5
    rw [Real.sin_neg, Real.sin_arccos, show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
    norm_num
  · change Real.sin (-Real.arccos (-24 / 25)) = -7 / 25
    rw [Real.sin_neg, Real.sin_arccos, show 1 - (-24 / 25 : ℝ) ^ 2 = (7 / 25) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
    norm_num
  · change Real.sin (Real.arccos (-5 / 13)) = 12 / 13
    rw [Real.sin_arccos, show 1 - (-5 / 13 : ℝ) ^ 2 = (12 / 13) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]

/-- Reduced 5-layer directed adjacency matrix with strictly positive off-diagonal weights. -/
def directedWitnessReducedAdj : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 6500, 295, 100, 6786], ![143, 0, 15925, 1300, 18083],
    ![153995, 910, 0, 135500, 17940], ![7850, 102050, 2500, 0, 84500], ![1495, 169, 130, 1300, 0]]

theorem directedWitnessReducedAdj_def :
    directedWitnessReducedAdj =
      Matrix.of ![![0, 6500, 295, 100, 6786], ![143, 0, 15925, 1300, 18083],
        ![153995, 910, 0, 135500, 17940], ![7850, 102050, 2500, 0, 84500],
        ![1495, 169, 130, 1300, 0]] := by
  rw [directedWitnessReducedAdj]

@[simp, grind =]
theorem directedWitnessReducedAdj_apply (l k : Fin 5) :
    directedWitnessReducedAdj l k =
      ![![0, 6500, 295, 100, 6786], ![143, 0, 15925, 1300, 18083],
        ![153995, 910, 0, 135500, 17940], ![7850, 102050, 2500, 0, 84500],
        ![1495, 169, 130, 1300, 0]] l k := by
  rw [directedWitnessReducedAdj, Matrix.of_apply]

/-- Inter-layer coupling matrix $\varepsilon_{lk} = \bar{A}_{lk} / 2$ for a 2-nodes-per-layer
multilayer realization of `directedWitnessReducedAdj`. -/
noncomputable def directedWitnessInterCoupling : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • directedWitnessReducedAdj

theorem directedWitnessInterCoupling_def :
    directedWitnessInterCoupling = (1 / 2 : ℝ) • directedWitnessReducedAdj := by
  rw [directedWitnessInterCoupling]

@[simp, grind =]
theorem directedWitnessInterCoupling_apply (l k : Fin 5) :
    directedWitnessInterCoupling l k = (1 / 2 : ℝ) * directedWitnessReducedAdj l k := by
  rw [directedWitnessInterCoupling, Matrix.smul_apply, smul_eq_mul]

/-- Diagonal entries of `directedWitnessInterCoupling` vanish. -/
theorem directedWitnessInterCoupling_diag (l : Fin 5) :
    directedWitnessInterCoupling l l = 0 := by
  fin_cases l <;> norm_num

/-- Every off-diagonal entry of `directedWitnessInterCoupling` is strictly positive. -/
theorem directedWitnessInterCoupling_pos_of_ne {l k : Fin 5} (hlk : l ≠ k) :
    0 < directedWitnessInterCoupling l k := by
  fin_cases l <;> fin_cases k <;> simp_all

/-- `directedWitnessPhase` is an exact zero-frequency Kuramoto equilibrium on
`directedWitnessReducedAdj`. -/
theorem isKuramotoEquilibrium_directedWitnessPhase :
    IsKuramotoEquilibrium 0 directedWitnessReducedAdj directedWitnessPhase := by
  rw [isKuramotoEquilibrium_iff_forall]
  intro l
  rw [zero_add, Fin.sum_univ_five]
  simp only [Real.sin_sub, cos_directedWitnessPhase, sin_directedWitnessPhase]
  fin_cases l <;> norm_num

/-- Reduced Kuramoto Jacobian matrix on `Fin 5` at `directedWitnessPhase` for
`directedWitnessReducedAdj`. -/
def directedWitnessJacobian : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![5029, -2500, 177, -96, -2610], ![-55, 3887, 8085, 816, -12733],
    ![92397, 462, -27775, -47696, -17388], ![-7536, 64056, -880, -65000, 9360],
    ![-575, -119, -126, 144, 676]]

theorem directedWitnessJacobian_def :
    directedWitnessJacobian =
      Matrix.of ![![5029, -2500, 177, -96, -2610], ![-55, 3887, 8085, 816, -12733],
        ![92397, 462, -27775, -47696, -17388], ![-7536, 64056, -880, -65000, 9360],
        ![-575, -119, -126, 144, 676]] := by
  rw [directedWitnessJacobian]

@[simp, grind =]
theorem directedWitnessJacobian_apply (l k : Fin 5) :
    directedWitnessJacobian l k =
      ![![5029, -2500, 177, -96, -2610], ![-55, 3887, 8085, 816, -12733],
        ![92397, 462, -27775, -47696, -17388], ![-7536, 64056, -880, -65000, 9360],
        ![-575, -119, -126, 144, 676]] l k := by
  rw [directedWitnessJacobian, Matrix.of_apply]

/-- Entrywise equality between `directedWitnessJacobian` and the reduced Kuramoto Jacobian of
`directedWitnessReducedAdj` at `directedWitnessPhase`. -/
theorem directedWitnessJacobian_eq_kuramoto_formula (l k : Fin 5) :
    directedWitnessJacobian l k =
      if l = k then
        - ∑ m ∈ Finset.univ.erase l,
            directedWitnessReducedAdj l m *
              Real.cos (directedWitnessPhase m - directedWitnessPhase l)
      else
        directedWitnessReducedAdj l k *
          Real.cos (directedWitnessPhase k - directedWitnessPhase l) := by
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun m : Fin 5 ↦ directedWitnessReducedAdj l m *
        Real.cos (directedWitnessPhase m - directedWitnessPhase l))
      (Finset.mem_univ l)
    have herase :
        (∑ m ∈ Finset.univ.erase l,
            directedWitnessReducedAdj l m *
              Real.cos (directedWitnessPhase m - directedWitnessPhase l)) =
          (∑ m : Fin 5,
              directedWitnessReducedAdj l m *
                Real.cos (directedWitnessPhase m - directedWitnessPhase l)) -
            directedWitnessReducedAdj l l *
              Real.cos (directedWitnessPhase l - directedWitnessPhase l) := by linarith
    rw [herase, Fin.sum_univ_five]
    simp only [Real.cos_sub, cos_directedWitnessPhase, sin_directedWitnessPhase]
    fin_cases l <;> norm_num
  · simp only [hlk, ↓reduceIte, Real.cos_sub, cos_directedWitnessPhase, sin_directedWitnessPhase]
    fin_cases l <;> fin_cases k <;> simp_all <;> norm_num

/-- On layer `0`, the off-diagonal cosine-weighted coupling sum $\lambda_0$ of the directed witness
is strictly negative (`-5029`), giving positive Jacobian diagonal entry `5029`. -/
theorem sum_erase_zero_directedWitnessReducedAdj_mul_cos :
    ∑ m ∈ Finset.univ.erase (0 : Fin 5),
        directedWitnessReducedAdj 0 m *
          Real.cos (directedWitnessPhase m - directedWitnessPhase 0) =
      -5029 := by
  have h := directedWitnessJacobian_eq_kuramoto_formula 0 0
  simp only [↓reduceIte] at h
  have h0 : directedWitnessJacobian 0 0 = 5029 := by norm_num
  linarith

/-- Every row of `directedWitnessJacobian` sums to zero. -/
theorem directedWitnessJacobian_mulVec_one :
    directedWitnessJacobian *ᵥ (fun _ : Fin 5 ↦ (1 : ℝ)) = 0 := by
  ext l
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases l <;> norm_num

/-- Exact characteristic polynomial of `directedWitnessJacobian`. -/
theorem charpoly_directedWitnessJacobian :
    directedWitnessJacobian.charpoly =
      Polynomial.X *
        (Polynomial.X ^ 4 + Polynomial.C 83183 * Polynomial.X ^ 3 +
          Polynomial.C 819304763 * Polynomial.X ^ 2 +
          Polynomial.C 9144799504392 * Polynomial.X +
          Polynomial.C 55150281385945872) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.charmatrix_apply, directedWitnessJacobian_apply, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  norm_num
  simp only [map_ofNat]
  ring

/-- `directedWitnessJacobian` is transversely linearly stable. -/
theorem isTransverselyStable_directedWitnessJacobian :
    IsTransverselyStable directedWitnessJacobian :=
  isTransverselyStable_of_charpoly_eq_X_mul_quartic charpoly_directedWitnessJacobian
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2209_05970
