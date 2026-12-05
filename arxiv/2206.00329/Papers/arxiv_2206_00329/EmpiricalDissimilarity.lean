/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Degond, Angelika Manhart, Sara
   Merino-Aceituno, Diane Peurichard, Lorenzo Sala, "How environment affects active particle
   swarms: a case study", arXiv:2206.00329, https://arxiv.org/abs/2206.00329, DOI:
   https://doi.org/10.1098/rsos.220791. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff

/-!
# Empirical Dissimilarity: Discrete Grid `ℓ²` Functional, Density Signatures, and EMD

Formalizes Section 5.1 of `arXiv:2206.00329v1` under standard Lean
axioms: the area-weighted discrete `ℓ²` grid functional, closed-interval density signatures and
partition-safe density histograms, the Earth Mover's Distance (EMD) linear program, optimal-flow
existence, metric properties on equal-positive-weight signatures (Rubner et al., 2000, Theorem 1),
and the resulting pseudometric on nonnegative density grids.

## Main declarations

* `Papers.arxiv_2206_00329.gridL2Sq`, `gridL2Sq_nonneg`, `gridL2Sq_eq_zero_iff`,
  `gridL2Sq_sub_eq_zero_iff`: discrete area-weighted `ℓ²` grid functional.
* `Papers.arxiv_2206_00329.gridMax`, `binEndpoint`, `densitySignature`, `histBinPred`,
  `densityHistogram`, `densityHistogram_sum_weights`, `exists_grid_densitySignature_weight_gt`,
  `exists_triangle_fail_grid_densitySignature`:
  grid maximum, bin boundaries `k * M / n_b`, closed-interval signatures, half-open partition
  histograms summing to `(N : ℝ)²`, boundary double-counting witness, and triangle-inequality
  counterexample for unpartitioned closed-interval signatures.
* `Papers.arxiv_2206_00329.IsEMDFlow`, `emdFlowCost`, `emdDist`, `exists_isEMDFlow_of_nonneg`,
  `exists_isMin_emdFlowCost`, `emdDist_nonneg`, `emdDist_symm`, `emdDist_self`, `emdDist_triangle`,
  `emdDist_eq_zero_iff`, `emdDist_eq_zero_iff_of_strictMono`: EMD LP, feasibility, attainment,
  metric properties, and zero-EMD characterizations.
* `Papers.arxiv_2206_00329.grid_histogram_emdDist_pseudometric`,
  `exists_ne_grid_histogram_emdDist_eq_zero`: pseudometric laws on nonnegative grids and distinct
  grids with zero histogram EMD.

## Source correspondence

`arXiv:2206.00329v1` (`main.tex`), Section 5.1: line 811
(`gridL2Sq`), `\eqref{signatures}` at line 837 (`densitySignature`, `densityHistogram`),
`\eqref{C1}`–`\eqref{C4}` at lines 851–867 (`IsEMDFlow`, `emdFlowCost`, `emdDist`; `\eqref{C4}`
sums over the cluster indices of `Q`), and line 875 (`emdDist_*` and grid pseudometric).

## Formalization notes

Because `\eqref{signatures}` uses closed intervals `[p_{k-1}, p_k]` for all `k`, interior
boundary values are double-counted (`exists_grid_densitySignature_weight_gt`), breaking the
equal-total-weight prerequisite of Rubner et al. (2000) and violating the triangle inequality
(`exists_triangle_fail_grid_densitySignature`); `densityHistogram` repairs this using `[0, p₁]`
and `(p_k, p_{k+1}]`.
-/

public section

namespace Papers.arxiv_2206_00329

section DiscreteGridL2

/-- Discrete area-weighted `ℓ²` functional `h² ∑ i, ∑ j, (ρ i j)²` on an `N × N` grid. -/
def gridL2Sq {N : ℕ} (h : ℝ) (ρ : Fin N → Fin N → ℝ) : ℝ :=
  h ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ρ i j) ^ 2

/-- Definitional unfolding lemma for `gridL2Sq`. -/
theorem gridL2Sq_def {N : ℕ} (h : ℝ) (ρ : Fin N → Fin N → ℝ) :
    gridL2Sq h ρ = h ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ρ i j) ^ 2 := by rfl

/-- The discrete grid `ℓ²` functional `gridL2Sq h ρ` is nonnegative for every `h` and `ρ`. -/
theorem gridL2Sq_nonneg {N : ℕ} (h : ℝ) (ρ : Fin N → Fin N → ℝ) : 0 ≤ gridL2Sq h ρ :=
  mul_nonneg (sq_nonneg h)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (ρ i j))

/-- For nonzero grid spacing `h ≠ 0`, `gridL2Sq h ρ = 0` iff `ρ` vanishes everywhere. -/
theorem gridL2Sq_eq_zero_iff {N : ℕ} {h : ℝ} (hh : h ≠ 0) (ρ : Fin N → Fin N → ℝ) :
    gridL2Sq h ρ = 0 ↔ ∀ i j, ρ i j = 0 := by
  rw [gridL2Sq_def, mul_eq_zero, sq_eq_zero_iff, or_iff_right hh,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _]
  exact ⟨fun hs i j ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sq_nonneg (ρ i k)).mp (hs i (Finset.mem_univ i)) j (Finset.mem_univ j)),
    fun hz i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hz i j]⟩

/-- For positive grid spacing `0 < h`, `gridL2Sq h (ρ₁ - ρ₂) = 0` iff `ρ₁ = ρ₂`. -/
theorem gridL2Sq_sub_eq_zero_iff {N : ℕ} {h : ℝ} (hh : 0 < h) (ρ₁ ρ₂ : Fin N → Fin N → ℝ) :
    gridL2Sq h (fun i j ↦ ρ₁ i j - ρ₂ i j) = 0 ↔ ρ₁ = ρ₂ := by
  rw [gridL2Sq_eq_zero_iff hh.ne']
  exact ⟨fun hd ↦ funext fun i ↦ funext fun j ↦ sub_eq_zero.mp (hd i j),
    fun he i j ↦ he ▸ sub_self _⟩

end DiscreteGridL2

section DensitySignatures

/-- Maximum value `M = max_{i, j} ρ_{i,j}` on a nonempty `N × N` grid. -/
def gridMax {N : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ ρ p.1 p.2)

/-- Definitional unfolding lemma for `gridMax`. -/
theorem gridMax_def {N : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) :
    gridMax ρ = Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ ρ p.1 p.2) := by rfl

/-- Every grid entry is bounded above by `gridMax ρ`. -/
theorem le_gridMax {N : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) (i j : Fin N) :
    ρ i j ≤ gridMax ρ :=
  Finset.le_sup' (fun p : Fin N × Fin N ↦ ρ p.1 p.2) (Finset.mem_univ (i, j))

/-- The grid maximum of a nonnegative grid is nonnegative. -/
theorem gridMax_nonneg {N : ℕ} [NeZero N] {ρ : Fin N → Fin N → ℝ}
    (hρ : ∀ i j, 0 ≤ ρ i j) : 0 ≤ gridMax ρ := (hρ 0 0).trans (le_gridMax ρ 0 0)

/-- Transposing a grid leaves `gridMax` invariant. -/
theorem gridMax_transpose {N : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) :
    gridMax (fun i j ↦ ρ j i) = gridMax ρ :=
  le_antisymm (Finset.sup'_le _ _ fun p _ ↦ le_gridMax ρ p.2 p.1)
    (Finset.sup'_le _ _ fun p _ ↦ le_gridMax (fun i j ↦ ρ j i) p.2 p.1)

/-- Histogram bin boundary `p_k = k * M / n_b` for bin count `n_b`. -/
noncomputable def binEndpoint (M : ℝ) (n_b k : ℕ) : ℝ := (k : ℝ) * M / (n_b : ℝ)

/-- Definitional unfolding lemma for `binEndpoint`. -/
theorem binEndpoint_def (M : ℝ) (n_b k : ℕ) :
    binEndpoint M n_b k = (k : ℝ) * M / (n_b : ℝ) := by rfl

/-- The initial bin boundary `p₀` equals `0`. -/
@[simp] theorem binEndpoint_zero (M : ℝ) (n_b : ℕ) : binEndpoint M n_b 0 = 0 := by
  simp [binEndpoint_def]

/-- The final bin boundary `p_{n_b}` equals `M` when `n_b ≠ 0`. -/
theorem binEndpoint_self (M : ℝ) (n_b : ℕ) [NeZero n_b] : binEndpoint M n_b n_b = M := by
  rw [binEndpoint_def, mul_div_cancel_left₀ M (Nat.cast_ne_zero.mpr (NeZero.ne n_b))]

/-- Monotonicity of bin endpoints in the bin index for nonnegative `M`. -/
theorem binEndpoint_mono {M : ℝ} (hM : 0 ≤ M) (n_b : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    binEndpoint M n_b k₁ ≤ binEndpoint M n_b k₂ := by simp only [binEndpoint_def]; gcongr

/-- Density signature `P[ρ]` from `\eqref{signatures}` using closed intervals `[p_k, p_{k+1}]`
for `k : Fin n_b`, where `p_k = k * M / n_b` and `M = gridMax ρ`. -/
noncomputable def densitySignature {N n_b : ℕ} [NeZero N]
    (ρ : Fin N → Fin N → ℝ) (k : Fin n_b) : ℝ × ℝ :=
  (binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1), ∑ i : Fin N, ∑ j : Fin N,
    if binEndpoint (gridMax ρ) n_b (k : ℕ) ≤ ρ i j ∧
        ρ i j ≤ binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1) then (1 : ℝ) else 0)

/-- Definitional unfolding lemma for `densitySignature`. -/
theorem densitySignature_def {N n_b : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) :
    densitySignature (n_b := n_b) ρ = fun k : Fin n_b ↦
      (binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1), ∑ i : Fin N, ∑ j : Fin N,
        if binEndpoint (gridMax ρ) n_b (k : ℕ) ≤ ρ i j ∧
            ρ i j ≤ binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1) then (1 : ℝ) else 0) := by rfl

/-- Representative value of bin `k` in `densitySignature ρ`. -/
@[simp] theorem densitySignature_fst {N n_b : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ)
    (k : Fin n_b) :
    (densitySignature (n_b := n_b) ρ k).1 = binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1) := by rfl

/-- Weight of bin `k` in `densitySignature ρ`. -/
theorem densitySignature_snd {N n_b : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) (k : Fin n_b) :
    (densitySignature (n_b := n_b) ρ k).2 = ∑ i : Fin N, ∑ j : Fin N,
      if binEndpoint (gridMax ρ) n_b (k : ℕ) ≤ ρ i j ∧
          ρ i j ≤ binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1) then (1 : ℝ) else 0 := by rfl

/-- Half-open bin membership predicate: bin `0` is `[0, p₁]` and bin `k ≥ 1` is `(p_k, p_{k+1}]`. -/
def histBinPred (M : ℝ) (n_b : ℕ) (k : Fin n_b) (x : ℝ) : Prop :=
  (if (k : ℕ) = 0 then 0 ≤ x else binEndpoint M n_b (k : ℕ) < x) ∧
    x ≤ binEndpoint M n_b ((k : ℕ) + 1)

/-- Definitional unfolding lemma for `histBinPred`. -/
theorem histBinPred_def (M : ℝ) (n_b : ℕ) (k : Fin n_b) (x : ℝ) :
    histBinPred M n_b k x = ((if (k : ℕ) = 0 then 0 ≤ x else binEndpoint M n_b (k : ℕ) < x) ∧
      x ≤ binEndpoint M n_b ((k : ℕ) + 1)) := by rfl

private theorem histBinPred_existsUnique {M : ℝ} (hM : 0 ≤ M) (n_b : ℕ) [NeZero n_b]
    {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) : ∃! k : Fin n_b, histBinPred M n_b k x := by
  have hn_pos : 0 < n_b := NeZero.pos n_b
  let S := Finset.univ.filter fun k : Fin n_b ↦ x ≤ binEndpoint M n_b ((k : ℕ) + 1)
  have hlast : (⟨n_b - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ : Fin n_b) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Nat.sub_add_cancel hn_pos, binEndpoint_self] using hxM⟩
  let k₀ : Fin n_b := S.min' ⟨_, hlast⟩
  have hk₀_up : x ≤ binEndpoint M n_b ((k₀ : ℕ) + 1) :=
    (Finset.mem_filter.mp (Finset.min'_mem S ⟨_, hlast⟩)).2
  have hk₀_lo : if (k₀ : ℕ) = 0 then 0 ≤ x else binEndpoint M n_b (k₀ : ℕ) < x := by
    split_ifs with hk0
    · exact hx0
    · have hkpos : 0 < (k₀ : ℕ) := Nat.pos_of_ne_zero hk0
      let kp : Fin n_b := ⟨(k₀ : ℕ) - 1, lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) k₀.isLt.le⟩
      have hnot : kp ∉ S := fun hm ↦
        (not_lt_of_ge (Finset.min'_le S kp hm)) (Nat.sub_lt hkpos Nat.one_pos)
      exact lt_of_not_ge fun hle ↦ hnot <| Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [kp, Nat.sub_add_cancel hkpos] using hle⟩
  refine ⟨k₀, ⟨hk₀_lo, hk₀_up⟩, fun k hk ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := binEndpoint_mono hM n_b hlt
    have : binEndpoint M n_b (k₀ : ℕ) < x := by simpa [show (k₀ : ℕ) ≠ 0 by omega] using hk₀_lo
    linarith [hk.2]
  · have := binEndpoint_mono hM n_b hgt
    have : binEndpoint M n_b (k : ℕ) < x := by simpa [show (k : ℕ) ≠ 0 by omega] using hk.1
    linarith [hk₀_up]

/-- Partition-safe density histogram: bin `0` collects `[0, p₁]` and bin `k ≥ 1` collects
`(p_k, p_{k+1}]`. -/
noncomputable def densityHistogram {N n_b : ℕ} [NeZero N]
    (ρ : Fin N → Fin N → ℝ) (k : Fin n_b) : ℝ × ℝ :=
  let _ := Classical.propDecidable
  (binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1),
    ∑ i : Fin N, ∑ j : Fin N, if histBinPred (gridMax ρ) n_b k (ρ i j) then (1 : ℝ) else 0)

/-- Definitional unfolding lemma for `densityHistogram`. -/
theorem densityHistogram_def {N n_b : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) :
    densityHistogram (n_b := n_b) ρ =
      let _ := Classical.propDecidable
      fun k : Fin n_b ↦
        (binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1), ∑ i : Fin N, ∑ j : Fin N,
          if histBinPred (gridMax ρ) n_b k (ρ i j) then (1 : ℝ) else 0) := by rfl

/-- Representative value of bin `k` in `densityHistogram ρ`. -/
@[simp] theorem densityHistogram_fst {N n_b : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ)
    (k : Fin n_b) :
    (densityHistogram (n_b := n_b) ρ k).1 = binEndpoint (gridMax ρ) n_b ((k : ℕ) + 1) := by rfl

/-- Weight of bin `k` in `densityHistogram ρ`. -/
theorem densityHistogram_snd {N n_b : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) (k : Fin n_b) :
    (densityHistogram (n_b := n_b) ρ k).2 =
      let _ := Classical.propDecidable
      ∑ i : Fin N, ∑ j : Fin N,
        if histBinPred (gridMax ρ) n_b k (ρ i j) then (1 : ℝ) else 0 := by rfl

/-- All cluster weights in `densityHistogram ρ` are nonnegative. -/
theorem densityHistogram_weight_nonneg {N n_b : ℕ} [NeZero N]
    (ρ : Fin N → Fin N → ℝ) (k : Fin n_b) : 0 ≤ (densityHistogram (n_b := n_b) ρ k).2 := by
  rw [densityHistogram_snd]; dsimp only
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num

/-- When `0 < gridMax ρ`, bin representatives of `densityHistogram ρ` are strictly increasing. -/
theorem densityHistogram_rep_strictMono {N n_b : ℕ} [NeZero N]
    {ρ : Fin N → Fin N → ℝ} (hM : 0 < gridMax ρ) :
    StrictMono (fun k : Fin n_b ↦ (densityHistogram (n_b := n_b) ρ k).1) := by
  intro k₁ k₂ hlt
  dsimp only; rw [densityHistogram_fst, densityHistogram_fst, binEndpoint_def, binEndpoint_def]
  have hn : (0 : ℝ) < (n_b : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) k₂.isLt)
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ hlt)) hM) hn

/-- Total weight conservation for `densityHistogram`: for any nonnegative `N × N` grid and
positive bin count `n_b`, the histogram weights sum to `(N : ℝ)²`. -/
theorem densityHistogram_sum_weights {N n_b : ℕ} [NeZero N] [NeZero n_b]
    {ρ : Fin N → Fin N → ℝ} (hρ : ∀ i j, 0 ≤ ρ i j) :
    ∑ k : Fin n_b, (densityHistogram (n_b := n_b) ρ k).2 = (N : ℝ) ^ 2 := by
  classical
  simp only [densityHistogram_snd]; rw [Finset.sum_comm]
  have hrow : ∀ i : Fin N, ∑ k : Fin n_b, ∑ j : Fin N,
      (if histBinPred (gridMax ρ) n_b k (ρ i j) then (1 : ℝ) else 0) = ∑ _ : Fin N, (1 : ℝ) :=
    fun i ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨k₀, hk₀, huniq⟩ :=
        histBinPred_existsUnique (gridMax_nonneg hρ) n_b (hρ i j) (le_gridMax ρ i j)
      exact (Finset.sum_eq_single k₀
        (fun k _ hne ↦ by simp [show ¬ histBinPred (gridMax ρ) n_b k (ρ i j) from
          fun hk ↦ hne (huniq k hk)])
        (fun hm ↦ (hm (Finset.mem_univ k₀)).elim)).trans (by simp [hk₀])
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]; simp [sq]

/-- Transposing a grid preserves its partition density histogram. -/
theorem densityHistogram_transpose {N n_b : ℕ} [NeZero N] (ρ : Fin N → Fin N → ℝ) :
    densityHistogram (n_b := n_b) (fun i j ↦ ρ j i) = densityHistogram (n_b := n_b) ρ := by
  ext k
  · simp [densityHistogram_fst, gridMax_transpose]
  · simp only [densityHistogram_snd]; rw [gridMax_transpose ρ]; exact Finset.sum_comm

/-- Explicit `2 × 2` nonnegative density grid whose literal closed-interval signature
`\eqref{signatures}` double-counts boundary entries at `p₁ = 1`, giving total weight `7 > 4`. -/
theorem exists_grid_densitySignature_weight_gt :
    ∃ ρ : Fin 2 → Fin 2 → ℝ,
      (∀ i j, 0 ≤ ρ i j) ∧ (2 : ℝ) ^ 2 < ∑ k : Fin 2, (densitySignature (n_b := 2) ρ k).2 := by
  let ρ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  have hmax : gridMax ρ = 2 := le_antisymm
    (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ])
    (by simpa [ρ] using le_gridMax ρ 0 0)
  refine ⟨ρ, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ], ?_⟩
  rw [Fin.sum_univ_two]
  simp only [densitySignature_snd, hmax, binEndpoint_def, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, one_add_one_eq_two]
  norm_num [ρ]

end DensitySignatures

section EarthMoversDistance

/-- Feasibility predicate for an Earth Mover's Distance flow `f` between finite signatures `P` and
`Q`, matching constraints `\eqref{C1}`–`\eqref{C4}`. -/
def IsEMDFlow {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ)
    (f : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j) ∧ (∀ i, ∑ j : Fin n, f i j ≤ (P i).2) ∧
  (∀ j, ∑ i : Fin m, f i j ≤ (Q j).2) ∧
  (∑ i : Fin m, ∑ j : Fin n, f i j = min (∑ i : Fin m, (P i).2) (∑ j : Fin n, (Q j).2))

/-- Definitional unfolding lemma for `IsEMDFlow`. -/
theorem isEMDFlow_def {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ)
    (f : Fin m → Fin n → ℝ) :
    IsEMDFlow P Q f = ((∀ i j, 0 ≤ f i j) ∧ (∀ i, ∑ j : Fin n, f i j ≤ (P i).2) ∧
      (∀ j, ∑ i : Fin m, f i j ≤ (Q j).2) ∧
      (∑ i : Fin m, ∑ j : Fin n, f i j =
        min (∑ i : Fin m, (P i).2) (∑ j : Fin n, (Q j).2))) := by rfl

private theorem isEMDFlow_transpose {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    {f : Fin m → Fin n → ℝ} (hf : IsEMDFlow P Q f) : IsEMDFlow Q P (fun j i ↦ f i j) := by
  refine ⟨fun j i ↦ hf.1 i j, fun j ↦ hf.2.2.1 j, fun i ↦ hf.2.1 i, ?_⟩
  rw [Finset.sum_comm, min_comm]; exact hf.2.2.2

private theorem isEMDFlow_row_sum_eq_of_le {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    {f : Fin m → Fin n → ℝ} (hf : IsEMDFlow P Q f)
    (hPQ : ∑ i : Fin m, (P i).2 ≤ ∑ j : Fin n, (Q j).2) (i : Fin m) :
    ∑ j : Fin n, f i j = (P i).2 := by
  have hsum : ∑ k : Fin m, ((P k).2 - ∑ j : Fin n, f k j) = 0 := by
    rw [Finset.sum_sub_distrib, hf.2.2.2, min_eq_left hPQ, sub_self]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hf.2.1 k)).mp
    hsum i (Finset.mem_univ i)]

private theorem isEMDFlow_col_sum_eq_of_le {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    {f : Fin m → Fin n → ℝ} (hf : IsEMDFlow P Q f)
    (hQP : ∑ j : Fin n, (Q j).2 ≤ ∑ i : Fin m, (P i).2) (j : Fin n) :
    ∑ i : Fin m, f i j = (Q j).2 :=
  isEMDFlow_row_sum_eq_of_le (isEMDFlow_transpose hf) hQP j

/-- Normalized transport cost `(∑ i, ∑ j, |(P i).1 - (Q j).1| * f i j) / (∑ i, ∑ j, f i j)`. -/
noncomputable def emdFlowCost {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ)
    (f : Fin m → Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, |(P i).1 - (Q j).1| * f i j) / (∑ i : Fin m, ∑ j : Fin n, f i j)

/-- Definitional unfolding lemma for `emdFlowCost`. -/
theorem emdFlowCost_def {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ)
    (f : Fin m → Fin n → ℝ) :
    emdFlowCost P Q f =
      (∑ i : Fin m, ∑ j : Fin n, |(P i).1 - (Q j).1| * f i j) /
        (∑ i : Fin m, ∑ j : Fin n, f i j) := by rfl

/-- Any nonnegative flow has nonnegative `emdFlowCost`. -/
theorem emdFlowCost_nonneg {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ)
    {f : Fin m → Fin n → ℝ} (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ emdFlowCost P Q f :=
  div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hf i j))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j)

private theorem emdFlowCost_transpose {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ)
    (f : Fin m → Fin n → ℝ) : emdFlowCost Q P (fun j i ↦ f i j) = emdFlowCost P Q f := by
  simp only [emdFlowCost_def]; congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [abs_sub_comm]
  · exact Finset.sum_comm

/-- Earth Mover's Distance `EMD(P, Q)` as the infimum of `emdFlowCost P Q f` over feasible flows. -/
noncomputable def emdDist {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ) : ℝ :=
  sInf (emdFlowCost P Q '' {f | IsEMDFlow P Q f})

/-- Definitional unfolding lemma for `emdDist`. -/
theorem emdDist_def {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ) :
    emdDist P Q = sInf (emdFlowCost P Q '' {f | IsEMDFlow P Q f}) := by rfl

/-- Feasibility of the EMD linear program for arbitrary nonnegative signatures `P` and `Q`, via
the scaled product coupling `(P i).2 * (Q j).2 / max (∑ (P ·).2) (∑ (Q ·).2)`. -/
theorem exists_isEMDFlow_of_nonneg {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    (hP : ∀ i, 0 ≤ (P i).2) (hQ : ∀ j, 0 ≤ (Q j).2) :
    ∃ f : Fin m → Fin n → ℝ, IsEMDFlow P Q f := by
  let WP := ∑ i : Fin m, (P i).2; let WQ := ∑ j : Fin n, (Q j).2; let M := max WP WQ
  have hWP : 0 ≤ WP := Finset.sum_nonneg fun i _ ↦ hP i
  have hWQ : 0 ≤ WQ := Finset.sum_nonneg fun j _ ↦ hQ j
  have hM : 0 ≤ M := le_max_of_le_left hWP
  have hdiv : ∀ {a : ℝ}, a ≤ M → a / M ≤ 1 := fun haM ↦ by
    by_cases hM0 : M = 0
    · simp [hM0]
    · exact (div_le_one (lt_of_le_of_ne hM (Ne.symm hM0))).mpr haM
  let f : Fin m → Fin n → ℝ := fun i j ↦ (P i).2 * (Q j).2 / M
  have hrow : ∀ i : Fin m, ∑ j : Fin n, f i j = (P i).2 * (WQ / M) := fun i ↦ by
    simp only [f, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]; rfl
  have hcol : ∀ j : Fin n, ∑ i : Fin m, f i j = (WP / M) * (Q j).2 := fun j ↦ by
    simp only [f, mul_div_assoc, ← Finset.sum_mul]; change WP * ((Q j).2 / M) = (WP / M) * (Q j).2
    ring
  refine ⟨f, fun i j ↦ div_nonneg (mul_nonneg (hP i) (hQ j)) hM,
    fun i ↦ (hrow i).le.trans (mul_le_of_le_one_right (hP i) (hdiv (le_max_right WP WQ))),
    fun j ↦ (hcol j).le.trans (mul_le_of_le_one_left (hQ j) (hdiv (le_max_left WP WQ))), ?_⟩
  have htot : ∑ i : Fin m, ∑ j : Fin n, f i j = WP * WQ / M := by
    simp only [hrow, ← Finset.sum_mul]; change WP * (WQ / M) = WP * WQ / M; ring
  rw [htot]; change WP * WQ / M = min WP WQ
  by_cases hM0 : M = 0
  · simp [le_antisymm (hM0 ▸ le_max_left WP WQ) hWP, le_antisymm (hM0 ▸ le_max_right WP WQ) hWQ]
  · rcases le_total WP WQ with hle | hle
    · rw [show M = WQ from max_eq_right hle, min_eq_left hle,
        mul_div_cancel_right₀ WP (max_eq_right hle ▸ hM0)]
    · rw [show M = WP from max_eq_left hle, min_eq_right hle, mul_comm WP WQ,
        mul_div_cancel_right₀ WQ (max_eq_left hle ▸ hM0)]

/-- Nonnegativity of `emdDist` for nonnegative signatures. -/
theorem emdDist_nonneg {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    (hP : ∀ i, 0 ≤ (P i).2) (hQ : ∀ j, 0 ≤ (Q j).2) : 0 ≤ emdDist P Q := by
  rw [emdDist_def]; obtain ⟨f₀, hf₀⟩ := exists_isEMDFlow_of_nonneg hP hQ
  exact le_csInf ⟨_, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, h⟩ ↦ h ▸ emdFlowCost_nonneg P Q hf.1

/-- Lower bound: `emdDist P Q ≤ emdFlowCost P Q f` for every feasible flow `f`. -/
theorem emdDist_le_emdFlowCost {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    {f : Fin m → Fin n → ℝ} (hf : IsEMDFlow P Q f) : emdDist P Q ≤ emdFlowCost P Q f := by
  rw [emdDist_def]
  exact csInf_le ⟨0, fun _ ⟨g, hg, h⟩ ↦ h ▸ emdFlowCost_nonneg P Q hg.1⟩ ⟨f, hf, rfl⟩

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Attainment of the minimum cost in the EMD linear program by compactness on
`Fin m → Fin n → ℝ`. -/
theorem exists_isMin_emdFlowCost {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    (hP : ∀ i, 0 ≤ (P i).2) (hQ : ∀ j, 0 ≤ (Q j).2) :
    ∃ f : Fin m → Fin n → ℝ, IsEMDFlow P Q f ∧ emdFlowCost P Q f = emdDist P Q ∧
      ∀ g, IsEMDFlow P Q g → emdFlowCost P Q f ≤ emdFlowCost P Q g := by
  let W := min (∑ i : Fin m, (P i).2) (∑ j : Fin n, (Q j).2)
  obtain ⟨f₀, hf₀⟩ := exists_isEMDFlow_of_nonneg hP hQ
  by_cases hW0 : W = 0
  · have hcost : ∀ g, IsEMDFlow P Q g → emdFlowCost P Q g = 0 := fun g hg ↦ by
      simp [emdFlowCost_def, show ∑ i, ∑ j, g i j = 0 by simpa [W, hW0] using hg.2.2.2]
    have hemd := le_antisymm ((emdDist_le_emdFlowCost hf₀).trans_eq (hcost f₀ hf₀))
      (emdDist_nonneg hP hQ)
    exact ⟨f₀, hf₀, (hcost f₀ hf₀).trans hemd.symm, fun g hg ↦ by rw [hcost f₀ hf₀, hcost g hg]⟩
  · let S : Set (Fin m → Fin n → ℝ) := {f | IsEMDFlow P Q f}
    have hB : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin n ↦
        Set.Icc (0 : ℝ) W) := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hSB : S ⊆ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) W :=
      fun f hf i _ j _ ↦ ⟨hf.1 i j, ((Finset.single_le_sum (fun j' _ ↦ hf.1 i j')
        (Finset.mem_univ j)).trans (Finset.single_le_sum (fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ hf.1 i' j') (Finset.mem_univ i))).trans_eq hf.2.2.2⟩
    have hc : ∀ i j, Continuous (fun f : Fin m → Fin n → ℝ ↦ f i j) :=
      fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    have hS : IsClosed S := by
      rw [show S = (⋂ i, ⋂ j, {f | 0 ≤ f i j}) ∩ ((⋂ i, {f | ∑ j, f i j ≤ (P i).2}) ∩
          ((⋂ j, {f | ∑ i, f i j ≤ (Q j).2}) ∩ {f | ∑ i, ∑ j, f i j = W})) from by
        ext f; simp [S, IsEMDFlow, W]]
      exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le continuous_const (hc i j)).inter
        ((isClosed_iInter fun i ↦ isClosed_le (continuous_finset_sum' _ fun j _ ↦ hc i j)
          continuous_const).inter ((isClosed_iInter fun j ↦ isClosed_le
            (continuous_finset_sum' _ fun i _ ↦ hc i j) continuous_const).inter (isClosed_eq
              (continuous_finset_sum' _ fun i _ ↦ continuous_finset_sum' _ fun j _ ↦ hc i j)
              continuous_const)))
    let Φ : (Fin m → Fin n → ℝ) → ℝ :=
      fun f ↦ (∑ i : Fin m, ∑ j : Fin n, |(P i).1 - (Q j).1| * f i j) / W
    have hΦ : Continuous Φ := Continuous.div_const (continuous_finset_sum' _ fun i _ ↦
      continuous_finset_sum' _ fun j _ ↦ continuous_const.mul (hc i j)) W
    obtain ⟨f, hfS, hfmin⟩ :=
      (hB.of_isClosed_subset hS hSB).exists_isMinOn ⟨f₀, hf₀⟩ hΦ.continuousOn
    have hceq : ∀ g ∈ S, emdFlowCost P Q g = Φ g := fun g hg ↦ by
      have ht : ∑ i : Fin m, ∑ j : Fin n, g i j = W := hg.2.2.2
      simp only [emdFlowCost_def, Φ, ht]
    have hmin : ∀ g, IsEMDFlow P Q g → emdFlowCost P Q f ≤ emdFlowCost P Q g := fun g hg ↦ by
      rw [hceq f hfS, hceq g hg]; exact hfmin hg
    have hemd : emdFlowCost P Q f = emdDist P Q := le_antisymm
      (by rw [emdDist_def]; exact le_csInf ⟨_, f, hfS, rfl⟩ fun _ ⟨g, hg, h⟩ ↦ h ▸ hmin g hg)
      (emdDist_le_emdFlowCost hfS)
    exact ⟨f, hfS, hemd, hmin⟩

/-- Symmetry of the Earth Mover's Distance `EMD(P, Q) = EMD(Q, P)`. -/
theorem emdDist_symm {m n : ℕ} (P : Fin m → ℝ × ℝ) (Q : Fin n → ℝ × ℝ) :
    emdDist P Q = emdDist Q P := by
  simp only [emdDist_def]; congr 1; ext c
  exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨fun j i ↦ f i j, isEMDFlow_transpose hf,
      h ▸ emdFlowCost_transpose P Q f⟩,
    fun ⟨g, hg, h⟩ ↦ ⟨fun i j ↦ g j i, isEMDFlow_transpose hg,
      h ▸ emdFlowCost_transpose Q P g⟩⟩

/-- Vanishing self-distance `EMD(P, P) = 0` for any nonnegative signature `P`. -/
theorem emdDist_self {m : ℕ} {P : Fin m → ℝ × ℝ} (hP : ∀ i, 0 ≤ (P i).2) :
    emdDist P P = 0 := by
  let f : Fin m → Fin m → ℝ := fun i j ↦ if i = j then (P i).2 else 0
  have hf : IsEMDFlow P P f :=
    ⟨fun i j ↦ by dsimp [f]; split_ifs; exacts [hP i, le_rfl],
      fun i ↦ by simp [f], fun j ↦ by simp [f], by simp [f]⟩
  have hnum : ∑ i : Fin m, ∑ j : Fin m, |(P i).1 - (P j).1| * f i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      dsimp [f]; split_ifs with hij <;> simp [hij]
  exact le_antisymm
    ((emdDist_le_emdFlowCost hf).trans_eq (by rw [emdFlowCost_def, hnum, zero_div]))
    (emdDist_nonneg hP hP)

/-- Triangle inequality for `emdDist` across three signatures `P, Q, R` sharing equal positive
total weight, via finite transport gluing through `Q`. -/
theorem emdDist_triangle {m n p : ℕ}
    {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ} {R : Fin p → ℝ × ℝ}
    (hP : ∀ i, 0 ≤ (P i).2) (hQ : ∀ j, 0 ≤ (Q j).2) (hR : ∀ k, 0 ≤ (R k).2)
    (hPQ : ∑ i : Fin m, (P i).2 = ∑ j : Fin n, (Q j).2)
    (hQR : ∑ j : Fin n, (Q j).2 = ∑ k : Fin p, (R k).2)
    (hpos : 0 < ∑ i : Fin m, (P i).2) :
    emdDist P R ≤ emdDist P Q + emdDist Q R := by
  let W := ∑ i : Fin m, (P i).2
  obtain ⟨f, hf, hf_eq, _⟩ := exists_isMin_emdFlowCost hP hQ
  obtain ⟨g, hg, hg_eq, _⟩ := exists_isMin_emdFlowCost hQ hR
  have hf_col := isEMDFlow_col_sum_eq_of_le hf hPQ.ge
  have hf_row := isEMDFlow_row_sum_eq_of_le hf hPQ.le
  have hg_row := isEMDFlow_row_sum_eq_of_le hg hQR.le
  have hg_col := isEMDFlow_col_sum_eq_of_le hg hQR.ge
  have h_row_glue : ∀ i j, (∑ k : Fin p, f i j * g j k / (Q j).2) = f i j := fun i j ↦ by
    rw [show ∑ k : Fin p, f i j * g j k / (Q j).2 = (f i j / (Q j).2) * (Q j).2 by
      rw [← hg_row j, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    by_cases hj : (Q j).2 = 0
    · rw [hj, (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hf.1 i' j).mp
        (hj ▸ hf_col j) i (Finset.mem_univ i), zero_div, zero_mul]
    · exact div_mul_cancel₀ _ hj
  have h_col_glue : ∀ j k, (∑ i : Fin m, f i j * g j k / (Q j).2) = g j k := fun j k ↦ by
    rw [show ∑ i : Fin m, f i j * g j k / (Q j).2 = ((Q j).2 / (Q j).2) * g j k by
      rw [← hf_col j, Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    by_cases hj : (Q j).2 = 0
    · rw [hj, (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hg.1 j k').mp
        (hj ▸ hg_row j) k (Finset.mem_univ k), zero_div, zero_mul]
    · rw [div_self hj, one_mul]
  let h : Fin m → Fin p → ℝ := fun i k ↦ ∑ j : Fin n, f i j * g j k / (Q j).2
  have h_flow : IsEMDFlow P R h := ⟨fun i k ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (mul_nonneg (hf.1 i j) (hg.1 j k)) (hQ j),
    fun i ↦ by dsimp [h]; rw [Finset.sum_comm]; simp_rw [h_row_glue i, hf_row i]; exact le_rfl,
    fun k ↦ by dsimp [h]; rw [Finset.sum_comm]; simp_rw [h_col_glue _ k, hg_col k]; exact le_rfl,
    by dsimp [h]; rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]; simp_rw [h_row_glue]
       exact hf.2.2.2.trans (by rw [hQR])⟩
  have hnum_le : ∑ i : Fin m, ∑ k : Fin p, |(P i).1 - (R k).1| * h i k ≤
      (∑ i : Fin m, ∑ j : Fin n, |(P i).1 - (Q j).1| * f i j) +
        ∑ j : Fin n, ∑ k : Fin p, |(Q j).1 - (R k).1| * g j k := by
    calc
      ∑ i : Fin m, ∑ k : Fin p, |(P i).1 - (R k).1| * h i k
        = ∑ i : Fin m, ∑ k : Fin p, ∑ j : Fin n,
            |(P i).1 - (R k).1| * (f i j * g j k / (Q j).2) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin m, ∑ k : Fin p, ∑ j : Fin n,
            (|(P i).1 - (Q j).1| + |(Q j).1 - (R k).1|) * (f i j * g j k / (Q j).2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (abs_sub_le (P i).1 (Q j).1 (R k).1)
              (div_nonneg (mul_nonneg (hf.1 i j) (hg.1 j k)) (hQ j))
      _ = (∑ i : Fin m, ∑ j : Fin n, |(P i).1 - (Q j).1| * f i j) +
            ∑ j : Fin n, ∑ k : Fin p, |(Q j).1 - (R k).1| * g j k := by
          simp only [add_mul, Finset.sum_add_distrib]; congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, h_row_glue i j]
          · rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              rw [← Finset.mul_sum, h_col_glue j k]
  have htf : ∑ i, ∑ j, f i j = W := by rw [hf.2.2.2, ← hPQ, min_self]
  have htg : ∑ j, ∑ k, g j k = W := by rw [hg.2.2.2, ← hQR, ← hPQ, min_self]
  have hth : ∑ i, ∑ k, h i k = W := by rw [h_flow.2.2.2, ← hPQ.trans hQR, min_self]
  calc
    emdDist P R ≤ emdFlowCost P R h := emdDist_le_emdFlowCost h_flow
    _ ≤ ((∑ i, ∑ j, |(P i).1 - (Q j).1| * f i j) + ∑ j, ∑ k, |(Q j).1 - (R k).1| * g j k) / W := by
        rw [emdFlowCost_def, hth]; exact div_le_div_of_nonneg_right hnum_le hpos.le
    _ = emdDist P Q + emdDist Q R := by
        rw [← hf_eq, ← hg_eq, emdFlowCost_def, emdFlowCost_def, htf, htg, add_div]

/-- Characterization of zero Earth Mover's Distance between two signatures of equal positive total
weight: `emdDist P Q = 0` iff for every location `x : ℝ`, the total cluster weight at `x` in `P`
equals that in `Q` (Rubner et al., 2000, Theorem 1). -/
theorem emdDist_eq_zero_iff {m n : ℕ} {P : Fin m → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    (hP : ∀ i, 0 ≤ (P i).2) (hQ : ∀ j, 0 ≤ (Q j).2)
    (hW : ∑ i : Fin m, (P i).2 = ∑ j : Fin n, (Q j).2)
    (hpos : 0 < ∑ i : Fin m, (P i).2) :
    emdDist P Q = 0 ↔
      ∀ x : ℝ, (∑ i : Fin m, if (P i).1 = x then (P i).2 else 0) =
        ∑ j : Fin n, if (Q j).1 = x then (Q j).2 else 0 := by
  constructor
  · intro hemd x
    obtain ⟨f, hf, hf_eq, _⟩ := exists_isMin_emdFlowCost hP hQ
    have htot : ∑ i : Fin m, ∑ j : Fin n, f i j = ∑ i : Fin m, (P i).2 := by
      rw [hf.2.2.2, ← hW, min_self]
    have hnum0 : ∑ i : Fin m, ∑ j : Fin n, |(P i).1 - (Q j).1| * f i j = 0 := by
      have hc := hf_eq.trans hemd; rw [emdFlowCost_def, htot] at hc
      exact (div_eq_zero_iff.mp hc).resolve_right hpos.ne'
    have hdiag : ∀ i j, (P i).1 ≠ (Q j).1 → f i j = 0 := fun i j hne ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (abs_nonneg _) (hf.1 i j')).mp ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ mul_nonneg (abs_nonneg _) (hf.1 i' j')).mp
          hnum0 i (Finset.mem_univ i)) j (Finset.mem_univ j))).resolve_left
        (abs_ne_zero.mpr (sub_ne_zero.mpr hne))
    have hrow := isEMDFlow_row_sum_eq_of_le hf hW.le
    have hcol := isEMDFlow_col_sum_eq_of_le hf hW.ge
    have hswap : ∀ i j,
        (if (P i).1 = x then f i j else 0) = if (Q j).1 = x then f i j else 0 := fun i j ↦ by
      by_cases h1 : (P i).1 = x <;> by_cases h2 : (Q j).1 = x
      · simp [h1, h2]
      · simp [h1, h2, hdiag i j (h1.symm ▸ Ne.symm h2)]
      · simp [h1, h2, hdiag i j (h2.symm ▸ h1)]
      · simp [h1, h2]
    calc
      (∑ i : Fin m, if (P i).1 = x then (P i).2 else 0)
        = ∑ i : Fin m, ∑ j : Fin n, if (P i).1 = x then f i j else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [hrow i]
      _ = ∑ j : Fin n, ∑ i : Fin m, if (Q j).1 = x then f i j else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hswap i j
      _ = ∑ j : Fin n, if (Q j).1 = x then (Q j).2 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [hcol j]
  · intro hmeas
    let wP : ℝ → ℝ := fun x ↦ ∑ i : Fin m, if (P i).1 = x then (P i).2 else 0
    have hwP : ∀ x, 0 ≤ wP x := fun x ↦
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hP i; exact le_rfl]
    let f : Fin m → Fin n → ℝ := fun i j ↦
      if (P i).1 = (Q j).1 then (P i).2 * (Q j).2 / wP (P i).1 else 0
    have hf_row : ∀ i : Fin m, ∑ j : Fin n, f i j = (P i).2 := fun i ↦ by
      have hs : ∑ j : Fin n, f i j =
          ((P i).2 / wP (P i).1) * ∑ j : Fin n, if (Q j).1 = (P i).1 then (Q j).2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [f]; by_cases hij : (P i).1 = (Q j).1
        · simp [hij, mul_div_right_comm]
        · simp [hij, Ne.symm hij]
      rw [hs, ← hmeas (P i).1]
      by_cases hw0 : wP (P i).1 = 0
      · have hle : (P i).2 ≤ wP (P i).1 := by
          simpa [wP] using Finset.single_le_sum (fun i' _ ↦
            show 0 ≤ if (P i').1 = (P i).1 then (P i').2 else 0 by
              split_ifs <;> [exact hP i'; exact le_rfl]) (Finset.mem_univ i)
        rw [hw0, le_antisymm (hle.trans_eq hw0) (hP i), zero_div, zero_mul]
      · exact div_mul_cancel₀ _ hw0
    have hf_col : ∀ j : Fin n, ∑ i : Fin m, f i j = (Q j).2 := fun j ↦ by
      have hs : ∑ i : Fin m, f i j = wP (Q j).1 * ((Q j).2 / wP (Q j).1) := by
        dsimp only [wP]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [f]; by_cases hij : (P i).1 = (Q j).1
        · simp [hij]; ring
        · simp [hij]
      rw [hs]; by_cases hw0 : wP (Q j).1 = 0
      · have hle : (Q j).2 ≤ wP (Q j).1 := by
          simpa [wP, ← hmeas (Q j).1] using Finset.single_le_sum (fun j' _ ↦
            show 0 ≤ if (Q j').1 = (Q j).1 then (Q j').2 else 0 by
              split_ifs <;> [exact hQ j'; exact le_rfl]) (Finset.mem_univ j)
        rw [hw0, le_antisymm (hle.trans_eq hw0) (hQ j), zero_mul]
      · exact mul_div_cancel₀ _ hw0
    have hf_flow : IsEMDFlow P Q f := ⟨fun i j ↦ by
      dsimp [f]; split_ifs
      · exact div_nonneg (mul_nonneg (hP i) (hQ j)) (hwP (P i).1)
      · exact le_rfl,
      fun i ↦ (hf_row i).le, fun j ↦ (hf_col j).le, by simp_rw [hf_row, ← hW, min_self]⟩
    have hnum : ∑ i : Fin m, ∑ j : Fin n, |(P i).1 - (Q j).1| * f i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        dsimp [f]; split_ifs with hij <;> simp [hij]
    exact le_antisymm
      ((emdDist_le_emdFlowCost hf_flow).trans_eq (by rw [emdFlowCost_def, hnum, zero_div]))
      (emdDist_nonneg hP hQ)

private theorem strictMono_eq_of_range_eq {m : ℕ} {a b : Fin m → ℝ}
    (ha : StrictMono a) (hb : StrictMono b) (hr : Set.range a = Set.range b) : a = b := by
  have hpoint : ∀ k : ℕ, ∀ (hk : k < m), a ⟨k, hk⟩ = b ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; refine le_antisymm ?_ ?_
      · obtain ⟨i, hi⟩ := hr.symm ▸ Set.mem_range_self (f := b) ⟨k, hk⟩
        have hki : k ≤ (i : ℕ) := by
          by_contra hlt; push Not at hlt
          have := ih (i : ℕ) hlt i.isLt; linarith [hb (show i < ⟨k, hk⟩ from hlt)]
        exact (ha.monotone hki).trans_eq hi
      · obtain ⟨j, hj⟩ := hr ▸ Set.mem_range_self (f := a) ⟨k, hk⟩
        have hkj : k ≤ (j : ℕ) := by
          by_contra hlt; push Not at hlt
          have := ih (j : ℕ) hlt j.isLt; linarith [ha (show j < ⟨k, hk⟩ from hlt)]
        exact (hb.monotone hkj).trans_eq hj
  exact funext fun i ↦ hpoint (i : ℕ) i.isLt

/-- For equal-length signatures with strictly positive weights, strictly increasing
representatives, and equal total weight, `emdDist P Q = 0` iff `P = Q`
(Rubner et al., 2000, Theorem 1). -/
theorem emdDist_eq_zero_iff_of_strictMono {m : ℕ} {P Q : Fin m → ℝ × ℝ}
    (hP_pos : ∀ i, 0 < (P i).2) (hQ_pos : ∀ i, 0 < (Q i).2)
    (hP_mono : StrictMono (fun i ↦ (P i).1)) (hQ_mono : StrictMono (fun i ↦ (Q i).1))
    (hW : ∑ i : Fin m, (P i).2 = ∑ i : Fin m, (Q i).2) :
    emdDist P Q = 0 ↔ P = Q := by
  by_cases hm : m = 0
  · subst hm; refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
    have hf₀ : IsEMDFlow P Q (fun i ↦ Fin.elim0 i) :=
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, by simp⟩
    exact le_antisymm ((emdDist_le_emdFlowCost hf₀).trans_eq (by simp [emdFlowCost_def]))
      (emdDist_nonneg (fun i ↦ (hP_pos i).le) (fun i ↦ (hQ_pos i).le))
  · have hpos : 0 < ∑ i : Fin m, (P i).2 :=
      Finset.sum_pos (fun i _ ↦ hP_pos i) ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    rw [emdDist_eq_zero_iff (fun i ↦ (hP_pos i).le) (fun i ↦ (hQ_pos i).le) hW hpos]
    refine ⟨fun hmeas ↦ ?_, by rintro rfl _; rfl⟩
    have h_eval : ∀ (R : Fin m → ℝ × ℝ), StrictMono (fun i ↦ (R i).1) → ∀ i : Fin m,
        (∑ i' : Fin m, if (R i').1 = (R i).1 then (R i').2 else 0) = (R i).2 :=
      fun R hR i ↦ Finset.sum_eq_single i
        (fun i' _ hne ↦ by simp [show (R i').1 ≠ (R i).1 from fun h ↦ hne (hR.injective h)])
        (fun hmem ↦ (hmem (Finset.mem_univ i)).elim) |>.trans (by simp)
    have hsub : ∀ {A B : Fin m → ℝ × ℝ}, (∀ i, 0 < (A i).2) →
        StrictMono (fun i ↦ (A i).1) →
        (∀ x, (∑ i, if (A i).1 = x then (A i).2 else 0) =
          ∑ j, if (B j).1 = x then (B j).2 else 0) →
        Set.range (fun i ↦ (A i).1) ⊆ Set.range (fun j ↦ (B j).1) := by
      rintro A B hA_pos hA_mono hAB _ ⟨i, rfl⟩
      have hpos' : 0 < ∑ j : Fin m, if (B j).1 = (A i).1 then (B j).2 else 0 := by
        rw [← hAB (A i).1, h_eval A hA_mono i]; exact hA_pos i
      by_contra hnot
      have h0 : (∑ j : Fin m, if (B j).1 = (A i).1 then (B j).2 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [show (B j).1 ≠ (A i).1 from fun h ↦ hnot ⟨j, h⟩]
      linarith
    have hrep := strictMono_eq_of_range_eq hP_mono hQ_mono <| Set.Subset.antisymm
      (hsub hP_pos hP_mono hmeas) (hsub hQ_pos hQ_mono fun x ↦ (hmeas x).symm)
    ext i
    · exact congr_fun hrep i
    · have hw := hmeas (P i).1; rw [h_eval P hP_mono i] at hw
      rw [hw]; simp_rw [congr_fun hrep i]; exact h_eval Q hQ_mono i

end EarthMoversDistance

section HistogramPseudometric

/-- The histogram Earth Mover's Distance `fun ρ₁ ρ₂ ↦ emdDist (densityHistogram ρ₁)
(densityHistogram ρ₂)` satisfies nonnegativity, self-zero, symmetry, and the triangle inequality
on nonnegative `N × N` grids (`N > 0`, `n_b > 0`). -/
theorem grid_histogram_emdDist_pseudometric {N n_b : ℕ} [NeZero N] [NeZero n_b] :
    (∀ ρ₁ ρ₂ : Fin N → Fin N → ℝ,
      0 ≤ emdDist (densityHistogram (n_b := n_b) ρ₁) (densityHistogram (n_b := n_b) ρ₂)) ∧
    (∀ ρ : Fin N → Fin N → ℝ,
      emdDist (densityHistogram (n_b := n_b) ρ) (densityHistogram (n_b := n_b) ρ) = 0) ∧
    (∀ ρ₁ ρ₂ : Fin N → Fin N → ℝ,
      emdDist (densityHistogram (n_b := n_b) ρ₁) (densityHistogram (n_b := n_b) ρ₂) =
        emdDist (densityHistogram (n_b := n_b) ρ₂) (densityHistogram (n_b := n_b) ρ₁)) ∧
    (∀ ρ₁ ρ₂ ρ₃ : Fin N → Fin N → ℝ,
      (∀ i j, 0 ≤ ρ₁ i j) → (∀ i j, 0 ≤ ρ₂ i j) → (∀ i j, 0 ≤ ρ₃ i j) →
      emdDist (densityHistogram (n_b := n_b) ρ₁) (densityHistogram (n_b := n_b) ρ₃) ≤
        emdDist (densityHistogram (n_b := n_b) ρ₁) (densityHistogram (n_b := n_b) ρ₂) +
          emdDist (densityHistogram (n_b := n_b) ρ₂) (densityHistogram (n_b := n_b) ρ₃)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N); positivity
  refine ⟨fun ρ₁ ρ₂ ↦ emdDist_nonneg
      (densityHistogram_weight_nonneg ρ₁) (densityHistogram_weight_nonneg ρ₂),
    fun ρ ↦ emdDist_self (densityHistogram_weight_nonneg ρ),
    fun ρ₁ ρ₂ ↦ emdDist_symm _ _, fun ρ₁ ρ₂ ρ₃ h₁ h₂ h₃ ↦ emdDist_triangle
      (densityHistogram_weight_nonneg ρ₁) (densityHistogram_weight_nonneg ρ₂)
      (densityHistogram_weight_nonneg ρ₃)
      (by rw [densityHistogram_sum_weights h₁, densityHistogram_sum_weights h₂])
      (by rw [densityHistogram_sum_weights h₂, densityHistogram_sum_weights h₃])
      (by rw [densityHistogram_sum_weights h₁]; exact hN_pos)⟩

/-- Two distinct nonnegative `2 × 2` density distributions can share the exact same density
histogram and thus have zero histogram EMD, confirming that histogram EMD is strictly a
pseudometric on density grids (`main.tex:875`). -/
theorem exists_ne_grid_histogram_emdDist_eq_zero (n_b : ℕ) :
    ∃ ρ₁ ρ₂ : Fin 2 → Fin 2 → ℝ,
      (∀ i j, 0 ≤ ρ₁ i j) ∧ (∀ i j, 0 ≤ ρ₂ i j) ∧ ρ₁ ≠ ρ₂ ∧
        emdDist (densityHistogram (n_b := n_b) ρ₁) (densityHistogram (n_b := n_b) ρ₂) = 0 := by
  let ρ₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let ρ₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦ ρ₁ j i
  have h₁ : ∀ i j, 0 ≤ ρ₁ i j := fun i j ↦ by dsimp [ρ₁]; split_ifs <;> norm_num
  have hne : ρ₁ ≠ ρ₂ := fun heq ↦ by simpa [ρ₁, ρ₂] using congr_fun (congr_fun heq 0) 1
  exact ⟨ρ₁, ρ₂, h₁, fun i j ↦ h₁ j i, hne, by
    rw [densityHistogram_transpose ρ₁]; exact emdDist_self (densityHistogram_weight_nonneg ρ₁)⟩

/-- Three nonnegative `2 × 2` density distributions whose closed-interval signatures
`\eqref{signatures}` violate the EMD triangle inequality due to boundary double-counting at
`p₁ = 1`. -/
theorem exists_triangle_fail_grid_densitySignature :
    ∃ ρ₁ ρ₂ ρ₃ : Fin 2 → Fin 2 → ℝ,
      (∀ i j, 0 ≤ ρ₁ i j) ∧ (∀ i j, 0 ≤ ρ₂ i j) ∧ (∀ i j, 0 ≤ ρ₃ i j) ∧
        emdDist (densitySignature (n_b := 2) ρ₁) (densitySignature (n_b := 2) ρ₂) +
          emdDist (densitySignature (n_b := 2) ρ₂) (densitySignature (n_b := 2) ρ₃) <
          emdDist (densitySignature (n_b := 2) ρ₁) (densitySignature (n_b := 2) ρ₃) := by
  let ρ₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then 2 else 0
  let ρ₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
  let ρ₃ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then 4 else 0
  let P₁ := densitySignature (n_b := 2) ρ₁
  let P₂ := densitySignature (n_b := 2) ρ₂
  let P₃ := densitySignature (n_b := 2) ρ₃
  have hm₁ : gridMax ρ₁ = 2 := le_antisymm
    (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ₁])
    (by simpa [ρ₁] using le_gridMax ρ₁ 1 1)
  have hm₂ : gridMax ρ₂ = 2 := le_antisymm
    (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ₂])
    (by simpa [ρ₂] using le_gridMax ρ₂ 1 1)
  have hm₃ : gridMax ρ₃ = 4 := le_antisymm
    (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ₃])
    (by simpa [ρ₃] using le_gridMax ρ₃ 1 1)
  have hP₁ : P₁ 0 = (1, 3) ∧ P₁ 1 = (2, 1) := by
    constructor <;> ext <;>
      simp only [P₁, densitySignature, hm₁, binEndpoint_def, Fin.sum_univ_two, ρ₁, Fin.isValue] <;>
      norm_num
  have hP₂ : P₂ 0 = (1, 3) ∧ P₂ 1 = (2, 4) := by
    constructor <;> ext <;>
      simp only [P₂, densitySignature, hm₂, binEndpoint_def, Fin.sum_univ_two, ρ₂, Fin.isValue] <;>
      norm_num
  have hP₃ : P₃ 0 = (2, 3) ∧ P₃ 1 = (4, 1) := by
    constructor <;> ext <;>
      simp only [P₃, densitySignature, hm₃, binEndpoint_def, Fin.sum_univ_two, ρ₃, Fin.isValue] <;>
      norm_num
  let f₁₂ : Fin 2 → Fin 2 → ℝ :=
    fun i j ↦ if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1 else 0
  have hf₁₂ : IsEMDFlow P₁ P₂ f₁₂ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [f₁₂], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [f₁₂, hP₁.1, hP₁.2]
    · intro j; fin_cases j <;> simp [f₁₂, hP₂.1, hP₂.2]
    · simp [f₁₂, Fin.sum_univ_two, hP₁.1, hP₁.2, hP₂.1, hP₂.2]
  have hd₁₂ : emdDist P₁ P₂ ≤ 0 := by
    refine (emdDist_le_emdFlowCost hf₁₂).trans_eq ?_
    simp [emdFlowCost_def, f₁₂, Fin.sum_univ_two, hP₁.1, hP₁.2, hP₂.1, hP₂.2]
  let f₂₃ : Fin 2 → Fin 2 → ℝ :=
    fun i j ↦ if i = 1 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1 else 0
  have hf₂₃ : IsEMDFlow P₂ P₃ f₂₃ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [f₂₃], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [f₂₃, Fin.sum_univ_two, hP₂.1, hP₂.2]; norm_num
    · intro j; fin_cases j <;> simp [f₂₃, hP₃.1, hP₃.2]
    · simp [f₂₃, Fin.sum_univ_two, hP₂.1, hP₂.2, hP₃.1, hP₃.2]
  have hd₂₃ : emdDist P₂ P₃ ≤ 1 / 2 := by
    refine (emdDist_le_emdFlowCost hf₂₃).trans_eq ?_
    simp [emdFlowCost_def, f₂₃, Fin.sum_univ_two, hP₂.2, hP₃.1, hP₃.2]
    norm_num
  have hP₁_nn : ∀ i, 0 ≤ (P₁ i).2 := fun i ↦ by fin_cases i <;> simp [hP₁.1, hP₁.2]
  have hP₃_nn : ∀ j, 0 ≤ (P₃ j).2 := fun j ↦ by fin_cases j <;> simp [hP₃.1, hP₃.2]
  obtain ⟨f₀, hf₀⟩ := exists_isEMDFlow_of_nonneg hP₁_nn hP₃_nn
  have hd₁₃ : (5 / 4 : ℝ) ≤ emdDist P₁ P₃ := by
    rw [emdDist_def]
    refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hW₁₃ : ∑ i : Fin 2, (P₁ i).2 = ∑ j : Fin 2, (P₃ j).2 := by
      simp [Fin.sum_univ_two, hP₁.1, hP₁.2, hP₃.1, hP₃.2]
    have hr0 := isEMDFlow_row_sum_eq_of_le hf hW₁₃.le 0
    have hr1 := isEMDFlow_row_sum_eq_of_le hf hW₁₃.le 1
    have hc1 := isEMDFlow_col_sum_eq_of_le hf hW₁₃.ge 1
    have htot := hf.2.2.2
    simp only [Fin.sum_univ_two, hP₁.1, hP₁.2, hP₃.1, hP₃.2] at hr0 hr1 hc1 htot
    norm_num at hr0 hr1 hc1 htot
    have hnum : f 0 0 + 3 * f 0 1 + 2 * f 1 1 = 5 := by linarith
    have hcost : emdFlowCost P₁ P₃ f = 5 / 4 := by
      rw [emdFlowCost_def]
      simp only [Fin.sum_univ_two, hP₁.1, hP₁.2, hP₃.1, hP₃.2]
      norm_num
      rw [hnum, htot]
    exact hcost.ge
  refine ⟨ρ₁, ρ₂, ρ₃,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ₁],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ₂],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ρ₃], ?_⟩
  linarith

end HistogramPseudometric

end Papers.arxiv_2206_00329
