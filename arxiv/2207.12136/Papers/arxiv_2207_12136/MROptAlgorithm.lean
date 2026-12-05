module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12136.MRFramework
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Finset.Interval

/-!
# The MR/OPT Multilevel Optimization Strategy

Formalization of Section 3 of Donat and López-Ureña, `arXiv:2207.12136`:
the MR/OPT approximation subspaces $\Xi_k$, auxiliary objective functions
$F_k$, sub-optimal iterate sequence $\{z^{L,k}\}_{k=0}^{L+1}$,
multiresolution detail invariance, monotonicity , and the nested affine subspace lemma.

## Main declarations

* `Papers.arxiv_2207_12136.mrOptApproxSpace`: the $k$-th level affine subspace $\Xi_k$.
* `Papers.arxiv_2207_12136.mrOptAuxObj`: the $k$-th level auxiliary objective $F_k$.
* `Papers.arxiv_2207_12136.mrOptIter`: the MR/OPT sub-optimal iterate sequence $z^{L,k}$.
* `Papers.arxiv_2207_12136.mrOptCoarseState`: the coarse state sequence $z_*^k$.
* `Papers.arxiv_2207_12136.IsMROptMinimizerSeq`: minimality of each step $\varepsilon_*^k$ for
  $F_k$.
* `Papers.arxiv_2207_12136.mrOptApproxSpace_subset_succ` and
  `Papers.arxiv_2207_12136.mrOptApproxSpace_eq_of_le`: Lemma .
* `Papers.arxiv_2207_12136.mrOptIter_antitone` and
  `Papers.arxiv_2207_12136.mrOptIter_last_isMin`: descent  and global
  optimality of $z^{L,L+1}$.

## Source correspondence

`MRoptimization_final.tex`:
* , , , :
  `mrOptIter`, `IsMROptMinimizerSeq`.
* : `mrOptApproxSpace`, `mrOptApproxSpace_eq_mrTransform_preimage`.
* : `mrOptAuxObj`.
* , , :
  `mrTransform_mrOptIter`, `detailMap_mrOptIter_eq`, `mrOptCoarseState_succ`.
* :
  `mrOptApproxSpace_subset_succ`, `mrOptApproxSpace_subset_of_le`,
  `mrOptApproxSpace_eq_of_le`.
*  and final Remark: `mrOptIter_isMinOn_approxSpace`,
  `mrOptIter_antitone`, `mrOptApproxSpace_top`, `mrOptIter_last_isMin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12136

section Definitions

variable (M : LinearMultiresolution) (L : ℕ)

/-- Affine approximation space `Ξ_k` around a base iterate `z` at resolution level `k ≤ L`: `{ z
+ P_k^L ε | ε ∈ ℝ^{N_k} }`. -/
def mrOptApproxSpace (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    Set (Fin (M.dim L) → ℝ) :=
  { w | ∃ ε : Fin (M.dim k) → ℝ, w = z + M.predIter k L hkL ε }

/-- Definitional unfolding of `mrOptApproxSpace`. -/
theorem mrOptApproxSpace_def (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    mrOptApproxSpace M L z k hkL =
      { w | ∃ ε : Fin (M.dim k) → ℝ, w = z + M.predIter k L hkL ε } := by
  rfl

/-- Membership characterization for `mrOptApproxSpace`. -/
@[simp, grind =]
theorem mem_mrOptApproxSpace_iff (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L)
    (w : Fin (M.dim L) → ℝ) :
    w ∈ mrOptApproxSpace M L z k hkL ↔
      ∃ ε : Fin (M.dim k) → ℝ, w = z + M.predIter k L hkL ε := Iff.rfl

/-- Base point `z` always lies in `mrOptApproxSpace M L z k hkL`. -/
theorem self_mem_mrOptApproxSpace (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    z ∈ mrOptApproxSpace M L z k hkL :=
  ⟨0, by simp⟩

/-- At the finest level `k = L`, the approximation space equals the entire ambient space. -/
@[simp]
theorem mrOptApproxSpace_top (z : Fin (M.dim L) → ℝ) :
    mrOptApproxSpace M L z L le_rfl = Set.univ := by
  ext w
  simp only [mem_mrOptApproxSpace_iff, LinearMultiresolution.predIter_self,
    ContinuousLinearMap.id_apply, Set.mem_univ, iff_true]
  exact ⟨w - z, by abel⟩

/-- Auxiliary `k`-th level objective function:
`F_k(ε) := F (z + P_k^L ε)`. -/
noncomputable def mrOptAuxObj (F : (Fin (M.dim L) → ℝ) → ℝ) (z : Fin (M.dim L) → ℝ)
    (k : ℕ) (hkL : k ≤ L) (ε : Fin (M.dim k) → ℝ) : ℝ :=
  F (z + M.predIter k L hkL ε)

/-- Definitional unfolding of `mrOptAuxObj`. -/
theorem mrOptAuxObj_def (F : (Fin (M.dim L) → ℝ) → ℝ) (z : Fin (M.dim L) → ℝ) (k : ℕ)
    (hkL : k ≤ L) :
    mrOptAuxObj M L F z k hkL = fun ε ↦ F (z + M.predIter k L hkL ε) := by
  rfl

/-- Pointwise evaluation of `mrOptAuxObj`. -/
@[simp, grind =]
theorem mrOptAuxObj_apply (F : (Fin (M.dim L) → ℝ) → ℝ) (z : Fin (M.dim L) → ℝ) (k : ℕ)
    (hkL : k ≤ L) (ε : Fin (M.dim k) → ℝ) :
    mrOptAuxObj M L F z k hkL ε = F (z + M.predIter k L hkL ε) := by
  rfl

/-- MR/OPT sub-optimal iterate sequence `z^{L,k}` for `0 ≤ k ≤ L + 1` given initial guess
`zBar = z^{L,0}` and per-level step perturbations `step k hkL : ℝ^{N_k}`. -/
noncomputable def mrOptIter (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) :
    ℕ → Fin (M.dim L) → ℝ
  | 0 => zBar
  | k + 1 =>
    if hkL : k ≤ L then
      mrOptIter zBar step k + M.predIter k L hkL (step k hkL)
    else
      mrOptIter zBar step k

/-- Base case `z^{L,0} = zBar`. -/
@[simp, grind =]
theorem mrOptIter_zero (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) :
    mrOptIter M L zBar step 0 = zBar := by
  rfl

/-- Recurrence `z^{L,k+1} = z^{L,k} + P_k^L ε_*^k` for `k ≤ L`. -/
@[simp]
theorem mrOptIter_succ (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {k : ℕ} (hkL : k ≤ L) :
    mrOptIter M L zBar step (k + 1) =
      mrOptIter M L zBar step k + M.predIter k L hkL (step k hkL) := by
  simp [mrOptIter, hkL]

/-- Coarse state sequence `z_*^k := D_L^k z^{L,k}` for `k ≤ L`. -/
noncomputable def mrOptCoarseState (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    Fin (M.dim k) → ℝ :=
  M.decimIter k L hkL (mrOptIter M L zBar step k)

/-- Definitional unfolding of `mrOptCoarseState`. -/
theorem mrOptCoarseState_def (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    mrOptCoarseState M L zBar step k hkL =
      M.decimIter k L hkL (mrOptIter M L zBar step k) := by
  rfl

/-- Equivalence between `M_{k,L}` representation and `mrOptApproxSpace`. -/
theorem mrTransform_mrOptIter (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {k : ℕ} (hkL : k ≤ L) :
    M.mrTransform k L hkL (mrOptIter M L zBar step k) =
      (mrOptCoarseState M L zBar step k hkL,
        fun r ↦ (M.mrTransform k L hkL zBar).2 r) := by
  induction k with
  | zero =>
    apply Prod.ext
    · simp only [LinearMultiresolution.mrTransform_fst, mrOptCoarseState_def, mrOptIter_zero]
    · funext r; rfl
  | succ k ih =>
    have hkL' : k ≤ L := Nat.le_of_succ_le hkL
    have hpred :
        M.predIter k L hkL' (step k hkL') =
          M.predIter (k + 1) L hkL (M.pred k (step k hkL')) := by
      rw [← M.predIter_succ k, M.predIter_predIter k.le_succ hkL]
    rw [mrOptIter_succ M L zBar step hkL', hpred,
      M.mrTransform_add_predIter (k + 1) L hkL (mrOptIter M L zBar step k)
        (M.pred k (step k hkL'))]
    have ih' := ih hkL'
    apply Prod.ext
    · simp only [LinearMultiresolution.mrTransform_fst, mrOptCoarseState_def,
        mrOptIter_succ M L zBar step hkL', hpred, map_add, M.decimIter_predIter]
    · funext r
      simp only [LinearMultiresolution.mrTransform_snd]
      have hmem : r.1 ∈ Finset.Ico k L := by
        have := Finset.mem_Ico.mp r.2
        exact Finset.mem_Ico.mpr ⟨Nat.le_of_succ_le this.1, this.2⟩
      have h_ih := congrArg (fun p : M.MRCoeffs k L ↦ p.2 ⟨r.1, hmem⟩) ih'
      simpa only [LinearMultiresolution.mrTransform_snd] using h_ih

/-- Detail invariance along MR/OPT iterates:
for `k ≤ r < L`, `d^r(z^{L,k}) = d^r(zBar)`. -/
theorem detailMap_mrOptIter_eq (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {k r : ℕ}
    (hkr : k ≤ r) (hrL : r + 1 ≤ L) :
    M.detailMap r L hrL (mrOptIter M L zBar step k) = M.detailMap r L hrL zBar := by
  have hkL : k ≤ L := hkr.trans (Nat.le_of_succ_le hrL)
  have h := congrArg (fun p : M.MRCoeffs k L ↦ p.2 ⟨r, Finset.mem_Ico.mpr ⟨hkr, hrL⟩⟩)
    (mrTransform_mrOptIter M L zBar step hkL)
  simpa only [LinearMultiresolution.mrTransform_snd] using h

/-- Exact coarse-state recurrence:
`z_*^{k+1} = M_{k,k+1}^{-1} (z_*^k, \bar{d}^k) + P_k^{k+1} \varepsilon_*^k`. -/
theorem mrOptCoarseState_succ (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {k : ℕ} (hkL : k + 1 ≤ L) :
    mrOptCoarseState M L zBar step (k + 1) hkL =
      (M.mrTransform k (k + 1) k.le_succ).symm
        (mrOptCoarseState M L zBar step k (Nat.le_of_succ_le hkL),
          fun r ↦ M.detailMap r.1 L
            ((Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2).trans hkL) zBar) +
        M.pred k (step k (Nat.le_of_succ_le hkL)) := by
  have hkL' : k ≤ L := Nat.le_of_succ_le hkL
  rw [mrOptCoarseState_def, mrOptIter_succ M L zBar step hkL', map_add]
  have hpred :
      M.decimIter (k + 1) L hkL (M.predIter k L hkL' (step k hkL')) =
        M.pred k (step k hkL') := by
    rw [← M.predIter_predIter k.le_succ hkL (step k hkL'), M.decimIter_predIter hkL,
      M.predIter_succ]
  rw [hpred]
  congr 1
  apply (M.mrTransform k (k + 1) k.le_succ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · simp only [LinearMultiresolution.mrTransform_fst, M.decimIter_decimIter k.le_succ hkL]
    rfl
  · funext i
    simp only [LinearMultiresolution.mrTransform_snd]
    rw [M.detailMap_decimIter (Nat.succ_le_of_lt (Finset.mem_Ico.mp i.2).2) hkL]
    exact detailMap_mrOptIter_eq M L zBar step (Finset.mem_Ico.mp i.2).1
      ((Nat.succ_le_of_lt (Finset.mem_Ico.mp i.2).2).trans hkL)

/-- Explicit multiresolution preimage characterization of `mrOptApproxSpace`:
`w ∈ Ξ_k ↔ M_{k,L} w = (z_*^k + ε, \bar{d}^k, ..., \bar{d}^{L-1})` for some `ε`. -/
theorem mem_mrOptApproxSpace_iff_mrTransform (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {k : ℕ} (hkL : k ≤ L)
    (w : Fin (M.dim L) → ℝ) :
    w ∈ mrOptApproxSpace M L (mrOptIter M L zBar step k) k hkL ↔
      ∃ ε : Fin (M.dim k) → ℝ,
        w = (M.mrTransform k L hkL).symm
          (mrOptCoarseState M L zBar step k hkL + ε,
            fun r ↦ (M.mrTransform k L hkL zBar).2 r) := by
  rw [mem_mrOptApproxSpace_iff]
  refine exists_congr fun ε ↦ ?_
  constructor
  · intro hw
    apply (M.mrTransform k L hkL).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hw, M.mrTransform_add_predIter,
      mrTransform_mrOptIter]
  · intro hw
    have h1 := congrArg (M.mrTransform k L hkL) hw
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    apply (M.mrTransform k L hkL).injective
    rw [M.mrTransform_add_predIter, mrTransform_mrOptIter, h1]

/-- **Lemma (, part 1, )**:
`Ξ_k ⊆ Ξ_{k+1}` for all `0 ≤ k < L`. -/
theorem mrOptApproxSpace_subset_succ (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {k : ℕ} (hkL : k + 1 ≤ L) :
    mrOptApproxSpace M L (mrOptIter M L zBar step k) k (Nat.le_of_succ_le hkL) ⊆
      mrOptApproxSpace M L (mrOptIter M L zBar step (k + 1)) (k + 1) hkL := by
  intro w hw
  obtain ⟨ε, rfl⟩ := hw
  refine ⟨M.pred k (ε - step k (Nat.le_of_succ_le hkL)), ?_⟩
  rw [mrOptIter_succ M L zBar step (Nat.le_of_succ_le hkL), map_sub, map_sub,
    ← M.predIter_succ k, M.predIter_predIter k.le_succ hkL,
    M.predIter_predIter k.le_succ hkL]
  abel

/-- Transitivity of nested MR/OPT subspaces: `Ξ_ℓ ⊆ Ξ_k` for `0 ≤ ℓ ≤ k ≤ L`. -/
theorem mrOptApproxSpace_subset_of_le (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L) :
    mrOptApproxSpace M L (mrOptIter M L zBar step ℓ) ℓ (hℓk.trans hkL) ⊆
      mrOptApproxSpace M L (mrOptIter M L zBar step k) k hkL := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    exact Set.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hkL)).trans
        (mrOptApproxSpace_subset_succ M L zBar step hkL)

/-- **Lemma (, part 2, )**:
for every `0 ≤ ℓ ≤ k ≤ L`, `Ξ_k` is equally centered at `z^{L,ℓ}`:
`Ξ_k = { z^{L,ℓ} + P_k^L ε | ε ∈ ℝ^{N_k} }`. -/
theorem mrOptApproxSpace_eq_of_le (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L) :
    mrOptApproxSpace M L (mrOptIter M L zBar step k) k hkL =
      mrOptApproxSpace M L (mrOptIter M L zBar step ℓ) k hkL := by
  have hmem : mrOptIter M L zBar step ℓ ∈
      mrOptApproxSpace M L (mrOptIter M L zBar step k) k hkL :=
    mrOptApproxSpace_subset_of_le M L zBar step hℓk hkL
      (self_mem_mrOptApproxSpace M L (mrOptIter M L zBar step ℓ) ℓ (hℓk.trans hkL))
  obtain ⟨δ, hδ⟩ := hmem
  ext w
  simp only [mem_mrOptApproxSpace_iff]
  constructor
  · rintro ⟨ε, rfl⟩
    refine ⟨ε - δ, ?_⟩
    rw [hδ, map_sub]
    abel
  · rintro ⟨ε, rfl⟩
    refine ⟨δ + ε, ?_⟩
    rw [hδ, map_add]
    abel

/-- Every earlier iterate `z^{L,ℓ}` (`ℓ ≤ k`) is separated from `z^{L,k}` by an explicit
prediction `P_k^L ε_ℓ^k`. -/
theorem exists_predIter_eq_mrOptIter_sub (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L) :
    ∃ ε : Fin (M.dim k) → ℝ,
      mrOptIter M L zBar step ℓ = mrOptIter M L zBar step k + M.predIter k L hkL ε :=
  mrOptApproxSpace_subset_of_le M L zBar step hℓk hkL
    (self_mem_mrOptApproxSpace M L (mrOptIter M L zBar step ℓ) ℓ (hℓk.trans hkL))

end Definitions

section Minimizers

variable (M : LinearMultiresolution) (L : ℕ)

/-- Predicate stating that `step` solves each `k`-th level auxiliary minimization problem: `step
k hkL ∈ argmin F_k`. -/
def IsMROptMinimizerSeq (F : (Fin (M.dim L) → ℝ) → ℝ) (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) : Prop :=
  ∀ (k : ℕ) (hkL : k ≤ L),
    IsMinOn (mrOptAuxObj M L F (mrOptIter M L zBar step k) k hkL) Set.univ (step k hkL)

/-- Definitional unfolding of `IsMROptMinimizerSeq`. -/
theorem isMROptMinimizerSeq_def (F : (Fin (M.dim L) → ℝ) → ℝ) (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) :
    IsMROptMinimizerSeq M L F zBar step ↔
      ∀ (k : ℕ) (hkL : k ≤ L),
        IsMinOn (mrOptAuxObj M L F (mrOptIter M L zBar step k) k hkL) Set.univ (step k hkL) :=
  Iff.rfl

/-- Characterization of `IsMROptMinimizerSeq`. -/
@[simp, grind =]
theorem isMROptMinimizerSeq_iff (F : (Fin (M.dim L) → ℝ) → ℝ) (zBar : Fin (M.dim L) → ℝ)
    (step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ) :
    IsMROptMinimizerSeq M L F zBar step ↔
      ∀ (k : ℕ) (hkL : k ≤ L),
        IsMinOn (mrOptAuxObj M L F (mrOptIter M L zBar step k) k hkL) Set.univ (step k hkL) :=
  Iff.rfl

/-- Each iterate `z^{L,k+1}` minimizes `F` over `Ξ_k`. -/
theorem mrOptIter_isMinOn_approxSpace {F : (Fin (M.dim L) → ℝ) → ℝ} {zBar : Fin (M.dim L) → ℝ}
    {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ}
    (hmin : IsMROptMinimizerSeq M L F zBar step) {k : ℕ} (hkL : k ≤ L) :
    IsMinOn F (mrOptApproxSpace M L (mrOptIter M L zBar step k) k hkL)
      (mrOptIter M L zBar step (k + 1)) := by
  intro w hw
  obtain ⟨ε, rfl⟩ := hw
  rw [mrOptIter_succ M L zBar step hkL]
  exact hmin k hkL (Set.mem_univ ε)

/-- Each iterate `z^{L,k+1}` also minimizes `F` over `mrOptApproxSpace` centered at any earlier
iterate `z^{L,ℓ}` (`ℓ ≤ k`). -/
theorem mrOptIter_isMinOn_approxSpace_of_le {F : (Fin (M.dim L) → ℝ) → ℝ}
    {zBar : Fin (M.dim L) → ℝ} {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ}
    (hmin : IsMROptMinimizerSeq M L F zBar step) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L) :
    IsMinOn F (mrOptApproxSpace M L (mrOptIter M L zBar step ℓ) k hkL)
      (mrOptIter M L zBar step (k + 1)) := by
  rw [← mrOptApproxSpace_eq_of_le M L zBar step hℓk hkL]
  exact mrOptIter_isMinOn_approxSpace M L hmin hkL

/-- Monotone descent of objective values along the MR/OPT sequence:
`F(z^{L,k+1}) ≤ F(z^{L,k})` for `k ≤ L`. -/
theorem mrOptIter_succ_le {F : (Fin (M.dim L) → ℝ) → ℝ} {zBar : Fin (M.dim L) → ℝ}
    {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ}
    (hmin : IsMROptMinimizerSeq M L F zBar step) {k : ℕ} (hkL : k ≤ L) :
    F (mrOptIter M L zBar step (k + 1)) ≤ F (mrOptIter M L zBar step k) :=
  mrOptIter_isMinOn_approxSpace M L hmin hkL
    (self_mem_mrOptApproxSpace M L (mrOptIter M L zBar step k) k hkL)

/-- Monotone non-increase across all levels `0 ≤ m ≤ k ≤ L + 1`. -/
theorem mrOptIter_antitone {F : (Fin (M.dim L) → ℝ) → ℝ} {zBar : Fin (M.dim L) → ℝ}
    {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ}
    (hmin : IsMROptMinimizerSeq M L F zBar step) {m k : ℕ} (hmk : m ≤ k) (hkL : k ≤ L + 1) :
    F (mrOptIter M L zBar step k) ≤ F (mrOptIter M L zBar step m) := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmk
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact le_rfl
    · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hkL' : k ≤ L := Nat.le_of_lt_succ hkL
      exact (mrOptIter_succ_le M L hmin hkL').trans (ih hmk' (hkL'.trans L.le_succ))

/-- Global optimality of the final MR/OPT iterate `z^{L,L+1}`. -/
theorem mrOptIter_last_isMin {F : (Fin (M.dim L) → ℝ) → ℝ} {zBar : Fin (M.dim L) → ℝ}
    {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ}
    (hmin : IsMROptMinimizerSeq M L F zBar step) :
    IsMinOn F Set.univ (mrOptIter M L zBar step (L + 1)) := by
  have h := mrOptIter_isMinOn_approxSpace M L hmin le_rfl
  rwa [mrOptApproxSpace_top] at h

end Minimizers

end Papers.arxiv_2207_12136
