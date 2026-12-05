module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2204_14023.GridModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Sort

/-!
# Residue-Class Symmetry of Generalized $k_t$-Dyck Paths

This module formalizes the combinatorial bijection permuting the counts of down-step endpoint
heights modulo $k$ in generalized $k_t$-Dyck paths from `arXiv:2204.14023v1` under standard Lean
axioms. By shifting each positive up-step count within its `1`-based residue block of length `k`
and re-sorting the multiset of up-step counts preceding down-steps, any permutation
`σ : Equiv.Perm (Fin k)` preserving the threshold partition `{r : Fin k | k ≤ r.val + 1 + t}`
induces an involution-compatible bijection on `GenDyckPath k t n` that permutes
`downStepCountMod`. Specializing to `t = k - 1` yields full $S_k$-symmetry of
`#(pathsWithModCounts k (k - 1) n a)`.

## Main declarations

- `Papers.arxiv_2204_14023.GenDyckPath.PreservesThreshold`,
  `Papers.arxiv_2204_14023.GenDyckPath.preservesThreshold_iff_sub_le`,
  `Papers.arxiv_2204_14023.GenDyckPath.preservesThreshold_pred`: threshold-preserving residue
  permutations and full symmetry at `t = k - 1`.
- `Papers.arxiv_2204_14023.GenDyckPath.shiftResidue`,
  `Papers.arxiv_2204_14023.GenDyckPath.coe_shiftResidue_eq`,
  `Papers.arxiv_2204_14023.GenDyckPath.shiftResidue_add_div_eq`: blockwise residue shift on
  up-step counts, signed left/right step-shift formula, and threshold quotient invariance.
- `Papers.arxiv_2204_14023.GenDyckPath.permuteResidues`,
  `Papers.arxiv_2204_14023.GenDyckPath.downStepCountMod_permuteResidues`: residue-permuting
  bijection on `GenDyckPath k t n` and equivariance of `downStepCountMod`.
- `Papers.arxiv_2204_14023.GenDyckPath.equivPathsWithModCounts_of_preservesThreshold`,
  `Papers.arxiv_2204_14023.GenDyckPath.card_pathsWithModCounts_perm_of_preservesThreshold`,
  `Papers.arxiv_2204_14023.GenDyckPath.equivPathsWithModCounts_pred_perm`,
  `Papers.arxiv_2204_14023.GenDyckPath.card_pathsWithModCounts_pred_perm`: bijections and
  cardinality symmetry for $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ and
  $\mathcal{K}_{k, k - 1}^n(a_1, \ldots, a_k)$.
- `Papers.arxiv_2204_14023.GenDyckPath.fig2Path`,
  `Papers.arxiv_2204_14023.GenDyckPath.steps_permuteResidues_fig2Path`: worked $3_2$-Dyck path
  exchange example of length `12`.

## Source correspondence

- `modk.tex` (lines 247–335, ):
  `GenDyckPath.shiftResidue`, `GenDyckPath.coe_shiftResidue_eq`, `GenDyckPath.permuteResidues`,
  `GenDyckPath.equivPathsWithModCounts_pred_perm`, `GenDyckPath.card_pathsWithModCounts_pred_perm`.
- `modk.tex` (lines 273–305, ):
  `GenDyckPath.fig2Path`, `GenDyckPath.steps_permuteResidues_fig2Path`.
- `modk.tex` (lines 336–339, general-$t$ symmetry remark):
  `GenDyckPath.PreservesThreshold`, `GenDyckPath.equivPathsWithModCounts_of_preservesThreshold`,
  `GenDyckPath.card_pathsWithModCounts_perm_of_preservesThreshold`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_14023

namespace GenDyckPath

/-! ### Threshold-preserving permutations of residue classes -/

/-- A permutation `σ` of `Fin k` preserves the height threshold at boundary parameter `t` if it
stabilizes the set of residue indices `r : Fin k` satisfying `k ≤ r.val + 1 + t`. -/
def PreservesThreshold (k t : ℕ) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∀ r : Fin k, k ≤ r.val + 1 + t ↔ k ≤ (σ r).val + 1 + t

theorem preservesThreshold_def (k t : ℕ) (σ : Equiv.Perm (Fin k)) :
    PreservesThreshold k t σ = ∀ r : Fin k, k ≤ r.val + 1 + t ↔ k ≤ (σ r).val + 1 + t := by rfl

@[simp, grind =]
theorem preservesThreshold_iff {k t : ℕ} {σ : Equiv.Perm (Fin k)} :
    PreservesThreshold k t σ ↔ ∀ r : Fin k, k ≤ r.val + 1 + t ↔ k ≤ (σ r).val + 1 + t := by rfl

/-- The identity permutation preserves every height threshold. -/
theorem preservesThreshold_refl (k t : ℕ) : PreservesThreshold k t (Equiv.refl (Fin k)) :=
  fun _ ↦ Iff.rfl

/-- Threshold preservation is closed under inverse permutations. -/
theorem preservesThreshold_symm {k t : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : PreservesThreshold k t σ) : PreservesThreshold k t σ.symm := by
  intro r
  simpa using (hσ (σ.symm r)).symm

/-- Threshold preservation is closed under composition of permutations. -/
theorem preservesThreshold_trans {k t : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hσ : PreservesThreshold k t σ) (hτ : PreservesThreshold k t τ) :
    PreservesThreshold k t (σ.trans τ) :=
  fun r ↦ (hσ r).trans (hτ (σ r))

/-- For `t ≤ k`, `PreservesThreshold k t σ` is equivalent to stabilizing the upper residue block
`{r : Fin k | k - t ≤ r.val + 1}` (and hence also its complement `{1, ..., k - t - 1}`). -/
theorem preservesThreshold_iff_sub_le {k t : ℕ} (ht : t ≤ k) (σ : Equiv.Perm (Fin k)) :
    PreservesThreshold k t σ ↔ ∀ r : Fin k, k - t ≤ r.val + 1 ↔ k - t ≤ (σ r).val + 1 := by
  rw [preservesThreshold_iff]
  refine forall_congr' fun r ↦ ?_
  omega

/-- At `t = k - 1` (`1 ≤ k`), every residue index satisfies `k ≤ r.val + 1 + (k - 1)`, so every
permutation `σ : Equiv.Perm (Fin k)` preserves the threshold. -/
theorem preservesThreshold_pred {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    PreservesThreshold k (k - 1) σ := by
  intro r
  omega

/-! ### Blockwise residue shifts on up-step counts -/

/-- Shifts a positive up-step count `x ≥ 1` within its `1`-based block
`{q * k + 1, ..., (q + 1) * k}` according to `σ : Equiv.Perm (Fin k)`, leaving `0` fixed. -/
def shiftResidue {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) (x : ℕ) : ℕ :=
  if x = 0 then 0 else ((x - 1) / k) * k + (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val + 1

theorem shiftResidue_def {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) (x : ℕ) :
    shiftResidue hk σ x =
      if x = 0 then 0 else ((x - 1) / k) * k + (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val + 1 := by rfl

@[simp, grind =]
theorem shiftResidue_zero {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    shiftResidue hk σ 0 = 0 := by
  rw [shiftResidue_def]
  simp

/-- Explicit blockwise formula for `shiftResidue` on positive up-step counts `1 ≤ x`. -/
theorem shiftResidue_of_one_le {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {x : ℕ}
    (hx : 1 ≤ x) :
    shiftResidue hk σ x = ((x - 1) / k) * k + (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val + 1 := by
  rw [shiftResidue_def, ite_eq_right (by omega)]

/-- Signed step-shift formula: for `1 ≤ x` in `1`-based residue class `i = (x - 1) % k + 1` sent to
`j = (σ ...).val + 1`, `shiftResidue` shifts `x` by `(j - i : ℤ)` up-steps (`i - j` to the left
when `j < i`, and `j - i` to the right when `i < j`). -/
theorem coe_shiftResidue_eq {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {x : ℕ} (hx : 1 ≤ x) :
    (shiftResidue hk σ x : ℤ) =
      (x : ℤ) + ((σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val : ℤ) - (((x - 1) % k : ℕ) : ℤ) := by
  rw [shiftResidue_of_one_le hk σ hx]
  set q := (x - 1) / k
  set r := (x - 1) % k
  have hdiv : q * k + r = x - 1 := by
    dsimp [q, r]
    rw [mul_comm, Nat.div_add_mod]
  omega

/-- Positive up-step counts remain positive under `shiftResidue`. -/
theorem one_le_shiftResidue {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ shiftResidue hk σ x := by
  rw [shiftResidue_of_one_le hk σ hx]
  omega

private lemma shiftResidue_sub_one_div {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {x : ℕ}
    (hx : 1 ≤ x) :
    (shiftResidue hk σ x - 1) / k = (x - 1) / k := by
  rw [shiftResidue_of_one_le hk σ hx, Nat.add_sub_cancel]
  set r := (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val
  have hr : r < k := (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).isLt
  have hcomm : ((x - 1) / k) * k + r = r + k * ((x - 1) / k) := by ring
  rw [hcomm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr, zero_add]

private lemma shiftResidue_sub_one_mod {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {x : ℕ}
    (hx : 1 ≤ x) :
    (shiftResidue hk σ x - 1) % k = (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val := by
  rw [shiftResidue_of_one_le hk σ hx, Nat.add_sub_cancel]
  set r := (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val
  have hr : r < k := (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).isLt
  have hcomm : ((x - 1) / k) * k + r = r + k * ((x - 1) / k) := by ring
  rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

@[simp]
theorem shiftResidue_refl {k : ℕ} (hk : 0 < k) (x : ℕ) :
    shiftResidue hk (Equiv.refl (Fin k)) x = x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [shiftResidue_of_one_le hk _ hx]
    have hdiv : ((x - 1) / k) * k + (x - 1) % k = x - 1 := by
      rw [mul_comm, Nat.div_add_mod]
    simp only [Equiv.refl_apply]
    omega

/-- Applying `shiftResidue` with `σ.symm` inverts `shiftResidue` with `σ` on all `x : ℕ`. -/
@[simp, grind =]
theorem shiftResidue_symm_apply {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) (x : ℕ) :
    shiftResidue hk σ.symm (shiftResidue hk σ x) = x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hy : 1 ≤ shiftResidue hk σ x := one_le_shiftResidue hk σ hx
    rw [shiftResidue_of_one_le hk σ.symm hy, shiftResidue_sub_one_div hk σ hx]
    have hfin : (⟨(shiftResidue hk σ x - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
        σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩ := by
      ext1
      exact shiftResidue_sub_one_mod hk σ hx
    rw [hfin, Equiv.symm_apply_apply]
    have hdiv : ((x - 1) / k) * k + (x - 1) % k = x - 1 := by
      rw [mul_comm, Nat.div_add_mod]
    dsimp only
    omega

/-- `shiftResidue hk σ` preserves the upper bound `k * n` for every `n : ℕ`. -/
theorem shiftResidue_le_mul {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {n x : ℕ}
    (hx : x ≤ k * n) :
    shiftResidue hk σ x ≤ k * n := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · simp
  · rw [shiftResidue_of_one_le hk σ hpos]
    have hlt : x - 1 < n * k := by rw [mul_comm]; omega
    have hq_lt : (x - 1) / k < n := (Nat.div_lt_iff_lt_mul hk).mpr hlt
    have hq_le : ((x - 1) / k + 1) * k ≤ n * k := Nat.mul_le_mul_right k hq_lt
    have hr : (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val < k := (σ _).isLt
    have hstep : ((x - 1) / k) * k + (σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val + 1 ≤
        ((x - 1) / k + 1) * k := by
      have hexp : ((x - 1) / k + 1) * k = ((x - 1) / k) * k + k := by ring
      omega
    rw [mul_comm k n]
    exact le_trans hstep hq_le

/-- For `1 ≤ x`, `shiftResidue hk σ x` lies in the `1`-based residue class `(σ r).val + 1` modulo
`k`, where `r = ⟨(x - 1) % k, ...⟩`. -/
theorem shiftResidue_modEq {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {x : ℕ} (hx : 1 ≤ x) :
    (shiftResidue hk σ x : ℤ) ≡
      ((σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩).val + 1 : ℤ) [ZMOD (k : ℤ)] := by
  rw [shiftResidue_of_one_le hk σ hx, Int.modEq_iff_dvd]
  set q := (x - 1) / k
  refine ⟨-(q : ℤ), ?_⟩
  push_cast
  ring

private lemma modEq_succ_iff_eq_fin {k : ℕ} (hk : 0 < k) {x : ℕ} (hx : 1 ≤ x) (j : Fin k) :
    (x : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)] ↔
      (⟨(x - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := by
  set q := (x - 1) / k
  set r := (x - 1) % k
  have hr_lt : r < k := Nat.mod_lt _ hk
  have hdiv : q * k + r = x - 1 := by
    dsimp [q, r]
    rw [mul_comm, Nat.div_add_mod]
  have hx_eq : (x : ℤ) = (q : ℤ) * (k : ℤ) + (r : ℤ) + 1 := by
    have h1 : x = q * k + r + 1 := by omega
    rw [h1]
    push_cast
    ring
  have hx_mod : (x : ℤ) ≡ ((r : ℕ) + 1 : ℤ) [ZMOD (k : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(q : ℤ), by linarith⟩
  constructor
  · intro h
    ext1
    have h1 : (r : ℤ) ≡ (j.val : ℤ) [ZMOD (k : ℤ)] := by
      simpa using (hx_mod.symm.trans h).sub_right 1
    have h2 : (r : ℤ) % (k : ℤ) = (j.val : ℤ) % (k : ℤ) := h1
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr_lt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)] at h2
    exact_mod_cast h2
  · intro h
    have hval : r = j.val := congrArg Fin.val h
    simpa [hval] using hx_mod

private lemma shiftResidue_modEq_iff {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) {x : ℕ}
    (hx : 1 ≤ x) (j : Fin k) :
    (shiftResidue hk σ x : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)] ↔
      (x : ℤ) ≡ ((σ.symm j).val + 1 : ℤ) [ZMOD (k : ℤ)] := by
  rw [modEq_succ_iff_eq_fin hk (one_le_shiftResidue hk σ hx),
    modEq_succ_iff_eq_fin hk hx]
  have hfin : (⟨(shiftResidue hk σ x - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
      σ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩ := by
    ext1
    exact shiftResidue_sub_one_mod hk σ hx
  rw [hfin, σ.eq_symm_apply.symm]

/-- Threshold quotient invariance: when `t < k` and `PreservesThreshold k t σ`, shifting `x` by
`shiftResidue` preserves `(x + t) / k`. -/
theorem shiftResidue_add_div_eq {k t : ℕ} (ht : t < k) {σ : Equiv.Perm (Fin k)}
    (hσ : PreservesThreshold k t σ) (x : ℕ) :
    (shiftResidue (Nat.zero_lt_of_lt ht) σ x + t) / k = (x + t) / k := by
  have hk : 0 < k := Nat.zero_lt_of_lt ht
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · set q := (x - 1) / k
    set r : Fin k := ⟨(x - 1) % k, Nat.mod_lt _ hk⟩
    have hx_eq : x + t = (r.val + 1 + t) + k * q := by
      have hdiv : q * k + r.val = x - 1 := by
        dsimp [q, r]
        rw [mul_comm, Nat.div_add_mod]
      have hmul : q * k = k * q := mul_comm q k
      omega
    have hs_eq : shiftResidue hk σ x + t = ((σ r).val + 1 + t) + k * q := by
      rw [shiftResidue_of_one_le hk σ hx]
      dsimp [q, r]
      ring
    rw [hs_eq, hx_eq, Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk]
    congr 1
    have hdiv_two : ∀ m : ℕ, m < 2 * k → m / k = if k ≤ m then 1 else 0 := by
      intro m hm
      split_ifs with hle
      · apply le_antisymm
        · have hlt : m / k < 2 := (Nat.div_lt_iff_lt_mul hk).mpr hm
          omega
        · exact (Nat.le_div_iff_mul_le hk).mpr (by omega)
      · exact Nat.div_eq_of_lt (by omega)
    rw [hdiv_two ((σ r).val + 1 + t) (by have := (σ r).isLt; omega),
      hdiv_two (r.val + 1 + t) (by have := r.isLt; omega)]
    by_cases hr : k ≤ r.val + 1 + t
    · rw [ite_eq_left hr, ite_eq_left ((hσ r).mp hr)]
    · rw [ite_eq_right hr, ite_eq_right (mt (hσ r).mpr hr)]

/-! ### Multiset sorting and the residue-permuting bijection on `GenDyckPath` -/

private lemma map_multiset_sort_of_monotone {g : ℕ → ℕ} (hg : Monotone g) (M : Multiset ℕ) :
    (M.sort (· ≤ ·)).map g = (M.map g).sort (· ≤ ·) := by
  have hp₁ : ((M.sort (· ≤ ·)).map g).Pairwise (· ≤ ·) :=
    (Multiset.pairwise_sort M (· ≤ ·)).map g fun _ _ h ↦ hg h
  have hp₂ : ((M.map g).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort (M.map g) (· ≤ ·)
  have hperm : ((M.sort (· ≤ ·)).map g).Perm ((M.map g).sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.sort_eq]
  exact hperm.eq_of_pairwise' hp₁ hp₂

private lemma sort_ofList_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (Multiset.ofList l).sort (· ≤ ·) = l := by
  have hperm : ((Multiset.ofList l).sort (· ≤ ·)).Perm l :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList l) (· ≤ ·))
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ (· ≤ ·)) hl

private lemma pairwise_ofFn_of_monotone {n : ℕ} {u : Fin n → ℕ} (hu : Monotone u) :
    (List.ofFn u).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact hu (Fin.mk_le_mk.mpr (le_of_lt hij))

private def permuteUpList {k t n : ℕ} (ht : t < k) (σ : Equiv.Perm (Fin k))
    (p : GenDyckPath k t n) : List ℕ :=
  ((Multiset.ofList (List.ofFn p.upBeforeDown)).map
    (shiftResidue (Nat.zero_lt_of_lt ht) σ)).sort (· ≤ ·)

private lemma length_permuteUpList {k t n : ℕ} (ht : t < k) (σ : Equiv.Perm (Fin k))
    (p : GenDyckPath k t n) :
    (permuteUpList ht σ p).length = n := by
  simp [permuteUpList]

private def permuteUpFun {k t n : ℕ} (ht : t < k) (σ : Equiv.Perm (Fin k))
    (p : GenDyckPath k t n) (m : Fin n) : ℕ :=
  (permuteUpList ht σ p)[m.val]'(by rw [length_permuteUpList]; exact m.isLt)

private lemma ofFn_permuteUpFun {k t n : ℕ} (ht : t < k) (σ : Equiv.Perm (Fin k))
    (p : GenDyckPath k t n) :
    List.ofFn (permuteUpFun ht σ p) = permuteUpList ht σ p := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_permuteUpList]
  · intro i hi₁ hi₂
    simp [permuteUpFun]

private lemma isValidUpSeq_permuteUpFun {k t n : ℕ} (ht : t < k) {σ : Equiv.Perm (Fin k)}
    (hσ : PreservesThreshold k t σ) (p : GenDyckPath k t n) :
    IsValidUpSeq k t n (permuteUpFun ht σ p) := by
  have hk : 0 < k := Nat.zero_lt_of_lt ht
  have hv := isValidUpSeq_iff.mp p.isValidUpSeq_upBeforeDown
  rw [isValidUpSeq_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hp : (permuteUpList ht σ p).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
      exact List.pairwise_iff_getElem.mp hp a.val b.val
        (by rw [length_permuteUpList]; exact a.isLt)
        (by rw [length_permuteUpList]; exact b.isLt) hlt
  · intro m
    have hmem : permuteUpFun ht σ p m ∈ permuteUpList ht σ p :=
      List.getElem_mem _
    rw [permuteUpList, Multiset.mem_sort, Multiset.mem_map] at hmem
    obtain ⟨x, hx, heq⟩ := hmem
    rw [← heq]
    simp only [Multiset.mem_coe, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact shiftResidue_le_mul hk σ (hv.2.1 i)
  · intro m
    rw [← Nat.le_div_iff_mul_le hk]
    let g : ℕ → ℕ := fun y ↦ (y + t) / k
    have hg : Monotone g := fun a b hab ↦ Nat.div_le_div_right (Nat.add_le_add_right hab t)
    have hmap_eq : (permuteUpList ht σ p).map g = (List.ofFn p.upBeforeDown).map g := by
      rw [permuteUpList, map_multiset_sort_of_monotone hg, Multiset.map_map]
      have hfun : (g ∘ shiftResidue hk σ) = g := by
        ext x
        exact shiftResidue_add_div_eq ht hσ x
      rw [hfun, ← map_multiset_sort_of_monotone hg,
        sort_ofList_of_pairwise (pairwise_ofFn_of_monotone hv.1)]
    have hm1 : m.val < ((permuteUpList ht σ p).map g).length := by
      rw [List.length_map, length_permuteUpList]; exact m.isLt
    have hm2 : m.val < ((List.ofFn p.upBeforeDown).map g).length := by
      simp [m.isLt]
    have hget : ((permuteUpList ht σ p).map g)[m.val]'hm1 =
        ((List.ofFn p.upBeforeDown).map g)[m.val]'hm2 := by
      simp [hmap_eq]
    simp only [List.getElem_map, List.getElem_ofFn, Fin.eta, g] at hget
    change m.val + 1 ≤ (permuteUpFun ht σ p m + t) / k
    rw [permuteUpFun, hget, Nat.le_div_iff_mul_le hk]
    exact hv.2.2 m

/-- Bijection on `GenDyckPath k t n` (`t < k`) induced by a threshold-preserving permutation
`σ : Equiv.Perm (Fin k)`, applying `shiftResidue` to the multiset of up-step counts preceding
down-steps and sorting into monotone order. -/
def permuteResidues {k t : ℕ} (ht : t < k) {σ : Equiv.Perm (Fin k)}
    (hσ : PreservesThreshold k t σ) (n : ℕ) :
    GenDyckPath k t n ≃ GenDyckPath k t n where
  toFun p := (equivUpSeq k t n).symm ⟨permuteUpFun ht σ p, isValidUpSeq_permuteUpFun ht hσ p⟩
  invFun q :=
    (equivUpSeq k t n).symm
      ⟨permuteUpFun ht σ.symm q, isValidUpSeq_permuteUpFun ht (preservesThreshold_symm hσ) q⟩
  left_inv p := by
    have hk : 0 < k := Nat.zero_lt_of_lt ht
    have hv := isValidUpSeq_iff.mp p.isValidUpSeq_upBeforeDown
    set q := (equivUpSeq k t n).symm ⟨permuteUpFun ht σ p, isValidUpSeq_permuteUpFun ht hσ p⟩
    have hq_ofFn : List.ofFn q.upBeforeDown = permuteUpList ht σ p := by
      rw [upBeforeDown_equivUpSeq_symm, ofFn_permuteUpFun]
    have hlist : permuteUpList ht σ.symm q = List.ofFn p.upBeforeDown := by
      rw [permuteUpList, hq_ofFn, permuteUpList, Multiset.sort_eq, Multiset.map_map]
      have hid : shiftResidue hk σ.symm ∘ shiftResidue hk σ = id := by
        ext x
        exact shiftResidue_symm_apply hk σ x
      rw [hid, Multiset.map_id, sort_ofList_of_pairwise (pairwise_ofFn_of_monotone hv.1)]
    apply upBeforeDown_injective k t n
    rw [upBeforeDown_equivUpSeq_symm]
    ext m
    have hm : m.val < (List.ofFn p.upBeforeDown).length := by simp [m.isLt]
    calc
      permuteUpFun ht σ.symm q m
        = (List.ofFn p.upBeforeDown)[m.val]'hm := by simp [permuteUpFun, hlist]
      _ = p.upBeforeDown m := by simp
  right_inv q := by
    have hk : 0 < k := Nat.zero_lt_of_lt ht
    have hv := isValidUpSeq_iff.mp q.isValidUpSeq_upBeforeDown
    set p := (equivUpSeq k t n).symm
      ⟨permuteUpFun ht σ.symm q, isValidUpSeq_permuteUpFun ht (preservesThreshold_symm hσ) q⟩
    have hp_ofFn : List.ofFn p.upBeforeDown = permuteUpList ht σ.symm q := by
      rw [upBeforeDown_equivUpSeq_symm, ofFn_permuteUpFun]
    have hlist : permuteUpList ht σ p = List.ofFn q.upBeforeDown := by
      rw [permuteUpList, hp_ofFn, permuteUpList, Multiset.sort_eq, Multiset.map_map]
      have hid : shiftResidue hk σ ∘ shiftResidue hk σ.symm = id := by
        ext x
        simpa using shiftResidue_symm_apply hk σ.symm x
      rw [hid, Multiset.map_id, sort_ofList_of_pairwise (pairwise_ofFn_of_monotone hv.1)]
    apply upBeforeDown_injective k t n
    rw [upBeforeDown_equivUpSeq_symm]
    ext m
    have hm : m.val < (List.ofFn q.upBeforeDown).length := by simp [m.isLt]
    calc
      permuteUpFun ht σ p m
        = (List.ofFn q.upBeforeDown)[m.val]'hm := by simp [permuteUpFun, hlist]
      _ = q.upBeforeDown m := by simp

@[simp, grind =]
theorem permuteResidues_symm {k t : ℕ} (ht : t < k) {σ : Equiv.Perm (Fin k)}
    (hσ : PreservesThreshold k t σ) (n : ℕ) :
    (permuteResidues ht hσ n).symm = permuteResidues ht (preservesThreshold_symm hσ) n := by rfl

private lemma card_filter_fin_eq_multiset_countP {n : ℕ} (f : Fin n → ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    #{m : Fin n | P (f m)} = Multiset.countP P (Multiset.ofList (List.ofFn f)) := by
  rw [Multiset.coe_countP, Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.countP_cons, ih (fun i ↦ f i.succ)]
    by_cases h : P (f 0) <;> simp [h, add_comm]

/-- Equivariance of down-step endpoint height statistics modulo `k` under `permuteResidues`:
the count in residue class `j` of `permuteResidues ht hσ n p` equals the count in residue class
`σ.symm j` of `p`. -/
@[simp, grind =]
theorem downStepCountMod_permuteResidues {k t : ℕ} (ht : t < k) {σ : Equiv.Perm (Fin k)}
    (hσ : PreservesThreshold k t σ) (n : ℕ) (p : GenDyckPath k t n) (j : Fin k) :
    (permuteResidues ht hσ n p).downStepCountMod j = p.downStepCountMod (σ.symm j) := by
  have hk : 0 < k := Nat.zero_lt_of_lt ht
  rw [downStepCountMod_eq_card_upBeforeDown, downStepCountMod_eq_card_upBeforeDown,
    card_filter_fin_eq_multiset_countP _ (fun y : ℕ ↦ (y : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)]),
    card_filter_fin_eq_multiset_countP _
      (fun y : ℕ ↦ (y : ℤ) ≡ ((σ.symm j).val + 1 : ℤ) [ZMOD (k : ℤ)])]
  have hup : List.ofFn (permuteResidues ht hσ n p).upBeforeDown = permuteUpList ht σ p := by
    change List.ofFn (((equivUpSeq k t n).symm _).upBeforeDown) = _
    rw [upBeforeDown_equivUpSeq_symm, ofFn_permuteUpFun]
  rw [hup, permuteUpList, Multiset.sort_eq, Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 1
  apply Multiset.filter_congr
  intro x hx
  simp only [Multiset.mem_coe, List.mem_ofFn] at hx
  obtain ⟨m, rfl⟩ := hx
  exact shiftResidue_modEq_iff hk σ (one_le_upBeforeDown ht p m) j

/-! ### Symmetry of refined path sets $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ -/

/-- Explicit bijection between $k_t$-Dyck paths with down-step residue counts `a` and those with
permuted counts `a ∘ σ`, whenever `t < k` and `PreservesThreshold k t σ`. -/
def equivPathsWithModCounts_of_preservesThreshold {k t : ℕ} (ht : t < k)
    {σ : Equiv.Perm (Fin k)} (hσ : PreservesThreshold k t σ) (n : ℕ) (a : Fin k → ℕ) :
    {p : GenDyckPath k t n // p.downStepCountMod = a} ≃
      {p : GenDyckPath k t n // p.downStepCountMod = a ∘ σ} where
  toFun p :=
    ⟨(permuteResidues ht hσ n).symm p.1, by
      ext j
      simp [p.2]⟩
  invFun q :=
    ⟨permuteResidues ht hσ n q.1, by
      ext j
      have h := congrFun q.2 (σ.symm j)
      simpa using h⟩
  left_inv p := by
    ext1
    exact (permuteResidues ht hσ n).apply_symm_apply p.1
  right_inv q := by
    ext1
    exact (permuteResidues ht hσ n).symm_apply_apply q.1

/-- General-$t$ residue symmetry: for `t < k` and any permutation `σ : Equiv.Perm (Fin k)`
preserving the threshold partition (`{k - t, ..., k}` and `{1, ..., k - t - 1}`),
`#(pathsWithModCounts k t n (a ∘ σ)) = #(pathsWithModCounts k t n a)`. -/
theorem card_pathsWithModCounts_perm_of_preservesThreshold {k t : ℕ} (ht : t < k)
    {σ : Equiv.Perm (Fin k)} (hσ : PreservesThreshold k t σ) (n : ℕ) (a : Fin k → ℕ) :
    #(pathsWithModCounts k t n (a ∘ σ)) = #(pathsWithModCounts k t n a) := by
  rw [pathsWithModCounts_def, pathsWithModCounts_def, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  exact Fintype.card_congr (equivPathsWithModCounts_of_preservesThreshold ht hσ n a).symm

/-- Explicit bijection between $\mathcal{K}_{k, k - 1}^n(a)$ and
$\mathcal{K}_{k, k - 1}^n(a \circ \sigma)$ for every `1 ≤ k` and arbitrary permutation
`σ : Equiv.Perm (Fin k)`. -/
def equivPathsWithModCounts_pred_perm {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    {p : GenDyckPath k (k - 1) n // p.downStepCountMod = a} ≃
      {p : GenDyckPath k (k - 1) n // p.downStepCountMod = a ∘ σ} :=
  equivPathsWithModCounts_of_preservesThreshold (by omega) (preservesThreshold_pred hk σ) n a

/-- Full $S_k$-symmetry of `#(pathsWithModCounts k (k - 1) n a)`: when `t = k - 1` (`1 ≤ k`),
permuting `(a_1, ..., a_k)` by any `σ : Equiv.Perm (Fin k)` preserves the number of $k_{k-1}$-Dyck
paths with those down-step height residue counts. -/
theorem card_pathsWithModCounts_pred_perm {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    #(pathsWithModCounts k (k - 1) n (a ∘ σ)) = #(pathsWithModCounts k (k - 1) n a) :=
  card_pathsWithModCounts_perm_of_preservesThreshold (by omega) (preservesThreshold_pred hk σ) n a

/-! ### Worked residue-exchange sanity check on a $3_2$-Dyck path of length $12$ -/

/-- Worked $3_2$-Dyck path of length `12` with step sequence
`[.U, .D, .U, .U, .U, .U, .U, .D, .U, .U, .D, .U]`, illustrating simultaneous exchange of
down-steps at heights `2` and `3` modulo `3`. -/
def fig2Path : GenDyckPath 3 2 3 where
  steps := [.U, .D, .U, .U, .U, .U, .U, .D, .U, .U, .D, .U]
  count_up := by decide
  count_down := by decide
  height_ge := by
    intro m hm
    rw [sum_map_stepDisplacement]
    revert m
    decide

private def fig2Target : GenDyckPath 3 2 3 where
  steps := [.U, .D, .U, .U, .U, .U, .D, .U, .U, .U, .U, .D]
  count_up := by decide
  count_down := by decide
  height_ge := by
    intro m hm
    rw [sum_map_stepDisplacement]
    revert m
    decide

/-- Simultaneously exchanging residue classes `2` and `3` modulo `3` (`Equiv.swap 1 2`) transforms
`fig2Path` into `[.U, .D, .U, .U, .U, .U, .D, .U, .U, .U, .U, .D]`. -/
theorem steps_permuteResidues_fig2Path :
    (permuteResidues (by decide : 2 < 3)
      (preservesThreshold_pred (by decide : 1 ≤ 3) (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
      3 fig2Path).steps =
      [.U, .D, .U, .U, .U, .U, .D, .U, .U, .U, .U, .D] := by
  suffices h :
      permuteResidues (by decide : 2 < 3)
        (preservesThreshold_pred (by decide : 1 ≤ 3) (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
        3 fig2Path = fig2Target by
    rw [h]
    rfl
  apply upBeforeDown_injective 3 2 3
  apply List.ofFn_inj.mp
  have hsrc : List.ofFn fig2Path.upBeforeDown = [1, 6, 8] := by
    simp [List.ofFn_succ, upBeforeDown_eq_upCountsFrom, fig2Path]
  have hdst : List.ofFn fig2Target.upBeforeDown = [1, 5, 9] := by
    simp [List.ofFn_succ, upBeforeDown_eq_upCountsFrom, fig2Target]
  have hperm :
      List.ofFn
        (permuteResidues (by decide : 2 < 3)
          (preservesThreshold_pred (by decide : 1 ≤ 3) (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
          3 fig2Path).upBeforeDown =
        permuteUpList (by decide : 2 < 3) (Equiv.swap (1 : Fin 3) (2 : Fin 3)) fig2Path := by
    change List.ofFn (((equivUpSeq 3 2 3).symm _).upBeforeDown) = _
    rw [upBeforeDown_equivUpSeq_symm, ofFn_permuteUpFun]
  rw [hperm, hdst, permuteUpList, hsrc]
  change ((Multiset.ofList [1, 6, 8]).map
    (shiftResidue (by decide : 0 < 3) (Equiv.swap (1 : Fin 3) (2 : Fin 3)))).sort (· ≤ ·) =
    [1, 5, 9]
  rw [Multiset.map_coe]
  have hmap :
      List.map (shiftResidue (by decide : 0 < 3) (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
        [1, 6, 8] = [1, 5, 9] := by
    decide
  rw [hmap]
  exact sort_ofList_of_pairwise (by decide)

end GenDyckPath

end Papers.arxiv_2204_14023
