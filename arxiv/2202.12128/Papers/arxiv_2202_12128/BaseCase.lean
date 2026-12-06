module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiona Sloothaak, Alp Akçay, Matthieu van
   der Heijden, Geert-Jan van Houtum, "After-sales services during an asset's lifetime:
   collaborative planning of system upgrades", arXiv:2202.12128 (v2),
   https://arxiv.org/abs/2202.12128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2202_12128.Objectives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collaborative Planning of System Upgrades: Convex and Concave Base-Case Analysis

This module analyzes the base-case upgrade planning problem (`c_d = 0`) over a finite asset
lifetime `H` under standard Lean axioms, establishing first-order optimality conditions and
characterizing optimal upgrade policies under convex and concave cycle cost functions. S-shaped and
general alternating piecewise convex-concave cycle cost functions are formalized in
`Papers.arxiv_2202_12128.SShapedBaseCase`.

## Main declarations

* `UpgradePolicy.replacePair`, `baseCost_replacePair`, `UpgradePolicy.add_T_le_horizon`,
  `UpgradePolicy.eq_noUpgrade_of_N_eq_zero`: pairwise cycle replacement and zero-upgrade policy
  uniqueness.
* `minBaseCost_eq_inf_range_sInf`, `deriv_eq_of_isOptimalBase`, `baseCandidateSet`,
  `mem_baseCandidateSet_of_isOptimalBase`: finite-upgrade reduction, first-order stationarity, and
  fixed-`N` candidate inter-upgrade sets.
* `equidistantBaseCost_le_baseCost_of_convexOn`, `exists_equidistant_isOptimalBase_of_convexOn`,
  `minBaseCost_eq_inf_equidistantBaseCost_of_convexOn`, `eq_equidistant_of_strictConvexOn`,
  `convexOn_equidistantBaseCost_real`, `equidistantBaseCost_second_diff_nonneg`,
  `equidistantBaseCost_le_of_local_min`: equidistant optimality and convexity under convex cycle
  costs, plus benchmarks `ex43Salvage`, `ex43GapA`, `ex43GapB`, `ex43A_isOptimalBase_one`, and
  `ex43B_isOptimalBase_four`.
* `cycleCost_lt_baseCost_of_concave_of_pos`, `isOptimalBase_noUpgrade_of_concave`,
  `isOptimalBase_iff_N_eq_zero_of_concave`: unique optimality of never upgrading under concave
  cycle costs.

## Source correspondence

* Section 4, eqs. 4.1–4.4:
  `minBaseCost_eq_inf_range_sInf`, `deriv_eq_of_isOptimalBase`, `baseCandidateSet`,
  `mem_baseCandidateSet_of_isOptimalBase`.
* Section 4.1, Proposition 4.1 (eq. 4.6), eq. 4.7, Lemma 4.2, Example 4.3, and Appendix C.1:
  `equidistantBaseCost_le_baseCost_of_convexOn`,
  `exists_equidistant_isOptimalBase_of_convexOn`, `convexOn_equidistantBaseCost_real`, `ex43A_*`,
  `ex43B_*`.
* Section 4.2, Lemma 4.4:
  `cycleCost_lt_baseCost_of_concave_of_pos`, `isOptimalBase_iff_N_eq_zero_of_concave`.
-/

public section

namespace Papers.arxiv_2202_12128

/-! ### Pairwise Cycle Replacement, Jensen Averaging, and First-Order Conditions -/

private lemma sum_pair_erase {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ r, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

/-- Pairwise replacement of distinct cycle durations `i ≠ j` by `u, w ≥ 0` with equal pair sum. -/
@[expose] def UpgradePolicy.replacePair {H : ℝ} (pi : UpgradePolicy H) (i j : Fin (pi.N + 1))
    (hij : i ≠ j) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) (hsum : u + w = pi.T i + pi.T j) :
    UpgradePolicy H where
  N := pi.N
  T r := if r = i then u else if r = j then w else pi.T r
  nonneg r := by split_ifs <;> [exact hu; exact hw; exact pi.nonneg r]
  sum_eq := by
    rw [sum_pair_erase hij]; have htot := pi.sum_eq; rw [sum_pair_erase hij pi.T] at htot
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
        (if r = i then u else if r = j then w else pi.T r) =
        ∑ r ∈ (Finset.univ.erase i).erase j, pi.T r := Finset.sum_congr rfl fun r hr ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1]
    simp only [↓reduceIte, hij.symm, hrest]; linarith

@[simp]
theorem UpgradePolicy.replacePair_N {H : ℝ} (pi : UpgradePolicy H) (i j : Fin (pi.N + 1))
    (hij : i ≠ j) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) (hsum : u + w = pi.T i + pi.T j) :
    (pi.replacePair i j hij u w hu hw hsum).N = pi.N := rfl

/-- Cycle duration formula for `UpgradePolicy.replacePair`. -/
theorem UpgradePolicy.replacePair_T {H : ℝ} (pi : UpgradePolicy H) (i j : Fin (pi.N + 1))
    (hij : i ≠ j) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) (hsum : u + w = pi.T i + pi.T j)
    (r : Fin ((pi.replacePair i j hij u w hu hw hsum).N + 1)) :
    (pi.replacePair i j hij u w hu hw hsum).T r =
      if r.1 = i.1 then u else if r.1 = j.1 then w else pi.T ⟨r.1, r.2⟩ := by
  change (if (⟨r.1, r.2⟩ : Fin (pi.N + 1)) = i then u
    else if (⟨r.1, r.2⟩ : Fin (pi.N + 1)) = j then w else pi.T ⟨r.1, r.2⟩) = _
  simp [Fin.ext_iff]

/-- Base-cost difference formula under `UpgradePolicy.replacePair`. -/
theorem baseCost_replacePair {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (pi : UpgradePolicy H)
    (i j : Fin (pi.N + 1)) (hij : i ≠ j) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hsum : u + w = pi.T i + pi.T j) :
    baseCost C c₀ (pi.replacePair i j hij u w hu hw hsum) =
      baseCost C c₀ pi - C (pi.T i) - C (pi.T j) + C u + C w := by
  rw [baseCost_def, baseCost_def]
  change (pi.N : ℝ) * c₀ +
    ∑ r : Fin (pi.N + 1), C (if r = i then u else if r = j then w else pi.T r) = _
  rw [sum_pair_erase hij, sum_pair_erase hij (fun r ↦ C (pi.T r))]
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
      C (if r = i then u else if r = j then w else pi.T r) =
      ∑ r ∈ (Finset.univ.erase i).erase j, C (pi.T r) := Finset.sum_congr rfl fun r hr ↦ by
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1]
  simp only [↓reduceIte, hij.symm, hrest]; ring

/-- Any two distinct cycle durations of `pi : UpgradePolicy H` have sum at most `H`. -/
theorem UpgradePolicy.add_T_le_horizon {H : ℝ} (pi : UpgradePolicy H) {i j : Fin (pi.N + 1)}
    (hij : i ≠ j) : pi.T i + pi.T j ≤ H := by
  have htot := pi.sum_eq; rw [sum_pair_erase hij pi.T] at htot
  linarith [Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ.erase i).erase j) ↦ pi.nonneg r]

/-- Any upgrade policy executing zero upgrades equals `UpgradePolicy.noUpgrade`. -/
theorem UpgradePolicy.eq_noUpgrade_of_N_eq_zero {H : ℝ} {pi : UpgradePolicy H} (hN0 : pi.N = 0)
    (hH : 0 ≤ H) : pi = UpgradePolicy.noUpgrade hH := by
  refine UpgradePolicy.ext hN0 ((Fin.heq_fun_iff (congrArg (· + 1) hN0)).mpr fun i ↦ ?_)
  have hsum := pi.sum_eq
  rw [Finset.sum_eq_single i (fun b _ hb ↦ False.elim (hb (by ext; omega))) (by simp)] at hsum
  rw [hsum]; exact (UpgradePolicy.noUpgrade_T hH ⟨i.1, by simp; omega⟩).symm

private lemma card_mul_map_avg_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {C : ℝ → ℝ} (hConv : ConvexOn ℝ D C) {f : ι → ℝ} (hf : ∀ i ∈ s, f i ∈ D) :
    (s.card : ℝ) * C ((∑ i ∈ s, f i) / (s.card : ℝ)) ≤ ∑ i ∈ s, C (f i) := by
  have hcpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hj := hConv.map_sum_le (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := f)
    (fun _ _ ↦ inv_nonneg.mpr hcpos.le) (by simp [nsmul_eq_mul, mul_inv_cancel₀ hcpos.ne']) hf
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [show (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i = (∑ i ∈ s, f i) / (s.card : ℝ) by rw [div_eq_inv_mul]]
    at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul

/-- Finite-upgrade reduction for the minimal base-case total cost over `0 ≤ N ≤ ⌊N̄⌋`. -/
theorem minBaseCost_eq_inf_range_sInf {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 ≤ H) :
    minBaseCost H (cycleCost v c_f h k) c₀ =
      (Finset.range (⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊ + 1)).inf'
        Finset.nonempty_range_add_one (fun N ↦ (N : ℝ) * c₀ +
          sInf { y | ∃ pi : UpgradePolicy H,
            pi.N = N ∧ y = ∑ i, cycleCost v c_f h k (pi.T i) }) := by
  set C := cycleCost v c_f h k
  let S : ℕ → Set ℝ := fun N ↦ { y | ∃ pi : UpgradePolicy H, pi.N = N ∧ y = ∑ i, C (pi.T i) }
  have hS_ne : ∀ N, (S N).Nonempty := fun N ↦
    ⟨_, UpgradePolicy.equidistant hH N, UpgradePolicy.equidistant_N hH N, rfl⟩
  have hS_bdd : ∀ N, BddBelow (S N) := fun N ↦ ⟨((N : ℝ) + 1) * (-v 0), by
    rintro _ ⟨pi, rfl, rfl⟩
    exact (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      neg_salvage_zero_le_cycleCost hc (pi.nonneg i)).trans_eq' (by simp [nsmul_eq_mul])⟩
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun N _ ↦ ?_
    have hle : minBaseCost H C c₀ - (N : ℝ) * c₀ ≤ sInf (S N) :=
      le_csInf (hS_ne N) fun y ⟨pi, hN, hy⟩ ↦ by
        subst hN hy; have hm := minBaseCost_le_baseCost hc pi; rw [baseCost_def] at hm; linarith
    linarith
  · obtain ⟨pi, hopt⟩ := exists_isOptimalBase hc hH
    have hmem : pi.N ∈ Finset.range (⌊upperBoundUpgrades c₀ v C H⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (le_upperBound_of_isOptimalBase hc hopt)))
    have hinf_le := Finset.inf'_le (fun N : ℕ ↦ (N : ℝ) * c₀ + sInf (S N)) hmem
    have hsInf_le : sInf (S pi.N) ≤ ∑ i, C (pi.T i) := csInf_le (hS_bdd pi.N) ⟨pi, rfl, rfl⟩
    have heq := hopt.baseCost_eq_minBaseCost; rw [baseCost_def] at heq; linarith

/-- The final cycle duration equals `H` minus the sum of the preceding `pi.N` cycle durations. -/
theorem UpgradePolicy.sub_sum_castSucc_eq_last {H : ℝ} (pi : UpgradePolicy H) :
    H - ∑ j : Fin pi.N, pi.T j.castSucc = pi.T (Fin.last pi.N) := by
  have hsum := pi.sum_eq; rw [Fin.sum_univ_castSucc] at hsum; linarith

/-- First-order necessary optimality condition: under interior differentiability of `cycleCost`, any
two cycles of a base-case optimal policy have equal marginal cycle cost `deriv C`. -/
theorem deriv_eq_of_isOptimalBase {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hdiff : DifferentiableOn ℝ (cycleCost v c_f h k) (Set.Ioo 0 H))
    {pi : UpgradePolicy H} (hopt : IsOptimalBase (cycleCost v c_f h k) c₀ pi)
    (i j : Fin (pi.N + 1)) :
    deriv (cycleCost v c_f h k) (pi.T i) = deriv (cycleCost v c_f h k) (pi.T j) := by
  by_cases hij : i = j
  · rw [hij]
  · set C := cycleCost v c_f h k
    have hi_pos : 0 < pi.T i := cycle_pos_of_isOptimalBase hc hH hopt i
    have hj_pos : 0 < pi.T j := cycle_pos_of_isOptimalBase hc hH hopt j
    have hij_le : pi.T i + pi.T j ≤ H := pi.add_T_le_horizon hij
    have hi_diff := (hdiff (pi.T i) ⟨hi_pos, by linarith⟩).differentiableAt
      (Ioo_mem_nhds hi_pos (by linarith))
    have hj_diff := (hdiff (pi.T j) ⟨hj_pos, by linarith⟩).differentiableAt
      (Ioo_mem_nhds hj_pos (by linarith))
    let g : ℝ → ℝ := fun δ ↦ C (pi.T i + δ) + C (pi.T j - δ)
    have hg_deriv : HasDerivAt g (deriv C (pi.T i) - deriv C (pi.T j)) 0 := by
      have h1 : HasDerivAt (fun δ : ℝ ↦ pi.T i + δ) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (pi.T i)
      have h2 : HasDerivAt (fun δ : ℝ ↦ pi.T j - δ) (-1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (pi.T j)
      have hi_d0 : HasDerivAt C (deriv C (pi.T i)) (pi.T i + 0) := by simpa using hi_diff.hasDerivAt
      have hj_d0 : HasDerivAt C (deriv C (pi.T j)) (pi.T j - 0) := by simpa using hj_diff.hasDerivAt
      convert (hi_d0.comp (0 : ℝ) h1).add (hj_d0.comp (0 : ℝ) h2) using 1 <;> [rfl; ring]
    have hg_min : IsLocalMin g 0 := by
      have hε : 0 < min (pi.T i) (pi.T j) := lt_min hi_pos hj_pos
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) fun δ hδ ↦ ?_
      have hle := hopt (pi.replacePair i j hij (pi.T i + δ) (pi.T j - δ)
        (by linarith [hδ.1, min_le_left (pi.T i) (pi.T j)])
        (by linarith [hδ.2, min_le_right (pi.T i) (pi.T j)]) (by ring))
      rw [baseCost_replacePair] at hle; dsimp only [g]; simp only [add_zero, sub_zero]; linarith
    linarith [hg_min.hasDerivAt_eq_zero hg_deriv]

/-- Candidate set of positive inter-upgrade vectors `t : Fin N → ℝ` satisfying stationarity. -/
@[expose] def baseCandidateSet (C : ℝ → ℝ) (H : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  { t | (∀ i, 0 < t i) ∧ ∑ j, t j < H ∧ ∀ i, deriv C (t i) = deriv C (H - ∑ j, t j) }

/-- Explicit set-builder unfolding of `baseCandidateSet`. -/
theorem baseCandidateSet_def (C : ℝ → ℝ) (H : ℝ) (N : ℕ) : baseCandidateSet C H N =
    { t | (∀ i, 0 < t i) ∧ ∑ j, t j < H ∧ ∀ i, deriv C (t i) = deriv C (H - ∑ j, t j) } := rfl

@[simp]
theorem mem_baseCandidateSet_iff {C : ℝ → ℝ} {H : ℝ} {N : ℕ} {t : Fin N → ℝ} :
    t ∈ baseCandidateSet C H N ↔
      (∀ i, 0 < t i) ∧ ∑ j, t j < H ∧ ∀ i, deriv C (t i) = deriv C (H - ∑ j, t j) := Iff.rfl

/-- Every base-case optimal policy over `H > 0` under interior differentiability of `cycleCost` has
its inter-upgrade vector in `baseCandidateSet`. -/
theorem mem_baseCandidateSet_of_isOptimalBase {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hdiff : DifferentiableOn ℝ (cycleCost v c_f h k) (Set.Ioo 0 H))
    {pi : UpgradePolicy H} (hopt : IsOptimalBase (cycleCost v c_f h k) c₀ pi) :
    (fun i : Fin pi.N ↦ pi.T i.castSucc) ∈ baseCandidateSet (cycleCost v c_f h k) H pi.N :=
  ⟨fun i ↦ cycle_pos_of_isOptimalBase hc hH hopt i.castSucc,
   by linarith [cycle_pos_of_isOptimalBase hc hH hopt (Fin.last pi.N), pi.sub_sum_castSucc_eq_last],
   fun i ↦ pi.sub_sum_castSucc_eq_last.symm ▸
     deriv_eq_of_isOptimalBase hc hH hdiff hopt i.castSucc (Fin.last pi.N)⟩

/-! ### Convex Cycle Costs -/

/-- Under convex cycle costs on `[0, H]`, `equidistantBaseCost` minorizes `baseCost`. -/
theorem equidistantBaseCost_le_baseCost_of_convexOn {H : ℝ} {C : ℝ → ℝ} (c₀ : ℝ)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) C) (pi : UpgradePolicy H) :
    equidistantBaseCost C c₀ H pi.N ≤ baseCost C c₀ pi := by
  rw [equidistantBaseCost_def, baseCost_def]
  have hj := card_mul_map_avg_le_sum (s := (Finset.univ : Finset (Fin (pi.N + 1))))
    Finset.univ_nonempty hConv (fun i _ ↦ pi.T_mem_Icc i)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, pi.sum_eq] at hj
  linarith

/-- Under convex cycle costs, an equidistant policy with `Nstar ≤ N̄` upgrades is optimal. -/
theorem exists_equidistant_isOptimalBase_of_convexOn {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k)) :
    ∃ Nstar : ℕ, (Nstar : ℝ) ≤ upperBoundUpgrades c₀ v (cycleCost v c_f h k) H ∧
      IsOptimalBase (cycleCost v c_f h k) c₀ (UpgradePolicy.equidistant hH Nstar) := by
  obtain ⟨pi, hopt⟩ := exists_isOptimalBase hc hH
  refine ⟨pi.N, le_upperBound_of_isOptimalBase hc hopt, fun pi' ↦ ?_⟩
  rw [baseCost_equidistant]
  exact le_trans (equidistantBaseCost_le_baseCost_of_convexOn c₀ hConv pi) (hopt pi')

/-- Closed-form finite minimum formula for `minBaseCost` under convex cycle costs. -/
theorem minBaseCost_eq_inf_equidistantBaseCost_of_convexOn {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k)) :
    minBaseCost H (cycleCost v c_f h k) c₀ =
      (Finset.range (⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊ + 1)).inf'
        Finset.nonempty_range_add_one
        (fun N ↦ equidistantBaseCost (cycleCost v c_f h k) c₀ H N) := by
  set C := cycleCost v c_f h k; apply le_antisymm
  · refine Finset.le_inf' _ _ fun N _ ↦ ?_
    simpa [baseCost_equidistant] using minBaseCost_le_baseCost hc (UpgradePolicy.equidistant hH N)
  · obtain ⟨Nstar, hN_ub, hopt⟩ := exists_equidistant_isOptimalBase_of_convexOn hc hH hConv
    have hmem : Nstar ∈ Finset.range (⌊upperBoundUpgrades c₀ v C H⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hN_ub))
    exact (Finset.inf'_le (fun N ↦ equidistantBaseCost C c₀ H N) hmem).trans_eq
      ((baseCost_equidistant C c₀ hH Nstar).symm.trans hopt.baseCost_eq_minBaseCost)

/-- Under strictly convex cycle costs on `[0, H]`, every base-case optimal policy has at most `N̄`
upgrades and equidistant cycle lengths `H / (N + 1)`. -/
theorem eq_equidistant_of_strictConvexOn {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ}
    (hConv : StrictConvexOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k))
    {pi : UpgradePolicy H} (hopt : IsOptimalBase (cycleCost v c_f h k) c₀ pi) :
    (pi.N : ℝ) ≤ upperBoundUpgrades c₀ v (cycleCost v c_f h k) H ∧
      ∀ i, pi.T i = H / ((pi.N : ℝ) + 1) := by
  refine ⟨le_upperBound_of_isOptimalBase hc hopt, fun i ↦ ?_⟩
  have hconst : ∀ j : Fin (pi.N + 1), pi.T i = pi.T j := fun j ↦ by
    by_contra hne; have hij : i ≠ j := fun h ↦ hne (congrArg pi.T h)
    set m := (pi.T i + pi.T j) / 2
    have hm0 : 0 ≤ m := div_nonneg (add_nonneg (pi.nonneg i) (pi.nonneg j)) (by norm_num)
    have hstrict := hConv.2 (pi.T_mem_Icc i) (pi.T_mem_Icc j) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    rw [show 1 / 2 * pi.T i + 1 / 2 * pi.T j = m by ring] at hstrict
    have hle := hopt (pi.replacePair i j hij m m hm0 hm0 (by ring))
    rw [baseCost_replacePair] at hle; linarith
  have hsum := pi.sum_eq; rw [Finset.sum_congr rfl fun j _ ↦ (hconst j).symm] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum
  exact (eq_div_iff (by positivity : (0 : ℝ) < (pi.N : ℝ) + 1).ne').mpr (by linarith)

/-- Continuous convexity of `s ↦ s c₀ + (s + 1) C(H / (s + 1))` on `[0, ∞)` under convex `C`. -/
theorem convexOn_equidistantBaseCost_real {C : ℝ → ℝ} (c₀ : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) C) :
    ConvexOn ℝ (Set.Ici 0) (fun s : ℝ ↦ s * c₀ + (s + 1) * C (H / (s + 1))) := by
  refine ⟨convex_Ici 0, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  have hs₁_ge : 0 ≤ s₁ := hs₁; have hs₂_ge : 0 ≤ s₂ := hs₂; set s := a * s₁ + b * s₂
  have hs1_pos : 0 < s₁ + 1 := by linarith
  have hs2_pos : 0 < s₂ + 1 := by linarith
  have hs_eq : s + 1 = a * (s₁ + 1) + b * (s₂ + 1) := by
    change a * s₁ + b * s₂ + 1 = a * (s₁ + 1) + b * (s₂ + 1); linarith
  have hs_pos : 0 < s + 1 := by nlinarith
  set α := a * (s₁ + 1) / (s + 1); set β := b * (s₂ + 1) / (s + 1)
  have hαβ : α + β = 1 := by dsimp only [α, β]; rw [← add_div, ← hs_eq, div_self hs_pos.ne']
  have hcomb : α * (H / (s₁ + 1)) + β * (H / (s₂ + 1)) = H / (s + 1) := by
    dsimp only [α, β]
    rw [show a * (s₁ + 1) / (s + 1) * (H / (s₁ + 1)) = a * H / (s + 1) by
          field_simp [hs_pos.ne', hs1_pos.ne'],
        show b * (s₂ + 1) / (s + 1) * (H / (s₂ + 1)) = b * H / (s + 1) by
          field_simp [hs_pos.ne', hs2_pos.ne'], ← add_div, ← add_mul, hab, one_mul]
  have hj := hConv.2 ⟨div_nonneg hH hs1_pos.le, div_le_self hH (by linarith)⟩
    ⟨div_nonneg hH hs2_pos.le, div_le_self hH (by linarith)⟩
    (div_nonneg (mul_nonneg ha hs1_pos.le) hs_pos.le)
    (div_nonneg (mul_nonneg hb hs2_pos.le) hs_pos.le) hαβ
  simp only [smul_eq_mul] at hj; rw [hcomb] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hs_pos.le
  rw [show (s + 1) * (α * C (H / (s₁ + 1)) + β * C (H / (s₂ + 1))) =
      a * (s₁ + 1) * C (H / (s₁ + 1)) + b * (s₂ + 1) * C (H / (s₂ + 1)) by
    dsimp only [α, β]; field_simp [hs_pos.ne']] at hmul
  simp only [smul_eq_mul]; dsimp only [s] at hmul ⊢; linarith

/-- Discrete second-difference convexity of `N ↦ equidistantBaseCost C c₀ H N` under convex `C`. -/
theorem equidistantBaseCost_second_diff_nonneg {C : ℝ → ℝ} (c₀ : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) C) (N : ℕ) :
    0 ≤ equidistantBaseCost C c₀ H (N + 2) - 2 * equidistantBaseCost C c₀ H (N + 1) +
      equidistantBaseCost C c₀ H N := by
  have hreal := (convexOn_equidistantBaseCost_real c₀ hH hConv).2
    (Set.mem_Ici.mpr (Nat.cast_nonneg N)) (Set.mem_Ici.mpr (Nat.cast_nonneg (N + 2)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hreal
  rw [show (1 / 2 : ℝ) * (N : ℝ) + 1 / 2 * ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) by
    push_cast; ring] at hreal
  rw [equidistantBaseCost_def, equidistantBaseCost_def, equidistantBaseCost_def]; linarith

/-- Monotonicity of consecutive first differences of `equidistantBaseCost` under convex `C`. -/
theorem equidistantBaseCost_diff_le_diff {C : ℝ → ℝ} (c₀ : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) C) (N : ℕ) :
    equidistantBaseCost C c₀ H (N + 1) - equidistantBaseCost C c₀ H N ≤
      equidistantBaseCost C c₀ H (N + 2) - equidistantBaseCost C c₀ H (N + 1) := by
  linarith [equidistantBaseCost_second_diff_nonneg c₀ hH hConv N]

private lemma convexOn_Ici_three_le {F : ℝ → ℝ} (hF : ConvexOn ℝ (Set.Ici 0) F)
    {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    (z - x) * F y ≤ (z - y) * F x + (y - x) * F z := by
  have hzx : 0 < z - x := sub_pos.mpr hxz
  have hj := hF.2 hx (le_trans hx hxz.le) (div_nonneg (sub_nonneg.mpr hyz) hzx.le)
    (div_nonneg (sub_nonneg.mpr hxy) hzx.le) (by field_simp [hzx.ne']; ring)
  simp only [smul_eq_mul] at hj
  rw [show (z - y) / (z - x) * x + (y - x) / (z - x) * z = y by field_simp [hzx.ne']; ring] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hzx.le
  rwa [show (z - x) * ((z - y) / (z - x) * F x + (y - x) / (z - x) * F z) =
    (z - y) * F x + (y - x) * F z by field_simp [hzx.ne']] at hmul

/-- Discrete unimodality criterion: local optimality against immediate integer neighbors implies
global optimality of `Nstar` for `equidistantBaseCost` under convex `C`. -/
theorem equidistantBaseCost_le_of_local_min {C : ℝ → ℝ} (c₀ : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) C) {Nstar : ℕ}
    (hprev : ∀ m, Nstar = m + 1 → equidistantBaseCost C c₀ H Nstar ≤ equidistantBaseCost C c₀ H m)
    (hnext : equidistantBaseCost C c₀ H Nstar ≤ equidistantBaseCost C c₀ H (Nstar + 1))
    (N : ℕ) : equidistantBaseCost C c₀ H Nstar ≤ equidistantBaseCost C c₀ H N := by
  let F : ℝ → ℝ := fun s ↦ s * c₀ + (s + 1) * C (H / (s + 1))
  have hF := convexOn_equidistantBaseCost_real c₀ hH hConv
  have hFeq : ∀ k : ℕ, equidistantBaseCost C c₀ H k = F k := fun _ ↦ equidistantBaseCost_def ..
  rcases lt_trichotomy N Nstar with hlt | rfl | hgt
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le N) hlt))
    have hpm := hprev m hm; rw [hFeq, hFeq] at hpm; rw [hFeq, hFeq]
    have hca : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N ≤ m)
    have hab : (m : ℝ) < (Nstar : ℝ) := by exact_mod_cast (by omega : m < Nstar)
    nlinarith [convexOn_Ici_three_le hF (Nat.cast_nonneg N) hca hab.le (lt_of_le_of_lt hca hab)]
  · exact le_rfl
  · rw [hFeq, hFeq] at hnext ⊢
    have hab : (Nstar : ℝ) < ((Nstar + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self Nstar
    have hbc : ((Nstar + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgt
    nlinarith [convexOn_Ici_three_le hF (Nat.cast_nonneg Nstar) hab.le hbc (lt_of_lt_of_le hab hbc)]

/-- Strict discrete unimodality criterion over all `N ≠ Nstar` under convex `C`. -/
theorem equidistantBaseCost_lt_of_strict_local_min {C : ℝ → ℝ} (c₀ : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) C) {Nstar : ℕ}
    (hprev : ∀ m, Nstar = m + 1 → equidistantBaseCost C c₀ H Nstar < equidistantBaseCost C c₀ H m)
    (hnext : equidistantBaseCost C c₀ H Nstar < equidistantBaseCost C c₀ H (Nstar + 1))
    {N : ℕ} (hN : N ≠ Nstar) : equidistantBaseCost C c₀ H Nstar < equidistantBaseCost C c₀ H N := by
  let F : ℝ → ℝ := fun s ↦ s * c₀ + (s + 1) * C (H / (s + 1))
  have hF := convexOn_equidistantBaseCost_real c₀ hH hConv
  have hFeq : ∀ k : ℕ, equidistantBaseCost C c₀ H k = F k := fun _ ↦ equidistantBaseCost_def ..
  rcases lt_trichotomy N Nstar with hlt | rfl | hgt
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le N) hlt))
    have hpm := hprev m hm; rw [hFeq, hFeq] at hpm; rw [hFeq, hFeq]
    have hca : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N ≤ m)
    have hab : (m : ℝ) < (Nstar : ℝ) := by exact_mod_cast (by omega : m < Nstar)
    nlinarith [convexOn_Ici_three_le hF (Nat.cast_nonneg N) hca hab.le (lt_of_le_of_lt hca hab)]
  · exact False.elim (hN rfl)
  · rw [hFeq, hFeq] at hnext ⊢
    have hab : (Nstar : ℝ) < ((Nstar + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self Nstar
    have hbc : ((Nstar + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgt
    nlinarith [convexOn_Ici_three_le hF (Nat.cast_nonneg Nstar) hab.le hbc (lt_of_lt_of_le hab hbc)]

/-! ### Convex Cycle Cost Numerical Benchmarks -/

private lemma rpow_ten_of_inv_ten {a : ℝ} (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
private lemma rpow_inv_ten_lt {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (h : a < y ^ (10 : ℕ)) :
    a ^ ((1 : ℝ) / 10) < y := lt_of_pow_lt_pow_left₀ 10 hy (by rwa [rpow_ten_of_inv_ten ha])
private lemma lt_rpow_inv_ten {a y : ℝ} (ha : 0 ≤ a) (h : y ^ (10 : ℕ) < a) :
    y < a ^ ((1 : ℝ) / 10) :=
  lt_of_pow_lt_pow_left₀ 10 (Real.rpow_nonneg ha _) (by rwa [rpow_ten_of_inv_ten ha])
private lemma rpow_eleven_tenths_eq {t : ℝ} (ht : 0 ≤ t) :
    t ^ ((11 : ℝ) / 10) = t * t ^ ((1 : ℝ) / 10) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [Real.zero_rpow (by norm_num)]; ring
  · rw [show ((11 : ℝ) / 10) = 1 + (1 : ℝ) / 10 by norm_num, Real.rpow_add hpos, Real.rpow_one]

/-- Linearly decreasing salvage value `v(t) = -t / 3` for the convex cycle cost settings. -/
noncomputable def ex43Salvage (t : ℝ) : ℝ := -t / 3

/-- Functionality gap penalty `c_f(t) = t / 24 + (11 / 100) t^(1/10)` (`t > 0`) in Setting A. -/
noncomputable def ex43GapA (t : ℝ) : ℝ := by
  classical exact if t ≤ 0 then 0 else t / 24 + (11 / 100) * t ^ ((1 : ℝ) / 10)

/-- Functionality gap penalty `c_f(t) = t^2 / 48 + (11 / 100) t^(1/10)` (`t > 0`) in Setting B. -/
noncomputable def ex43GapB (t : ℝ) : ℝ := by
  classical exact if t ≤ 0 then 0 else t ^ 2 / 48 + (11 / 100) * t ^ ((1 : ℝ) / 10)

private lemma strictConvexOn_tenth_rpow :
    StrictConvexOn ℝ (Set.Icc 0 30) (fun t : ℝ ↦ (1 / 10) * t ^ ((11 : ℝ) / 10)) := by
  have hr := (strictConvexOn_rpow (by norm_num : (1 : ℝ) < 11 / 10)).subset
    Set.Icc_subset_Ici_self (convex_Icc 0 30)
  refine ⟨convex_Icc 0 30, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := mul_lt_mul_of_pos_left (hr.2 hx hy hxy ha hb hab) (by norm_num : (0 : ℝ) < 1 / 10)
  simp only [smul_eq_mul] at h ⊢; linarith

private abbrev Ex43Pack (d : ℕ) (c : ℝ) (c_f : ℝ → ℝ) : Prop :=
  CostAssumptions 4 ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0) ∧
  (∀ T ≥ 0, cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0) T =
    T / 3 + (c / ((d : ℝ) + 1)) * T ^ (d + 1) + (1 / 10) * T ^ ((11 : ℝ) / 10)) ∧
  StrictConvexOn ℝ (Set.Icc 0 30) (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0))

private lemma ex43_poly_helper (d : ℕ) (hd : 1 ≤ d) {c : ℝ} (hc : 0 ≤ c) {c_f : ℝ → ℝ}
    (hcf0 : c_f 0 = 0)
    (hcf_pos : ∀ t > 0, c_f t = c * t ^ d + (11 / 100) * t ^ ((1 : ℝ) / 10)) :
    Ex43Pack d c c_f := by
  have hca : CostAssumptions 4 ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0) :=
    { c₀_pos := by norm_num, salvage_zero_lt := by simp [ex43Salvage]
      salvage_antitone := fun _ _ _ _ hab ↦ by dsimp [ex43Salvage]; linarith
      salvage_differentiable := ((differentiable_id.neg).div_const 3).differentiableOn
      gap_zero := hcf0
      gap_monotone := fun a ha b hb hab ↦ by
        rcases eq_or_lt_of_le (ha : 0 ≤ a) with rfl | hapos
        · rcases eq_or_lt_of_le (hb : 0 ≤ b) with rfl | hbpos
          · exact le_rfl
          · rw [hcf0, hcf_pos b hbpos]; positivity
        · rw [hcf_pos a hapos, hcf_pos b (lt_of_lt_of_le hapos hab)]
          nlinarith [pow_le_pow_left₀ hapos.le hab d,
            Real.rpow_le_rpow hapos.le hab (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      rate_nonneg := fun _ _ ↦ le_rfl, repair_nonneg := fun _ _ ↦ le_rfl
      rate_monotone := fun _ _ _ _ _ ↦ le_rfl, repair_monotone := fun _ _ _ _ _ ↦ le_rfl }
  have hC : ∀ T ≥ 0, cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0) T =
      T / 3 + (c / ((d : ℝ) + 1)) * T ^ (d + 1) + (1 / 10) * T ^ ((11 : ℝ) / 10) := fun T hT ↦ by
    rw [cycleCost_def]
    have heq : Set.EqOn c_f (fun t ↦ c * t ^ d + (11 / 100) * t ^ ((1 : ℝ) / 10))
        (Set.uIcc 0 T) := fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · dsimp only; rw [hcf0, zero_pow (by omega : d ≠ 0), Real.zero_rpow (by norm_num)]; ring
      · exact hcf_pos t hpos
    rw [intervalIntegral.integral_congr heq]
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hderiv : ∀ x ∈ Set.uIcc 0 T,
        HasDerivAt (fun t : ℝ ↦ (c / ((d : ℝ) + 1)) * t ^ (d + 1) +
          (1 / 10) * t ^ ((11 : ℝ) / 10))
          (c * x ^ d + (11 / 100) * x ^ ((1 : ℝ) / 10)) x := fun x _ ↦ by
      have hp1 : HasDerivAt (fun t : ℝ ↦ (c / ((d : ℝ) + 1)) * t ^ (d + 1)) (c * x ^ d) x := by
        convert ((hasDerivAt_pow (d + 1) x).const_mul (c / ((d : ℝ) + 1))) using 1
        push_cast; field_simp [hd1_pos.ne']
      have hr := (Real.hasDerivAt_rpow_const (x := x) (p := (11 : ℝ) / 10)
        (Or.inr (by norm_num))).const_mul (1 / 10 : ℝ)
      rw [show (11 : ℝ) / 10 - 1 = (1 : ℝ) / 10 by norm_num] at hr
      exact hp1.add (by convert hr using 1; ring)
    have hint := (hca.toFunctionalityGapAssumptions.intervalIntegrable le_rfl hT).congr
      (fun t ht ↦ heq (Set.uIoc_subset_uIcc ht))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [ex43Salvage, zero_pow (by omega : d + 1 ≠ 0),
      Real.zero_rpow (by norm_num : ((11 : ℝ) / 10) ≠ 0), mul_zero, intervalIntegral.integral_zero]
    ring
  have hlin : ConvexOn ℝ (Set.Icc 0 30) (fun t : ℝ ↦ t / 3) :=
    ((convexOn_id (convex_Icc 0 30)).smul (by norm_num : (0 : ℝ) ≤ 1 / 3)).congr
      fun t _ ↦ by simp [smul_eq_mul]; ring
  have hpow : ConvexOn ℝ (Set.Icc 0 30) (fun t : ℝ ↦ (c / ((d : ℝ) + 1)) * t ^ (d + 1)) :=
    ((convexOn_pow (d + 1)).subset Set.Icc_subset_Ici_self (convex_Icc 0 30)).smul
      (div_nonneg hc (by positivity))
  exact ⟨hca, hC, ((hlin.add hpow).add_strictConvexOn strictConvexOn_tenth_rpow).congr
    fun t ht ↦ (hC t ht.1).symm⟩

private theorem ex43A_pack : Ex43Pack 1 (1 / 24) ex43GapA :=
  ex43_poly_helper 1 le_rfl (by norm_num) (by simp [ex43GapA])
    (fun t ht ↦ by simp [ex43GapA, not_le.mpr ht]; ring)
private theorem ex43B_pack : Ex43Pack 2 (1 / 48) ex43GapB :=
  ex43_poly_helper 2 (by omega) (by norm_num) (by simp [ex43GapB])
    (fun t ht ↦ by simp [ex43GapB, not_le.mpr ht]; ring)
/-- Standing cost assumptions for convex Setting A (`H = 30`, `c₀ = 4`). -/
theorem ex43A_costAssumptions : CostAssumptions 4 ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0) :=
  ex43A_pack.1
/-- Standing cost assumptions for convex Setting B (`H = 30`, `c₀ = 4`). -/
theorem ex43B_costAssumptions : CostAssumptions 4 ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0) :=
  ex43B_pack.1
/-- Closed-form cycle cost `C_A(T)` for `T ≥ 0` in Setting A. -/
theorem ex43A_cycleCost_eq {T : ℝ} (hT : 0 ≤ T) :
    cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0) T =
      T / 3 + (3 / 16) * (T / 3) ^ 2 + (1 / 10) * T ^ ((11 : ℝ) / 10) := by
  rw [ex43A_pack.2.1 T hT]; push_cast; ring
/-- Closed-form cycle cost `C_B(T)` for `T ≥ 0` in Setting B. -/
theorem ex43B_cycleCost_eq {T : ℝ} (hT : 0 ≤ T) :
    cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0) T =
      T / 3 + (3 / 16) * (T / 3) ^ 3 + (1 / 10) * T ^ ((11 : ℝ) / 10) := by
  rw [ex43B_pack.2.1 T hT]; push_cast; ring
/-- Strict convexity of `cycleCost` on `[0, 30]` in Setting A. -/
theorem ex43A_strictConvexOn :
    StrictConvexOn ℝ (Set.Icc 0 30) (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) :=
  ex43A_pack.2.2
/-- Convexity of `cycleCost` on `[0, 30]` in Setting A. -/
theorem ex43A_convexOn :
    ConvexOn ℝ (Set.Icc 0 30) (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) :=
  ex43A_strictConvexOn.convexOn
/-- Strict convexity of `cycleCost` on `[0, 30]` in Setting B. -/
theorem ex43B_strictConvexOn :
    StrictConvexOn ℝ (Set.Icc 0 30) (cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0)) :=
  ex43B_pack.2.2
private lemma unique_optimal_of_strict_neighbors {c_f : ℝ → ℝ}
    (hc : CostAssumptions 4 ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0))
    (hsc : StrictConvexOn ℝ (Set.Icc 0 30) (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)))
    {Nstar : ℕ}
    (hprev : ∀ m, Nstar = m + 1 →
      equidistantBaseCost (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 Nstar <
        equidistantBaseCost (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 m)
    (hnext : equidistantBaseCost (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 Nstar <
      equidistantBaseCost (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 (Nstar + 1)) :
    IsOptimalBase (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)) 4
      (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) Nstar) ∧
    ∀ pi : UpgradePolicy 30,
      IsOptimalBase (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)) 4 pi ↔
        pi = UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) Nstar := by
  have hopt_eq : IsOptimalBase (cycleCost ex43Salvage c_f (fun _ ↦ 0) (fun _ ↦ 0)) 4
      (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) Nstar) := fun pi ↦ by
    rw [baseCost_equidistant]
    exact le_trans (equidistantBaseCost_le_of_local_min 4 (by norm_num) hsc.convexOn
      (fun m hm ↦ (hprev m hm).le) hnext.le pi.N)
      (equidistantBaseCost_le_baseCost_of_convexOn 4 hsc.convexOn pi)
  refine ⟨hopt_eq, fun pi ↦ ⟨fun hopt ↦ ?_, fun h ↦ h ▸ hopt_eq⟩⟩
  have hT := (eq_equidistant_of_strictConvexOn hc hsc hopt).2
  have hNs : pi.N = Nstar := by
    by_contra hne
    have hlt := equidistantBaseCost_lt_of_strict_local_min 4 (by norm_num) hsc.convexOn hprev
      hnext hne
    have hle1 := equidistantBaseCost_le_baseCost_of_convexOn 4 hsc.convexOn pi
    have hle2 := hopt (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) Nstar)
    rw [baseCost_equidistant] at hle2; linarith
  have hNs_real : (pi.N : ℝ) = (Nstar : ℝ) := by exact_mod_cast hNs
  refine UpgradePolicy.ext hNs ((Fin.heq_fun_iff (congrArg (· + 1) hNs)).mpr fun i ↦ ?_)
  rw [hT i, hNs_real]
  exact (UpgradePolicy.equidistant_T (by norm_num : (0 : ℝ) ≤ 30) Nstar ⟨i.1, by simp; omega⟩).symm
/-- In Setting A (`H = 30`, `c₀ = 4`), `N = 1` equidistant upgrade strictly beats `N = 0`. -/
theorem ex43A_equidistant_lt_zero :
    equidistantBaseCost (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 1 <
      equidistantBaseCost (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 0 := by
  rw [equidistantBaseCost_def, equidistantBaseCost_def,
    show (30 : ℝ) / ((1 : ℕ) + 1) = 15 by norm_num, show (30 : ℝ) / ((0 : ℕ) + 1) = 30 by norm_num,
    ex43A_cycleCost_eq (by norm_num), ex43A_cycleCost_eq (by norm_num),
    rpow_eleven_tenths_eq (by norm_num), rpow_eleven_tenths_eq (by norm_num)]
  push_cast; linarith [rpow_inv_ten_lt (a := 15) (y := 33 / 25) (by norm_num) (by norm_num)
    (by norm_num), lt_rpow_inv_ten (a := 30) (y := 1) (by norm_num) (by norm_num)]
/-- In Setting A (`H = 30`, `c₀ = 4`), `N = 1` equidistant upgrade strictly beats `N = 2`. -/
theorem ex43A_equidistant_lt_two :
    equidistantBaseCost (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 1 <
      equidistantBaseCost (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 2 := by
  rw [equidistantBaseCost_def, equidistantBaseCost_def,
    show (30 : ℝ) / ((1 : ℕ) + 1) = 15 by norm_num, show (30 : ℝ) / ((2 : ℕ) + 1) = 10 by norm_num,
    ex43A_cycleCost_eq (by norm_num), ex43A_cycleCost_eq (by norm_num),
    rpow_eleven_tenths_eq (by norm_num), rpow_eleven_tenths_eq (by norm_num)]
  push_cast; linarith [rpow_inv_ten_lt (a := 15) (y := 33 / 25) (by norm_num) (by norm_num)
    (by norm_num), lt_rpow_inv_ten (a := 10) (y := 5 / 4) (by norm_num) (by norm_num)]
/-- In Setting A (`H = 30`, `c₀ = 4`), upgrading once at `T = 15` is globally optimal. -/
theorem ex43A_isOptimalBase_one :
    IsOptimalBase (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) 4
      (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) 1) :=
  (unique_optimal_of_strict_neighbors ex43A_costAssumptions ex43A_strictConvexOn
    (fun m hm ↦ by rw [show m = 0 by omega]; exact ex43A_equidistant_lt_zero)
    ex43A_equidistant_lt_two).1
/-- In Setting A (`H = 30`, `c₀ = 4`), `N = 1` (`T = 15`) is the unique base-case optimal policy. -/
theorem ex43A_unique_optimal (pi : UpgradePolicy 30) :
    IsOptimalBase (cycleCost ex43Salvage ex43GapA (fun _ ↦ 0) (fun _ ↦ 0)) 4 pi ↔
      pi = UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) 1 :=
  (unique_optimal_of_strict_neighbors ex43A_costAssumptions ex43A_strictConvexOn
    (fun m hm ↦ by rw [show m = 0 by omega]; exact ex43A_equidistant_lt_zero)
    ex43A_equidistant_lt_two).2 pi
/-- In Setting B (`H = 30`, `c₀ = 4`), `N = 4` equidistant upgrades strictly beat `N = 3`. -/
theorem ex43B_equidistant_lt_three :
    equidistantBaseCost (cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 4 <
      equidistantBaseCost (cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 3 := by
  rw [equidistantBaseCost_def, equidistantBaseCost_def,
    show (30 : ℝ) / ((4 : ℕ) + 1) = 6 by norm_num,
    show (30 : ℝ) / ((3 : ℕ) + 1) = 15 / 2 by norm_num,
    ex43B_cycleCost_eq (by norm_num), ex43B_cycleCost_eq (by norm_num),
    rpow_eleven_tenths_eq (by norm_num), rpow_eleven_tenths_eq (by norm_num)]
  push_cast; linarith [rpow_inv_ten_lt (a := 6) (y := 6 / 5) (by norm_num) (by norm_num)
    (by norm_num), lt_rpow_inv_ten (a := 15 / 2) (y := 61 / 50) (by norm_num) (by norm_num)]
/-- In Setting B (`H = 30`, `c₀ = 4`), `N = 4` equidistant upgrades strictly beat `N = 5`. -/
theorem ex43B_equidistant_lt_five :
    equidistantBaseCost (cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 4 <
      equidistantBaseCost (cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0)) 4 30 5 := by
  rw [equidistantBaseCost_def, equidistantBaseCost_def,
    show (30 : ℝ) / ((4 : ℕ) + 1) = 6 by norm_num, show (30 : ℝ) / ((5 : ℕ) + 1) = 5 by norm_num,
    ex43B_cycleCost_eq (by norm_num), ex43B_cycleCost_eq (by norm_num),
    rpow_eleven_tenths_eq (by norm_num), rpow_eleven_tenths_eq (by norm_num)]
  push_cast; linarith [rpow_inv_ten_lt (a := 6) (y := 6 / 5) (by norm_num) (by norm_num)
    (by norm_num), lt_rpow_inv_ten (a := 5) (y := 1) (by norm_num) (by norm_num)]
/-- In Setting B (`H = 30`, `c₀ = 4`), `N = 4` equidistant upgrades (`T = 6`) are optimal. -/
theorem ex43B_isOptimalBase_four :
    IsOptimalBase (cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0)) 4
      (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) 4) :=
  (unique_optimal_of_strict_neighbors ex43B_costAssumptions ex43B_strictConvexOn
    (fun m hm ↦ by rw [show m = 3 by omega]; exact ex43B_equidistant_lt_three)
    ex43B_equidistant_lt_five).1
/-- In Setting B (`H = 30`, `c₀ = 4`), `N = 4` (`T = 6`) is the unique base-case optimal policy. -/
theorem ex43B_unique_optimal (pi : UpgradePolicy 30) :
    IsOptimalBase (cycleCost ex43Salvage ex43GapB (fun _ ↦ 0) (fun _ ↦ 0)) 4 pi ↔
      pi = UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) 4 :=
  (unique_optimal_of_strict_neighbors ex43B_costAssumptions ex43B_strictConvexOn
    (fun m hm ↦ by rw [show m = 3 by omega]; exact ex43B_equidistant_lt_three)
    ex43B_equidistant_lt_five).2 pi
/-! ### Concave Cycle Costs -/
/-- Under concave cycle costs on `[0, H]` (`H > 0`), any policy executing `N ≥ 1` upgrades has
strictly higher base cost than never upgrading (`C(H)`). -/
theorem cycleCost_lt_baseCost_of_concave_of_pos {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hConc : ConcaveOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k))
    {pi : UpgradePolicy H} (hN : 1 ≤ pi.N) :
    cycleCost v c_f h k H < baseCost (cycleCost v c_f h k) c₀ pi := by
  set C := cycleCost v c_f h k
  have hpoint : ∀ i : Fin (pi.N + 1),
      (1 - pi.T i / H) * C 0 + (pi.T i / H) * C H ≤ C (pi.T i) := fun i ↦ by
    have hc_ineq := hConc.2 ⟨le_rfl, hH.le⟩ ⟨hH.le, le_rfl⟩
      (sub_nonneg.mpr ((div_le_one hH).mpr (pi.T_le_horizon i)))
      (div_nonneg (pi.nonneg i) hH.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc_ineq
    rwa [div_mul_cancel₀ _ hH.ne'] at hc_ineq
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpoint i
  have hθ_sum : ∑ i : Fin (pi.N + 1), pi.T i / H = 1 := by
    rw [← Finset.sum_div, pi.sum_eq, div_self hH.ne']
  have hlhs : ∑ i : Fin (pi.N + 1), ((1 - pi.T i / H) * C 0 + (pi.T i / H) * C H) =
      (pi.N : ℝ) * C 0 + C H := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hθ_sum]; push_cast; ring
  rw [hlhs, show C 0 = -v 0 from cycleCost_zero v c_f h k] at hsum
  have hN1 : (1 : ℝ) ≤ (pi.N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (pi.N : ℝ) * (c₀ - v 0) := mul_pos (by linarith) hc.c₀_sub_salvage_zero_pos
  rw [baseCost_def]; linarith
/-- Under concave cycle costs (`H > 0`), no policy with `N ≥ 1` upgrades is optimal. -/
theorem not_isOptimalBase_of_concave_of_pos {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hConc : ConcaveOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k))
    {pi : UpgradePolicy H} (hN : 1 ≤ pi.N) : ¬ IsOptimalBase (cycleCost v c_f h k) c₀ pi :=
  fun hopt ↦ by
    have hle := hopt (UpgradePolicy.noUpgrade hH.le); rw [baseCost_noUpgrade] at hle
    linarith [cycleCost_lt_baseCost_of_concave_of_pos hc hH hConc hN]
/-- Under concave cycle costs on `[0, H]` (`H > 0`), never upgrading is optimal in the base case. -/
theorem isOptimalBase_noUpgrade_of_concave {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hConc : ConcaveOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k)) :
    IsOptimalBase (cycleCost v c_f h k) c₀ (UpgradePolicy.noUpgrade hH.le) := fun pi ↦ by
  rw [baseCost_noUpgrade]
  rcases Nat.eq_zero_or_pos pi.N with hN0 | hNpos
  · rw [UpgradePolicy.eq_noUpgrade_of_N_eq_zero hN0 hH.le, baseCost_noUpgrade]
  · exact (cycleCost_lt_baseCost_of_concave_of_pos hc hH hConc hNpos).le

/-- Under concave cycle costs (`H > 0`), a policy is base-case optimal iff `pi.N = 0`. -/
theorem isOptimalBase_iff_N_eq_zero_of_concave {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hConc : ConcaveOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k)) (pi : UpgradePolicy H) :
    IsOptimalBase (cycleCost v c_f h k) c₀ pi ↔ pi.N = 0 :=
  ⟨fun hopt ↦ by
    by_contra hne
    exact not_isOptimalBase_of_concave_of_pos hc hH hConc (Nat.pos_of_ne_zero hne) hopt,
   fun hN0 ↦ UpgradePolicy.eq_noUpgrade_of_N_eq_zero hN0 hH.le ▸
     isOptimalBase_noUpgrade_of_concave hc hH hConc⟩

end Papers.arxiv_2202_12128

end
