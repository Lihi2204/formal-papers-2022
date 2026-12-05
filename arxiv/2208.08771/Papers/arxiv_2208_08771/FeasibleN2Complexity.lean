module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Francisco N. C. Sobral,
   "Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point
   algorithms for linear programming", arXiv:2208.08771, https://arxiv.org/abs/2208.08771.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08771.FeasibleN2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasible `𝒩₂` Worst-Case `O(n)` Complexity and Non-Vacuity (`arXiv:2208.08771`)

Completes Subsection 3.1 (`n2`) of Gondzio and Sobral (2022) under standard Lean axioms, building
on `Papers.arxiv_2208_08771.FeasibleN2`:

1. **Wright short-step admissibility & Newton preservation**: parameter validity
   (`n2_wright_params_valid`), uniform step-size lower bound `0.03 / √n`
   (`n2_stepsize_lower_bound`), and single-step Newton `𝒩₂(θ)` preservation
   (`newton_n2_nbhd_preservation`).
2. **Worst-case `O(n)` iteration complexity**: global `𝒩₂(0.4)` invariant, `1 - 0.012 / n`
   two-step complementarity contraction, and `O(n)` stopping bound via
   `armijo_geometric_iter_bound` (`feasibleN2_O_n_complexity`).
3. **Concrete `Fin 2` non-vacuity witness**: genuine 2D LP realizing `IsAlgo1Trace`,
   `InN2Nbhd`, all `n2_qn_nbhd_preservation` hypotheses, and geometric convergence
   (`exists_feasibleN2_nonvacuity_fin_two`).
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section PolynomialComplexity

/-- The standard short-step parameters `θ = 0.4` and `σ = 1 - 0.4 / √n` are admissible for
Theorem `t:n2conv` for every dimension `n ≥ 1`. -/
theorem n2_wright_params_valid (n : Type*) [Fintype n] [Nonempty n] :
    let θ : ℝ := 0.4
    let σ : ℝ := 1 - 0.4 / Real.sqrt (Fintype.card n)
    (0 < θ ∧ θ < 16 / 25) ∧ (0 < σ ∧ σ < 1) ∧
      (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ)) ≤ θ * σ := by
  intro θ σ
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hs_ge1 : 1 ≤ Real.sqrt (Fintype.card n) := Real.one_le_sqrt.mpr hN_ge1
  have hs_pos : 0 < Real.sqrt (Fintype.card n) := by linarith
  have hs_sq : Real.sqrt (Fintype.card n) ^ 2 = (Fintype.card n : ℝ) :=
    Real.sq_sqrt (by linarith)
  have hθ_range : 0 < θ ∧ θ < 16 / 25 := by dsimp [θ]; norm_num
  have hdiv_le : 0.4 / Real.sqrt (Fintype.card n) ≤ 0.4 :=
    div_le_self (by norm_num) hs_ge1
  have hdiv_pos : 0 < 0.4 / Real.sqrt (Fintype.card n) := div_pos (by norm_num) hs_pos
  have hσ_range : 0 < σ ∧ σ < 1 := by
    dsimp [σ]
    constructor <;> linarith
  have hwr : (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) /
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ)) ≤ θ * σ := by
    have hnum_eq : θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2 = 8 / 25 := by
      have hNne : (Fintype.card n : ℝ) ≠ 0 := by linarith
      dsimp only [θ, σ]
      rw [show 1 - (1 - 0.4 / Real.sqrt (Fintype.card n)) = 0.4 / Real.sqrt (Fintype.card n) by
        ring, div_pow, hs_sq]
      field_simp
      norm_num
    have h232_pos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
    have h232_sq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two]
      norm_num
    have h232_ge : (20 : ℝ) ≤ 9 * (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      have hsq : (20 : ℝ) ^ 2 ≤ (9 * (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, h232_sq]; norm_num
      exact le_of_sq_le_sq hsq (by positivity)
    have hσ_ge : (3 / 5 : ℝ) ≤ σ := by dsimp [σ]; linarith
    have hrhs_ge : (6 / 25 : ℝ) ≤ θ * σ := by dsimp [θ]; nlinarith
    have hlhs_le : (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ)) ≤ 6 / 25 := by
      rw [hnum_eq, show 1 - θ = 3 / 5 by dsimp [θ]; norm_num]
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hlhs_le.trans hrhs_ge
  exact ⟨hθ_range, hσ_range, hwr⟩

/-- Uniform step-size lower bound `0.03 / √n` for the Wright parameter choice in `𝒩₂`. -/
theorem n2_stepsize_lower_bound (n : Type*) [Fintype n] [Nonempty n] :
    let σ : ℝ := 1 - 0.4 / Real.sqrt (Fintype.card n)
    0.03 / Real.sqrt (Fintype.card n) ≤
      min ((1 - σ) / (4 * σ)) (σ * (1 - σ) / (10 * (1 - σ) + 4)) := by
  intro σ
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hs_ge1 : 1 ≤ Real.sqrt (Fintype.card n) := Real.one_le_sqrt.mpr hN_ge1
  have hs_pos : 0 < Real.sqrt (Fintype.card n) := by linarith
  have h1σ : 1 - σ = 0.4 / Real.sqrt (Fintype.card n) := by dsimp [σ]; ring
  have hσ_ge : (0.6 : ℝ) ≤ σ := by
    have h1 : 0.4 / Real.sqrt (Fintype.card n) ≤ 0.4 := div_le_self (by norm_num) hs_ge1
    dsimp [σ]; linarith
  have hσ_lt : σ < 1 := by
    have h1 : 0 < 0.4 / Real.sqrt (Fintype.card n) := div_pos (by norm_num) hs_pos
    dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  refine le_min ?_ ?_
  · rw [h1σ, le_div_iff₀ (by positivity)]
    have h1 : 0.03 / Real.sqrt (Fintype.card n) * (4 * σ) =
        (0.12 * σ) / Real.sqrt (Fintype.card n) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
  · have hden_pos : 0 < 10 * (1 - σ) + 4 := by
      have : 0 ≤ 1 - σ := by rw [h1σ]; positivity
      linarith
    have hden_le : 10 * (1 - σ) + 4 ≤ 8 := by
      have : 1 - σ ≤ 0.4 := by rw [h1σ]; exact div_le_self (by norm_num) hs_ge1
      linarith
    have hnum_ge : (0.24 : ℝ) / Real.sqrt (Fintype.card n) ≤ σ * (1 - σ) := by
      rw [h1σ, show (0.24 : ℝ) / Real.sqrt (Fintype.card n) =
        0.6 * (0.4 / Real.sqrt (Fintype.card n)) by ring]
      exact mul_le_mul_of_nonneg_right hσ_ge (div_nonneg (by norm_num) hs_pos.le)
    have hdiv : (0.24 : ℝ) / Real.sqrt (Fintype.card n) / 8 ≤
        σ * (1 - σ) / (10 * (1 - σ) + 4) :=
      div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
    refine hdiv.trans_eq' ?_
    ring

/-- A single feasible Newton step preserves membership in `𝒩₂(θ)` whenever the step stays strictly
positive and `(θ² + n(1 - σ)²) / (2^{3/2}(1 - θ)) ≤ θ σ`. -/
theorem newton_n2_nbhd_preservation {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {θ σ α : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    {x1 : n → ℝ} {lam1 : m → ℝ} {z1 : n → ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ0 : 0 ≤ σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hwr : (θ ^ 2 + (Fintype.card n : ℝ) * (1 - σ) ^ 2) /
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ)) ≤ θ * σ)
    (hn2 : InN2Nbhd A b c θ x lam z)
    (hN : IsNewtonStep A b c x lam z σ dx dlam dz)
    (hx1 : x1 = x + α • dx) (hlam1 : lam1 = lam + α • dlam) (hz1 : z1 = z + α • dz)
    (hx1_pos : ∀ j, 0 < x1 j) (hz1_pos : ∀ j, 0 < z1 j) :
    InN2Nbhd A b c θ x1 lam1 z1 := by
  have hf := hn2.inFeasibleSet
  have hμ : 0 < compMeasure x z := compMeasure_pos hf.x_pos hf.z_pos
  have hres := feasible_step_preserves_residuals hf.primal_eq hf.dual_eq hN.primal_eq hN.dual_eq α
  rw [← hx1, ← hlam1, ← hz1] at hres
  have horth := hN.dotProduct_eq_zero hf
  have hμ1 : compMeasure x1 z1 = (1 - α + α * σ) * compMeasure x z := by
    rw [newtonStep_compMeasure_eq hN hx1 hz1, horth, mul_zero, zero_div, add_zero]
  have hdiff : (fun j ↦ x1 j * z1 j - compMeasure x1 z1) =
      (1 - α) • (fun j ↦ x j * z j - compMeasure x z) +
        (α ^ 2) • (fun j ↦ dx j * dz j) := by
    ext j
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      newtonStep_comp_prod hN hx1 hz1 j, hμ1]
    ring
  have htri : vecNorm (fun j ↦ x1 j * z1 j - compMeasure x1 z1) ≤
      (1 - α) * vecNorm (fun j ↦ x j * z j - compMeasure x z) +
        α ^ 2 * vecNorm (fun j ↦ dx j * dz j) := by
    rw [hdiff]
    have h1 := vecNorm_add_le ((1 - α) • (fun j ↦ x j * z j - compMeasure x z))
      ((α ^ 2) • (fun j ↦ dx j * dz j))
    rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg (sub_nonneg.mpr hα1),
      abs_of_nonneg (sq_nonneg α)] at h1
    exact h1
  have hnewt := newton_comp_norm_le_n2 hθ0 hθ1 hn2 hN
  have hb1 : (1 - α) * vecNorm (fun j ↦ x j * z j - compMeasure x z) ≤
      (1 - α) * θ * compMeasure x z := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn2.norm_le (sub_nonneg.mpr hα1)
  have hb2 : α ^ 2 * vecNorm (fun j ↦ dx j * dz j) ≤ α ^ 2 * (θ * σ) * compMeasure x z := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnewt.trans (mul_le_mul_of_nonneg_right hwr hμ.le))
      (sq_nonneg α)
  have hb3 : ((1 - α) + α ^ 2 * σ) * θ * compMeasure x z ≤
      θ * ((1 - α + α * σ) * compMeasure x z) := by
    have hα_sq : α ^ 2 ≤ α := by nlinarith
    nlinarith [mul_pos hθ0 hμ, mul_le_mul_of_nonneg_right hα_sq hσ0]
  have hbound : vecNorm (fun j ↦ x1 j * z1 j - compMeasure x1 z1) ≤ θ * compMeasure x1 z1 := by
    calc
      vecNorm (fun j ↦ x1 j * z1 j - compMeasure x1 z1)
          ≤ (1 - α) * vecNorm (fun j ↦ x j * z j - compMeasure x z) +
              α ^ 2 * vecNorm (fun j ↦ dx j * dz j) := htri
      _ ≤ (1 - α) * θ * compMeasure x z + α ^ 2 * (θ * σ) * compMeasure x z :=
            add_le_add hb1 hb2
      _ = ((1 - α) + α ^ 2 * σ) * θ * compMeasure x z := by ring
      _ ≤ θ * ((1 - α + α * σ) * compMeasure x z) := hb3
      _ = θ * compMeasure x1 z1 := by rw [hμ1]
  rw [inN2Nbhd_iff, inFeasibleSet_iff]
  exact ⟨⟨hres.1, hres.2, hx1_pos, hz1_pos⟩, hbound⟩

/-- Worst-case `O(n)` iteration complexity of Algorithm 1 in the feasible `𝒩₂(0.4)` neighborhood
with `α_k = 0.03 / √n` and `σ_k = 1 - 0.4 / √n` (`gs2.tex:1905-1925`). -/
theorem feasibleN2_O_n_complexity {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ} {α σ : ℕ → ℝ}
    (hA : A.HasFullRowRank)
    (ht : IsAlgo1Trace A b c x lam z dx dlam dz α σ)
    (h0 : InN2Nbhd A b c 0.4 (x 0) (lam 0) (z 0))
    (hα_even : ∀ j, α (2 * j) = 0.03 / Real.sqrt (Fintype.card n))
    (hα_odd : ∀ j, α (2 * j + 1) = 0.03 / Real.sqrt (Fintype.card n))
    (hσ : ∀ k, σ k = 1 - 0.4 / Real.sqrt (Fintype.card n))
    {eps κ : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (_hκ : 0 < κ)
    (hμ0 : compMeasure (x 0) (z 0) ≤ eps ^ (-κ)) :
    (∀ k, InN2Nbhd A b c 0.4 (x k) (lam k) (z k)) ∧
    (∀ j, compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) ≤
      (1 - 0.012 / (Fintype.card n : ℝ)) * compMeasure (x (2 * j)) (z (2 * j))) ∧
    ∀ k, 2 * Nat.ceil (((κ + 1) * |Real.log eps|) / (0.012 / (Fintype.card n : ℝ))) ≤ k →
      compMeasure (x k) (z k) ≤ eps := by
  have hpv := n2_wright_params_valid n
  have hslb := n2_stepsize_lower_bound n
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hs_ge1 : 1 ≤ Real.sqrt (Fintype.card n) := Real.one_le_sqrt.mpr hN_ge1
  have hs_pos : 0 < Real.sqrt (Fintype.card n) := by linarith
  have hα_pos : 0 < 0.03 / Real.sqrt (Fintype.card n) := div_pos (by norm_num) hs_pos
  have hα_le1 : 0.03 / Real.sqrt (Fintype.card n) ≤ 1 :=
    (div_le_self (by norm_num) hs_ge1).trans (by norm_num)
  have ht_steps := (isAlgo1Trace_iff.mp ht).2.2
  have hnbhd_even : ∀ j, InN2Nbhd A b c 0.4 (x (2 * j)) (lam (2 * j)) (z (2 * j)) ∧
      InN2Nbhd A b c 0.4 (x (2 * j + 1)) (lam (2 * j + 1)) (z (2 * j + 1)) := by
    intro j
    induction j with
    | zero =>
      have hk0 := isAlgo1Step_iff.mp (ht_steps 0)
      have hN0 : IsNewtonStep A b c (x 0) (lam 0) (z 0) (σ 0) (dx 0) (dlam 0) (dz 0) :=
        hk0.1 ⟨0, rfl⟩
      have h1 : InN2Nbhd A b c 0.4 (x 1) (lam 1) (z 1) := by
        refine newton_n2_nbhd_preservation (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ h0 hN0
          hk0.2.2.1 hk0.2.2.2.1 hk0.2.2.2.2.1 (ht.x_pos 1) (ht.z_pos 1)
        · rw [hσ 0]; exact hpv.2.1.1.le
        · rw [hα_even 0]; exact hα_pos.le
        · rw [hα_even 0]; exact hα_le1
        · rw [hσ 0]; exact hpv.2.2
      exact ⟨h0, h1⟩
    | succ j ih =>
      have hpair := ht.newtonQNPair_at_two_mul j
      have h2j2 : InN2Nbhd A b c 0.4 (x (2 * (j + 1))) (lam (2 * (j + 1))) (z (2 * (j + 1))) := by
        rw [show 2 * (j + 1) = 2 * j + 2 by ring]
        refine n2_qn_nbhd_preservation hA hpair (by norm_num) (by norm_num) ?_ ?_ rfl ?_ ?_
          ih.1 ih.2 ?_ ?_ ?_ ?_
        · rw [hσ (2 * j)]; exact hpv.2.1.1.le
        · rw [hσ (2 * j)]; exact hpv.2.1.2
        · rw [hσ (2 * j), hσ (2 * j + 1)]
        · rw [hσ (2 * j)]; exact hpv.2.2
        · rw [hα_even j]; exact hα_pos
        · rw [hα_even j, hσ (2 * j)]; exact hslb
        · rw [hα_even j, hα_odd j]
        · rw [hα_odd j, hσ (2 * j)]; exact hslb.trans (min_le_right _ _)
      have hk := isAlgo1Step_iff.mp (ht_steps (2 * (j + 1)))
      have hNk : IsNewtonStep A b c (x (2 * (j + 1))) (lam (2 * (j + 1))) (z (2 * (j + 1)))
          (σ (2 * (j + 1))) (dx (2 * (j + 1))) (dlam (2 * (j + 1))) (dz (2 * (j + 1))) :=
        hk.1 ⟨j + 1, by ring⟩
      have h2j3 : InN2Nbhd A b c 0.4
          (x (2 * (j + 1) + 1)) (lam (2 * (j + 1) + 1)) (z (2 * (j + 1) + 1)) := by
        refine newton_n2_nbhd_preservation (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ h2j2 hNk
          hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1
          (ht.x_pos (2 * (j + 1) + 1)) (ht.z_pos (2 * (j + 1) + 1))
        · rw [hσ (2 * (j + 1))]; exact hpv.2.1.1.le
        · rw [hα_even (j + 1)]; exact hα_pos.le
        · rw [hα_even (j + 1)]; exact hα_le1
        · rw [hσ (2 * (j + 1))]; exact hpv.2.2
      exact ⟨h2j2, h2j3⟩
  have hnbhd_all : ∀ k, InN2Nbhd A b c 0.4 (x k) (lam k) (z k) := by
    intro k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact (hnbhd_even j).1
    · exact (hnbhd_even j).2
  have hstep_dec : ∀ j, compMeasure (x (2 * j + 1)) (z (2 * j + 1)) =
      (1 - 0.012 / (Fintype.card n : ℝ)) * compMeasure (x (2 * j)) (z (2 * j)) ∧
      compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) ≤
        (1 - 0.012 / (Fintype.card n : ℝ)) * compMeasure (x (2 * j)) (z (2 * j)) := by
    intro j
    have hpair := ht.newtonQNPair_at_two_mul j
    obtain ⟨hμ2, hμ1⟩ := hpair.compMeasure_feasible hA (hnbhd_even j).1.inFeasibleSet
    have hprod_eq : α (2 * j) * (1 - σ (2 * j)) = 0.012 / (Fintype.card n : ℝ) := by
      rw [hα_even j, hσ (2 * j), show 1 - (1 - 0.4 / Real.sqrt (Fintype.card n)) =
        0.4 / Real.sqrt (Fintype.card n) by ring]
      have hs_sq : Real.sqrt (Fintype.card n) * Real.sqrt (Fintype.card n) =
          (Fintype.card n : ℝ) := Real.mul_self_sqrt (by linarith)
      rw [div_mul_div_comm, hs_sq]
      norm_num
    have hμ1' : compMeasure (x (2 * j + 1)) (z (2 * j + 1)) =
        (1 - 0.012 / (Fintype.card n : ℝ)) * compMeasure (x (2 * j)) (z (2 * j)) := by
      rw [hμ1, hprod_eq]
    have h2_le : compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) ≤
        compMeasure (x (2 * j + 1)) (z (2 * j + 1)) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, hμ2]
      have hμ1_nn : 0 ≤ compMeasure (x (2 * j + 1)) (z (2 * j + 1)) :=
        compMeasure_nonneg (fun i ↦ (ht.x_pos (2 * j + 1) i).le)
          (fun i ↦ (ht.z_pos (2 * j + 1) i).le)
      have hfac_le : 1 - α (2 * j + 1) * (1 - σ (2 * j + 1)) ≤ 1 := by
        have h1 : 0 ≤ 1 - σ (2 * j + 1) := by
          rw [hσ (2 * j + 1)]; exact sub_nonneg.mpr hpv.2.1.2.le
        have h2 : 0 ≤ α (2 * j + 1) := by rw [hα_odd j]; exact hα_pos.le
        linarith [mul_nonneg h2 h1]
      exact mul_le_of_le_one_left hμ1_nn hfac_le
    exact ⟨hμ1', h2_le.trans_eq hμ1'⟩
  have hr0 : 0 < (0.012 : ℝ) / (Fintype.card n : ℝ) := by positivity
  have hr1 : (0.012 : ℝ) / (Fintype.card n : ℝ) < 1 := by
    have : (0.012 : ℝ) / (Fintype.card n : ℝ) ≤ 0.012 := div_le_self (by norm_num) hN_ge1
    linarith
  have hiter : ∀ k,
      2 * Nat.ceil (((κ + 1) * |Real.log eps|) / (0.012 / (Fintype.card n : ℝ))) ≤ k →
        compMeasure (x k) (z k) ≤ eps := by
    intro k hk
    have heven_bound : ∀ m : ℕ,
        Nat.ceil (((κ + 1) * |Real.log eps|) / (0.012 / (Fintype.card n : ℝ))) ≤ m →
          compMeasure (x (2 * m)) (z (2 * m)) ≤ eps := fun m hm ↦
      armijo_geometric_iter_bound (μ := fun j ↦ compMeasure (x (2 * j)) (z (2 * j)))
        heps0 heps1 hr0 hr1 (by simpa using hμ0) (fun j ↦ (hstep_dec j).2) hm
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact heven_bound m (by omega)
    · have hm_ge : Nat.ceil (((κ + 1) * |Real.log eps|) / (0.012 / (Fintype.card n : ℝ))) ≤ m :=
        by omega
      have hμ_odd : compMeasure (x (2 * m + 1)) (z (2 * m + 1)) ≤
          compMeasure (x (2 * m)) (z (2 * m)) := by
        rw [(hstep_dec m).1]
        have hμm_nn : 0 ≤ compMeasure (x (2 * m)) (z (2 * m)) :=
          compMeasure_nonneg (fun i ↦ (ht.x_pos (2 * m) i).le)
            (fun i ↦ (ht.z_pos (2 * m) i).le)
        exact mul_le_of_le_one_left hμm_nn (by linarith)
      exact hμ_odd.trans (heven_bound m hm_ge)
  exact ⟨hnbhd_all, fun j ↦ (hstep_dec j).2, hiter⟩

end PolynomialComplexity

section NonVacuity

/-- Concrete `Fin 2` non-vacuity witness on a genuine 2D linear program
(`min x₀ + x₁` subject to `x₀ - x₁ = 0`, `x ≥ 0`), realizing `IsAlgo1Trace`, `InN2Nbhd`,
all `n2_qn_nbhd_preservation` hypotheses, and `O(n)` geometric convergence under standard
Lean axioms. -/
theorem exists_feasibleN2_nonvacuity_fin_two :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ)
      (x : ℕ → Fin 2 → ℝ) (lam : ℕ → Fin 1 → ℝ) (z : ℕ → Fin 2 → ℝ)
      (dx : ℕ → Fin 2 → ℝ) (dlam : ℕ → Fin 1 → ℝ) (dz : ℕ → Fin 2 → ℝ) (α σ : ℕ → ℝ),
      A.HasFullRowRank ∧
      IsAlgo1Trace A b c x lam z dx dlam dz α σ ∧
      (∀ k, InN2Nbhd A b c 0.4 (x k) (lam k) (z k)) ∧
      (0.4 ^ 2 + (Fintype.card (Fin 2) : ℝ) * (1 - σ 0) ^ 2) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - 0.4)) ≤ 0.4 * σ 0 ∧
      0 < α 0 ∧ α 0 ≤ min ((1 - σ 0) / (4 * σ 0))
        (σ 0 * (1 - σ 0) / (10 * (1 - σ 0) + 4)) ∧
      α 0 ≤ α 1 ∧ α 1 ≤ σ 0 * (1 - σ 0) / (10 * (1 - σ 0) + 4) ∧
      (∀ j, compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) ≤
        (1 - 0.012 / (Fintype.card (Fin 2) : ℝ)) * compMeasure (x (2 * j)) (z (2 * j))) ∧
      (∀ k, 2 * Nat.ceil (((1 + 1 : ℝ) * |Real.log (1 / 2 : ℝ)|) /
        (0.012 / (Fintype.card (Fin 2) : ℝ))) ≤ k → compMeasure (x k) (z k) ≤ 1 / 2) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
  let b : Fin 1 → ℝ := ![0]
  let c : Fin 2 → ℝ := ![1, 1]
  let α₀ : ℝ := 0.03 / Real.sqrt (Fintype.card (Fin 2))
  let σ₀ : ℝ := 1 - 0.4 / Real.sqrt (Fintype.card (Fin 2))
  let r : ℝ := 1 - α₀ * (1 - σ₀)
  let x : ℕ → Fin 2 → ℝ := fun k _ ↦ r ^ k
  let lam : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let z : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  let dx : ℕ → Fin 2 → ℝ := fun k _ ↦ -(1 - σ₀) * r ^ k
  let dlam : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let dz : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ α₀
  let σ : ℕ → ℝ := fun _ ↦ σ₀
  have hA : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct]
  have hs_pos : 0 < Real.sqrt (Fintype.card (Fin 2)) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    positivity
  have hr_eq : r = 1 - 0.006 := by
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    have hsq : Real.sqrt (Fintype.card (Fin 2)) * Real.sqrt (Fintype.card (Fin 2)) = 2 := by
      rw [hcard, Real.mul_self_sqrt zero_le_two]
    dsimp only [r, α₀, σ₀]
    rw [show 1 - (1 - 0.4 / Real.sqrt (Fintype.card (Fin 2))) =
      0.4 / Real.sqrt (Fintype.card (Fin 2)) by ring, div_mul_div_comm, hsq]
    norm_num
  have hr_pos : 0 < r := by rw [hr_eq]; norm_num
  have hμ_eq : ∀ k, compMeasure (x k) (z k) = r ^ k := by
    intro k
    rw [compMeasure_eq_div]
    simp [x, z, dotProduct]
  have hpr_k : ∀ k, A *ᵥ x k = b := by
    intro k
    ext i
    fin_cases i
    simp [A, b, x, Matrix.mulVec, dotProduct]
  have hdr_k : ∀ k, Aᵀ *ᵥ lam k + z k = c := by
    intro k
    ext j
    fin_cases j <;> simp [A, c, lam, z, Matrix.mulVec, dotProduct]
  have hN_eq : ∀ k, IsNewtonStep A b c (x k) (lam k) (z k) (σ k) (dx k) (dlam k) (dz k) := by
    intro k
    rw [isNewtonStep_iff]
    have hpr0 : primalResidual A b (x k) = 0 := primalResidual_eq_zero_iff.mpr (hpr_k k)
    have hdr0 : dualResidual 0 A c (x k) (lam k) (z k) = 0 := by
      rw [dualResidual_eq_zero_iff, Matrix.zero_mulVec, sub_zero]
      exact hdr_k k
    refine ⟨?_, ?_, ?_⟩
    · rw [hpr0]
      ext i
      fin_cases i
      simp [A, dx, Matrix.mulVec, dotProduct]
    · rw [hdr0]
      ext j
      fin_cases j <;> simp [A, dlam, dz, Matrix.mulVec, dotProduct]
    · ext j
      rw [compResidual_apply, hμ_eq k]
      dsimp only [x, z, dx, dz, σ]
      ring
  have htrace : IsAlgo1Trace A b c x lam z dx dlam dz α σ := by
    rw [isAlgo1Trace_iff]
    refine ⟨fun _ ↦ by simp [x], fun _ ↦ by simp [z], fun k ↦ ?_⟩
    rw [isAlgo1Step_iff]
    refine ⟨fun _ ↦ hN_eq k, fun hodd ↦ ?_, ?_, ?_, ?_, ?_,
      fun _ ↦ pow_pos hr_pos _, fun _ ↦ zero_lt_one⟩
    · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hodd)
      rw [isQNStep_iff]
      set yk := secantY A b c (x (k - 1)) (lam (k - 1)) (z (k - 1)) (x k) (lam k) (z k)
      set sk := secantS (α (k - 1)) (dx (k - 1)) (dlam (k - 1)) (dz (k - 1))
      set vk := newtonRhs A b c (x k) (lam k) (z k) (σ k)
      set J := kktJacobian A (x (k - 1)) (z (k - 1))
      have hJunit : IsUnit J :=
        isUnit_kktJacobian hA (fun _ ↦ pow_pos hr_pos _) (fun _ ↦ zero_lt_one)
      have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJunit
      have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk_ge1
      have hr_pow : r ^ k = r ^ (k - 1) * r := by
        conv_lhs => rw [← hk_sub, pow_succ]
      have hxk_step : x k = x (k - 1) + α (k - 1) • dx (k - 1) := by
        ext j
        simp only [x, α, dx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hr_pow]
        dsimp only [r]
        ring
      have hlam_step : lam k = lam (k - 1) + α (k - 1) • dlam (k - 1) := by
        ext i; simp [lam, dlam]
      have hz_step : z k = z (k - 1) + α (k - 1) • dz (k - 1) := by
        ext j; simp [z, dz]
      have hJsk : J *ᵥ sk = yk := by
        have hsk_eq : sk = α (k - 1) • packKKT (dx (k - 1)) (dlam (k - 1)) (dz (k - 1)) :=
          secantS_def _ _ _ _
        have hyk_eq : yk = packKKT (α (k - 1) • (Aᵀ *ᵥ dlam (k - 1) + dz (k - 1)))
            (α (k - 1) • (A *ᵥ dx (k - 1)))
            (fun j ↦ x k j * z k j - x (k - 1) j * z (k - 1) j) :=
          secantY_eq_formula A b c hxk_step hlam_step hz_step
        rw [hsk_eq, packKKT_smul, kktJacobian_mulVec_packKKT, hyk_eq]
        congr 1
        · rw [Matrix.mulVec_smul, smul_add]
        · rw [Matrix.mulVec_smul]
        · ext j
          simp only [z, x, dx, dz, α, Pi.smul_apply, smul_eq_mul, mul_one, one_mul, mul_zero,
            add_zero]
          rw [hr_pow]
          dsimp only [r]
          ring
      have hH_y : J⁻¹ *ᵥ yk = sk := by
        rw [← hJsk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJdet, Matrix.one_mulVec]
      have hJv : J *ᵥ packKKT (dx k) (dlam k) (dz k) = vk := by
        dsimp only [vk]
        rw [kktJacobian_mulVec_packKKT, newtonRhs_def, packKKT_inj_iff]
        have hN' := hN_eq k
        rw [isNewtonStep_iff] at hN'
        refine ⟨hN'.2.1, hN'.1, ?_⟩
        ext j
        rw [compResidual_apply, hμ_eq k]
        simp [z, x, dx, dz, σ]
        ring
      have hH_v : J⁻¹ *ᵥ vk = packKKT (dx k) (dlam k) (dz k) := by
        rw [← hJv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJdet, Matrix.one_mulVec]
      have h0mv : Matrix.vecMulVec (0 : Fin 2 ⊕ Fin 1 ⊕ Fin 2 → ℝ) yk = 0 := by
        ext a b; simp [Matrix.vecMulVec]
      rw [broydenBadStep_eq_add, Matrix.add_mulVec, hH_y, sub_self, h0mv, smul_zero,
        Matrix.zero_mulVec, add_zero, hH_v]
    · ext j
      simp only [x, α, dx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ']
      dsimp only [r]
      ring
    · ext i; simp [lam, dlam]
    · ext j; simp [z, dz]
    · constructor
      · positivity
      · have h1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (Fin 2)) := by
          simp only [Fintype.card_fin, Nat.cast_ofNat]
          exact Real.one_le_sqrt.mpr (by norm_num)
        exact (div_le_self (by norm_num) h1).trans (by norm_num)
  have h0 : InN2Nbhd A b c 0.4 (x 0) (lam 0) (z 0) := by
    rw [inN2Nbhd_iff, inFeasibleSet_iff, hμ_eq 0]
    refine ⟨⟨hpr_k 0, hdr_k 0, fun _ ↦ by simp [x], fun _ ↦ by simp [z]⟩, ?_⟩
    have hvec0 : (fun j : Fin 2 ↦ x 0 j * z 0 j - r ^ 0) = 0 := by
      ext j; simp [x, z]
    rw [hvec0, vecNorm_zero]
    norm_num
  have hcmp := feasibleN2_O_n_complexity hA htrace h0 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (eps := (1 / 2 : ℝ)) (κ := 1) (by norm_num) (by norm_num) zero_lt_one
    (by rw [hμ_eq 0]; norm_num)
  have hpv := n2_wright_params_valid (Fin 2)
  have hslb := n2_stepsize_lower_bound (Fin 2)
  refine ⟨A, b, c, x, lam, z, dx, dlam, dz, α, σ, hA, htrace, hcmp.1, hpv.2.2,
    div_pos (by norm_num) hs_pos, hslb, le_rfl, hslb.trans (min_le_right _ _),
    hcmp.2.1, hcmp.2.2⟩

end NonVacuity

end Papers.arxiv_2208_08771
